#!/usr/bin/env python3
"""Tests for certify_c7.py (two-phase cover, Lemma wb2).  Run where python-flint is installed (the checker needs it):
    python3 test_certify_c7.py            (env C7_TMP = work dir, C7_CODE = dir of certify_c7.py, C7_DATA = dir of z2000.json,
                                                      vectors_c2.json, cert_c2_L594.json; defaults: the directory of this file)
Every broken input must exit non-zero with FAIL and a named reason.  The one-phase regression uses C2's 48 vectors at L = 594 with an empty J.
The synthetic PASS case reuses one C2 vector in boxes: M(beta, Q) >= m_1 - N > 0 for x_1 well inside that vector's arc (m_2 >= -A_2), so it
passes by construction.  The mirrored-x_1 and far-vector cases use the same boxes with x_1 moved away: some box (the one holding the
trough of g_2) has m_2 = -A_2, so M <= m_1 - N < 0 and the box must FAIL.
"""
import os, sys, json, math, subprocess, time, unittest, shutil
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = os.environ.get("C7_CODE", HERE)
DATA = os.environ.get("C7_DATA", HERE)
TMP = os.environ.get("C7_TMP", os.path.join(HERE, "_c7_test_tmp"))
PIFR = F("3.14159265358979323846264338327950288419716939937510")
EE = 40
SC = 2 ** EE
TWOPI_UP = -int(-(2 * PIFR * SC) // 1) + 1        # ceil(2 pi 2^40) + 1 (slightly larger than the true upper end)


def load(n):
    return json.load(open(os.path.join(DATA, n)))


def run(inp, name, extra=()):
    os.makedirs(TMP, exist_ok=True)
    ip = os.path.join(TMP, name + ".in.json"); op = os.path.join(TMP, name + ".out.json")
    json.dump(inp, open(ip, "w"))
    cmd = [sys.executable, os.path.join(CODE, "certify_c7.py"), os.path.join(DATA, "z2000.json"), ip, op, "--jobs", "1",
           "--cache", os.path.join(TMP, "cache")] + list(extra)
    t0 = time.time()
    p = subprocess.run(cmd, capture_output=True, text=True)
    out = json.load(open(op)) if os.path.exists(op) else None
    return p.returncode, p.stdout, p.stderr, out, time.time() - t0


def dy(x):
    return int(round(F(x) * SC)) if not isinstance(x, float) else int(round(x * SC))


class Base(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        v = load("vectors_c2.json")
        cls.vec = {x["idx"]: x["a"] for x in v["vectors"]}
        cls.rows = load("cert_c2_L594.json")["result"]["rows"]
        cls.rho_ref = load("cert_c2_L594.json")["result"]["certified_max_rho_upper_float"]
        cls.arcs594 = [{"id": f"arc{i}", "a": a} for i, a in cls.vec.items()]
        # arc centres (phi coordinates) and half widths from the C2 record
        cen = {}
        for r in cls.rows:
            lo, hi = r["arc_lo_f"], r["arc_hi_f"]
            cen[r["idx"]] = ((lo + hi) / 2 % (2 * math.pi), (hi - lo) / 2)
        cls.cen = cen
        # centre with 2c mod 2 pi in [1, 2 pi - 1] so that the mirror image -c is more than 1 rad away
        good = [i for i, (c, h) in cen.items() if 1.0 <= (2 * c) % (2 * math.pi) <= 2 * math.pi - 1.0]
        cls.ib = max(good, key=lambda i: cen[i][1])
        # a far vector: centre 0.3 .. 1.0 rad from c
        cb = cen[cls.ib][0]
        far = [i for i, (c, h) in cen.items() if 0.3 <= abs(c - cb) <= 1.0]
        cls.far = far[0]

    def inputs(self, L=594, boxes=True, half=0.02, vec=None):
        d = {"L": L, "den_exp": 50, "edge_exp": EE, "J": {"u": 0, "v": 0}, "arcs": [dict(x) for x in self.arcs594], "boxes": []}
        if not boxes:
            return d
        c = self.cen[self.ib][0]
        u, v = dy(c - half), dy(c + half)
        mid = (u + v) // 2
        a0 = dy(-3.0)
        step = (TWOPI_UP + 3) // 4
        e2 = [a0 + i * step for i in range(5)]
        a = self.vec[self.ib] if vec is None else self.vec[vec]
        d["J"] = {"u": u, "v": v}
        for ci, (l, h) in enumerate([(u, mid), (mid, v)]):
            for ri in range(4):
                d["boxes"].append({"id": f"b{ci}_{ri}", "x1": [l, h], "x2": [e2[ri], e2[ri + 1]], "a": list(a)})
        return d

    def inputs593(self):
        d = self.inputs(L=593, boxes=False)
        for x in d["arcs"]:
            x["a"] = x["a"][:593]
        return d

    def fails(self, rc, err, key):
        self.assertNotEqual(rc, 0, "broken input was accepted")
        self.assertIn("FAIL", err)
        self.assertIn(key, err, f"reason not named; stderr: {err[-300:]}")


class T(Base):
    def test_00_regression_c2_594(self):
        rc, so, se, out, t = run(self.inputs(boxes=False), "reg", ["--L", "594"])
        print(f"\n[regression C2 L=594, 48 one-phase arcs, J empty] rc={rc} time={t:.1f}s stdout={so.strip()[:200]}", file=sys.stderr)
        self.assertEqual(rc, 0, se[-500:])
        r = out["result"]
        self.assertEqual(out["status"], "PASS")
        self.assertAlmostEqual(r["certified_max_rho_upper_float"], self.rho_ref, delta=1e-9)
        self.assertAlmostEqual(r["certified_max_rho_upper_float"], 0.9950736714, delta=1e-8)
        self.assertTrue(r["cover"]["ok"])
        self.assertEqual(len(r["arc_rows"]), 48)
        self.assertIn("code_commit", out); self.assertIn("inputs_sha256", out)

    def test_01_synthetic_pass(self):
        inp = self.inputs()
        rc, so, se, out, t = run(inp, "synth", ["--L", "594"])
        print(f"\n[synthetic PASS, 8 boxes] rc={rc} time={t:.1f}s {so.strip()[:200]}", file=sys.stderr)
        self.assertEqual(rc, 0, se[-500:])
        self.assertEqual(out["status"], "PASS")
        rows = out["result"]["box_rows"]
        self.assertEqual(len(rows), 8)
        self.assertTrue(all(r["status"] == "PASS" and r["M_lower"] > 0 for r in rows))
        mm = out["result"]["min_margin"]
        self.assertGreater(mm["M_lower"], 0); self.assertIn("where", mm)

    def test_02_broken_594_entries(self):
        d = self.inputs593()
        d["arcs"][0]["a"] = list(list(self.vec.values())[0])      # 594 entries in an L = 593 file
        self.assertEqual(len(d["arcs"][0]["a"]), 594)
        rc, so, se, out, t = run(d, "b594")
        self.fails(rc, se, "exactly L entries")

    def test_03_broken_declared_L(self):
        d = self.inputs593(); d["L"] = 594
        rc, so, se, out, t = run(d, "bL")
        self.fails(rc, se, "declared L")

    def test_04_broken_negative_entry(self):
        d = self.inputs593(); d["arcs"][3]["a"][7] = -1
        rc, so, se, out, t = run(d, "bneg")
        self.fails(rc, se, "negative weight")

    def test_05_broken_S_zero(self):
        d = self.inputs593(); d["arcs"][2]["a"] = [0] * 593
        rc, so, se, out, t = run(d, "bS0")
        self.fails(rc, se, "S = sum of weights is 0")

    def test_06_broken_seam_gap_x2_1ulp(self):
        d = self.inputs(); d["boxes"][0]["x2"][1] -= 1       # 1 ulp (2^-40) gap in the x_2 seam of column 0
        rc, so, se, out, t = run(d, "bgap", ["--L", "594"])
        self.fails(rc, se, "tiling gap or overlap in x2")

    def test_07_broken_deleted_box(self):
        d = self.inputs(); del d["boxes"][1]
        rc, so, se, out, t = run(d, "bdel", ["--L", "594"])
        self.fails(rc, se, "tiling gap or overlap in x2")

    def test_08_broken_x1_seam_shifted(self):
        d = self.inputs()
        for b in d["boxes"]:
            if b["x1"][1] == d["J"]["v"]:
                b["x1"][0] += 1          # column 1 no longer starts where column 0 ends
        rc, so, se, out, t = run(d, "bx1", ["--L", "594"])
        self.fails(rc, se, "tiling gap or overlap in x1")

    def test_09_broken_J_seam_not_inside_arc(self):
        d = self.inputs()
        v = F(d["J"]["v"], SC)
        keep = []
        rowof = {r["idx"]: r for r in self.rows}
        for x, i in zip(d["arcs"], self.vec):
            r = rowof[i]
            lo, hi = F(r["arc_lo"]), F(r["arc_hi"])
            inside = any(lo + 2 * PIFR * m < v < hi + 2 * PIFR * m for m in range(-2, 4))
            if not inside:
                keep.append(x)
        self.assertLess(len(keep), 48)
        d["arcs"] = keep
        rc, so, se, out, t = run(d, "bJ", ["--L", "594"])
        self.fails(rc, se, "not strictly inside")

    def test_10_broken_Wused_below_Wup(self):
        d = self.inputs(boxes=False); d["W_used"] = "8/10000"
        rc, so, se, out, t = run(d, "bW", ["--L", "594"])
        self.fails(rc, se, "guard refuses: W_used")

    def test_11_broken_mirrored_x1(self):
        d = self.inputs()
        u, v = d["J"]["u"], d["J"]["v"]
        d["J"] = {"u": -v, "v": -u}
        for b in d["boxes"]:
            l, h = b["x1"]; b["x1"] = [-h, -l]
        rc, so, se, out, t = run(d, "bmir", ["--L", "594"])
        self.fails(rc, se, "box")
        self.assertTrue(any(r["status"] == "FAIL" for r in out["result"]["box_rows"]))
        self.assertTrue(out["result"]["cover"]["ok"], "the failure must come from the boxes, not from the arc cover")

    def test_12_broken_neighbour_vector_far_away(self):
        d = self.inputs(vec=self.far)
        rc, so, se, out, t = run(d, "bfar", ["--L", "594"])
        self.fails(rc, se, "box")
        self.assertTrue(any(r["status"] == "FAIL" for r in out["result"]["box_rows"]))

    def test_13_unmirrored_control_passes(self):
        # control for tests 11 and 12: the same boxes with the right vector pass (this is test 01 again, from the cache)
        rc, so, se, out, t = run(self.inputs(), "ctl", ["--L", "594"])
        self.assertEqual(rc, 0, se[-300:])

    def test_15_tampered_weight_refused(self):
        import hashlib
        d = self.inputs593()
        d["source_sha256"] = hashlib.sha256(json.dumps([[x["id"], x["a"]] for x in d["arcs"] + d["boxes"]], separators=(",", ":")).encode()).hexdigest()
        d["arcs"][3]["a"][7] += 1
        rc, so, se, out, t = run(d, "btamper")
        self.fails(rc, se, "source_sha256 does not match")

    def test_14_stale_output_removed(self):
        os.makedirs(TMP, exist_ok=True)
        op = os.path.join(TMP, "bneg.out.json"); open(op, "w").write('{"status": "PASS"}')
        d = self.inputs593(); d["arcs"][3]["a"][7] = -1
        rc, so, se, out, t = run(d, "bneg")
        self.assertIsNone(out)


if __name__ == "__main__":
    unittest.main(verbosity=2)
