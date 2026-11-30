#!/usr/bin/env python3
"""Tests for certify_c8.py (pure Python, run on the desktop: about a minute).

Usage: python3 test_c8.py WORKDIR
Builds a tiny synthetic problem (4 zeros, vectors that are single unit weights,
J of width 0.1), runs C8 on it as a black box and checks the exit code and the
named reason. The synthetic problem uses --synthetic (any K, C from the zero
file); the real zero list is not needed. Broken inputs must FAIL (exit 1) or be
REFUSED (exit 2), loudly, with the named reason.
"""
import sys, os, json, math, subprocess, copy, math
HERE = os.path.dirname(os.path.abspath(__file__))
C8 = os.path.join(HERE, "certify_c8.py")
EE = 40
G = [3.0, 5.0, 8.0, 12.0]


def make_zeros(path):
    mids = [[round(g * 2 ** 20), -20, 0, 0] for g in G]
    w = [1 / (0.25 + g * g) for g in G]
    # C_synthetic = 2 sum w + 1e-3 (as an exact fraction string)
    from fractions import Fraction as Fr
    c = 2 * sum(Fr(1) / (Fr(1, 4) + Fr(m[0], 2 ** 20) ** 2) for m in mids) + Fr(1, 1000)
    json.dump({"eps_exp": -60, "gamma_mid_man_exp_rad_man_exp": mids, "C_synthetic": str(c)}, open(path, "w"))


def phi1(j0):
    th = 2 * math.atan(1 / (2 * G[0]))
    return (-j0 * th - math.pi) % (2 * math.pi)


def delta_vec(j0, L=593, val=2 ** 50):
    a = [0] * L
    a[j0] = val
    return a


def best_j0(center):
    def dist(j):
        d = (phi1(j) - center) % (2 * math.pi)
        return min(d, 2 * math.pi - d)
    return min(range(593), key=dist)


def make_inputs():
    jc = 4.2
    j_box = best_j0(jc)
    c_box = phi1(j_box)
    # J = [c - 0.05, c + 0.05] around the peak (as a real number near 4.2)
    cb = jc + ((c_box - jc + math.pi) % (2 * math.pi) - math.pi)
    u = math.floor((cb - 0.05) * 2 ** EE)
    v = math.ceil((cb + 0.05) * 2 ** EE)
    mid = (u + v) // 2
    step = math.ceil((2 * math.pi + 1e-9) * 2 ** EE / 8)
    a0 = -math.floor(math.pi * 2 ** EE) - 5
    boxes = []
    for (lo, hi) in ((u, mid), (mid, v)):
        for r in range(8):
            boxes.append({"x1": [lo, hi], "x2": [a0 + r * step, a0 + (r + 1) * step], "vec": 100})
    vecs = [{"idx": 100, "a": delta_vec(j_box)}]
    arcs = []
    n_arcs = 8
    for i in range(n_arcs):
        j0 = best_j0(i * 2 * math.pi / n_arcs)
        vecs.append({"idx": i, "a": delta_vec(j0)})
        arcs.append(i)
    inp = {"L": 593, "den_exp": 50, "edge_exp": EE, "vectors": vecs, "arc_vectors": arcs,
           "J": {"u": u, "v": v}, "x2_start": a0, "boxes": boxes}
    return inp, {"v": v / 2 ** EE, "j_box": j_box, "cb": cb}


def run(work, name, inp, extra=()):
    ip = os.path.join(work, name + "_in.json")
    op = os.path.join(work, name + "_out.json")
    json.dump(inp, open(ip, "w"))
    p = subprocess.run([sys.executable, "-I", C8, os.path.join(work, "z.json"), ip, op, "--synthetic", *extra],
                       capture_output=True, text=True)
    out = json.load(open(op)) if os.path.exists(op) else None
    return p.returncode, p.stdout.strip(), out



def unit_tests():
    """cos/sin enclosures against math, and m_lower (the interior-minimum rule)
    against a fine sampling of g on random arcs shorter than pi."""
    import random, importlib.util
    from fractions import Fraction as Fr
    spec = importlib.util.spec_from_file_location("c8", C8)
    c8 = importlib.util.module_from_spec(spec); spec.loader.exec_module(c8)
    rnd = random.Random(1)
    for _ in range(40):
        y = Fr(rnd.randint(-12 * 2 ** 40, 12 * 2 ** 40), 2 ** 40)
        (cl, ch), (sl, sh) = c8.cos_sin_enc(y)
        assert cl <= Fr(math.cos(float(y))) + Fr(1, 10 ** 12) and ch >= Fr(math.cos(float(y))) - Fr(1, 10 ** 12)
        assert ch - cl < Fr(1, 2 ** 150) and sh - sl < Fr(1, 2 ** 150)
        assert cl <= Fr(math.cos(float(y)))+Fr(1,10**12) and sl <= math.sin(float(y)) + 1e-12 <= sh + 2e-12
    worst, rules = 1.0, set()
    for _ in range(300):
        re_ = rnd.uniform(-1, 1); im = rnd.uniform(-1, 1)
        w = rnd.uniform(0.01, 0.2)
        a = Fr(rnd.randint(-6 * 2 ** 40, 6 * 2 ** 40), 2 ** 40)
        b = a + Fr(rnd.randint(1, 3 * 2 ** 40), 2 ** 40)
        mk = lambda x: (Fr(x), Fr(x))
        m, rule = c8.m_lower((mk(w)), (mk(re_)), (mk(im)), c8.cos_sin_enc(a), c8.cos_sin_enc(b))
        rules.add(rule)
        fa, fb = float(a), float(b)
        g = lambda y: -2 * w * (re_ * math.cos(y) - im * math.sin(y))
        true_min = min(g(fa + (fb - fa) * t / 2000) for t in range(2001))
        assert float(m) <= true_min + 1e-12, (float(m), true_min)
        worst = min(worst, true_min - float(m))
    assert rules == {"ends", "interior_or_undecided"}, rules
    arc_guard_tests(c8)
    print("ok   unit: cos_sin_enc and m_lower sound on random inputs; rules seen", sorted(rules))


def arc_guard_tests(c8):
    """Review finding 3: arcs are sound for every 2 pi shift and when arg is ill defined."""
    import random, cmath
    from fractions import Fraction as Fr
    rnd = random.Random(7)
    pt = lambda x: (Fr(x), Fr(x))
    # (b) enclosure of B containing 0 (disc radius >= |centre|), also straddling the cut: FAIL
    for (cr, ci, e) in ((0.0, 0.0, 1e-3), (-1e-4, 0.0, 1e-3), (-1.0, 1e-9, 2.0), (-1.0, 0.0, 1.0)):
        r = c8.arc_interval(pt(0.1), (Fr(cr), Fr(cr)), (Fr(ci), Fr(ci)), Fr(e), Fr(1, 100))
        assert r[0] == "FAIL" and r[2] is None, (cr, ci, e, r)
    # (b) enclosure wide but away from 0, straddling the branch cut: FAIL (too wide) or sound
    r = c8.arc_interval(pt(0.1), (Fr(-1), Fr(-1)), (Fr(0), Fr(0)), Fr(1, 2), Fr(1, 100))
    assert r[0] == "FAIL", r
    # arcs near the branch cut: every B in the disc, every 2 pi shift: g > H on the arc
    n_pass = 0
    for _ in range(200):
        ang = math.pi + rnd.uniform(-0.2, 0.2) if rnd.random() < 0.5 else rnd.uniform(-math.pi, math.pi)
        mod = rnd.uniform(0.5, 2)
        cr, ci = mod * math.cos(ang), mod * math.sin(ang)
        e = rnd.choice([1e-9, 1e-3, 0.05])
        w, H = 0.1, rnd.uniform(0.01, 0.15)
        st, why, l, rr, _, _ = c8.arc_interval(pt(w), pt(cr), pt(ci), Fr(e), Fr(H))
        if st != "PASS":
            continue
        n_pass += 1
        for _ in range(8):
            th = rnd.uniform(0, 2 * math.pi); rad = e * math.sqrt(rnd.random())
            B = complex(cr, ci) + rad * cmath.exp(1j * th)
            for k in range(-2, 3):
                for t in range(11):
                    y = float(l) + (float(rr) - float(l)) * t / 10 + 2 * math.pi * k
                    g = -2 * w * (cmath.exp(1j * y) * B).real
                    # arc at shift k is where g > H holds (the arc is mod 2 pi)
                    assert g > H - 1e-12, (cr, ci, e, H, y, g)
    assert n_pass > 50, n_pass
    # (a) minimiser/arc reached only after a 2 pi shift: arc around -1.8 must cover [4.0, 5.0]
    arc = (Fr(-2.3), Fr(-1.0), 5)
    ok, gap, chain, _, first = c8.cover_shifts([arc], Fr(4), Fr(5))
    assert ok and chain == [5], (ok, gap)
    # shift by 2 pi in the other direction (arc near 10, target near 3.5) and a real gap
    ok, gap, chain, _, _ = c8.cover_shifts([(Fr(9.0), Fr(10.0), 6)], Fr(3.0), Fr(3.5))
    assert ok, gap
    ok, gap, _, _, _ = c8.cover_shifts([arc], Fr(0), Fr(5))
    assert not ok and gap is not None
    print("ok   unit: arc guards (B containing 0, branch cut, 2 pi shifts)")


def main(work):
    unit_tests()
    os.makedirs(work, exist_ok=True)
    make_zeros(os.path.join(work, "z.json"))
    base, info = make_inputs()
    results = []

    def expect(name, inp, code, needle, extra=()):
        rc, out, rec = run(work, name, inp, extra)
        ok = rc == code and needle in out
        results.append((name, ok))
        print(("ok   " if ok else "BAD  ") + f"{name}: exit {rc} (want {code}) {out[:150]}")

    expect("synthetic_pass", base, 0, "PASS")
    rc, out, rec = run(work, "synthetic_pass", base)
    r = rec["result"]
    assert r["boxes"] == 16 and float(r["max_box_ratio_upper"]) < 0.5 and float(r["max_rho_upper"]) < 0.7, r["max_box_ratio_upper"]
    print("     pass case: max rho", r["max_rho_upper"], "max box ratio", r["max_box_ratio_upper"],
          "min M", r["min_box_M_lower"], "time", r["time_total_s"], "s")

    b = copy.deepcopy(base); b["vectors"][1]["a"].append(0)
    expect("vector_length_594", b, 2, "need L = 593")
    b = copy.deepcopy(base); b["L"] = 594
    expect("declared_L_594", b, 2, "declared L = 594")
    b = copy.deepcopy(base); b["vectors"][1]["a"][5] = -1
    expect("negative_entry", b, 2, "negative weight")
    b = copy.deepcopy(base); b["vectors"][1]["a"] = [0] * 593
    expect("S_zero", b, 2, "S = 0")
    b = copy.deepcopy(base); b["boxes"][3]["x2"][0] += 1      # 1 ulp gap (2^-40) between rows 2 and 3
    expect("seam_gap_1ulp", b, 1, "tiling gap")
    b = copy.deepcopy(base); b["boxes"][3]["x2"][0] -= 1
    expect("seam_overlap_1ulp", b, 1, "tiling overlap")
    b = copy.deepcopy(base); b["boxes"][7]["x2"][1] -= 1000   # last edge below a0 + 2 pi
    b["boxes"][7]["x2"][1] = b["boxes"][7]["x2"][0] + 2 ** 38
    expect("last_x2_edge_short", b, 1, "tiling")
    b = copy.deepcopy(base); b["J"]["v"] += 1
    expect("J_seam_v_differs_from_box_edge", b, 1, "J seam")
    # J seam not strictly inside an arc: drop every arc whose float arc holds v (+ margin)
    b = copy.deepcopy(base)
    th = 2 * math.atan(1 / (2 * G[0]))
    w = [1 / (0.25 + g * g) for g in G]
    rho = (2 * sum(w[1:]) + 1e-3) / (2 * w[0])
    hw = math.acos(rho)
    keep = []
    for idx in b["arc_vectors"]:
        j0 = next(i for i, x in enumerate(b["vectors"][1:], 1) if x["idx"] == idx)
        j0 = b["vectors"][j0]["a"].index(2 ** 50)
        p0 = phi1(j0)
        near = min(abs(((p0 - info["v"] + math.pi) % (2 * math.pi)) - math.pi), 9)
        if near > hw + 0.05:
            keep.append(idx)
    assert len(keep) < len(b["arc_vectors"])
    b["arc_vectors"] = keep
    expect("J_seam_v_not_in_arc", b, 1, "J seam v not strictly inside an arc")
    # an arc vector fails (rho >= 1) while boxes are present: FAIL, no crash (name clash `first`)
    b = copy.deepcopy(base)
    for v in b["vectors"]:
        if v["idx"] == b["arc_vectors"][0]:
            v["a"] = [2 ** 50] * 593   # B1 small, S large: rho >= 1
    expect("arc_fails_with_boxes", b, 1, "arc vector")
    b = copy.deepcopy(base); b["W_used"] = "1/1000000"
    expect("W_used_below_W_up", b, 2, "W_used")
    b = copy.deepcopy(base); b["W_used"] = "1/10"
    expect("W_used_above_ok", b, 0, "PASS")
    # mirrored x_1: boxes and J reflected
    b = copy.deepcopy(base)
    for bx in b["boxes"]:
        bx["x1"] = [-bx["x1"][1], -bx["x1"][0]]
    b["J"] = {"u": -base["J"]["v"], "v": -base["J"]["u"]}
    expect("mirrored_x1", b, 1, "M lower end")
    # box assigned the vector of an arc 1 rad away
    b = copy.deepcopy(base)
    b["boxes"][0]["vec"] = best_vec_far(base, info)
    expect("box_wrong_vector", b, 1, "M lower end")
    # one box deleted
    b = copy.deepcopy(base); del b["boxes"][5]
    expect("box_deleted", b, 1, "tiling")
    # J wider than the boxes
    b = copy.deepcopy(base); b["J"]["u"] -= 10
    expect("J_wider_than_boxes", b, 1, "J seam")
    # source_sha256: right hash passes, one weight changed (hash left) is refused
    sys.path.insert(0, os.path.join(os.path.dirname(C8), "..", "..", "..", "scripts", "bracket"))
    import hashlib
    def with_hash(inp):
        b = copy.deepcopy(inp)
        for v in b["vectors"]:
            v["id"] = "v%d" % v["idx"]
        b["source_sha256"] = hashlib.sha256(json.dumps([[v["id"], v["a"]] for v in b["vectors"]], separators=(",", ":")).encode()).hexdigest()
        return b
    hb = with_hash(base)
    expect("source_sha256_ok", hb, 0, "PASS")
    b = copy.deepcopy(hb); b["vectors"][1]["a"][5] += 1
    expect("tampered_weight_refused", b, 2, "source_sha256 does not match")
    # domain guards must hold under python -O (an assert would vanish)
    code = ("import importlib.util,sys\nfrom fractions import Fraction as Fr\n"
            "s=importlib.util.spec_from_file_location('c8',%r);c=importlib.util.module_from_spec(s);s.loader.exec_module(c)\n"
            "n=0\n"
            "for f,a in ((c.cos_sin_enc,(Fr(17),)),(c.atan_enc,(Fr(3,4),)),(c.zero_data,(Fr(1,2),Fr(1,100)))):\n"
            "    try: f(*a)\n"
            "    except c.Refused: n+=1\n"
            "assert n==3 or sys.exit(1)\n" % C8)
    try:   # without the guard the arithmetic runs away: a timeout is a failure
        p = subprocess.run([sys.executable, "-O", "-c", code], capture_output=True, text=True, timeout=60)
        ok, msg = p.returncode == 0, p.stderr[-200:]
    except subprocess.TimeoutExpired:
        ok, msg = False, "timeout (guard absent under -O)"
    results.append(("guards_refuse_under_O", ok))
    print(("ok   " if ok else "BAD  ") + "guards_refuse_under_O: " + msg)
    bad = [n for n, ok in results if not ok]
    print(f"{len(results) - len(bad)}/{len(results)} passed" + (f"  FAILED: {bad}" if bad else ""))
    return 1 if bad else 0


def best_vec_far(base, info):
    # an arc vector whose peak is far from the J centre
    cb = info["cb"]
    best, bd = None, -1
    for v in base["vectors"][1:]:
        j0 = v["a"].index(2 ** 50)
        d = (phi1(j0) - cb) % (2 * math.pi)
        d = min(d, 2 * math.pi - d)
        if d > bd:
            best, bd = v["idx"], d
    return best


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
