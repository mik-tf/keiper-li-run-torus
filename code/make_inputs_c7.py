#!/usr/bin/env python3
"""Build the C7 inputs file (certify_c7.py, two-phase cover, Lemma wb2) from the point files of the numerical search.
NUMERICAL side only: how the vectors were found does not matter to the proof; certify_c7.py rechecks everything from the integers written here.
Usage: make_inputs_c7.py STEP2A_DIR OUT.json [--c8 OUT_C8.json; default OUT with _c8 before .json] [--L 593] [--nk 512] [--np 64] [--jk1 338] [--jk2 347] [--bk1 313] [--bk2 379] [--stride 4]
Point files (written by the search scripts, which are not shipped): v2_KKK_JJ.json (box: x_1 = 2 pi k / nk centre, x_2 = -pi + 2 pi (j+1)/np) and v1_KKK.json (arc).
Weights: negative entries clamped to 0, then a_j -> floor(a_j 2^50 / max_j a_j) exactly (Fraction); refuses L != 593 entries, no positive entry, a missing point.
Edges (integers over 2^40, pi from 50 digits, so rounding is irrelevant, the integers are what count): x_1 column edges 2 pi (k - 1/2) / nk
for k = jk1 .. jk2 + 1 (shared); x_2 edges a_0 + i * 2 pi / np with a_0 = -pi + pi / np and the last edge raised to >= a_0 + ceil(2 pi 2^40) + 1
(the upper end of 2 pi).  J = [u, v] = first and last x_1 edge; the same two integers are written as J and as the box seams.
"""
import sys, os, json, hashlib
from fractions import Fraction as F

PI = F("3.14159265358979323846264338327950288419716939937510")
EE = 40; DEN = 50


def die(m):
    raise SystemExit("REFUSED: " + m)


def to_int_vec(a, L):
    if not isinstance(a, list) or len(a) != L:
        die(f"vector has {0 if not isinstance(a, list) else len(a)} entries, L = {L}")
    c = [F(x) if x > 0 else F(0) for x in a]          # clamp (nonnegative at input-making)
    m = max(c)
    if m <= 0:
        die("no positive entry after the clamp (S = 0)")
    out = [(x * 2 ** DEN / m).__floor__() for x in c]
    if max(out) != 2 ** DEN or min(out) < 0 or not sum(out) > 0:
        die("internal: scaling")
    return out


def build(d, L=593, nk=512, np_=64, jk1=338, jk2=347, bk1=313, bk2=379, stride=4):
    sc = 2 ** EE
    twopi_up = (2 * PI * sc).__ceil__() + 1
    ks = list(range(jk1, jk2 + 2))
    e1 = [round(2 * PI * (F(k) - F(1, 2)) / nk * sc) for k in ks]
    a0 = round((-PI + PI / np_) * sc)
    e2 = [a0 + round(i * 2 * PI / np_ * sc) for i in range(np_)]
    last = max(a0 + round(2 * PI * sc), a0 + twopi_up)
    e2.append(last)
    arcs = []; boxes = []
    arc_ks = [k for k in range(nk) if not jk1 <= k <= jk2 and (bk1 <= k <= bk2 or k % stride == 0)]
    for k in arc_ks:
        p = os.path.join(d, f"v1_{k:03d}.json")
        if not os.path.exists(p):
            die(f"missing arc point {p}")
        j = json.load(open(p))
        if j.get("status") != 0 or "a" not in j:
            die(f"arc point {p} has no solved vector")
        arcs.append({"id": f"arc{k:03d}", "k": k, "a": to_int_vec(j["a"], L)})
    for ci, k in enumerate(range(jk1, jk2 + 1)):
        for r in range(np_):
            p = os.path.join(d, f"v2_{k:03d}_{r:02d}.json")
            if not os.path.exists(p):
                die(f"missing box point {p}")
            j = json.load(open(p))
            if j.get("status") != 0 or "a" not in j:
                die(f"box point {p} has no solved vector")
            boxes.append({"id": f"box{k:03d}_{r:02d}", "x1": [e1[ci], e1[ci + 1]], "x2": [e2[r], e2[r + 1]], "a": to_int_vec(j["a"], L)})
    r = {"L": L, "den_exp": DEN, "edge_exp": EE, "J": {"u": e1[0], "v": e1[-1]}, "arcs": arcs, "boxes": boxes,
            "note": f"nk={nk} np={np_} J columns k={jk1}..{jk2}; arcs k in {bk1}..{bk2} outside J plus every {stride}th"}
    r["source_sha256"] = source_hash(r)
    return r


def source_hash(r):
    src = [[x["id"], x["a"]] for x in r["arcs"] + r["boxes"]]
    return hashlib.sha256(json.dumps(src, separators=(",", ":")).encode()).hexdigest()


def to_c8(r):
    na = len(r["arcs"])
    vecs = [{"idx": i, "id": x["id"], "a": x["a"]} for i, x in enumerate(r["arcs"] + r["boxes"])]
    boxes = [{"x1": b["x1"], "x2": b["x2"], "vec": na + i} for i, b in enumerate(r["boxes"])]
    out = {"L": r["L"], "den_exp": r["den_exp"], "edge_exp": r["edge_exp"], "vectors": vecs, "arc_vectors": list(range(na)),
           "J": dict(r["J"]), "boxes": boxes, "source_sha256": r["source_sha256"], "note": r["note"]}
    if boxes:
        out["x2_start"] = r["boxes"][0]["x2"][0]
    return out


def main():
    a = sys.argv[1:]; opt = {"--L": 593, "--nk": 512, "--np": 64, "--jk1": 338, "--jk2": 347, "--bk1": 313, "--bk2": 379, "--stride": 4}
    pos = []; i = 0; c8 = None
    while i < len(a):
        if a[i] == "--c8":
            c8 = a[i + 1]; i += 2
        elif a[i] in opt:
            opt[a[i]] = int(a[i + 1]); i += 2
        else:
            pos.append(a[i]); i += 1
    if len(pos) != 2:
        raise SystemExit(__doc__)
    r = build(pos[0], opt["--L"], opt["--nk"], opt["--np"], opt["--jk1"], opt["--jk2"], opt["--bk1"], opt["--bk2"], opt["--stride"])
    json.dump(r, open(pos[1], "w"))
    c8 = c8 or (pos[1][:-5] + "_c8.json" if pos[1].endswith(".json") else pos[1] + "_c8.json")
    json.dump(to_c8(r), open(c8, "w"))
    print(f"wrote {c8} (C8 format), source_sha256 {r['source_sha256']}")
    print(f"wrote {pos[1]}: {len(r['arcs'])} arcs, {len(r['boxes'])} boxes, J = [{r['J']['u']}, {r['J']['v']}] over 2^{EE}")


if __name__ == "__main__":
    main()
