#!/usr/bin/env python3
"""C8: independent exact second checker for the two-phase cover at window L = 593.

Written from Lemma wb2 and the plan research/p3-bracket-step2-plan.md (sections
1 to 3), not from certify_c7.py or certify_c2.py. The transcendental enclosures
(arctan, pi, log, the unit-vector table) are copied from C6, which is itself
independent of Arb. Python integers and fractions.Fraction only: no python-flint,
no mpmath, no float in any decision. cos and sin of the rational box ends come
from rational Taylor series with an explicit remainder, rounded outward.

Usage: certify_c8.py z2000.json inputs_c7_L593.json OUT.json [--jobs N]
       [--synthetic] [--regression-L N]

Inputs file (JSON), the format C8 reads (C7 must write the same):
  "L": 593            declared length; every vector must have exactly this length
  "den_exp": 50       beta_j = a_j / 2^50
  "edge_exp": 40      box and J edges are integers over 2^40
  "vectors": [{"idx": i, "a": [593 integers >= 0]}, ...]
  "arc_vectors": [idx, ...]     one-phase vectors (absent: all vectors are arcs)
  "J": {"u": int, "v": int}     closed arc of x_1 covered by boxes; null/absent: no boxes
  "x2_start": a_0 (int)         the x_2 range is [a_0, a_0 + 2 pi]
  "boxes": [{"x1": [lo, hi], "x2": [lo, hi], "vec": idx}, ...]  closed boxes
  "W_used": "p/q" (optional)    the W the producer used; must be >= W_up as C8 derives it
Checks (any failure is FAIL or REFUSED, never silent):
  L = 593 exactly, beta_j >= 0, S > 0; arcs from Lemma wb (rho < 1, coverage of
  [v, u + 2 pi] by open arcs, v and u + 2 pi strictly inside arcs); boxes by
  Lemma wb2 (M = m_1 + m_2 - H_2 > 0, interior minimum by the sign of g', no arg);
  tiling of J x [a_0, a_0 + 2 pi] by the stored integer edges (shared edges equal,
  last x_2 edge >= a_0 + upper end of 2 pi, x_1 edges from exactly u to exactly v,
  every arc shorter than pi); W_used >= W_up.
Shared sign convention: one function g_k(y) = -2 w_k Re(e^{iy} B_k) with
B_k = sum_j beta_j e^{i j theta_k}, used for arcs and boxes alike (arcs: the arc
is the set where g_1 > H_1, derived through phi_0 = -arg B_1 - pi as in C6).
Not rechecked: part (a) of the zero list (needs zeta); C7 does that.
--synthetic is for tests only: any K, C taken from the zero file ("C_synthetic").
"""
import sys, json, time, hashlib, resource, datetime, argparse, subprocess, os
from fractions import Fraction as Fr
from math import isqrt
from multiprocessing import Pool

XP = 170          # dyadic grid 2^-XP for arguments and angle bounds
P = 160           # fixed-point scale of the unit vectors e^{i j theta}
WP = 150          # grid of the weights w_k
TINY = Fr(1, 2 ** 90)   # extra shrink of every arc end

# gamma_E, 37 decimals, a trusted constant with 1e-36 slack
GAMMA_LO = Fr(5772156649015328606065120900824024, 10 ** 34)
GAMMA_HI = GAMMA_LO + Fr(1, 10 ** 33)


def fl(x, p):  # floor of Fraction x to the grid 2^-p
    return Fr((x.numerator << p) // x.denominator, 1 << p)


def cl(x, p):
    return -fl(-x, p)


# ---------------------------------------------------------------- series
def atan_enc(x):
    """enclosure (lo, hi) of arctan(x), x Fraction in [0, 1/2]."""
    if not 0 <= x <= Fr(1, 2):
        raise Refused("atan_enc: argument outside [0, 1/2]")
    lo_x, hi_x = fl(x, XP), cl(x, XP)

    def ser(t):
        n, s, t2, pw = 0, Fr(0), t * t, t
        while True:
            term = pw / (2 * n + 1)
            s += term if n % 2 == 0 else -term
            n += 1
            pw *= t2
            nxt = pw / (2 * n + 1)
            if nxt < Fr(1, 2 ** (XP + 4)):
                break
        nxt_s = s + (nxt if n % 2 == 0 else -nxt)   # s_{n+1}
        return min(s, nxt_s), max(s, nxt_s)         # alternating, decreasing

    return fl(ser(lo_x)[0], XP), cl(ser(hi_x)[1], XP)


def pi_enc():  # Machin
    a5, a239 = atan_enc(Fr(1, 5)), atan_enc(Fr(1, 239))
    return 16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0]


PI_LO, PI_HI = pi_enc()


def atan01_enc(t):
    """arctan of exact Fraction t in [0, 1]."""
    if t <= Fr(1, 2):
        return atan_enc(t)
    u = (1 - t) / (1 + t)          # in [0, 1/3]
    ul, uh = atan_enc(u)
    return PI_LO / 4 - uh, PI_HI / 4 - ul


def atan2_enc(y, x):
    """arg of the nonzero Gaussian rational x + i y, in (-pi, pi]."""
    ax, ay = abs(x), abs(y)
    if not (ax or ay):
        raise Refused("atan2_enc: zero argument")
    if ay <= ax:
        a = atan01_enc(Fr(ay) / Fr(ax))
    else:
        b = atan01_enc(Fr(ax) / Fr(ay))
        a = (PI_LO / 2 - b[1], PI_HI / 2 - b[0])
    if x > 0 and y >= 0:
        return a
    if x <= 0 and y >= 0:
        return (PI_LO - a[1], PI_HI - a[0])
    if x < 0 and y < 0:
        return (-(PI_HI - a[0]), -(PI_LO - a[1]))
    return (-a[1], -a[0])


def atanh_enc(u):
    """artanh(u), u Fraction in [0, 1/2]."""
    lo_u, hi_u = fl(u, XP), cl(u, XP)

    def ser(t):
        s, n, t2, pw = Fr(0), 0, t * t, t
        while pw / (2 * n + 1) >= Fr(1, 2 ** (XP + 4)):
            s += pw / (2 * n + 1)
            n += 1
            pw *= t2
        return s, s + pw / (1 - t2)   # tail <= pw / (1 - t^2)

    return fl(ser(lo_u)[0], XP), cl(ser(hi_u)[1], XP)


def log_enc(x):
    """log of Fraction x in [1, 2.5] as 2 artanh((x-1)/(x+1))."""
    a, b = atanh_enc((x - 1) / (x + 1))
    return 2 * a, 2 * b


def log4pi_enc():
    a, b = atanh_enc(Fr(1, 3))      # log 2 = 2 artanh(1/3)
    l2 = (2 * a, 2 * b)
    # log(4 pi) = 3 log 2 + log(pi / 2), pi/2 in [1.57, 1.58]
    return (3 * l2[0] + log_enc(PI_LO / 2)[0], 3 * l2[1] + log_enc(PI_HI / 2)[1])


# ---------------------------------------------------------------- zeros
def load_zeros(path):
    z = json.load(open(path))
    eps = Fr(2) ** z["eps_exp"]
    out = []
    for mm, me, rm, re_ in z["gamma_mid_man_exp_rad_man_exp"]:
        mid = Fr(mm) * Fr(2) ** me
        rad = abs(Fr(rm) * Fr(2) ** re_)
        out.append((mid, eps + rad))
    return out, z


def zero_data(mid, e):
    glo, ghi = mid - e, mid + e
    if not glo > 1:
        raise Refused("zero_data: lower end of the zero interval must exceed 1")
    th_lo = fl(2 * atan_enc(1 / (2 * ghi))[0], XP)   # theta decreases in g
    th_hi = cl(2 * atan_enc(1 / (2 * glo))[1], XP)
    w_hi = cl(1 / (Fr(1, 4) + glo * glo), WP)         # w decreases in g
    w_lo = fl(1 / (Fr(1, 4) + ghi * ghi), WP)
    return th_lo, th_hi, w_lo, w_hi


def unit_table(th_m, L):
    """fixed point (units 2^-P) of e^{i j th_m}, j < L, error <= 8 j units."""
    t2 = th_m * th_m
    c, s = Fr(0), Fr(0)
    term_c, term_s = Fr(1), th_m
    n = 0
    tol = Fr(1, 2 ** (P + 10))
    while True:   # th_m < 1: alternating, decreasing terms
        c += term_c if n % 2 == 0 else -term_c
        s += term_s if n % 2 == 0 else -term_s
        term_c = term_c * t2 / ((2 * n + 1) * (2 * n + 2))
        term_s = term_s * t2 / ((2 * n + 2) * (2 * n + 3))
        n += 1
        if term_c < tol and term_s < tol:
            break
    one = 1 << P
    ur = (c.numerator * one + c.denominator // 2) // c.denominator
    ui = (s.numerator * one + s.denominator // 2) // s.denominator
    zr, zi = [one], [0]
    for _ in range(1, L):
        a, b = zr[-1], zi[-1]
        zr.append((a * ur - b * ui) >> P)    # floor: error < 1 per component
        zi.append((a * ui + b * ur) >> P)
    return zr, zi




# ------------------------------------------------- cos and sin of a rational
def cos_sin_enc(y):
    """enclosures ((clo, chi), (slo, shi)) of cos y and sin y, y an exact
    Fraction with |y| <= 16: Taylor series, remainder <= 2 |first omitted term|
    once the term ratio is <= 1/2."""
    if not abs(y) <= 16:
        raise Refused("cos_sin_enc: |y| must be <= 16")
    y2 = y * y
    tol = Fr(1, 2 ** (XP + 4))

    def ser(term, a):
        s, n = Fr(0), 0
        while True:
            s += term if n % 2 == 0 else -term
            ratio = y2 / ((2 * n + a) * (2 * n + a + 1))
            term = term * ratio
            n += 1
            nxt_ratio = y2 / ((2 * n + a) * (2 * n + a + 1))
            if nxt_ratio <= Fr(1, 2) and abs(term) < tol:
                break
        rem = 2 * abs(term)
        lo, hi = fl(s - rem, XP), cl(s + rem, XP)
        return max(lo, Fr(-1)), min(hi, Fr(1))

    return ser(Fr(1), 1), ser(y, 2)


# ------------------------------------------------------ interval arithmetic
def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return min(p), max(p)


def isub(a, b):
    return a[0] - b[1], a[1] - b[0]


def iadd(a, b):
    return a[0] + b[0], a[1] + b[1]


def sqrt_up(q):
    """rational upper bound of sqrt(q), q >= 0 Fraction."""
    n = (q.numerator << 200) // q.denominator + 1
    return Fr(isqrt(n) + 1, 1 << 100)


def g_enc(w, re, im, cs):
    """enclosure of g(y) = -2 w Re(e^{iy} B) = -2 w (Re B cos y - Im B sin y)."""
    t = isub(imul(re, cs[0]), imul(im, cs[1]))
    r = imul(w, t)
    return -2 * r[1], -2 * r[0]


def dg_sign_enc(re, im, cs):
    """enclosure of D(y) = Re B sin y + Im B cos y; g'(y) = 2 w D(y)."""
    return iadd(imul(re, cs[1]), imul(im, cs[0]))


def m_lower(w, re, im, cs_a, cs_b):
    """lower bound of min over the arc [a, b] (b - a < pi) of g (Lemma wb2 rule)."""
    mod_up = sqrt_up(max(abs(re[0]), abs(re[1])) ** 2 + max(abs(im[0]), abs(im[1])) ** 2)
    a_up = 2 * w[1] * mod_up
    da, db = dg_sign_enc(re, im, cs_a), dg_sign_enc(re, im, cs_b)
    interior = da[1] < 0 and db[0] > 0          # g'(a) < 0 < g'(b) certified
    not_interior = da[0] >= 0 or db[1] <= 0     # g'(a) >= 0 or g'(b) <= 0 certified
    if not_interior and not interior:
        ga, gb = g_enc(w, re, im, cs_a), g_enc(w, re, im, cs_b)
        return min(ga[0], gb[0]), "ends"
    return -a_up, "interior_or_undecided"


# ---------------------------------------------------------------- zero sums
def arc_interval(w1, re1, im1, errd, H1):
    """One-phase arc where g_1(y) = A cos(y - phi) > H1, phi = -arg B_1 - pi, from the
    enclosure B_1 in the disc of radius errd around the centre of (re1, im1).
    Returns (status, reason, left, right, rho_up, A_lower). Guards (review finding 3):
    (b) B_1 must stay away from 0 (mod_lo > 0 and relative radius < 1/4), so arg is
    well defined on the whole enclosure; only the arg of the centre is used and the
    angular error 2 s_up is subtracted from both ends, so the branch cut is harmless
    (the arc is an interval mod 2 pi: arg = pi and arg = -pi give the same arc);
    (a) the caller tries every 2 pi shift of the arc (cover_shifts), not one."""
    cre, cim = (re1[0] + re1[1]) / 2, (im1[0] + im1[1]) / 2
    mod_lo = Fr(isqrt(int((cre * cre + cim * cim) * (1 << 400)))) / (1 << 200) - errd
    if mod_lo <= 0:
        return "FAIL", "B1 lower end not positive", None, None, None, None
    a_lo_amp = 2 * w1[0] * mod_lo
    rho_up = cl(H1 / a_lo_amp, 100)
    if rho_up >= 1:
        return "FAIL", "rho >= 1", None, None, rho_up, a_lo_amp
    al, ah = atan2_enc(cim, cre)
    s_up = cl(errd / mod_lo, 100)
    if s_up >= Fr(1, 4):
        return "FAIL", "B1 enclosure too wide", None, None, rho_up, a_lo_amp
    delta = 2 * s_up
    phi_lo, phi_hi = -ah - PI_HI, -al - PI_LO
    s2 = 1 - rho_up * rho_up
    sq_lo = Fr(isqrt((s2.numerator << (2 * XP)) // s2.denominator), 1 << XP)
    ac_lo = atan2_enc(sq_lo, rho_up)[0]
    left = phi_hi + delta - ac_lo + TINY
    right = phi_lo - delta + ac_lo - TINY
    if right <= left:
        return "FAIL", "empty arc", None, None, rho_up, a_lo_amp
    return "PASS", None, left, right, rho_up, a_lo_amp


def cover_shifts(arcs, t_lo, t_hi):
    """Chain of open arcs, each tried at every 2 pi shift m in -1..3, covering [t_lo, t_hi].
    Returns (ok, gap_at, chain, min_overlap, first_arc)."""
    shifts = []
    for (l, r, idx) in arcs:
        for m in range(-1, 4):
            sh = (m * 2 * PI_LO, m * 2 * PI_HI)
            shifts.append((l + max(sh), r + min(sh), idx))   # conservative: smaller arc
    cur, chain, min_ov, prev_r, first = t_lo, [], None, None, None
    while cur <= t_hi:
        cand = [s for s in shifts if s[0] < cur < s[1]]
        if not cand:
            return False, cur, chain, min_ov, first
        best = max(cand, key=lambda s: s[1])
        if prev_r is not None:
            ov = prev_r - best[0]
            min_ov = ov if min_ov is None else min(min_ov, ov)
        else:
            first = best[2]
        chain.append(best[2])
        cur = prev_r = best[1]
    return True, None, chain, min_ov, first


def process_chunk(args):
    idxs, zeros, nz, jsum, L = args
    sum_wlo = 0
    nvec = len(nz)
    hacc = [0] * nvec
    first = {}
    for k in idxs:
        mid, e = zeros[k]
        th_lo, th_hi, w_lo, w_hi = zero_data(mid, e)
        wlo_int = int(w_lo * (1 << WP))
        whi_int = int(w_hi * (1 << WP))
        sum_wlo += wlo_int
        th_m = fl((th_lo + th_hi) / 2, XP)
        r = max(th_hi - th_m, th_m - th_lo)
        r_units = -((-r.numerator << P) // r.denominator)
        zr, zi = unit_table(th_m, L)
        rows = []
        for i in range(nvec):
            br = sum(b * zr[j] for j, b in nz[i])
            bi = sum(b * zi[j] for j, b in nz[i])
            # fixed-point error <= 8 j units per component (norm <= 12 j), theta radius part <= r_units sum j beta_j (a norm bound)
            err = jsum[i] * (12 + r_units)     # component half-width and disc radius, units 2^-(P+50)
            if k < 2:
                rows.append((br, bi, err))
            else:
                up = isqrt(br * br + bi * bi) + 1 + err
                hacc[i] += 2 * whi_int * up
        if k < 2:
            first[k] = (wlo_int, whi_int, rows)
    return sum_wlo, hacc, first


# ---------------------------------------------------------------- helpers
def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def fdec(x, nd=12):
    x = Fr(x)
    sgn = "-" if x < 0 else ""
    x = abs(x)
    n = (x.numerator * 10 ** nd) // x.denominator
    s = str(n).rjust(nd + 1, "0")
    return sgn + s[:-nd] + "." + s[-nd:]


def code_commit():
    here = os.path.dirname(os.path.abspath(__file__))
    try:
        h = subprocess.run(["git", "-C", here, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
        d = subprocess.run(["git", "-C", here, "status", "--porcelain", "--", os.path.abspath(__file__)],
                           capture_output=True, text=True).stdout.strip()
        return {"commit": h or "unknown", "script_dirty": bool(d)}
    except Exception:
        return {"commit": "unknown", "script_dirty": True}


class Refused(Exception):
    pass


def source_hash(vecs):
    """as scripts/bracket/make_inputs_c7.py source_hash: sha256 of json [[id, a], ...] over arcs then boxes."""
    src = [[v["id"], v["a"]] for v in vecs]
    return hashlib.sha256(json.dumps(src, separators=(",", ":")).encode()).hexdigest()


# ------------------------------------------------------------ input checks
def check_inputs(inp, L_req, K, synthetic):
    """returns dict of parsed data; raises Refused with the named reason."""
    if inp.get("L") != L_req:
        raise Refused(f"declared L = {inp.get('L')}, need exactly {L_req}")
    if inp.get("den_exp") != 50:
        raise Refused("den_exp != 50")
    ee = inp.get("edge_exp")
    if not isinstance(ee, int) or not 0 < ee <= 80:
        raise Refused("edge_exp missing or out of range")
    vecs = inp["vectors"]
    byidx = {}
    for v in vecs:
        if v["idx"] in byidx:
            raise Refused(f"duplicate vector idx {v['idx']}")
        a = v["a"]
        if len(a) != L_req:
            raise Refused(f"vector {v['idx']} has {len(a)} weights, need L = {L_req}")
        if not all(isinstance(x, int) and not isinstance(x, bool) for x in a):
            raise Refused(f"vector {v['idx']} has a non-integer weight")
        if min(a) < 0:
            raise Refused(f"vector {v['idx']} has a negative weight")
        if sum(a) <= 0:
            raise Refused(f"vector {v['idx']} has S = 0")
        byidx[v["idx"]] = v
    if not synthetic or "source_sha256" in inp:
        if "source_sha256" not in inp:
            raise Refused("source_sha256 missing")
        if any("id" not in v for v in vecs):
            raise Refused("source_sha256 given but a vector has no id")
        if source_hash(vecs) != inp["source_sha256"]:
            raise Refused("source_sha256 does not match the weights (inputs tampered or stale)")
    arc_ids = inp.get("arc_vectors")
    if arc_ids is None:
        arc_ids = [v["idx"] for v in vecs]
    for i in arc_ids:
        if i not in byidx:
            raise Refused(f"arc vector {i} not in vectors")
    boxes = inp.get("boxes") or []
    J = inp.get("J")
    if boxes and not J:
        raise Refused("boxes given without J")
    if J and not boxes:
        raise Refused("J given without boxes")
    for b in boxes:
        if b["vec"] not in byidx:
            raise Refused(f"box vector {b['vec']} not in vectors")
    return {"edge_exp": ee, "vecs": vecs, "byidx": byidx, "arc_ids": arc_ids,
            "boxes": boxes, "J": J}


def check_tiling(boxes, J, a0, ee):
    """exact integer check of the tiling of J x [a0, a0 + 2 pi]. Returns a
    list of named failures (empty = ok)."""
    fails = []
    u, v = J["u"], J["v"]
    unit = Fr(1, 1 << ee)
    if not u < v:
        fails.append("J: u >= v")
    x1lo = min(b["x1"][0] for b in boxes)
    x1hi = max(b["x1"][1] for b in boxes)
    if x1lo != u:
        fails.append(f"J seam: smallest box x1 edge {x1lo} != u {u}")
    if x1hi != v:
        fails.append(f"J seam: largest box x1 edge {x1hi} != v {v}")
    for n, b in enumerate(boxes):
        for key in ("x1", "x2"):
            lo, hi = b[key]
            if not lo < hi:
                fails.append(f"box {n}: empty {key}")
            elif Fr(hi - lo) * unit >= PI_LO:
                fails.append(f"box {n}: {key} arc not shorter than pi")
    xe = sorted({e for b in boxes for e in b["x1"]})
    top = Fr(a0) * unit + 2 * PI_HI
    for s_lo, s_hi in zip(xe, xe[1:]):
        col = sorted((b["x2"][0], b["x2"][1], n) for n, b in enumerate(boxes)
                     if b["x1"][0] <= s_lo and b["x1"][1] >= s_hi)
        if not col:
            fails.append(f"tiling gap: no box over x1 slab [{s_lo}, {s_hi}]")
            continue
        if col[0][0] != a0:
            fails.append(f"tiling: slab [{s_lo}, {s_hi}] starts at x2 edge {col[0][0]}, need a_0 = {a0}")
        for p, q in zip(col, col[1:]):
            if q[0] != p[1]:
                kind = "gap" if q[0] > p[1] else "overlap"
                fails.append(f"tiling {kind}: slab [{s_lo}, {s_hi}], box {p[2]} ends {p[1]}, box {q[2]} starts {q[0]}")
        if Fr(col[-1][1]) * unit < top:
            fails.append(f"tiling: slab [{s_lo}, {s_hi}] last x2 edge below a_0 + 2 pi (upper end)")
    return fails


# ------------------------------------------------------------------- main
def _run(zpath, ipath, outpath, jobs, synthetic=False, L_req=593):
    t0 = time.time()
    rec = {"purpose": "proof" if not synthetic else "test", "certificate": "C8", "status": None,
           "run_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
           "code": code_commit(), "script_sha256": sha(__file__),
           "inputs_sha256": {"zeros": sha(zpath), "inputs": sha(ipath)}, "argv": sys.argv[1:]}

    def finish(status, reason, code, result=None):
        rec["status"] = status
        rec["reason"] = reason
        rec["result"] = result
        rec["time_total_s"] = round(time.time() - t0, 2)
        json.dump(rec, open(outpath, "w"), indent=1)
        print(f"{status}  {reason}")
        return code

    zeros, zraw = load_zeros(zpath)
    K = len(zeros)
    if not synthetic and K != 2000:
        return finish("REFUSED", "need 2000 zeros", 2)
    if K < 3:
        return finish("REFUSED", "need at least 3 zeros", 2)
    if not synthetic and L_req != 593:
        pass   # only reachable through --regression-L, recorded below
    inp = json.load(open(ipath))
    try:
        d = check_inputs(inp, L_req, K, synthetic)
    except Refused as e:
        return finish("REFUSED", str(e), 2)
    L, ee = L_req, d["edge_exp"]
    vecs, byidx, boxes, J = d["vecs"], d["byidx"], d["boxes"], d["J"]
    pos = {v["idx"]: n for n, v in enumerate(vecs)}
    fails = []
    a0 = inp.get("x2_start")
    if boxes:
        if a0 is None:
            return finish("REFUSED", "x2_start missing", 2)
        fails += check_tiling(boxes, J, a0, ee)
    nvec = len(vecs)
    nz = [[(j, b) for j, b in enumerate(v["a"]) if b] for v in vecs]
    jsum = [sum(j * b for j, b in n) for n in nz]
    S = [Fr(sum(v["a"]), 1 << 50) for v in vecs]

    if synthetic:
        C_up = Fr(zraw["C_synthetic"])
    else:
        C_up = 2 + GAMMA_HI - log4pi_enc()[0]
    chunks = [[0], [1]] + [list(range(2 + c, K, jobs * 8)) for c in range(jobs * 8)]
    chunks = [c for c in chunks if c]
    tasks = [(c, zeros, nz, jsum, L) for c in chunks]
    if jobs > 1:
        with Pool(jobs) as pool:
            res = pool.map(process_chunk, tasks, chunksize=1)
    else:
        res = [process_chunk(t) for t in tasks]
    t_sums = time.time() - t0
    sum_wlo = sum(r[0] for r in res)
    first = {}
    for r in res:
        first.update(r[2])
    W_up = C_up - 2 * Fr(sum_wlo, 1 << WP)
    if not (0 < W_up and (synthetic or W_up < Fr(1, 1000))):
        return finish("REFUSED", f"W upper end implausible {float(W_up)}", 2)
    if "W_used" in inp:
        Wu = Fr(inp["W_used"])
        if Wu < W_up:
            return finish("REFUSED", f"W_used {float(Wu):.6e} below W_up {float(W_up):.6e}", 2)
    Hk = [sum(r[1][i] for r in res) for i in range(nvec)]   # k >= 3, units 2^-(WP+P+50)
    scale = Fr(1, 1 << (WP + P + 50))
    unit = Fr(1, 1 << (P + 50))
    P2 = 2 * PI_HI

    def zk(k, i):
        """(w interval, Re interval, Im interval, error radius errq) for zero k, vector i."""
        wlo, whi, rows = first[k]
        br, bi, err = rows[i]
        e = err * unit
        return ((Fr(wlo, 1 << WP), Fr(whi, 1 << WP)), (br * unit - e, br * unit + e),
                (bi * unit - e, bi * unit + e), e)

    def mod_up_of(re, im):
        return sqrt_up(max(abs(re[0]), abs(re[1])) ** 2 + max(abs(im[0]), abs(im[1])) ** 2)

    # H_2 upper end (k >= 3) per vector; H_1 upper end adds the k = 2 term
    H2 = []
    for i in range(nvec):
        H2.append(Hk[i] * scale + W_up * S[i])
    H1 = []
    for i in range(nvec):
        w2, re2, im2, _ = zk(1, i)
        H1.append(H2[i] + 2 * w2[1] * mod_up_of(re2, im2))

    # ---- arcs
    arcs, arow = [], []
    max_rho = Fr(0)
    for idx in d["arc_ids"]:
        i = pos[idx]
        w1, re1, im1, e1 = zk(0, i)
        row = {"vec": idx}
        arow.append(row)
        st, why, left, right, rho_up, a_lo_amp = arc_interval(w1, re1, im1, e1, H1[i])
        row["M_lower"] = None if a_lo_amp is None else str(a_lo_amp - H1[i])
        if a_lo_amp is not None:
            row["M_lower_dec"] = fdec(a_lo_amp - H1[i], 15)
        if rho_up is not None:
            row["rho_upper"] = fdec(rho_up, 15)
            max_rho = max(max_rho, rho_up)
        if st != "PASS":
            row.update(status="FAIL", reason=why)
            fails.append(f"arc vector {idx}: {why}")
            continue
        row.update(status="PASS", arc_lo=fdec(left, 15), arc_hi=fdec(right, 15))
        arcs.append((left, right, idx))

    # ---- coverage of [v, u + 2 pi] by open arcs
    unit_e = Fr(1, 1 << ee)
    if boxes:
        t_lo = Fr(J["v"]) * unit_e
        t_hi = Fr(J["u"]) * unit_e + P2
    else:
        t_lo, t_hi = Fr(0), P2
    cover = {"target_lo": fdec(t_lo, 12), "target_hi_upper": fdec(t_hi, 12)}
    cover_ok, gap, chain, min_ov, first_arc = cover_shifts(arcs, t_lo, t_hi)
    if not cover_ok:
        what = "J seam v not strictly inside an arc" if not chain and boxes else "coverage gap"
        fails.append(f"{what} at {fdec(gap, 9)}")
        cover.update(gap_at=fdec(gap, 12))
    else:
        cover["first_arc_vec"] = first_arc
        cover["last_arc_vec"] = chain[-1]
    cover.update(ok=cover_ok, chain_len=len(chain), min_strict_overlap=None if min_ov is None else fdec(min_ov, 12))

    # ---- boxes (Lemma wb2)
    cs_cache = {}

    def cs(e):
        if e not in cs_cache:
            cs_cache[e] = cos_sin_enc(Fr(e) * unit_e)
        return cs_cache[e]

    brow = []
    max_ratio, min_M = None, None
    for n, b in enumerate(boxes):
        i = pos[b["vec"]]
        row = {"box": n, "x1": b["x1"], "x2": b["x2"], "vec": b["vec"]}
        brow.append(row)
        w1, re1, im1, _ = zk(0, i)
        w2, re2, im2, _ = zk(1, i)
        m1, r1 = m_lower(w1, re1, im1, cs(b["x1"][0]), cs(b["x1"][1]))
        m2, r2 = m_lower(w2, re2, im2, cs(b["x2"][0]), cs(b["x2"][1]))
        M = m1 + m2 - H2[i]
        row["M_lower"] = str(M)
        row["M_lower_dec"] = fdec(M, 15)
        row["min_rule"] = [r1, r2]
        min_M = M if min_M is None else min(min_M, M)
        if M > 0:
            ratio = cl(H2[i] / (m1 + m2), 100)
            row["ratio_upper"] = fdec(ratio, 15)
            max_ratio = ratio if max_ratio is None else max(max_ratio, ratio)
            row["status"] = "PASS"
        else:
            row["status"] = "FAIL"
            row["reason"] = "M <= 0"
            fails.append(f"box {n} (x1 {b['x1']}, x2 {b['x2']}): M lower end {fdec(M, 9)} <= 0")
    t_total = time.time() - t0
    ok = not fails
    result = {
        "L": L, "vectors": nvec, "arc_vectors": len(arcs) + sum(1 for r in arow if r["status"] != "PASS"),
        "boxes": len(boxes), "zeros_used": K,
        "arithmetic": "python int and fractions.Fraction, rational Taylor with explicit remainder, dyadic outward rounding",
        "W_upper": fdec(W_up, 15), "W_upper_float": float(W_up),
        "max_rho_upper": fdec(max_rho, 15) if arow else None,
        "max_box_ratio_upper": None if max_ratio is None else fdec(max_ratio, 15),
        "min_box_M_lower": None if min_M is None else fdec(min_M, 15),
        "min_box_M_lower_exact": None if min_M is None else str(min_M),
        "cover": cover, "tiling_failures": [f for f in fails if f.startswith(("tiling", "J seam", "J:", "box"))
                                           and "M lower" not in f],
        "failures": fails[:200], "n_failures": len(fails),
        "arc_rows": arow, "box_rows": brow,
        "time_sums_s": round(t_sums, 2), "time_total_s": round(t_total, 2), "jobs": jobs,
        "peak_rss_kb_self": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "python_version": sys.version.split()[0],
    }
    reason = (f"max rho {fdec(max_rho, 10) if arow else '-'}  max box ratio "
              f"{fdec(max_ratio, 10) if max_ratio is not None else '-'}  W_up {float(W_up):.10e}  "
              f"{len(boxes)} boxes {nvec} vectors {t_total:.1f}s") if ok else \
             f"{len(fails)} failure(s), first: {fails[0]}"
    return finish("PASS" if ok else "FAIL", reason, 0 if ok else 1, result)


def run(zpath, ipath, outpath, jobs, synthetic=False, L_req=593):
    """a domain guard deep in the arithmetic raises Refused: no PASS, a REFUSED record, exit 2."""
    try:
        return _run(zpath, ipath, outpath, jobs, synthetic, L_req)
    except Refused as e:
        json.dump({"purpose": "proof" if not synthetic else "test", "certificate": "C8", "status": "REFUSED",
                   "reason": str(e), "result": None, "argv": sys.argv[1:]}, open(outpath, "w"), indent=1)
        print(f"REFUSED  {e}")
        return 2


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("zeros")
    ap.add_argument("inputs")
    ap.add_argument("out")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--synthetic", action="store_true", help="tests only")
    ap.add_argument("--regression-L", type=int, default=593,
                    help="regression runs only (C2's 594 vectors as arcs); the real certificate is 593")
    a = ap.parse_args()
    sys.exit(run(a.zeros, a.inputs, a.out, min(a.jobs, 4), a.synthetic, a.regression_L))
