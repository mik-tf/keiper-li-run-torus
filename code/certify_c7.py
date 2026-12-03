#!/usr/bin/env python3
"""Certificate C7 (this paper): two-phase cover at window L (L = 593), Lemma wb2.
Spec: Lemma wb2 of this paper.  Base code: certify_c2.py (setup_globals, zero_task, sum logic).

Claim certified (CONDITIONAL ON RH and part (a) of the zero list, like C2): every window of L consecutive indices has both signs of c_n,
provided (i) the one-phase arcs (C2 logic) cover [v, u + 2 pi] by open arcs with strict overlaps, v and u + 2 pi strictly inside arcs, and
(ii) the closed boxes tile J x [a_0, a_0 + 2 pi], J = [u, v], and every box has a certified lower end of M(beta, Q) > 0 (Lemma wb2).

Inputs (JSON, see make_inputs_c7.py; all coordinates are integers over 2^edge_exp, weights integers over 2^den_exp):
  {"L": 593, "den_exp": 50, "edge_exp": 40, "J": {"u": int, "v": int}, "W_used": "p/q" (optional; default the certified upper end of W),
   "arcs":  [{"id": str, "a": [L ints]}],
   "boxes": [{"id": str, "x1": [lo, hi], "x2": [lo, hi], "a": [L ints]}]}
J empty (u = v, no boxes) is the one-phase case (the C2 regression: every window of L is excluded by arcs alone).

What the checker does itself (nothing is assumed):
  * L must equal the --L option (default 593) and the declared L; every vector has exactly L entries, every beta_j >= 0 (integer), S > 0;
  * tiling: columns (equal x1 intervals) chain with shared edges from u to v; inside a column the x2 intervals chain with equal shared
    edges and the last edge >= first edge + 2 pi (upper end of pi); every interval is shorter than pi;
  * W_used >= certified upper end of W; zeros: Hardy Z sign change at both ends of all 2000 intervals (as C2);
  * theta*_k, w*_k balls over I_k; B_1, B_2 and H_3 = sum_{k>=3} 2 w_k |B_k|upper from them; H_2 = H_3 + W_used S;
  * boxes: m_k = lower bound of g_k over the arc [a, b] with the arg-free interior-minimum rule (section 1 IMPORTANT):
    g_k(y) = -2 w_k Re(e^{iy} B_k); interior minimum certified -> -A_upper; certified absent -> min of the lower ends of g_k(a), g_k(b);
    undecided -> -A_upper.  M = m_1 + m_2 - H_2; the decision is on the LOWER end of M (never the midpoint);
  * arcs: rho upper < 1 as in C2; coverage of [v, u + 2 pi] as in C2; the same g_k function is used to check the arc centre phi0 = -arg B_1 - pi
    (g_1(phi0) must enclose A_1 = 2 w_1 |B_1|: a sign-mirrored phase is refused).
Result JSON: per arc and box the lower end of M, ratio upper end, minimum-margin location, PASS or FAIL; input hashes; script sha and code commit.
Usage: python3 certify_c7.py ZEROS.json INPUTS.json OUT.json [--L 593] [--jobs 1] [--cache DIR] [--structure-only]
   or: python3 certify_c7.py INPUTS_DIR OUT.json   (INPUTS_DIR holds z2000.json and inputs_c7_L593.json)
Failures: SystemExit("FAIL ...") with status 1; a failing arc or box also writes OUT with status FAIL.  No assert.
"""
import sys, json, time, resource, hashlib, datetime, os, subprocess
from fractions import Fraction
from multiprocessing import Pool
import flint
from flint import arb, acb, ctx, fmpq, arb_mat

EPS_EXP = -20
DEN_EXP = 50
PREC = 128
NCHUNK = 16
BATCH = 128          # vectors per sum task (memory)
CODE_TAG = "c7-v1"
FZ = Fraction


def fail(msg):
    raise SystemExit("FAIL: " + msg)


def sg(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def Zf(t):
    s = acb(arb(1) / 2, t)
    thv = acb(arb(1) / 4, t / 2).lgamma().imag - t / 2 * arb.pi().log()
    return (acb(0, thv).exp() * s.zeta()).real


def q(man, e):
    return fmpq(man * 2 ** e, 1) if e >= 0 else fmpq(man, 2 ** (-e))


def mk(t):
    m, e, rm, re_ = t
    return arb(m) * arb(2) ** e + (arb(rm) * arb(2) ** re_) * arb(-1).union(arb(1))


def ex(x):
    m, e = x.mid().man_exp(); r, re_ = x.rad().man_exp()
    return (int(m), int(e), int(r), int(re_))


def frac(x):
    if x.rad() != 0:
        fail("internal: endpoint is not exact")
    m, e = x.man_exp()
    return FZ(int(m)) * FZ(2) ** int(e)


def fstr(f):
    return f"{f.numerator}/{f.denominator}"


def isint(x):
    return type(x) is int


# ---------------------------------------------------------------- the shared sign function (arcs and boxes)
def g_val(wk, B, y):
    """g_k(y) = -2 w_k Re(e^{iy} B_k) = -2 w_k (Re B cos y - Im B sin y).  wk arb, B acb, y arb."""
    return -2 * wk * (B.real * y.cos() - B.imag * y.sin())


def g_der(wk, B, y):
    """g_k'(y) = 2 w_k (Re B sin y + Im B cos y)."""
    return 2 * wk * (B.real * y.sin() + B.imag * y.cos())


def a_upper(wk, B):
    """A_k upper end (exact arb): 2 w_k |B_k|."""
    return (2 * wk * B.abs_upper()).upper()


def m_lower(wk, B, a, b):
    """certified lower bound of min of g_k over [a, b] (a < b exact arbs, b - a < pi) and a tag for where it comes from."""
    da = g_der(wk, B, a); db = g_der(wk, B, b)
    if da < 0 and db > 0:
        return -a_upper(wk, B), "interior(-A)"
    if da > 0 or db < 0:
        ga = g_val(wk, B, a).lower(); gb = g_val(wk, B, b).lower()
        return (ga, "left") if ga <= gb else (gb, "right")
    return -a_upper(wk, B), "undecided(-A)"


# ---------------------------------------------------------------- globals, filled in main and in each worker by setup_globals
G = {}


def setup_globals(zfile):
    ctx.prec = PREC
    zj = json.load(open(zfile))
    N = zj["N"]
    if not (zj["count_NT"] == N == 2000 and zj["sign_changes"] == N and zj["eps_exp"] == EPS_EXP):
        fail("zeros header is not N = 2000, 2000 sign changes, eps 2^-20")
    mids = [arb(q(l[0], l[1])) for l in zj["gamma_mid_man_exp_rad_man_exp"]]
    if len(mids) != N:
        fail("number of midpoints")
    eps = arb(2) ** EPS_EXP
    pm1 = arb(-1).union(arb(1))
    G["N"] = N; G["mids"] = mids; G["eps"] = eps
    G["T"] = arb(fmpq(*zj["T"]))
    gam = [g + eps * pm1 for g in mids]
    one = arb(1)
    G["w"] = [one / (one / 4 + g * g) for g in gam]
    G["th"] = [2 * (one / (2 * g)).atan() for g in gam]


def zero_task(rng):
    ctx.prec = PREC
    mids, eps, N, T = G["mids"], G["eps"], G["N"], G["T"]
    for i in rng:
        g = mids[i]
        if not (g - eps) > 0:
            return f"zero {i+1} interval not positive"
        if not sg(Zf(g - eps)) * sg(Zf(g + eps)) == -1:
            return f"no Hardy Z sign change at the endpoints of interval {i+1}"
        nxt = mids[i + 1] - eps if i + 1 < N else T
        if not (g + eps) < nxt:
            return f"interval {i+1} overlaps the next one (or exceeds T)"
    return None


def sum_task(args):
    """ks 0-based zero indices, vecs list of int lists.  k = 0, 1 return B_1, B_2 per vector; k >= 2 are summed into H_3 = sum 2 w_k |B_k|upper."""
    ks, vecs = args
    ctx.prec = PREC
    nv = len(vecs); L = len(vecs[0])
    two50 = arb(2) ** DEN_EXP
    ent = []
    for j in range(L):
        for v in range(nv):
            ent.append(arb(vecs[v][j]) / two50)       # exact
    Am = arb_mat(L, nv, ent)
    w, th = G["w"], G["th"]
    part = [arb(0)] * nv
    Bs = {}
    for k in ks:
        cr = []; sr = []
        for j in range(L):
            e = acb(0, th[k] * j).exp()
            cr.append(e.real); sr.append(e.imag)
        Re = arb_mat(1, L, cr) * Am
        Im = arb_mat(1, L, sr) * Am
        if k < 2:
            Bs[k] = [ex(Re[0, v]) + ex(Im[0, v]) for v in range(nv)]
        else:
            for v in range(nv):
                part[v] = part[v] + 2 * w[k] * acb(Re[0, v], Im[0, v]).abs_upper()
    return [ex(p) for p in part], Bs


# ---------------------------------------------------------------- input checks (integers only, before any heavy work)
def read_inputs(vfile, L_expected):
    try:
        V = json.load(open(vfile))
    except Exception as e:
        fail(f"inputs unreadable: {e}")
    if V.get("den_exp") != DEN_EXP:
        fail("weights den_exp must be 50")
    ee = V.get("edge_exp")
    if not isint(ee) or ee < 0 or ee > 60:
        fail("edge_exp missing or not an integer in 0..60")
    L = V.get("L")
    if not isint(L) or L != L_expected:
        fail(f"declared L = {L} but the window is L = {L_expected}: refused (length is a format rule)")
    J = V.get("J")
    if not isinstance(J, dict) or not isint(J.get("u")) or not isint(J.get("v")):
        fail("J must hold integer u and v")
    arcs = V.get("arcs"); boxes = V.get("boxes")
    if not isinstance(arcs, list) or not isinstance(boxes, list) or not arcs:
        fail("arcs missing or empty")
    items = []
    for kind, lst in (("arc", arcs), ("box", boxes)):
        for it in lst:
            vid = it.get("id", "?")
            raw = it.get("a")
            if not isinstance(raw, list):
                fail(f"{kind} {vid}: no weight list")
            if not all(isint(x) for x in raw):
                fail(f"{kind} {vid}: weight is not an integer")
            if len(raw) != L:
                fail(f"{kind} {vid} has {len(raw)} weights, the window is L = {L}: refused (exactly L entries, window = support)")
            if any(x < 0 for x in raw):
                fail(f"{kind} {vid}: negative weight (beta_j < 0) refused")
            if not sum(raw) > 0:
                fail(f"{kind} {vid}: S = sum of weights is 0: refused")
            items.append((kind, vid))
    ids = [i for i in items]
    if len(set(ids)) != len(ids):
        fail("duplicate ids")
    if "source_sha256" in V:
        src = [[x["id"], x["a"]] for x in arcs + boxes]
        if hashlib.sha256(json.dumps(src, separators=(",", ":")).encode()).hexdigest() != V["source_sha256"]:
            fail("source_sha256 does not match the weights (inputs tampered or stale)")
    return V, L, ee, J["u"], J["v"]


def check_tiling(boxes, u, v, ee):
    """exact integer tiling check of J x [a_0, a_0 + 2 pi]."""
    ctx.prec = PREC
    sc = 2 ** ee
    pi_lo = (FZ(frac(arb.pi().lower())) * sc).__floor__()           # floor(pi_lower * 2^ee)
    twopi_lo = (FZ(frac((2 * arb.pi()).lower())) * sc).__floor__()
    twopi_up = (FZ(frac((2 * arb.pi()).upper())) * sc).__ceil__()    # ceil(2 pi_upper * 2^ee)
    if not boxes:
        if u != v:
            fail("no boxes but J = [u, v] is not empty (u != v)")
        return twopi_up, 0
    if not u < v:
        fail("boxes present but J is empty or reversed (need u < v)")
    if not v - u < twopi_lo:
        fail("J is not shorter than 2 pi")
    cols = {}
    for b in boxes:
        x1, x2 = b.get("x1"), b.get("x2")
        for nm, x in (("x1", x1), ("x2", x2)):
            if not (isinstance(x, list) and len(x) == 2 and isint(x[0]) and isint(x[1])):
                fail(f"box {b.get('id')}: {nm} must be two integers")
            if not x[0] < x[1]:
                fail(f"box {b.get('id')}: empty or reversed {nm} interval")
            if not x[1] - x[0] < pi_lo:
                fail(f"box {b.get('id')}: {nm} interval is not shorter than pi")
        cols.setdefault((x1[0], x1[1]), []).append(b)
    keys = sorted(cols)
    if keys[0][0] != u:
        fail(f"tiling: first x1 column edge {keys[0][0]} is not the J seam u = {u}")
    if keys[-1][1] != v:
        fail(f"tiling: last x1 column edge {keys[-1][1]} is not the J seam v = {v} (J seam must be the same integer as in the arc cover)")
    for c0, c1 in zip(keys, keys[1:]):
        if c0[1] != c1[0]:
            fail(f"tiling gap or overlap in x1: column ending {c0[1]} then column starting {c1[0]}")
    for key in keys:
        col = sorted(cols[key], key=lambda b: tuple(b["x2"]))
        for b0, b1 in zip(col, col[1:]):
            if b0["x2"][1] != b1["x2"][0]:
                fail(f"tiling gap or overlap in x2 (seam {b0['x2'][1]} vs {b1['x2'][0]}) in column {key}: boxes {b0['id']}, {b1['id']}")
        if col[-1]["x2"][1] < col[0]["x2"][0] + twopi_up:
            fail(f"tiling: x2 edges of column {key} do not reach a_0 + 2 pi (upper end of pi)")
    return twopi_up, len(keys)


def main():
    args = sys.argv[1:]
    opt = {"--jobs": "1", "--cache": None, "--L": "593"}
    flags = {"--structure-only": False}
    pos = []
    i = 0
    while i < len(args):
        if args[i] in opt:
            opt[args[i]] = args[i + 1]; i += 2
        elif args[i] in flags:
            flags[args[i]] = True; i += 1
        else:
            pos.append(args[i]); i += 1
    if len(pos) == 2 and os.path.isdir(pos[0]):
        zfile = os.path.join(pos[0], "z2000.json"); vfile = os.path.join(pos[0], "inputs_c7_L593.json"); out = pos[1]
    elif len(pos) == 3:
        zfile, vfile, out = pos
    else:
        raise SystemExit(__doc__)
    L_exp = int(opt["--L"]); jobs = int(opt["--jobs"]); cache = opt["--cache"]
    t_start = time.time()
    ctx.prec = PREC
    if os.path.exists(out):
        os.remove(out)                       # a stale PASS must never be mistaken for this run
    def sha(p):
        return hashlib.sha256(open(p, "rb").read()).hexdigest()
    V, L, ee, u, v = read_inputs(vfile, L_exp)
    arcs = V["arcs"]; boxes = V["boxes"]
    twopi_up_int, ncols = check_tiling(boxes, u, v, ee)
    if flags["--structure-only"]:
        print(f"STRUCTURE OK: L={L} arcs={len(arcs)} boxes={len(boxes)} columns={ncols}")
        return
    setup_globals(zfile)
    N = G["N"]; w = G["w"]; th = G["th"]
    # ---- constants and the W_used guard
    C = 2 + arb.const_euler() - (4 * arb.pi()).log()
    W = C - 2 * sum(w, arb(0))
    if not W > 0:
        fail("W not positive")
    Wu = W.upper()
    if V.get("W_used") is None:
        Wused_u = Wu
    else:
        try:
            p_, q_ = str(V["W_used"]).split("/")
            wb = arb(fmpq(int(p_), int(q_)))
        except Exception:
            fail("W_used must be a string p/q")
        if not wb.lower() >= Wu:
            fail(f"guard refuses: W_used {V['W_used']} is below the certified upper end of W = {float(Wu)}")
        Wused_u = wb.upper()
    # ---- zero intervals
    t0 = time.time()
    with Pool(jobs, initializer=setup_globals, initargs=(zfile,)) as pool:   # works under any start method
        zres = pool.map(zero_task, [range(c, N, NCHUNK) for c in range(NCHUNK)])
    for r in zres:
        if r:
            fail(r)
    t_zeros = time.time() - t0
    # ---- per-vector sums
    t0 = time.time()
    zsha = sha(zfile)
    allv = [("arc", x["id"], x["a"]) for x in arcs] + [("box", x["id"], x["a"]) for x in boxes]
    keys = [hashlib.sha256((CODE_TAG + zsha + str(L) + ",".join(map(str, a))).encode()).hexdigest() for _, _, a in allv]
    got = {}; cache_hits = 0
    if cache:
        for n_, kx in enumerate(keys):
            p = os.path.join(cache, kx + ".json")
            if os.path.exists(p):
                got[n_] = json.load(open(p)); cache_hits += 1
    todo = [n_ for n_ in range(len(allv)) if n_ not in got]
    for b0 in range(0, len(todo), BATCH):
        sub = todo[b0:b0 + BATCH]
        tv = [allv[n_][2] for n_ in sub]
        tasks = [([0, 1], tv)] + [([k for k in range(2, N) if k % NCHUNK == c], tv) for c in range(NCHUNK)]
        with Pool(jobs, initializer=setup_globals, initargs=(zfile,)) as pool:   # works under any start method
            res = pool.map(sum_task, tasks, chunksize=1)
        Bs = res[0][1]
        for pos_, n_ in enumerate(sub):
            tot = arb(0)
            for c in range(1, NCHUNK + 1):
                tot = tot + mk(tuple(res[c][0][pos_]))
            got[n_] = {"H3": list(ex(tot)), "B1": list(Bs[0][pos_]), "B2": list(Bs[1][pos_])}
            if cache:
                os.makedirs(cache, exist_ok=True)
                json.dump(got[n_], open(os.path.join(cache, keys[n_] + ".json"), "w"))
    t_sums = time.time() - t0

    def getB(n_, nm):
        t = got[n_][nm]
        return acb(mk(tuple(t[:4])), mk(tuple(t[4:])))
    two50 = arb(2) ** DEN_EXP
    twopi = 2 * arb.pi()
    sc = arb(2) ** ee
    problems = []
    margins = []          # (M_lower arb, kind, id, where)
    # ---- one-phase arcs
    arc_rows = []; segs = []; rho_max = None
    for n_, x in enumerate(arcs):
        S = sum((arb(t) / two50 for t in x["a"]), arb(0))
        H3 = mk(tuple(got[n_]["H3"])); B1 = getB(n_, "B1"); B2 = getB(n_, "B2")
        N1 = H3 + 2 * w[1] * B2.abs_upper() + Wused_u * S         # upper end of the one-phase numerator
        absl = B1.abs_lower()
        if not absl > 0:
            problems.append(f"arc {x['id']}: |B_1| ball contains 0: refused"); arc_rows.append({"id": x["id"], "status": "FAIL", "why": "|B1| contains 0"}); continue
        A1l = (2 * w[0] * absl).lower()
        rho_up = (N1 / (2 * w[0] * absl)).upper()
        Mlow = (A1l - N1).lower()
        phi0 = -B1.arg() - arb.pi()
        # the shared sign function must see a maximum A_1 at phi0 (refuses a mirrored phase convention)
        gdiff = g_val(w[0], B1, phi0) - 2 * w[0] * (B1.real ** 2 + B1.imag ** 2).sqrt()
        if not gdiff.overlaps(arb(0)):
            fail(f"arc {x['id']}: g_1(phi0) does not equal 2 w_1 |B_1|: sign convention mismatch")
        row = {"id": x["id"], "rho_upper": rho_up.str(15, radius=False), "M_lower": float(Mlow), "M_lower_exact": Mlow.str(15, radius=False)}
        if not rho_up < 1:
            row["status"] = "FAIL"; row["why"] = "rho upper >= 1"
            problems.append(f"arc {x['id']}: rho upper end {float(rho_up)} >= 1")
            arc_rows.append(row); margins.append((Mlow, "arc", x["id"], "phi0"))
            continue
        h = rho_up.acos()
        lo = (phi0 - h).upper(); hi = (phi0 + h).lower()
        if not hi > lo:
            row["status"] = "FAIL"; row["why"] = "empty arc"; problems.append(f"arc {x['id']}: empty arc")
            arc_rows.append(row); continue
        row.update({"status": "PASS", "arc_lo": fstr(frac(lo)), "arc_hi": fstr(frac(hi)), "arc_lo_f": float(lo), "arc_hi_f": float(hi)})
        arc_rows.append(row)
        margins.append((Mlow, "arc", x["id"], "phi0"))
        if rho_max is None or rho_up > rho_max:
            rho_max = rho_up
        for m in range(-2, 4):
            sh = twopi * m
            segs.append((frac((lo + sh).upper()), frac((hi + sh).lower()), x["id"]))
    # ---- coverage of [v, u + 2 pi] by open arcs
    uF = FZ(u, 2 ** ee); vF = FZ(v, 2 ** ee)
    target = uF + frac(twopi.upper())
    segs = [s for s in segs if s[1] > s[0]]

    def inside(pt):
        return any(lo_ < pt < hi_ for lo_, hi_, _ in segs)
    cover_ok = True
    if not inside(vF):
        problems.append("J seam v is not strictly inside any one-phase arc"); cover_ok = False
    if not inside(target):
        problems.append("J seam u + 2 pi is not strictly inside any one-phase arc"); cover_ok = False
    chain = []; min_ov = None
    if cover_ok:
        cur = vF
        while cur <= target:
            best = None
            for lo_, hi_, ix in segs:
                if lo_ < cur < hi_ and (best is None or hi_ > best[1]):
                    best = (lo_, hi_, ix)
            if best is None:
                problems.append(f"coverage gap at phi = {float(cur)} (no arc contains the point; arcs open, an end shared is a gap)")
                cover_ok = False
                break
            if chain:
                ov = float(cur - best[0])
                min_ov = ov if min_ov is None else min(min_ov, ov)
            chain.append(best[2]); cur = best[1]
    # ---- boxes
    box_rows = []; Rmax = None
    na = len(arcs)
    for n_, b in enumerate(boxes):
        idx = na + n_
        S = sum((arb(t) / two50 for t in b["a"]), arb(0))
        H3 = mk(tuple(got[idx]["H3"])); B1 = getB(idx, "B1"); B2 = getB(idx, "B2")
        H2 = H3 + Wused_u * S
        a1 = arb(b["x1"][0]) / sc; b1 = arb(b["x1"][1]) / sc
        a2 = arb(b["x2"][0]) / sc; b2 = arb(b["x2"][1]) / sc
        m1, t1 = m_lower(w[0], B1, a1, b1)
        m2, t2 = m_lower(w[1], B2, a2, b2)
        Mlow = (m1 + m2 - H2.upper()).lower()
        den = m1 + m2
        Rup = (H2.upper() / den).upper() if den > 0 else None
        ok = Mlow > 0
        row = {"id": b["id"], "x1": b["x1"], "x2": b["x2"], "M_lower": float(Mlow), "M_lower_exact": Mlow.str(15, radius=False),
               "R_upper": (float(Rup) if Rup is not None else None), "where": {"x1": t1, "x2": t2}, "status": "PASS" if ok else "FAIL"}
        box_rows.append(row)
        margins.append((Mlow, "box", b["id"], f"x1:{t1},x2:{t2}"))
        if not ok:
            problems.append(f"box {b['id']}: certified lower end of M = {float(Mlow)} <= 0")
        if Rup is not None and (Rmax is None or Rup > Rmax):
            Rmax = Rup
    minm = min(margins, key=lambda t: float(t[0])) if margins else None
    status = "PASS" if not problems else "FAIL"
    peak_self = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    peak_child = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    here = os.path.dirname(os.path.abspath(sys.argv[0]))
    try:
        commit = subprocess.run(["git", "-C", here, "rev-parse", "HEAD"], capture_output=True, text=True, timeout=20).stdout.strip() or "unknown"
        dirty = bool(subprocess.run(["git", "-C", here, "status", "--porcelain", "--", os.path.abspath(sys.argv[0])], capture_output=True, text=True, timeout=20).stdout.strip())
    except Exception:
        commit = "unknown"; dirty = None
    res = {
        "purpose": "proof", "certificate": "C7", "status": status,
        "run_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "script_sha256": sha(sys.argv[0]), "code_commit": commit, "code_dirty": dirty,
        "inputs_sha256": {"zeros": zsha, "inputs": sha(vfile)},
        "source_sha256_checked": "source_sha256" in V,
        "claim": f"under RH and part (a): every window of {L} consecutive c_n has both signs (one-phase arcs plus two-phase boxes, Lemma wb2)",
        "result": {
            "L": L, "den_exp": DEN_EXP, "edge_exp": ee, "J": {"u": u, "v": v}, "arcs": na, "boxes": len(boxes), "columns": ncols,
            "zeros_used": N, "zeros_Z_rechecked": N, "W_upper": float(Wu), "W_used_upper": float(Wused_u), "W_used_is_certified_upper": bool(Wused_u == Wu),
            "certified_max_rho_upper": (rho_max.str(15, radius=False) if rho_max is not None else None),
            "certified_max_rho_upper_float": (float(rho_max) if rho_max is not None else None),
            "certified_max_box_R_upper": (float(Rmax) if Rmax is not None else None),
            "min_margin": ({"M_lower": float(minm[0]), "kind": minm[1], "id": minm[2], "where": minm[3]} if minm else None),
            "cover": {"circle_target_upper": float(target), "arcs_in_chain": len(chain), "chain_vectors": chain, "min_strict_overlap": min_ov,
                      "shifts_of_2pi": "-2..3", "open_arcs": True, "ok": cover_ok},
            "problems": problems, "arc_rows": arc_rows, "box_rows": box_rows,
        },
        "prec_bits": PREC, "python_flint_version": flint.__version__, "python_version": sys.version, "argv": " ".join(sys.argv),
        "time_zeros_s": t_zeros, "time_sums_s": t_sums, "time_total_s": time.time() - t_start, "cache_hits": cache_hits, "jobs": jobs,
        "peak_rss_kb_self": peak_self, "peak_rss_kb_children": peak_child,
    }
    json.dump(res, open(out, "w"), indent=1)
    if problems:
        fail(f"{len(problems)} problem(s), first: {problems[0]}")
    print(f"PASS C7 L={L}: {na} arcs cover [v, u+2pi] (max rho {rho_max.str(10, radius=False) if rho_max is not None else None}), "
          f"{len(boxes)} boxes certified (min M lower {float(minm[0]) if minm else None}, max R upper {float(Rmax) if Rmax is not None else None})")


if __name__ == "__main__":
    main()
