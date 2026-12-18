"""
Exact Hecke eigenvalues of the eigenforms of S_{j,k}(Gamma[2]), per S6
isotypic piece s[lam], for all odd primes p < 200 (T(p)) and p = 3..13
(T_1(p^2)), checked against the Compositio traces.

Usage (from the scripts directory, with Sage):

    sage -python level2_hecke.py --ref REFDIR --evals DIR[,DIR...] \
        [--out ../data/level2_hecke] J,K [J,K ...]

Inputs:
  * ../data/level2/J_K.json (milestone 1): exact matrices of T(p), p = 3..13,
    and T_1(9) on each multiplicity space; they define the eigenforms: an
    eigenform is f = sum_i v_i f_i with v M = lambda v (row vector), where the
    row i of M gives T f_i in the basis f_1, ..., f_m of
    ../data/level2/basis_J_K.in.
  * the output files q{q}_{c0}_{c1}.txt of "level2.exe evals" in the
    directories DIR: for each form f_i of each piece and one or two base
    points tau, f_i(tau) and partial sums over the cosets of T(p) (or
    T_1(p^2)) as balls. A value of q counts only if its chunks cover all
    cosets.
  * REFDIR/e_J_K.json: the Compositio entries (see level2_compositio.py).

For each orbit and each q with numerical data, lambda is recognised from
lambda_sigma = (T f^sigma)(tau) / f^sigma(tau) in all complex embeddings
sigma of the Hecke field K: its coordinates in an integral basis of K are
integers (Hecke eigenvalues are algebraic integers), read off when the balls
are narrow enough; the result must lie in all the balls (both points). When
there are no numerical data for q = p (p > 37 outside the pieces computed
numerically), lambda_p of a rational non-lift orbit that is alone among the
non-lifts of its piece is the Compositio trace, and lambda_p of a lift is
computed from classical newforms (its motive); all available sources must
agree.

Writes OUT/J_K.json (schema in OUT/README.md) and prints a report with every
mismatch.
"""

import argparse
import glob
import json
import os
import re
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from sage.all import (QQ, ZZ, Integer, Matrix, NumberField, PolynomialRing, RealBallField,
                      ComplexBallField, pari, prime_range, vector, Newforms, Partition)
from level2_compositio import LoadReference, ParseMotive

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")
PRIMES = list(prime_range(3, 200))
T1_PRIMES = [3, 5, 7, 11, 13]
BITS = 1024
RBF = RealBallField(BITS)
CBF = ComplexBallField(BITS)
Rx = PolynomialRing(QQ, "x")


def IrrepDim(lam):
    return int(Partition(list(lam)).dimension())


def LamKey(lam):
    return ",".join(str(x) for x in lam)


def nb_cosets(q):
    q = ZZ(q)
    if q.is_prime():
        return 1 + q + q**2 + q**3
    p = q.isqrt()
    return p + p**2 + p**3 + p**4


# ---------- numerical data ----------

def _ball(m, e, rm, re_):
    x = RBF(Integer(m)) * RBF(2)**Integer(e)
    r = RBF(Integer(rm)) * RBF(2)**Integer(re_)
    return x.add_error(r.upper())


def LoadEvals(dirs, labels):
    """dict q -> {label: {"src": {(i, pt): CBF}, "img": {(i, pt): CBF}}} for the
    q whose chunks cover all cosets; also the dict q -> info. Each directory
    (one run, one set of pieces) must cover the cosets on its own; the pieces of
    different runs are merged, a piece present in several runs being taken from
    the first of them."""
    files = {}
    for d in dirs:
        for fn in glob.glob(os.path.join(d, "q*_*_*.txt")):
            m = re.fullmatch(r"q(\d+)_(\d+)_(\d+)\.txt", os.path.basename(fn))
            if m:
                q, c0, c1 = int(m.group(1)), int(m.group(2)), int(m.group(3))
                files.setdefault(q, {}).setdefault(d, []).append((c0, c1, fn))
    res = {}
    info = {}
    for q, bydir in files.items():
        n = nb_cosets(q)
        data = {}
        used = []
        for d in dirs:
            if d not in bydir:
                continue
            lst = sorted(bydir[d])
            # choose a cover of [0, n) by the chunks of this run
            pos = 0
            chosen = []
            for c0, c1, fn in lst:
                if c0 == pos and c1 > pos:
                    chosen.append(fn)
                    pos = c1
            if pos != n:
                used.append("{}: incomplete ({} of {} cosets)".format(os.path.basename(d.rstrip("/")), pos, n))
                continue
            new = {}
            precs = set()
            for fn in chosen:
                with open(fn) as f:
                    lines = f.read().split("\n")
                if "END" not in lines:
                    raise ValueError("truncated file " + fn)
                precs.add(int(lines[0].split()[4]))
                for l in lines[1:]:
                    if l == "END" or l == "":
                        continue
                    t = l.split()
                    lab, i, pt = t[0], int(t[1]), int(t[2])
                    if lab not in labels or lab in data:
                        continue
                    v = [int(x) for x in t[3:]]
                    s = CBF(_ball(*v[0:4]), _ball(*v[4:8]))
                    g = CBF(_ball(*v[8:12]), _ball(*v[12:16]))
                    D = new.setdefault(lab, {"src": {}, "img": {}})
                    if (i, pt) in D["src"]:
                        if not D["src"][(i, pt)].overlaps(s):
                            raise ValueError("inconsistent source values in " + fn)
                        D["img"][(i, pt)] += g
                    else:
                        D["src"][(i, pt)] = s
                        D["img"][(i, pt)] = g
            data.update(new)
            used.append("{}: {} chunks, precision {}".format(os.path.basename(d.rstrip("/")), len(chosen), sorted(precs)))
        if data:
            res[q] = data
            info[q] = "complete: " + "; ".join(used)
        else:
            info[q] = "; ".join(used)
    return res, info


# ---------- fields and eigenforms ----------

class Orbit:
    def __init__(self, pol, K, root, v):
        self.pol = pol        # polredabs (or polredbest) polynomial, or x - r
        self.K = K            # QQ or NumberField(pol)
        self.v = v            # eigenvector over K
        self.ev = {}          # q -> element of K (T(p), or T_1(p^2) for q = p^2)
        self.balls = {}       # q -> numerical balls (per point, per embedding)
        self.src = {}         # q -> list of sources
        self.notes = []
        self.is_lift = False
        self.lift = None
        self.reduction = "polredabs"
        if K is QQ:
            self.emb = [lambda x: CBF(x)]
            self.basis = [QQ(1)]
        else:
            roots = CBF["x"](pol).roots(multiplicities=False)
            assert len(roots) == K.degree()
            self.emb = [(lambda r: (lambda x: x.polynomial()(r)))(r) for r in roots]
            self.basis = K.integral_basis()

    def degree(self):
        return 1 if self.K is QQ else self.K.degree()

    def tr(self, x):
        return QQ(x) if self.K is QQ else x.trace()

    def coords(self, x):
        return [str(QQ(x))] if self.K is QQ else [str(c) for c in x.list()]


def FixScaling(H, D, w):
    """The exact matrices H may refer to multiples d_i f_i of the forms f_i of
    the basis file. Find the d_i (d_0 = 1) from the numerical values at q = 3:
    d_i T f_i(tau) = sum_j M_ij d_j f_j(tau) at the first point, check at the
    second, and return the matrices D^-1 M D (row i: T f_i in the f_j) and d."""
    M = H[3]
    m = M.nrows()
    scale = CBF(3)**w
    pts = sorted(set(pt for (_, pt) in D["src"]))
    A = Matrix(CBF, m, m, lambda i, j: M[i, j] * D["src"][(j, pts[0])]
               - (D["img"][(i, pts[0])] * scale if i == j else 0))
    # solve with d_0 = 1
    B = A.matrix_from_columns(range(1, m))
    rhs = -A.column(0)
    sol = B.solve_right(rhs) if m > 1 else []
    d = [QQ(1)]
    for c in sol:
        x = c.real()
        if not (c.imag().contains_zero() and x.rad() < 1e-20):
            raise ValueError("scaling not determined numerically")
        y = QQ(pari.bestappr(pari(str(x.mid())), 10**15))
        if not x.contains_exact(y):
            raise ValueError("scaling not rational")
        d.append(y)
    Dm = Matrix(QQ, m, m, lambda i, j: d[i] if i == j else 0)
    Hn = {q: Dm.inverse() * T * Dm for q, T in H.items()}
    # check at all points: T f_i = sum_j Hn[3]_ij f_j
    for pt in pts:
        for i in range(m):
            lhs = D["img"][(i, pt)] * scale
            rhs = sum(CBF(Hn[3][i, j]) * D["src"][(j, pt)] for j in range(m))
            if not lhs.overlaps(rhs):
                raise ValueError("corrected matrix of T(3) does not match the numerical values")
    return Hn, d


def Decompose(H):
    """Orbits of the multiplicity space from the exact matrices H (q -> matrix)."""
    primes = [p for p in (3, 5, 7, 11, 13) if p in H]
    M = None
    for c in [[1], [1, 1], [1, 2, 3], [1, -3, 7, 11], [3, 1, -5, 2, 7]]:
        M = sum(ci * H[p] for ci, p in zip(c, primes))
        if M.charpoly().is_squarefree():
            break
    if not M.charpoly().is_squarefree():
        # allowed: a rational eigensystem of multiplicity m whose eigenspace has
        # dimension m (m independent eigenforms with the same eigenvalues for
        # p <= 13, e.g. a lift occurring twice); each basis vector of the
        # eigenspace becomes an orbit and is checked numerically on its own
        for pol, mult in M.charpoly().factor():
            if mult > 1 and not (pol.degree() == 1 and
                                 (M - (-pol[0] / pol[1])).left_kernel().dimension() == mult):
                raise ValueError("no combination of T(p) with squarefree characteristic polynomial")
    orbits = []
    for pol, mult in M.charpoly().factor():
        if pol.degree() == 1:
            root = -pol[0] / pol[1]
            K = QQ
            g = Rx.gen() - root
            vs = (M - root).left_kernel().basis()
            red = "rational"
            if mult > 1:
                for vi in vs:
                    o = Orbit(g, K, root, vi)
                    o.reduction = red
                    o.notes.append("eigensystem of multiplicity {} for p <= 13 (eigenspace of dimension {}); "
                                   "this orbit is one basis vector of the eigenspace".format(mult, len(vs)))
                    for q, T in H.items():
                        w_ = vi * T
                        i = [i for i in range(len(w_)) if vi[i] != 0][0]
                        lq = w_[i] / vi[i]
                        assert w_ == lq * vi, "not an eigenvector of T({})".format(q)
                        o.ev[q] = lq
                        o.src[q] = ["milestone-1 exact matrix"]
                    orbits.append(o)
                continue
            v = vs
        else:
            try:
                g = Rx(pari.polredabs(pol))
                red = "polredabs"
            except Exception:
                g = Rx(pari.polredbest(pol))
                red = "polredbest (polredabs failed)"
            K = NumberField(g, "a")
            root = pol.change_ring(K).roots()[0][0]
            v = (M.change_ring(K) - root).left_kernel().basis()
        assert len(v) == 1
        o = Orbit(g, K, root, v[0])
        o.reduction = red
        for q, T in H.items():
            w = v[0] * T.change_ring(K)
            i = [i for i in range(len(w)) if v[0][i] != 0][0]
            lq = w[i] / v[0][i]
            assert w == lq * v[0], "not an eigenvector of T({})".format(q)
            o.ev[q] = lq
            o.src[q] = ["milestone-1 exact matrix"]
        orbits.append(o)
    return orbits


def Recognise(o, vals_by_pt):
    """vals_by_pt: list over points of lists over embeddings of CBF balls.
    Returns (element of K or None, message)."""
    d = o.degree()
    lam = vals_by_pt[0]
    W = Matrix(CBF, [[e(b) for b in o.basis] for e in o.emb])
    try:
        n = W.solve_right(vector(CBF, lam))
    except Exception as ex:
        return None, "solve failed: {}".format(ex)
    ints = []
    worst = 0
    for c in n:
        re_, im_ = c.real(), c.imag()
        rad = max(re_.rad(), im_.rad())
        worst = max(worst, float(rad))
        if not (rad < 0.25 and im_.contains_zero()):
            return None, "insufficient precision (coordinate radius {:.3g})".format(float(rad))
        z = re_.mid().round()
        if not re_.contains_integer() or not re_.contains_exact(ZZ(z)):
            return None, "coordinate is not near an integer: {}".format(re_)
        ints.append(ZZ(z))
    x = sum(a * b for a, b in zip(ints, o.basis))
    if o.K is QQ:
        x = QQ(x)
    for pt, vals in enumerate(vals_by_pt):
        for e, val in zip(o.emb, vals):
            if not val.overlaps(CBF(e(x))):
                return None, "recognised value not in the ball at point {}".format(pt)
    return x, "ok (largest coordinate radius {:.2g})".format(worst)


def NumericEigen(o, D, q, w):
    """lambda_q of the orbit o from the numerical data D of its piece."""
    p = ZZ(q) if ZZ(q).is_prime() else ZZ(q).isqrt()
    is_T1 = not ZZ(q).is_prime()
    scale = CBF(p)**(2 * w if is_T1 else w)
    pts = sorted(set(pt for (_, pt) in D["src"]))
    m = len(o.v)
    vals_by_pt = []
    for pt in pts:
        vals = []
        for e in o.emb:
            ve = [e(o.v[i]) if o.K is not QQ else CBF(o.v[i]) for i in range(m)]
            num = sum(ve[i] * D["img"][(i, pt)] for i in range(m)) * scale
            den = sum(ve[i] * D["src"][(i, pt)] for i in range(m))
            vals.append(num / den)
        vals_by_pt.append(vals)
    o.balls[q] = vals_by_pt
    x, msg = Recognise(o, vals_by_pt)
    return x, msg, len(pts)


# totals over all pieces of the run: Compositio checks, ok, ok but circular
COUNTS = {}


def BallCheck(o, x, vals_by_pt):
    """(True, relative radius) if x lies in all balls and they are narrow
    (relative radius < 1e-3), else (False, relative radius)."""
    worst = 0.0
    for vals in vals_by_pt:
        for e, val in zip(o.emb, vals):
            t = CBF(e(x)) if o.K is not QQ else CBF(x)
            if not val.overlaps(t):
                return False, None
            a = abs(complex(val.mid()))
            rad = float(max(val.real().rad(), val.imag().rad()))
            worst = max(worst, rad / a if a > 0 else float("inf"))
    return worst < 1e-3, worst


# ---------- lifts ----------

_nf_cache = {}


def NewformOrbits(N, w):
    if (N, w) not in _nf_cache:
        _nf_cache[(N, w)] = Newforms(N, w, names="b")
    return _nf_cache[(N, w)]


def LiftCandidates(motive, j, k):
    """List of candidate lift eigen-systems: dicts with 'desc', 'F' (coefficient
    field), 'ap' (function p -> element of F, the eigenvalue of T(p)) and 'tp2'
    (function p -> trace of Frobenius at p^2, in F)."""
    terms = ParseMotive(motive)
    main = [(c, C) for c, a, C in terms if C is not None and a == 0]
    twisted = [(c, a, C) for c, a, C in terms if C is not None and a > 0]
    pure = sorted(set(a for c, a, C in terms if C is None), reverse=True)
    cands = []
    if not twisted:
        # Saito-Kurokawa type: a_p(g) + p^a1 + p^a2
        for c, C in main:
            N, wt, sign = C
            for g in NewformOrbits(N, wt):
                F = g.hecke_eigenvalue_field()
                desc = "SK-type: newform {} of level {} weight {} + L^{} + L^{}".format(
                    g.hecke_eigenvalue_field().defining_polynomial() if F is not QQ else "rational",
                    N, wt, *pure)
                cands.append({
                    "desc": desc, "F": F, "g": (g,), "N": (N,), "wt": (wt,),
                    "ap": (lambda g, pure: lambda p: g[p] + sum(ZZ(p)**a for a in pure))(g, pure),
                    "tp2": (lambda g, wt, pure: lambda p: g[p]**2 - 2 * ZZ(p)**(wt - 1)
                            + sum(ZZ(p)**(2 * a) for a in pure))(g, wt, pure)})
    else:
        # Yoshida type: a_p(g1) + p^b a_p(g2)
        for c1, C1 in main:
            for c2, b, C2 in twisted:
                for g1 in NewformOrbits(C1[0], C1[1]):
                    for g2 in NewformOrbits(C2[0], C2[1]):
                        F1 = g1.hecke_eigenvalue_field()
                        F2 = g2.hecke_eigenvalue_field()
                        if F1 is not QQ and F1.degree() > 1 and F2 is not QQ and F2.degree() > 1:
                            continue   # not needed for the spaces at hand
                        F = F1 if (F1 is not QQ and F1.degree() > 1) else F2
                        cands.append({
                            "desc": "Yoshida-type: newforms of level {} weight {} and level {} weight {} (times L^{})".format(
                                C1[0], C1[1], C2[0], C2[1], b),
                            "F": F, "g": (g1, g2), "N": (C1[0], C2[0]), "wt": (C1[1], C2[1]),
                            "ap": (lambda g1, g2, b: lambda p: F(g1[p]) + ZZ(p)**b * F(g2[p]))(g1, g2, b),
                            "tp2": (lambda g1, g2, b, w1, w2: lambda p: F(g1[p])**2 - 2 * ZZ(p)**(w1 - 1)
                                    + ZZ(p)**(2 * b) * (F(g2[p])**2 - 2 * ZZ(p)**(w2 - 1)))(
                                        g1, g2, b, C1[1], C2[1])})
    return cands


def MatchLift(o, cands):
    """Find a candidate and an isomorphism F -> K matching the exact eigenvalues
    of T(p), p = 3..13. Returns (cand, phi) or None."""
    ps = [p for p in (3, 5, 7, 11, 13) if p in o.ev]
    for c in cands:
        F = c["F"]
        dF = 1 if F is QQ else F.degree()
        if dF != o.degree():
            continue
        if F is QQ:
            maps = [lambda x: QQ(x)]
        else:
            maps = [(lambda h: (lambda x: h(x)))(h) for h in F.embeddings(o.K)]
        for phi in maps:
            if all(phi(c["ap"](p)) == o.ev[p] for p in ps):
                return c, phi
    return None


# ---------- verification ----------

def NormPoly(o, coeffs):
    """Norm from K to Q of the polynomial sum coeffs[i] X^i (coeffs in K)."""
    R2 = PolynomialRing(QQ, ["X", "y"])
    X, y = R2.gens()
    G = sum(o.K(c).polynomial()(y) * X**i for i, c in enumerate(coeffs))
    N = R2(o.pol(y)).resultant(G, y)
    assert all(e[1] == 0 for e in N.dict())
    return PolynomialRing(QQ, "X")({e[0]: c for e, c in N.dict().items()})

def EulerData(lp, l1, p, w):
    """Coefficients of the Frobenius polynomial X^4 - s1 X^3 + a2 X^2 - a3 X + a4
    and power sums s1..s4 of its roots."""
    a1 = lp
    a2 = p * l1 + p**w + p**(w - 2)
    a3 = p**w * lp
    a4 = p**(2 * w)
    s1 = a1
    s2 = a1 * s1 - 2 * a2
    s3 = a1 * s2 - a2 * s1 + 3 * a3
    s4 = a1 * s3 - a2 * s2 + a3 * s1 - 4 * a4
    return (a1, a2, a3, a4), {1: s1, 2: s2, 3: s3, 4: s4}


def RunSpace(j, k, refdir, evals, outdir, report):
    t0 = time.time()
    counts = {}  # Compositio checks of this space, merged into COUNTS at the end
    w = 2 * k + j - 3
    with open(os.path.join(DATA, "level2", "{}_{}.json".format(j, k))) as f:
        m1 = json.load(f)
    ref = LoadReference(refdir, j, k)
    with open(os.path.join(refdir, "e_{}_{}.json".format(j, k))) as f:
        for e in json.load(f):
            lam_ = tuple(int(x) for x in e["character"].split(","))
            if lam_ in ref:
                ref[lam_]["raw_traces"] = {int(t["q"]): str(t["value"]) for t in e.get("traces", [])}
    out = {"j": j, "k": k, "w": w, "pieces": {}}
    lines = []
    allok = True

    def bad(s):
        nonlocal allok
        allok = False
        lines.append("MISMATCH " + s)

    for key, piece in m1["pieces"].items():
        lam = tuple(int(x) for x in key.split(","))
        if lam == (6,) or piece["m"] == 0:
            continue
        label = "{}_{}_{}".format(j, k, key)
        r = ref.get(lam, {"lift": 0, "nonlift": 0, "traces": {}, "motive": "0", "polys": {}})
        H = {int(q): Matrix(QQ, [[QQ(x) for x in row] for row in M]) for q, M in piece["hecke"].items()}
        scaling = None
        if piece["m"] > 1 and 3 in evals and label in evals[3]:
            H, scaling = FixScaling(H, evals[3][label], w)
            if scaling != [1] * piece["m"]:
                lines.append("{}: the milestone-1 matrices refer to the basis forms scaled by {} "
                             "(RemoveEisenstein normalises the forms but not the matrices); corrected".format(
                                 label, [str(x) for x in scaling]))
        orbits = Decompose(H)
        # T_1(9) from milestone 1 is keyed 9
        # numerical values
        num_info = {}
        for q in sorted(evals):
            D = evals[q].get(label)
            if D is None:
                continue
            for o in orbits:
                x, msg, npts = NumericEigen(o, D, q, w)
                num_info.setdefault(q, []).append(msg)
                if x is None:
                    if not msg.startswith("insufficient precision"):
                        o.notes.append("q={}: numerical recognition failed: {}".format(q, msg))
                    continue
                if q in o.ev and q in H:
                    if o.ev[q] != x:
                        bad("{} q={}: numerical {} != exact (milestone 1) {}".format(label, q, x, o.ev[q]))
                        continue
                    o.src[q].append("numerical ({} point{})".format(npts, "s" if npts > 1 else ""))
                elif q in o.ev:
                    if o.ev[q] != x:
                        bad("{} q={}: numerical {} != {} ({})".format(label, q, x, o.ev[q], o.src[q]))
                        continue
                    o.src[q].append("numerical ({} point{})".format(npts, "s" if npts > 1 else ""))
                else:
                    o.ev[q] = x
                    o.src[q] = ["numerical ({} point{})".format(npts, "s" if npts > 1 else "")]
        # lifts
        nlift = r["lift"]
        if nlift > 0:
            cands = LiftCandidates(r["motive"], j, k)
            found = []
            for o in orbits:
                mt = MatchLift(o, cands)
                if mt is not None:
                    found.append((o, mt))
            if sum(o.degree() for o, _ in found) != nlift:
                bad("{}: {} lift dimensions identified, Compositio has {} ({})".format(
                    label, sum(o.degree() for o, _ in found), nlift, r["motive"]))
            for o, (c, phi) in found:
                o.is_lift = True
                o.lift = c["desc"]
                for p in PRIMES:
                    x = phi(c["ap"](p))
                    if p in o.ev:
                        if o.ev[p] != x:
                            bad("{} p={}: lift value {} != {} ({})".format(label, p, x, o.ev[p], o.src[p]))
                        else:
                            o.src[p].append("lift motive")
                    else:
                        o.ev[p] = x
                        o.src[p] = ["lift motive"]
                for p in T1_PRIMES:
                    t = phi(c["tp2"](p))
                    lp = o.ev[p]
                    l1 = (lp**2 - t - 2 * (ZZ(p)**w + ZZ(p)**(w - 2))) / (2 * p)
                    if p * p in o.ev:
                        if o.ev[p * p] != l1:
                            bad("{} T_1({}): lift value {} != {} ({})".format(label, p * p, l1, o.ev[p * p], o.src[p * p]))
                        else:
                            o.src[p * p].append("lift motive")
                    else:
                        o.ev[p * p] = l1
                        o.src[p * p] = ["lift motive"]
        nonlifts = [o for o in orbits if not o.is_lift]
        lifts = [o for o in orbits if o.is_lift]
        # do the Compositio traces of the piece count the lifts? (decided at p <= 13)
        interp = "all"
        if nlift > 0 and r["traces"]:
            small = [p for p in (3, 5, 7, 11, 13) if p in r["traces"]]
            # allow one entry of the Compositio data with a lost first character
            n_nl = sum(sum(o.tr(o.ev[p]) for o in nonlifts) == r["traces"][p] for p in small)
            n_all = sum(sum(o.tr(o.ev[p]) for o in orbits) == r["traces"][p] for p in small)
            need = len(small) if len(small) < 4 else len(small) - 1
            if small and n_nl >= need and n_nl > n_all:
                interp = "non-lifts"
            elif small and n_all >= need and n_all > n_nl:
                interp = "all"
            else:
                interp = None
                bad("{}: the Compositio traces at p <= 13 match neither the non-lifts nor all orbits".format(label))
        # a rational non-lift alone among the non-lifts: Compositio traces
        if len(nonlifts) == 1 and nonlifts[0].degree() == 1 and r["traces"] and interp is not None:
            o = nonlifts[0]
            for p in PRIMES:
                if p not in r["traces"]:
                    continue
                x = QQ(r["traces"][p])
                if interp == "all":
                    if not all(p in l.ev for l in lifts):
                        continue
                    x -= sum(l.tr(l.ev[p]) for l in lifts)
                if p in o.ev:
                    if o.ev[p] != x:
                        # recorded and reported by the verification below
                        o.notes.append("p={}: Compositio trace {} differs from {}".format(p, x, o.ev[p]))
                    else:
                        o.src[p].append("Compositio trace")
                else:
                    o.ev[p] = x
                    o.src[p] = ["Compositio trace (alone among the non-lifts of its piece)"]
            for p in T1_PRIMES:
                if p * p in r["traces"] and p in o.ev and interp == "non-lifts" or (nlift == 0 and p * p in r["traces"] and p in o.ev):
                    t = QQ(r["traces"][p * p])
                    l1 = (o.ev[p]**2 - t - 2 * (ZZ(p)**w + ZZ(p)**(w - 2))) / (2 * p)
                    if p * p in o.ev:
                        if o.ev[p * p] == l1:
                            o.src[p * p].append("Compositio trace at q = {}".format(p * p))
                    else:
                        o.ev[p * p] = l1
                        o.src[p * p] = ["Compositio trace at q = {} (relation of the README)".format(p * p)]
        # ---- values not recognised numerically: check them against the numerical balls ----
        for o in orbits:
            for q in sorted(list(o.ev)):
                if q not in o.balls and o.src[q][0].startswith("Compositio trace"):
                    # no numerical value to check it against: the Compositio data has
                    # truncated entries, so an unchecked trace is not used
                    o.notes.append("q={}: Compositio trace not used (no numerical check available)".format(q))
                    del o.ev[q]
                    del o.src[q]
                    continue
                if q not in o.balls or any(x.startswith("numerical") for x in o.src[q]):
                    continue
                st = BallCheck(o, o.ev[q], o.balls[q])
                if st[0]:
                    o.src[q].append("checked numerically (low precision, relative radius {:.1e})".format(st[1]))
                    continue
                if st[1] is not None and o.src[q][0] == "lift motive":
                    # exact value of a lift identified at p <= 13; the ball is only wide
                    o.src[q].append("consistent with the numerical ball (wide: relative radius {:.1e})".format(st[1]))
                    continue
                if st[1] is not None and o.src[q][0].startswith("Compositio trace (alone") and o.K is QQ:
                    # the ball is too wide to pin the value down, but it must at least
                    # exclude every way the Compositio string could have been truncated
                    raw = r.get("raw_traces", {}).get(q)
                    if raw is not None:
                        sign = "-" if raw.startswith("-") else ""
                        body = raw.lstrip("-")
                        alts = [sign + d + body for d in "123456789"] + [("" if sign else "-") + body] + \
                               [sign + d + "0" + body for d in "123456789"]
                        hit = False
                        for c in alts:
                            y = QQ(int(c))
                            if interp == "all":
                                y -= sum(l.tr(l.ev[q]) for l in lifts if q in l.ev)
                            if BallCheck(o, y, o.balls[q])[1] is not None:
                                hit = True
                        if not hit:
                            o.src[q].append("consistent with the numerical ball, which excludes every truncation "
                                            "or sign alternative (relative radius {:.1e})".format(st[1]))
                            continue
                restored = None
                undetermined = False
                # only a trace at a prime q is a value of lambda_q; at q = p^2 the
                # Compositio trace was converted to lambda_1(p^2) and is not repaired
                if "Compositio trace" in o.src[q][0] and o.K is QQ and ZZ(q).is_prime():
                    raw = r.get("raw_traces", {}).get(q)
                    cands = []
                    if raw is not None:
                        sign = "-" if raw.startswith("-") else ""
                        body = raw.lstrip("-")
                        strs = [sign + d + body for d in "123456789"] + ["-" + body] + \
                               [sign + d + "0" + body for d in "123456789"]
                        loose = []
                        for c in strs:
                            y = QQ(int(c))
                            if interp == "all":
                                y -= sum(l.tr(l.ev[q]) for l in lifts if q in l.ev)
                            bc = BallCheck(o, y, o.balls[q])
                            if bc[0]:
                                cands.append((c, y))
                            if bc[1] is not None:
                                loose.append((c, y))
                        # a wide ball still decides if the Compositio value lies outside
                        # it and exactly one completion lies in it; if the Compositio
                        # value itself lies in the ball, the ball cannot decide
                        if not cands and st[1] is None and len(loose) == 1:
                            cands = loose
                        if not cands and st[1] is not None:
                            undetermined = True
                    if len(cands) == 1:
                        restored = cands[0]
                if undetermined:
                    o.notes.append("q={}: Compositio trace {} lies in a numerical ball too wide to tell it from a "
                                   "truncation or sign alternative (relative radius {:.1e}); value undetermined, "
                                   "not used".format(q, raw, st[1]))
                    bad("{} q={}: Compositio value {} undetermined (numerical ball too wide, relative radius {:.1e})".format(
                        label, q, raw, st[1]))
                    del o.ev[q]
                    del o.src[q]
                elif restored is not None:
                    o.notes.append("p={}: Compositio trace {} is truncated; {} restored (the only completion in the numerical ball)".format(
                        q, raw, restored[0]))
                    bad("{} q={}: Compositio trace {} is truncated (leading characters lost), numerics give {}".format(
                        label, q, raw, restored[0]))
                    o.ev[q] = restored[1]
                    o.src[q] = ["Compositio trace with the leading digit restored by the numerical value"]
                else:
                    b0 = o.balls[q][0][0]
                    bad("{} q={}: value {} ({}) is not in the numerical ball (ball {} +- {:.2e}, relative radius {})".format(
                        label, q, o.ev[q], o.src[q], b0.real().mid(), float(b0.real().rad()), st[1]))
                    del o.ev[q]
                    del o.src[q]
        # ---- verification against Compositio ----
        def from_site(o, q):
            # a value read off a Compositio trace (not one restored by the numerics)
            return q in o.src and o.src[q][0].startswith("Compositio trace") and "restored" not in o.src[q][0]
        ver = []
        for q in sorted(r["traces"]):
            qq = ZZ(q)
            p, e = (qq, 1) if qq.is_prime() else qq.perfect_power()
            if e == 1:
                if not all(p in o.ev for o in orbits):
                    ver.append({"q": q, "status": "missing"})
                    bad("{} q={}: eigenvalues missing".format(label, q))
                    continue
                tot_nl = sum(o.tr(o.ev[p]) for o in nonlifts)
                tot = sum(o.tr(o.ev[p]) for o in orbits)
            else:
                if not all(p in o.ev and p * p in o.ev for o in orbits):
                    ver.append({"q": q, "status": "not computed (needs T_1({}))".format(p * p)})
                    continue
                def sq(o):
                    _, s = EulerData(o.ev[p], o.ev[p * p], ZZ(p), w)
                    return o.tr(s[e])
                tot_nl = sum(sq(o) for o in nonlifts)
                tot = sum(sq(o) for o in orbits)
            refv = r["traces"][q]
            if nlift == 0:
                ok = (tot == refv)
                how = "all orbits"
            else:
                if tot_nl == refv:
                    ok, how = True, "non-lift orbits"
                elif tot == refv:
                    ok, how = True, "all orbits (lifts included)"
                else:
                    ok, how = False, "neither"
            vr = {"q": q, "ours": str(tot_nl if nlift else tot), "compositio": str(refv),
                  "ok": ok, "sum_over": how}
            if any(from_site(o, p) or (e == 2 and from_site(o, p * p)) for o in orbits):
                # the trace is (partly) built from this very Compositio value:
                # agreement is not an independent check
                vr["taken_from_compositio"] = True
            if not ok:
                raw = r.get("raw_traces", {}).get(q, str(refv))
                ours = str(tot_nl if (nlift and interp == "non-lifts") else tot)
                if raw.lstrip("-").startswith("0") or (len(ours) > len(raw) and ours.endswith(raw.lstrip("-"))):
                    vr["note"] = ("Compositio value {} looks truncated (leading digits lost; ours {}): "
                                  "defect of the Compositio data").format(raw, ours)
                ver.append(vr)
                bad("{} q={}: trace {} (non-lifts {}) vs Compositio {}{}".format(
                    label, q, tot, tot_nl, raw, " [" + vr["note"] + "]" if "note" in vr else ""))
            else:
                ver.append(vr)
        # Compositio polynomials at p = 3, 5, 7: product of the Frobenius polynomials of the non-lifts
        polys = []
        X = PolynomialRing(QQ, "X").gen()
        for p, s in sorted(r.get("polys", {}).items()):
            if not all(p in o.ev and p * p in o.ev for o in nonlifts):
                continue
            prod = 1
            for o in nonlifts:
                (a1, a2, a3, a4), _ = EulerData(o.ev[p], o.ev[p * p], ZZ(p), w)
                if o.K is QQ:
                    fo = X**4 - a1 * X**3 + a2 * X**2 - a3 * X + a4
                else:
                    fo = NormPoly(o, [a4, -a3, a2, -a1, 1])
                prod *= fo
            if s.startswith("^"):
                lines.append("{} p={}: Compositio polynomial lost its leading 'x' ({}...); restored".format(label, p, s[:20]))
                s = "x" + s
            try:
                refp = PolynomialRing(QQ, "X")(re.sub(r"(\d)\s*x", r"\1*x", s).replace("x", "X"))
            except Exception:
                polys.append({"p": p, "ok": None, "note": "Compositio polynomial not parseable: " + s[:40]})
                lines.append("{} p={}: Compositio polynomial not parseable ({}...)".format(label, p, s[:30]))
                continue
            if refp.degree() != prod.degree():
                polys.append({"p": p, "ok": None, "note": "degree {} vs {}".format(refp.degree(), prod.degree())})
                lines.append("{} p={}: Compositio polynomial of degree {}, ours {}".format(
                    label, p, refp.degree(), prod.degree()))
                continue
            if prod == refp:
                okp, conv = True, "X^4 - lambda_p X^3 + ..."
            elif prod(-X) == refp:
                okp, conv = True, "X^4 + lambda_p X^3 + ... (roots negated)"
            else:
                okp, conv = False, ""
            polys.append({"p": p, "ok": okp, "convention": conv})
            if not okp:
                bad("{} p={}: Frobenius polynomial differs from Compositio's".format(label, p))
        # Ramanujan
        ram = []
        for o in orbits:
            worst = 0
            for p in PRIMES:
                if p not in o.ev:
                    continue
                bound = 4 * float(p)**(w / 2.0)
                for e in o.emb:
                    a = abs(complex(e(o.ev[p]) if o.K is not QQ else CBF(o.ev[p]))) / bound
                    worst = max(worst, a)
            ram.append(worst)
            if worst > 1 and not o.is_lift:
                bad("{}: Ramanujan bound fails for a non-lift ({:.3f})".format(label, worst))
        # output
        pj = {"lambda": key, "irrep_dim": IrrepDim(lam), "m": piece["m"],
              "compositio_traces_count": interp,
              "m_lift_compositio": nlift, "m_nonlift_compositio": r["nonlift"],
              "lift_motive_compositio": r["motive"] if nlift else None,
              "orbits": [], "verification": ver, "compositio_polynomials": polys,
              "numerical_recognition": {str(q): v for q, v in num_info.items()}}
        for idx, (o, rr) in enumerate(zip(orbits, ram)):
            od = {"index": idx, "degree": o.degree(),
                  "field": [str(c) for c in o.pol.list()],
                  "field_reduction": o.reduction,
                  "is_lift": o.is_lift, "lift": o.lift,
                  "lmfdb_multiplicity": IrrepDim(lam),
                  "eigenvalues": {str(p): o.coords(o.ev[p]) for p in PRIMES if p in o.ev},
                  "eigenvalues_T1": {str(p * p): o.coords(o.ev[p * p]) for p in T1_PRIMES if p * p in o.ev},
                  "eigenvalues_Tp2": {}, "sources": {}, "ramanujan_max_ratio": rr,
                  "notes": o.notes}
            for p in T1_PRIMES:
                if p in o.ev and p * p in o.ev:
                    P = ZZ(p)
                    od["eigenvalues_Tp2"][str(p * p)] = o.coords(
                        o.ev[p]**2 - P * o.ev[p * p] - (P**w + P**(w - 1) + P**(w - 2)))
            for q in sorted(o.src):
                od["sources"][str(q)] = o.src[q]
            missing = [p for p in PRIMES if p not in o.ev]
            if missing:
                bad("{} orbit {}: no eigenvalue for p in {}".format(label, idx, missing))
            missing1 = [p * p for p in T1_PRIMES if p * p not in o.ev]
            if missing1:
                bad("{} orbit {}: no T_1 eigenvalue for q in {}".format(label, idx, missing1))
            pj["orbits"].append(od)
        out["pieces"][key] = pj
        nver = sum(1 for v in ver if v.get("ok"))
        nsite = sum(1 for v in ver if v.get("ok") and v.get("taken_from_compositio"))
        for key_, n_ in (("ok", nver), ("checks", len(ver)), ("site", nsite)):
            counts[key_] = counts.get(key_, 0) + n_
        lines.append("{}: m={} orbits {} (lifts {}), Compositio checks {}/{} ok, of which {} taken from the site "
                     "and not independently checked, Ramanujan max ratio (non-lifts) {:.3f}".format(
            label, piece["m"], [o.degree() for o in orbits], [o.degree() for o in orbits if o.is_lift],
            nver, len(ver), nsite, max([rr for o, rr in zip(orbits, ram) if not o.is_lift] or [0])))
    out["time"] = time.time() - t0
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "{}_{}.json".format(j, k)), "w") as f:
        json.dump(out, f, indent=1, default=lambda x: int(x) if x in ZZ else str(x))
    # into the run totals only once the space is written
    for key_, n_ in counts.items():
        COUNTS[key_] = COUNTS.get(key_, 0) + n_
    report.append(("({},{})".format(j, k), allok, lines))
    return allok


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--evals", required=True)
    ap.add_argument("--out", default=os.path.join(DATA, "level2_hecke"))
    ap.add_argument("spaces", nargs="+")
    a = ap.parse_args()
    labels = set()
    spaces = []
    for s in a.spaces:
        j, k = [int(x) for x in s.split(",")]
        spaces.append((j, k))
        with open(os.path.join(DATA, "level2", "{}_{}.json".format(j, k))) as f:
            for key in json.load(f)["pieces"]:
                labels.add("{}_{}_{}".format(j, k, key))
    evals, info = LoadEvals(a.evals.split(","), labels)
    for q in sorted(info):
        print("q = {}: {}".format(q, info[q]))
    report = []
    allok = True
    for j, k in spaces:
        try:
            allok = RunSpace(j, k, a.ref, evals, a.out, report) and allok
        except Exception as ex:
            import traceback
            traceback.print_exc()
            report.append(("({},{})".format(j, k), False, ["FAILED: {}".format(ex)]))
            allok = False
    for sp, ok, lines in report:
        print(sp, "OK" if ok else "MISMATCH")
        for l in lines:
            print("   ", l)
    print("Compositio checks: {}/{} ok, of which {} taken from the site and not independently checked".format(
        COUNTS.get("ok", 0), COUNTS.get("checks", 0), COUNTS.get("site", 0)))
    print("ALL OK" if allok else "SOME MISMATCHES")
