"""
Vector-valued Siegel modular forms of genus 2 on Gamma[2] (level 2).

The forms are linear combinations of the monomials

    Sym^j(G_i1, ..., G_ij) * theta_r1 * ... * theta_rl,     l = 2k - j,

of Clery, van der Geer and Grushevsky, arXiv:1306.6018, Section 16 (CvdGG):
the G_i are the gradients of the six odd theta functions at z = 0, the
theta_r the ten even theta constants. A monomial is a tuple of 16 exponents
indexed by the theta characteristic ab = 8 a1 + 4 a2 + 2 b1 + b2 (the
convention of acb_theta); the exponent of an odd characteristic counts the
gradient. This only reaches the weights with j <= 2k.

The group Sp4(Z) acts on monomials by monomial matrices: for g in Sp4(Z),
f|g = (+-1) * f', where f' is obtained by permuting the characteristics. This
is computed exactly from the table data/level2_multipliers.json, made by
level2.exe mult (see MultiplierTable). Gamma[2]-invariance of a monomial is
then a congruence on its exponents (the conditions of CvdGG Prop. 16.2 as
printed are not used; they did not agree with the numerical test).

S6 = Sp4(Z)/Gamma[2] is identified with the permutations of the six odd
characteristics. For each partition lam of 6, the multiplicity space of the
isotypic component s[lam] is the image of a Young symmetrizer e_lam; the cusp
forms in it are the kernel of Siegel's Phi operator at the 15 one-dimensional
boundary components, which is computed exactly: Phi of a monomial is a
monomial in the genus 1 theta constants theta00, theta01, theta10, reduced
with Jacobi's identity theta00^4 = theta01^4 + theta10^4.

The Hecke operators T(p) and T_1(p^2), p odd, are computed numerically by
level2.exe hecke on a basis of each multiplicity space, with the coset
representatives of hecke.c made congruent to 1 mod 2. The normalisations are
those of hecke.c: T(p) is p^(2k+j-3) sum f|alpha over the 1+p+p^2+p^3 cosets,
T_1(p^2) is p^(4k+2j-6) sum f|alpha over the p+p^2+p^3+p^4 cosets of
diag(1,p,p^2,p).

Usage (from the scripts directory, with sage -python):

    from Level2 import *
    S = Level2Space(2, 7)
    S.CuspBasis()                 # dict lam -> list of forms
    S.HeckeMatrices([3, 5, 7])    # dict lam -> dict q -> matrix
    S.HeckeDecomposition()        # eigenforms per lam
"""

import itertools
import json
import os
import random
import subprocess
import time

from sage.all import (QQ, ZZ, Matrix, PolynomialRing, NumberField, pari,
                      Partitions, binomial, gcd, lcm, factorial, prod)

SCRIPTS = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(SCRIPTS, "..", "data")
EXE = os.path.join(SCRIPTS, "level2.exe")
MULT_FILE = os.path.join(DATA, "level2_multipliers.json")

ODD = [5, 7, 10, 11, 13, 14]
EVEN = [0, 1, 2, 3, 4, 6, 8, 9, 12, 15]

def CharVector(ab):
    return ((ab >> 3) & 1, (ab >> 2) & 1, (ab >> 1) & 1, ab & 1)

def IsOdd(ab):
    a1, a2, b1, b2 = CharVector(ab)
    return (a1 * b1 + a2 * b2) % 2 == 1

assert [ab for ab in range(16) if IsOdd(ab)] == ODD

# ---------- Matrices in Sp4(Z) ----------

J4 = [[0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, 0, 0], [0, -1, 0, 0]]
# generators of Sp4(Z)/Gamma[2] = S6 used in CvdGG
X_MAT = [[1, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
Y_MAT = [[0, 1, 0, 1], [1, 0, 1, 0], [1, 0, 1, 1], [-1, 1, 0, 1]]

def MatMul(P, Q):
    return [[sum(P[i][l] * Q[l][j] for l in range(4)) for j in range(4)] for i in range(4)]

def MatMod2(M):
    return tuple(tuple(x % 2 for x in r) for r in M)

def IsSymplectic(M):
    Mt = [list(r) for r in zip(*M)]
    return MatMul(MatMul(Mt, J4), M) == J4

def SymplecticInverse(M):
    # M^{-1} = -J M^t J
    Mt = [list(r) for r in zip(*M)]
    R = MatMul(MatMul(J4, Mt), J4)
    return [[-x for x in r] for r in R]

def S6Representatives():
    """The 720 elements of Sp4(F2), as short integral words in X and Y."""
    I = [[int(i == j) for j in range(4)] for i in range(4)]
    elems = {MatMod2(I): I}
    frontier = [MatMod2(I)]
    while frontier:
        new = []
        for key in frontier:
            M = elems[key]
            for G in (X_MAT, Y_MAT):
                N = MatMul(M, G)
                k2 = MatMod2(N)
                if k2 not in elems:
                    elems[k2] = N
                    new.append(k2)
        frontier = new
    assert len(elems) == 720
    return [elems[k] for k in sorted(elems)]

def Gamma2Generators(nb_random=30, seed=1):
    """Elements of Gamma[2]: -1, the sign changes, squares of the transvections
    of primitive vectors with entries in {-1, 0, 1}, and products of random
    words with the inverse of their S6 representative (as a check)."""
    res = [[[-int(i == j) for j in range(4)] for i in range(4)]]
    for s in [(1, -1), (-1, 1)]:
        res.append([[int(i == j) * s[i % 2] for j in range(4)] for i in range(4)])
    seen = set()
    for v in itertools.product([-1, 0, 1], repeat=4):
        if all(x == 0 for x in v):
            continue
        w = tuple(-x for x in v)
        if w in seen:
            continue
        seen.add(tuple(v))
        Jv = [sum(J4[i][l] * v[l] for l in range(4)) for i in range(4)]
        # T_v^2 = 1 + 2 v (J v)^t ... as x -> x + 2 <x, v> v with <x, v> = x^t J v
        M = [[int(i == j) + 2 * v[i] * Jv[j] for j in range(4)] for i in range(4)]
        assert IsSymplectic(M)
        res.append(M)
    reps = {MatMod2(M): M for M in S6Representatives()}
    rng = random.Random(seed)
    gens = [X_MAT, Y_MAT, J4]
    for _ in range(nb_random):
        M = [[int(i == j) for j in range(4)] for i in range(4)]
        for _ in range(6):
            M = MatMul(M, rng.choice(gens))
        M = MatMul(SymplecticInverse(reps[MatMod2(M)]), M)
        assert MatMod2(M) == MatMod2([[int(i == j) for j in range(4)] for i in range(4)])
        res.append(M)
    for M in res:
        assert IsSymplectic(M)
    return res

def RunMultipliers(mats, tag="mult"):
    fin = os.path.join(DATA, "temp_" + tag + ".in")
    fout = os.path.join(DATA, "temp_" + tag + ".out")
    with open(fin, "w") as f:
        for M in mats:
            f.write(" ".join(str(x) for r in M for x in r) + "\n")
    subprocess.run([EXE, "mult", fin, fout], check=True, capture_output=True)
    res = []
    with open(fout) as f:
        for line in f:
            a = [int(x) for x in line.split()]
            res.append(([a[2 * n] for n in range(16)], [a[2 * n + 1] for n in range(16)]))
    os.remove(fin)
    os.remove(fout)
    assert len(res) == len(mats)
    return res

def ComputeMultiplierTable(filename=MULT_FILE):
    """Compute and store the action of the 720 S6 representatives and of the
    Gamma[2] generators on theta constants and gradients."""
    s6 = S6Representatives()
    g2 = Gamma2Generators()
    r6 = RunMultipliers(s6, "s6")
    r2 = RunMultipliers(g2, "g2")
    data = {"s6": [{"mat": M, "src": s, "e": e} for M, (s, e) in zip(s6, r6)],
            "gamma2": [{"mat": M, "src": s, "e": e} for M, (s, e) in zip(g2, r2)]}
    for d in data["gamma2"]:
        assert d["src"] == list(range(16)), "Gamma[2] element permutes characteristics"
    with open(filename, "w") as f:
        json.dump(data, f)
    return data

# ---------- The action of S6 on monomials ----------

def Sign(p):
    """Sign of a permutation given as a tuple."""
    p = list(p)
    s = 1
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]
            p[i], p[j] = p[j], p[i]
            s = -s
    return s

def Compose(p, q):
    """(p o q)(i) = p(q(i))"""
    return tuple(p[q[i]] for i in range(len(q)))

def CycleType(p):
    seen = set()
    res = []
    for i in range(len(p)):
        if i in seen:
            continue
        n = 0
        j = i
        while j not in seen:
            seen.add(j)
            j = p[j]
            n += 1
        res.append(n)
    return tuple(sorted(res, reverse=True))

class MultiplierTable:
    def __init__(self, filename=MULT_FILE):
        if not os.path.exists(filename):
            ComputeMultiplierTable(filename)
        with open(filename) as f:
            data = json.load(f)
        self.s6 = data["s6"]
        self.gamma2 = data["gamma2"]
        # permutation of the odd characteristics (indices into ODD)
        self.perms = []
        for d in self.s6:
            self.perms.append(tuple(ODD.index(d["src"][ODD[i]]) for i in range(6)))
        assert len(set(self.perms)) == 720
        self.index = {p: i for i, p in enumerate(self.perms)}
        # Gamma[2] congruences: sum_n e_n z_n = 0 mod 8 for each row z
        rows = set(tuple(d["e"]) for d in self.gamma2)
        self.gamma2_rows = sorted(rows)
        # check: perms is an anti-homomorphism Sp4(F2) -> S6
        mod2 = {MatMod2(d["mat"]): i for i, d in enumerate(self.s6)}
        rng = random.Random(0)
        for _ in range(50):
            g, h = rng.randrange(720), rng.randrange(720)
            gh = mod2[MatMod2(MatMul(self.s6[g]["mat"], self.s6[h]["mat"]))]
            assert self.perms[gh] == Compose(self.perms[h], self.perms[g])
        # one representative for each of the 15 one-dimensional boundary
        # components: g P with P the stabilizer of the second basis vector mod 2
        cusps = {}
        for i, d in enumerate(self.s6):
            key = tuple(d["mat"][r][1] % 2 for r in range(4))
            cusps.setdefault(key, i)
        assert len(cusps) == 15
        self.cusp_reps = sorted(cusps.values())
        # one representative g for each of the 10 components of the Humbert
        # surface H1: f|g restricted to the diagonal is f on the zero locus of
        # theta_m, where g maps theta_m to a multiple of theta_15
        comps = {}
        for i, d in enumerate(self.s6):
            m = d["src"].index(15)
            comps.setdefault(m, i)
        assert sorted(comps) == EVEN
        self.humbert_reps = [comps[m] for m in EVEN]

    def IsInvariant(self, e):
        """Whether the monomial with exponents e is Gamma[2]-invariant."""
        return all(sum(a * b for a, b in zip(e, z)) % 8 == 0 for z in self.gamma2_rows)

    def Character(self, e):
        return tuple(sum(a * b for a, b in zip(e, z)) % 8 for z in self.gamma2_rows)

    def Slash(self, e, g):
        """f|g = sign * f' for the monomial f with exponents e and the S6
        representative number g. Returns (sign, f')."""
        d = self.s6[g]
        z = sum(a * b for a, b in zip(e, d["e"])) % 8
        assert z in (0, 4), "multiplier is not +-1"
        new = [0] * 16
        for n in range(16):
            new[d["src"][n]] += e[n]
        return (1 if z == 0 else -1), tuple(new)

    def SlashForm(self, f, g):
        res = {}
        for m, c in f.items():
            s, m2 = self.Slash(m, g)
            res[m2] = res.get(m2, 0) + s * c
        return {m: c for m, c in res.items() if c != 0}

    def YoungSymmetrizer(self, lam):
        """Dictionary S6 index -> coefficient of a Young symmetrizer of shape
        lam (a quasi-idempotent of type s[lam])."""
        rows = []
        n = 0
        for r in lam:
            rows.append(list(range(n, n + r)))
            n += r
        cols = [[rows[i][c] for i in range(len(rows)) if len(rows[i]) > c] for c in range(lam[0])]
        def group(blocks):
            res = [tuple(range(6))]
            for b in blocks:
                new = []
                for p in itertools.permutations(b):
                    r = list(range(6))
                    for x, y in zip(b, p):
                        r[x] = y
                    for q in res:
                        new.append(Compose(tuple(r), q))
                res = new
            return res
        R = group(rows)
        C = group(cols)
        e = {}
        for r in R:
            for c in C:
                g = self.index[Compose(r, c)]
                e[g] = e.get(g, 0) + Sign(c)
        return {g: c for g, c in e.items() if c != 0}

    def Project(self, f, e):
        """sum_g e_g f|g for the form f (dict monomial -> coefficient)."""
        res = {}
        for m, c in f.items():
            for g, a in e.items():
                s, m2 = self.Slash(m, g)
                res[m2] = res.get(m2, 0) + s * a * c
        return {m: c for m, c in res.items() if c != 0}

    def CharacterOfSpan(self, forms, ring=QQ):
        """Character of the S6 action on the span of the given forms, assumed
        S6-stable; returns dict cycle type -> trace."""
        mons = sorted(set(m for f in forms for m in f))
        pos = {m: i for i, m in enumerate(mons)}
        B = Matrix(ring, len(forms), len(mons), sparse=True)
        for i, f in enumerate(forms):
            for m, c in f.items():
                B[i, pos[m]] = c
        piv = B.transpose().pivots()
        res = {}
        for g in range(720):
            ct = CycleType(self.perms[g])
            if ct in res:
                continue
            res[ct] = None
        for ct in list(res.keys()):
            g = [i for i in range(720) if CycleType(self.perms[i]) == ct][0]
            img = Matrix(ring, len(forms), len(mons), sparse=True)
            for i, f in enumerate(forms):
                for m, c in self.SlashForm(f, g).items():
                    if m not in pos:
                        raise ValueError("span is not S6-stable")
                    img[i, pos[m]] = c
            # solve img = A B on the pivot columns
            A = img.matrix_from_columns(piv) * B.matrix_from_columns(piv).inverse()
            res[ct] = A.trace()
        return res

# ---------- Siegel's Phi operator ----------

def PhiMonomial(e, j):
    """Phi (at the boundary component tau22 -> i oo) of the first coordinate
    of the monomial e, as a dict {(r, b): coeff} meaning
    theta00^r theta01^b theta10^c (r < 4, c determined by the degree), up to
    the common factor (-pi)^j. Zero unless all characteristics have a2 = 0."""
    for n in range(16):
        if e[n] > 0 and (n & 4):
            return {}
    # odd characteristics with a2 = 0 are 10, 11: theta11' = -pi theta00 theta01 theta10
    A = e[0] + e[1] + j
    B = e[2] + e[3] + j
    q, r = divmod(A, 4)
    return {(r, B + 4 * i): binomial(q, i) for i in range(q + 1)}

_G1 = {(0, 0): 0, (0, 1): 1, (1, 0): 2}

def _Jacobi(A):
    """theta00^A[0] theta01^A[1] theta10^A[2] reduced with
    theta00^4 = theta01^4 + theta10^4: dict (r, b) -> coeff."""
    q, r = divmod(A[0], 4)
    return {(r, A[1] + 4 * i): binomial(q, i) for i in range(q + 1)}

def RestrictDiagonal(e, j):
    """Restriction of the monomial e (vector-valued, all coordinates) to the
    diagonal tau12 = 0, which is the zero locus of theta_15 (char 1111). On
    the diagonal an even theta constant is theta_{a1b1}(tau1) theta_{a2b2}(tau2)
    (zero for 1111), and the gradient of an odd theta function is
    (theta11'(tau1) theta_{a2b2}(tau2), 0) if a1b1 = 11, else
    (0, theta_{a1b1}(tau1) theta11'(tau2)), with theta11' = -pi theta00 theta01 theta10.
    Returns a dict (a, r1, b1, r2, b2) -> coeff, meaning the coordinate
    x^a y^(j-a) of Sym^j times the reduced genus 1 monomials in tau1 and tau2,
    up to the common factor (-pi)^j."""
    if e[15] != 0:
        return {}
    A1 = [0, 0, 0]
    A2 = [0, 0, 0]
    a = 0
    for n in range(16):
        if e[n] == 0:
            continue
        a1, a2, b1, b2 = CharVector(n)
        p1, p2 = (a1, b1), (a2, b2)
        if IsOdd(n):
            if p1 == (1, 1):
                a += e[n]
                for t in range(3):
                    A1[t] += e[n]
                A2[_G1[p2]] += e[n]
            else:
                for t in range(3):
                    A2[t] += e[n]
                A1[_G1[p1]] += e[n]
        else:
            A1[_G1[p1]] += e[n]
            A2[_G1[p2]] += e[n]
    res = {}
    for k1, c1 in _Jacobi(A1).items():
        for k2, c2 in _Jacobi(A2).items():
            res[(a,) + k1 + k2] = c1 * c2
    return res

def DivideByChi5(f, power=1):
    """f / chi5^power, chi5 = product of the ten even theta constants."""
    res = {}
    for m, c in f.items():
        m2 = list(m)
        for n in EVEN:
            m2[n] -= power
        res[tuple(m2)] = c
    return res

class DiagonalJet:
    """Taylor expansion in t = tau12 at tau12 = 0, up to order t^(order-1),
    of the theta gradient monomials (all coordinates of Sym^j).

    By the heat equation d/dtau12 = (2 pi i)^(-1) d^2/dz1 dz2, and at
    tau12 = 0 a genus 2 theta function with characteristic (a1 a2, b1 b2) is
    theta_{a1b1}(tau1, z1) theta_{a2b2}(tau2, z2). So the coefficient of t^s
    of a factor is (2 pi i)^(-s) / s! times a product of z-derivatives at 0
    of genus 1 theta constants. These are, with D = (2 pi i)^(-1) d/dtau,
      theta_c^(2r) = (-8 pi^2)^r D^r theta_c (c even),
      theta_11^(2r+1) = (-8 pi^2)^r D^r theta_11', theta_11' = -pi theta00 theta01 theta10,
    zero otherwise, and with a, b, c = theta00, theta01, theta10 and E2:
      D a = a (E2 + c^4 - b^4)/24, D b = b (E2 - c^4 - a^4)/24,
      D c = c (E2 + a^4 + b^4)/24, D E2 = (E2^2 - E4)/12, E4 = (a^8+b^8+c^8)/2
    (all checked numerically). Polynomials in a, b, c, E2 modulo
    a^4 = b^4 + c^4 are zero iff they reduce to zero, since E2 is
    algebraically independent of the modular forms and the theta constants
    satisfy no other relation. The coefficient of t^s of a monomial of
    weight Sym^j carries the factor i^(-s) pi^(s+j), dropped here."""

    def __init__(self, order):
        self.order = order
        self.R = PolynomialRing(QQ, "x,y,a1,b1,c1,e1,a2,b2,c2,e2", order="degrevlex")
        x, y, a1, b1, c1, e1, a2, b2, c2, e2 = self.R.gens()
        self.vars = [(a1, b1, c1, e1), (a2, b2, c2, e2)]
        self.I = self.R.ideal([a1**4 - b1**4 - c1**4, a2**4 - b2**4 - c2**4])
        self.S = PolynomialRing(self.R, "t")
        self._th = {}
        self._factor = {}
        self._mono = {}

    def D(self, p, i):
        a, b, c, e = self.vars[i]
        E4 = (a**8 + b**8 + c**8) / 2
        img = {a: a * (e + c**4 - b**4) / 24, b: b * (e - c**4 - a**4) / 24,
               c: c * (e + a**4 + b**4) / 24, e: (e**2 - E4) / 12}
        return sum(p.derivative(v) * w for v, w in img.items())

    def Theta(self, ch, N, i):
        """N-th z-derivative at z = 0 of the genus 1 theta function with
        characteristic ch = (a, b) in the variable tau_(i+1), without pi."""
        key = (ch, N, i)
        if key not in self._th:
            a, b, c, e = self.vars[i]
            if ch == (1, 1):
                if N % 2 == 0:
                    res = self.R(0)
                elif N == 1:
                    res = -a * b * c
                else:
                    res = -8 * self.D(self.Theta(ch, N - 2, i), i)
            else:
                if N % 2 == 1:
                    res = self.R(0)
                elif N == 0:
                    res = {(0, 0): a, (0, 1): b, (1, 0): c}[ch]
                else:
                    res = -8 * self.D(self.Theta(ch, N - 2, i), i)
            self._th[key] = res
        return self._th[key]

    def Factor(self, n):
        """Series in t (truncated) of the factor for characteristic n: the
        theta constant (n even) or x G_1 + y G_2 (n odd)."""
        if n not in self._factor:
            a1, a2, b1, b2 = CharVector(n)
            c1, c2 = (a1, b1), (a2, b2)
            x, y = self.R.gens()[:2]
            coeffs = []
            for s in range(self.order):
                w = QQ(1) / (2**s * factorial(s))
                if IsOdd(n):
                    v = x * self.Theta(c1, s + 1, 0) * self.Theta(c2, s, 1) + \
                        y * self.Theta(c1, s, 0) * self.Theta(c2, s + 1, 1)
                else:
                    v = self.Theta(c1, s, 0) * self.Theta(c2, s, 1)
                coeffs.append(w * v)
            self._factor[n] = self.S(coeffs)
        return self._factor[n]

    def Monomial(self, e):
        """dict (s, exponent tuple in x, y, a1, ..., e2) -> coefficient, the
        reduced coefficient of t^s, s < order."""
        e = tuple(e)
        if e not in self._mono:
            if len(self._mono) > 20000:
                # bound the memory used by the cache
                self._mono.clear()
            p = self.S(1)
            for n in range(16):
                if e[n] == 0:
                    continue
                F = self.Factor(n)
                for _ in range(e[n]):
                    p = (p * F).truncate(self.order)
            res = {}
            for s, c in enumerate(p.list()):
                if c == 0:
                    continue
                c = c.reduce(self.I)
                for mon, v in c.dict().items():
                    res[(s,) + tuple(mon)] = v
            self._mono[e] = res
        return self._mono[e]

# ---------- Sampling Gamma[2]-invariant monomials ----------

def RandomMultiset(rng, n, kinds):
    """Uniformly random exponent vector of length kinds with sum n."""
    if kinds == 1:
        return [n]
    bars = sorted(rng.sample(range(n + kinds - 1), kinds - 1))
    res = []
    prev = -1
    for b in bars:
        res.append(b - prev - 1)
        prev = b
    res.append(n + kinds - 1 - prev - 1)
    return res

def RandomShaped(rng, n, kinds, shapes):
    """Random exponent vector of length kinds with sum n, whose shape (sorted
    nonzero exponents) is uniform among the partitions of n with at most
    kinds parts."""
    lam = rng.choice(shapes)
    pos = rng.sample(range(kinds), len(lam))
    res = [0] * kinds
    for p, x in zip(pos, lam):
        res[p] = x
    return res

class InvariantSampler:
    """Random Gamma[2]-invariant monomials of weight (j, k), j <= 2k.
    Half of the samples are uniform among monomials, half have a shape
    drawn uniformly first (see RandomShaped), so that monomials with large
    exponents, e.g. Sym^8(G_1^4, G_2^4) theta_7 theta_8 theta_9 theta_10
    (CvdGG Ex. 16.11), are not too rare."""
    def __init__(self, T, j, k, seed=0):
        self.T = T
        self.j = j
        self.k = k
        self.l = 2 * k - j
        assert self.l >= 0
        self.rng = random.Random(seed)
        self.t = min(self.l, 4)
        self.table = {}
        for E in itertools.combinations_with_replacement(range(10), self.t):
            e = [0] * 16
            for i in E:
                e[EVEN[i]] += 1
            self.table.setdefault(T.Character(e), []).append(e)
        self.odd_shapes = [list(p) for p in Partitions(j, max_length=6)]
        self.even_shapes = [list(p) for p in Partitions(self.l - self.t, max_length=10)]
        self.count = binomial(j + 5, 5) * binomial(self.l + 9, 9)
        self.all = None
        if self.count <= 20000:
            self.all = []
            for O in itertools.combinations_with_replacement(range(6), j):
                for E in itertools.combinations_with_replacement(range(10), self.l):
                    e = [0] * 16
                    for i in O:
                        e[ODD[i]] += 1
                    for i in E:
                        e[EVEN[i]] += 1
                    if T.IsInvariant(e):
                        self.all.append(tuple(e))
            self.rng.shuffle(self.all)
            self.pos = 0

    def Sample(self):
        if self.all is not None:
            if len(self.all) == 0:
                return None
            m = self.all[self.pos % len(self.all)]
            self.pos += 1
            return m
        for _ in range(1000):
            e = [0] * 16
            if self.rng.random() < 0.5:
                o = RandomMultiset(self.rng, self.j, 6)
                ev = RandomMultiset(self.rng, self.l - self.t, 10)
            else:
                o = RandomShaped(self.rng, self.j, 6, self.odd_shapes)
                ev = RandomShaped(self.rng, self.l - self.t, 10, self.even_shapes)
            for i in range(6):
                e[ODD[i]] = o[i]
            for i in range(10):
                e[EVEN[i]] += ev[i]
            ch = self.T.Character(e)
            need = tuple((-x) % 8 for x in ch)
            cands = self.table.get(need)
            if cands:
                e2 = self.rng.choice(cands)
                res = tuple(a + b for a, b in zip(e, e2))
                assert self.T.IsInvariant(res)
                return res
        return None

# ---------- Dimension formulas (CvdGG Thm 12.1, Prop. 13.2) ----------

def DimM(j, k):
    """dim M_{j,k}(Gamma[2]) by CvdGG Theorem 12.1 (k >= 3, j even; for j = 0
    the formulas for k >= 4 even and k >= 5 odd)."""
    if j % 2 == 1:
        return 0
    if j == 0:
        if k % 2 == 0:
            return ZZ((k + 1) * (k**2 + 2 * k + 12)) / 12
        if k < 5:
            return 0
        k0 = k - 5
        return ZZ((k0 + 1) * (k0**2 + 2 * k0 + 12)) / 12
    if k % 2 == 1:
        return ZZ(2 * (j + 1) * k**3 + 3 * (j**2 - 2 * j - 8) * k**2
                  + (j**3 - 9 * j**2 - 42 * j + 118) * k
                  + (-2 * j**3 - 9 * j**2 + 152 * j - 216)) / 24
    return ZZ(2 * (j + 1) * k**3 + 3 * (j**2 - 2 * j + 2) * k**2
              + (j**3 - 9 * j**2 - 12 * j + 28) * k
              + (-2 * j**3 - 9 * j**2 + 182 * j - 336)) / 24

def ConjugatePartition(lam):
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0]))

def IrrepDim(lam):
    from sage.all import Partition
    return Partition(lam).dimension()

def LamKey(lam):
    return ",".join(str(x) for x in lam)

# ---------- Files for level2.exe ----------

def WriteSpaces(filename, spaces, mode="w"):
    """spaces: list of (label, j, k, forms) with forms dicts monomial -> int."""
    with open(filename, mode) as f:
        for label, j, k, forms in spaces:
            mons = sorted(set(m for g in forms for m in g))
            pos = {m: i for i, m in enumerate(mons)}
            f.write("SPACE {} {} {} {} {}\n".format(label, j, k, len(mons), len(forms)))
            for m in mons:
                f.write(" ".join(str(x) for x in m) + "\n")
            for g in forms:
                items = sorted(g.items())
                f.write(str(len(items)))
                for m, c in items:
                    f.write(" {} {}".format(pos[m], c))
                f.write("\n")

def ReadMatrices(filename):
    """Read the output of level2.exe hecke: dict label -> matrix over QQ."""
    res = {}
    with open(filename) as f:
        lines = [l.strip() for l in f]
    i = 0
    while i < len(lines):
        if lines[i] == "":
            i += 1
            continue
        label = lines[i]
        i += 1
        if lines[i] == "[]":
            # a space without forms (e.g. a piece emptied by RemoveEisenstein)
            res[label] = Matrix(QQ, 0, 0)
            i += 1
            continue
        rows = []
        while lines[i] != "]":
            t = lines[i].replace("[", " ").replace("]", " ").split()
            if t:
                rows.append([QQ(x) for x in t])
            i += 1
        i += 1
        res[label] = Matrix(QQ, rows)
    return res

def RunExe(args, log=None):
    t = time.time()
    run = subprocess.run([EXE] + [str(a) for a in args], capture_output=True)
    if log is not None:
        with open(log, "w") as f:
            f.write(run.stdout.decode("ASCII", "replace"))
    if run.returncode != 0:
        raise RuntimeError("level2.exe {} failed:\n{}".format(args[0],
            run.stdout.decode("ASCII", "replace")[-3000:]))
    return time.time() - t

# ---------- Spaces ----------

class Level2Space:
    """S_{j,k}(Gamma[2]) decomposed under S6, for j <= 2k."""

    def __init__(self, j, k, cusp_dims=None, T=None, seed=0, prec=600, tmp=None, verbose=True,
                 chi5_power=None):
        """cusp_dims: dict lam (tuple) -> expected multiplicity of s[lam] in
        S_{j,k}(Gamma[2]); the search for each lam stops once the cusp part of
        the span reaches it and one more round gives nothing new. Without it,
        the search stops when the span of M_{j,k} e_lam saturates."""
        assert j % 2 == 0
        self.j = j
        self.k = k
        # for j > 2k, f in M_{j,k} is found as P / chi5 with P in M_{j,k+5}
        # vanishing on the ten components of H1
        # more generally f = P / chi5^r, P in M_{j,k+5r} vanishing to order r
        self.r = (0 if 2 * k >= j else (j - 2 * k + 9) // 10) if chi5_power is None else chi5_power
        self.kP = k + 5 * self.r
        if 2 * self.kP < j:
            raise ValueError("no monomials of weight (j, k + 5r) for r = {}".format(self.r))
        self.jet = DiagonalJet(self.r) if self.r >= 2 else None
        self.T = T if T is not None else MultiplierTable()
        self.cusp_dims = cusp_dims
        self.seed = seed
        self.prec = prec
        self.tmp = tmp if tmp is not None else os.path.join(DATA, "temp_l2_{}_{}".format(j, k))
        self.verbose = verbose
        self.basis = {}       # lam -> list of forms spanning M e_lam found so far
        self.cusp = {}        # lam -> list of forms, basis of S e_lam
        self.stats = {}
        self.hecke = {}       # lam -> {q: matrix}

    def __repr__(self):
        return "Space of cusp forms of weight (j, k) = ({}, {}) on Gamma[2]".format(self.j, self.k)

    def log(self, *args):
        if self.verbose:
            print("({},{})".format(self.j, self.k), *args, flush=True)

    def _Rank(self, forms, N):
        """Indices of a maximal independent subset, chosen greedily."""
        fin = self.tmp + "_rank.in"
        fout = self.tmp + "_rank.out"
        WriteSpaces(fin, [("rank", self.j, self.kP, forms)])
        env = dict(os.environ, PREC=str(self.prec))
        run = subprocess.run([EXE, "rank", str(N), fin, fout], capture_output=True, env=env)
        if run.returncode != 0:
            raise RuntimeError(run.stdout.decode())
        with open(fout) as f:
            a = f.read().split()
        os.remove(fin)
        os.remove(fout)
        r = int(a[1])
        return [int(x) for x in a[2:2 + r]]

    def _PhiMatrix(self, forms):
        """Matrix whose kernel (on the right) is the cusp forms among the
        combinations of forms."""
        rows = {}
        for col, f in enumerate(forms):
            for ci, g in enumerate(self.T.cusp_reps):
                for m, c in self.T.SlashForm(f, g).items():
                    for key, b in PhiMonomial(m, self.j).items():
                        r = (ci,) + key
                        rows.setdefault(r, {})
                        rows[r][col] = rows[r].get(col, 0) + c * b
        keys = sorted(rows)
        Phi = Matrix(QQ, len(keys), len(forms), sparse=True)
        for i, r in enumerate(keys):
            for col, c in rows[r].items():
                Phi[i, col] = c
        return Phi

    def _VanishMatrix(self, forms):
        """Matrix whose right kernel is the combinations of forms vanishing on
        the ten components of H1 (to order r)."""
        rows = {}
        restrict = (lambda m: RestrictDiagonal(m, self.j)) if self.jet is None else self.jet.Monomial
        for col, f in enumerate(forms):
            for ci, g in enumerate(self.T.humbert_reps):
                for m, c in self.T.SlashForm(f, g).items():
                    for key, b in restrict(m).items():
                        r = (ci,) + key
                        rows.setdefault(r, {})
                        rows[r][col] = rows[r].get(col, 0) + c * b
        keys = sorted(rows)
        V = Matrix(QQ, len(keys), len(forms), sparse=True)
        for i, r in enumerate(keys):
            for col, c in rows[r].items():
                V[i, col] = c
        return V

    def _CuspCombinations(self, forms):
        """Rows: combinations of the forms (of weight (j, kP)) giving a basis
        of the cusp forms (r = 0), or of the forms divisible by chi5 (r = 1;
        for k even these still contain Eisenstein series, removed later
        using their Hecke eigenvalues, see RemoveEisenstein)."""
        if self.r >= 1:
            return self._VanishMatrix(forms).right_kernel_matrix()
        Phi = self._PhiMatrix(forms)
        K = Phi.right_kernel_matrix()
        return K

    def MultiplicitySpace(self, lam, max_rounds=60):
        """Find forms spanning (at least) the cusp part of M_{j,k} e_lam."""
        lam = tuple(lam)
        # chi5 spans the sign representation, so P = f chi5 lies in s[lam'] if
        # f lies in s[lam] (lam' the conjugate partition)
        e = self.T.YoungSymmetrizer(ConjugatePartition(lam) if self.r % 2 == 1 else lam)
        sampler = InvariantSampler(self.T, self.j, self.kP, seed=hash((self.seed, lam)) % 2**32)
        target = None if self.cusp_dims is None else self.cusp_dims.get(lam, 0)
        basis = []
        seen = set()
        cusp_dim = 0
        N = 40 if target is None else max(40, 3 * target + 20)
        stale = 0
        t0 = time.time()
        nb_tried = 0
        for rnd in range(max_rounds):
            R = max(20, 2 * len(basis) + 10)
            cands = []
            for _ in range(20 * R):
                if len(cands) >= R:
                    break
                m = sampler.Sample()
                if m is None:
                    break
                nb_tried += 1
                v = self.T.Project({m: 1}, e)
                if not v:
                    continue
                g = gcd(list(v.values()))
                key = tuple(sorted((mm, c // g) for mm, c in v.items()))
                key2 = tuple(sorted((mm, -c // g) for mm, c in v.items()))
                if key in seen or key2 in seen:
                    continue
                seen.add(key)
                cands.append({mm: c // g for mm, c in v.items()})
            if not cands:
                break
            while True:
                piv = self._Rank(basis + cands, N)
                if len(piv) < N:
                    break
                N *= 2
            new_basis = [(basis + cands)[i] for i in piv]
            grew = len(new_basis) > len(basis)
            basis = new_basis
            if grew:
                K = self._CuspCombinations(basis) if basis else Matrix(QQ, 0, 0)
                cusp_dim = K.nrows()
                stale = 0
            else:
                stale += 1
            self.log("lam", lam, "round", rnd, "rank", len(basis), "cusp", cusp_dim,
                     "target", target, "tried", nb_tried)
            # for P / chi5^r and k even the forms found include Eisenstein
            # series: be more patient
            patience = 2 if (self.r >= 1 and self.k % 2 == 0) else 1
            if target is not None and cusp_dim >= target and stale >= patience:
                break
            if target is None and stale >= 2:
                break
            if sampler.all is not None and sampler.pos >= len(sampler.all) and stale >= 1:
                break
        K = self._CuspCombinations(basis) if basis else Matrix(QQ, 0, 0)
        cusp = []
        for row in K.rows():
            row = row * row.denominator()
            row = row / gcd(list(row))
            w = {}
            for c, f in zip(row, basis):
                if c == 0:
                    continue
                for m, a in f.items():
                    w[m] = w.get(m, 0) + ZZ(c) * a
            w = {m: c for m, c in w.items() if c != 0}
            cusp.append(DivideByChi5(w, self.r) if self.r >= 1 else w)
        self.basis[lam] = basis
        self.cusp[lam] = cusp
        self.stats[lam] = {"rank_M": len(basis), "cusp": len(cusp), "tried": nb_tried,
                           "rounds": rnd + 1, "time": time.time() - t0,
                           "monomials": len(set(m for f in cusp for m in f))}
        return cusp

    def CuspBasis(self, lams=None):
        if lams is None:
            lams = [tuple(p) for p in Partitions(6)]
            if self.cusp_dims is not None:
                lams = [l for l in lams if self.cusp_dims.get(l, 0) > 0]
        for lam in lams:
            if tuple(lam) not in self.cusp:
                self.MultiplicitySpace(lam)
        return self.cusp

    def HeckeMatrices(self, qs, lams=None):
        """dict lam -> {q: matrix of T(q)} (T_1(p^2) for q = p^2)."""
        lams = [l for l in (lams or self.cusp.keys()) if len(self.cusp[l]) > 0]
        spaces = [("{}_{}_{}".format(self.j, self.k, LamKey(l)), self.j, self.k, self.cusp[l])
                  for l in lams]
        fin = self.tmp + "_hecke.in"
        WriteSpaces(fin, spaces)
        for q in qs:
            fout = self.tmp + "_hecke_{}.out".format(q)
            env = dict(os.environ, PREC=str(self.prec))
            t = time.time()
            run = subprocess.run([EXE, "hecke", str(q), fin, fout], capture_output=True, env=env)
            out = run.stdout.decode()
            with open(self.tmp + "_hecke_{}.log".format(q), "w") as f:
                f.write(out)
            if run.returncode != 0:
                raise RuntimeError("hecke failed for q = {}:\n{}".format(q, out[-2000:]))
            precs = [int(l.split()[4][:-1]) for l in out.splitlines() if l.startswith("(hecke) attempt")]
            mats = ReadMatrices(fout)
            os.remove(fout)
            for l, sp in zip(lams, spaces):
                self.hecke.setdefault(l, {})[q] = mats[sp[0]]
                self.stats.setdefault(l, {}).setdefault("hecke", {})[q] = {
                    "time": time.time() - t, "prec": precs[-1] if precs else None}
            self.log("T({}) done in {:.1f}s, final precision {}".format(q, time.time() - t,
                     precs[-1] if precs else None))
        os.remove(fin)
        return self.hecke

    def RemoveEisenstein(self, lam, p=3, q=5, c=7):
        """For forms found as P / chi5^r with k even, the space found for lam
        is M_{j,k} e_lam, Eisenstein series included. Remove the Klingen
        Eisenstein series, identified by their eigenvalues a_p(g)(1 + p^(k-2))
        for g in S_{j+k}(Gamma(2)) = S_{j+k}(Gamma0(4)) (j > 0): the factors of
        the characteristic polynomial of T(p) + c T(q) dividing that of
        (1 + p^(k-2)) T_p + c (1 + q^(k-2)) T_q on S_{j+k}(Gamma0(4)) are
        Eisenstein. (Using T(p) alone fails in weight (8,4), where a cusp form
        shares its T(3) eigenvalue with a Klingen Eisenstein series.)
        For scalar weight (j = 0) the Siegel Eisenstein series, with eigenvalue
        (1 + p^(k-1)) (1 + p^(k-2)) of T(p), are removed as well.
        Restricts self.cusp[lam] and self.hecke[lam] to the complement.
        Returns the number of Eisenstein series removed."""
        from sage.all import ModularSymbols
        assert self.k % 2 == 0
        mats = self.hecke[lam]
        R = PolynomialRing(QQ, "x")
        M = ModularSymbols(4, self.j + self.k, sign=1).cuspidal_subspace()
        if M.dimension() == 0:
            K = R(1)
        else:
            K = R(((1 + p**(self.k - 2)) * M.hecke_matrix(p) +
                   c * (1 + q**(self.k - 2)) * M.hecke_matrix(q)).charpoly())
        if self.j == 0:
            k = self.k
            K *= R.gen() - ((1 + p**(k - 1)) * (1 + p**(k - 2)) +
                            c * (1 + q**(k - 1)) * (1 + q**(k - 2)))
        Tc = mats[p] + c * mats[q]
        eis = R(1)
        cusp = R(1)
        for h, mult in Tc.charpoly().factor():
            if K % h == 0:
                eis *= h**mult
            else:
                cusp *= h**mult
        d = Tc.nrows()
        # cusp part: image of eis(Tc), i.e. the sum of the generalized
        # eigenspaces of the cuspidal factors (rows: the action is on the left)
        B = eis(Tc).row_space().basis_matrix() if eis.degree() < d else Matrix(QQ, 0, d)
        E = cusp(Tc).row_space().basis_matrix() if cusp.degree() < d else Matrix(QQ, 0, d)
        # B: basis (rows, in terms of the forms) of the cusp part, each row
        # made a primitive integral vector: the forms below are these rows, so
        # the Hecke matrices must be computed in this basis too
        rows = []
        for row in B.rows():
            row = row * row.denominator()
            rows.append(row / gcd(list(row)))
        B = Matrix(QQ, rows) if rows else B
        new = {}
        for qq, T in mats.items():
            new[qq] = B.solve_left(B * T) if B.nrows() > 0 else Matrix(QQ, 0, 0)
        forms = []
        for row in B.rows():
            w = {}
            for c, f in zip(row, self.cusp[lam]):
                if c == 0:
                    continue
                for m, a in f.items():
                    w[m] = w.get(m, 0) + ZZ(c) * a
            forms.append({m: c for m, c in w.items() if c != 0})
        self.cusp[lam] = forms
        self.hecke[lam] = new
        self.stats[lam]["eisenstein_removed"] = E.nrows()
        return E.nrows()

    def HeckeDecomposition(self, lam, primes):
        """Eigenforms of the multiplicity space of s[lam]: list of dicts with
        the Hecke field polynomial (polredbest) and the eigenvalues of T(q)
        for q in self.hecke[lam], as lists of coordinates in the power basis
        of a root a of the polynomial."""
        mats = self.hecke[lam]
        d = mats[primes[0]].nrows()
        # a generic combination of the T(p) to separate the eigenforms
        M = None
        for c in [[1], [1, 1], [1, 2, 3], [1, -3, 7, 11], [3, 1, -5, 2, 7]]:
            M = sum(ci * mats[p] for ci, p in zip(c, primes))
            if M.charpoly().is_squarefree():
                break
        fac = M.charpoly().factor()
        res = []
        R = PolynomialRing(QQ, "x")
        for pol, mult in fac:
            if pol.degree() == 1:
                F = QQ
                root = pol.roots()[0][0]
                newpol = R.gen() - root
            else:
                oldpol = pol
                newpol = R(pari.polredbest(pol))
                while newpol != oldpol:
                    oldpol = newpol
                    newpol = R(pari.polredbest(newpol))
                F = NumberField(newpol, "a")
                root = pol.change_ring(F).roots()[0][0]
            N = M.change_ring(F)
            V = (N - root).left_kernel().basis()
            # if the eigenspace of M has dimension > 1, it is still one Hecke
            # eigensystem (occurring len(V) times) when every stored operator
            # acts on it as a scalar; otherwise M did not separate the eigenforms
            v = V[0]
            ev = {}
            scalar = True
            for q, T in mats.items():
                TF = T.change_ring(F)
                w = v * TF
                i = [i for i in range(d) if v[i] != 0][0]
                lam_q = w[i] / v[i]
                if any(u * TF != lam_q * u for u in V):
                    scalar = False
                    break
                ev[q] = [str(c) for c in (lam_q.list() if F is not QQ else [lam_q])]
            if not scalar:
                assert len(V) > 1, "not an eigenvector"
                res.append({"field": [int(c) for c in newpol.list()], "multiplicity": len(V),
                            "error": "eigenspace of dimension {} on which the Hecke operators "
                                     "do not all act as scalars".format(len(V))})
                continue
            res.append({"field": [int(c) for c in newpol.list()], "eigenvalues": ev,
                        "multiplicity": len(V)})
        return res
