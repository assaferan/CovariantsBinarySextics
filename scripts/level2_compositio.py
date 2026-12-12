"""
Reference data for S_{j,k}(Gamma[2]) from the website of Clery and van der
Geer accompanying their Compositio paper, https://smf.compositio.nl, used
read-only as a check.

The entries for (j, k) are at
    https://smf.compositio.nl/api/Entries/2/2?j=J&k=K&l=0
Download them yourself into a fresh directory, as files e_J_K.json, e.g.

    mkdir ref && cd ref
    curl -s -o e_2_7.json 'https://smf.compositio.nl/api/Entries/2/2?j=2&k=7&l=0'

Each entry gives, for one S6 representation s[lam], the numbers of lifts and
non-lifts in the multiplicity space, the traces of Frobenius at odd prime
powers q < 200 (for p prime this is the trace of T(p) on the multiplicity
space) and, when there are lifts, their motive, e.g. C[4,12] + L^6 + L^5.
The downloaded files are treated as untrusted data: only numbers and the
motive strings are read, and the motive strings are parsed, not evaluated.
"""

import json
import os
import re

from sage.all import ZZ, ModularSymbols, prime_range

def LamFromString(s):
    lam = tuple(int(x) for x in s.split(","))
    assert sum(lam) == 6 and all(x > 0 for x in lam)
    return lam

def LoadReference(refdir, j, k):
    """dict lam -> {"lift", "nonlift", "traces": {q: int}, "motive": str,
    "polys": {p: str}}; None if there is no file."""
    fn = os.path.join(refdir, "e_{}_{}.json".format(j, k))
    if not os.path.exists(fn):
        return None
    with open(fn) as f:
        data = json.load(f)
    res = {}
    for e in data:
        lam = LamFromString(e["character"])
        res[lam] = {"lift": int(e["dimLift"]), "nonlift": int(e["dimNonLift"]),
                    "traces": {int(t["q"]): ZZ(int(t["value"])) for t in e.get("traces", [])},
                    "motive": str(e.get("motivicLift", "0")),
                    "polys": {int(t["p"]): str(t["value"]) for t in e.get("polynomials", [])}}
    return res

def CuspDims(ref):
    return {lam: d["lift"] + d["nonlift"] for lam, d in ref.items()}

# ---------- Motives of lifts ----------

def ParseMotive(s):
    """Parse a motive such as C^{-}[2,18]+2 L^{9}+2 L^{8}+C[1,18] into a list
    of terms (coefficient, power of L, (N, w, sign) or None)."""
    s = s.replace("\\begin{array}{l}", "").replace("\\end{array}", "")
    s = s.replace("\\", "").replace("{", "").replace("}", "").replace(" ", "")
    s = s.replace("C^+", "P").replace("C^-", "M")
    if s in ("", "0"):
        return []
    res = []
    for t in s.split("+"):
        m = re.fullmatch(r"(\d*)(L(?:\^(\d+))?)?(?:([CPM])\[(\d+),(\d+)\])?", t)
        if m is None or t == "":
            raise ValueError("cannot parse motive term {}".format(t))
        c = int(m.group(1)) if m.group(1) else 1
        a = 0
        if m.group(2):
            a = int(m.group(3)) if m.group(3) else 1
        C = None
        if m.group(4):
            sign = {"C": 0, "P": 1, "M": -1}[m.group(4)]
            C = (int(m.group(5)), int(m.group(6)), sign)
        res.append((c, a, C))
    return res

_cache = {}

def NewformTrace(N, w, sign, p, convention="AL"):
    """Trace of T(p) on the new subspace of S_w(Gamma0(N)); if sign = +-1,
    only on the part where the Atkin-Lehner involution W_N (convention "AL")
    or the sign of the functional equation (convention "eps", that is
    (-1)^(w/2) times the eigenvalue of W_N) is sign."""
    key = (N, w)
    if key not in _cache:
        M = ModularSymbols(N, w, sign=1).cuspidal_subspace().new_subspace()
        _cache[key] = M
    M = _cache[key]
    if sign == 0:
        return M.hecke_operator(p).matrix().trace()
    if M.dimension() == 0:
        return 0
    s = sign
    if convention == "eps":
        s = sign * (-1)**(w // 2)
    W = M.atkin_lehner_operator(N).matrix()
    sub = (W - s).kernel()
    if sub.dimension() == 0:
        return 0
    T = M.hecke_operator(p).matrix()
    B = sub.basis_matrix()
    # T preserves sub; restrict
    R = B.solve_left(B * T)
    return R.trace()

def MotiveTrace(s, p, convention="AL"):
    tot = 0
    for c, a, C in ParseMotive(s):
        t = p**a
        if C is not None:
            t *= NewformTrace(C[0], C[1], C[2], p, convention)
        tot += c * t
    return tot
