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

def NewformTrace(N, w, sign, p, convention="AL", power=1):
    """Sum of a_p over the newforms of level N, weight w, trivial character;
    if sign = +-1 (N prime), only over those whose Atkin-Lehner eigenvalue
    (convention "AL") or sign of the functional equation (convention "eps",
    (-1)^(w/2) times the Atkin-Lehner eigenvalue) is sign. The Atkin-Lehner
    eigenvalue is read off a_N = -N^(w/2-1) * eigenvalue. With power = 2,
    sums the traces of Frobenius at p^2 instead, a_p^2 - 2 p^(w-1)."""
    from sage.all import Newforms
    key = (N, w)
    if key not in _cache:
        _cache[key] = Newforms(N, w, names="a")
    tot = 0
    for f in _cache[key]:
        if sign != 0:
            al = -f[N] / N**(w // 2 - 1)
            assert al in (1, -1)
            s = al if convention == "AL" else al * (-1)**(w // 2)
            if s != sign:
                continue
        c = f[p]**power - (2 * p**(w - 1) if power == 2 else 0)
        tot += c.trace() if hasattr(c, "trace") and c.parent() is not ZZ else c
    return ZZ(tot)

def MotiveTrace(s, q, convention="AL"):
    """Trace of Frobenius at q = p or p^2 on the motive s."""
    from sage.all import ZZ as Z
    q = Z(q)
    p, e = q.perfect_power() if not q.is_prime() else (q, 1)
    assert e in (1, 2)
    tot = 0
    for c, a, C in ParseMotive(s):
        t = q**a
        if C is not None:
            t *= NewformTrace(C[0], C[1], C[2], p, convention, power=e)
        tot += c * t
    return tot
