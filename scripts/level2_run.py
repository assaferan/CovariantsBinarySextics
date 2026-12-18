"""
Compute Hecke eigenforms of S_{j,k}(Gamma[2]) per S6 isotypic piece.

Usage (from the scripts directory):

    sage -python level2_run.py --ref REFDIR [--qs 3,5,7,9,11,13] [--out ../data/level2] J,K [J,K ...]

REFDIR holds the Compositio entries e_J_K.json (see level2_compositio.py);
they give the multiplicity of each s[lam] in S_{j,k}(Gamma[2]), which is used
only to stop the search for a basis of each multiplicity space (the search
also stops only after one more round of candidates adds nothing, and the
total rank is compared with CvdGG Thm 12.1). Without --ref, the search stops
when the multiplicity space of M_{j,k} saturates.

Writes OUT/J_K.json (multiplicities, Hecke matrices, eigenforms, timings) and
OUT/basis_J_K.in (the cusp basis of each multiplicity space, in the input
format of level2.exe, so that the Hecke matrices can be recomputed).
q = p^2 gives T_1(p^2), as in hecke.c.
"""

import argparse
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from Level2 import (Level2Space, MultiplierTable, DimM, IrrepDim, LamKey,
                    WriteSpaces, DATA)
from level2_compositio import LoadReference, CuspDims
from sage.all import Partitions

def RunSpace(j, k, qs, refdir, outdir, T, prec=600, chi5_powers=None):
    t0 = time.time()
    ref = LoadReference(refdir, j, k) if refdir else None
    dims = CuspDims(ref) if ref is not None else None
    # all eleven pieces, also those without cusp forms, so that the total
    # rank of M_{j,k} can be compared with CvdGG Thm 12.1
    lams = [tuple(l) for l in Partitions(6)]
    # The monomials of weight (j, k) do not always span M_{j,k} (never for
    # j >= 6 or j > 2k, and not for (4,5)); then use P / chi5 instead.
    rmin = 0 if j < 6 and 2 * k >= j else max(1, (j - 2 * k + 9) // 10)
    rs = list(range(rmin, rmin + 3)) if chi5_powers is None else chi5_powers
    for r in rs:
        S = Level2Space(j, k, cusp_dims=dims, T=T, prec=prec, chi5_power=r)
        S.CuspBasis(lams)
        key = "cusp" if S.r >= 1 else "rank_M"
        total = sum(int(IrrepDim(l)) * S.stats[l][key] for l in lams)
        S.log("monomials of weight (j, k + {}): rank of M = {}, Thm 12.1: {}".format(
            5 * r, total, DimM(j, k)))
        if total == DimM(j, k):
            break
    tb = time.time() - t0
    nonzero = [l for l in lams if len(S.cusp[l]) > 0]
    # a piece with fewer cusp forms than the reference is incomplete (the
    # monomials do not span it); its span need not be Hecke stable
    incomplete = [l for l in lams if dims is not None and len(S.cusp[l]) < dims.get(l, 0)]
    nonzero = [l for l in nonzero if l not in incomplete]
    if nonzero:
        S.HeckeMatrices(qs, nonzero)
    if S.r >= 1 and k % 2 == 0:
        # the forms P / chi5 include the Eisenstein series; T(3) and T(5)
        # (computed above, also for the pieces without cusp forms) identify them
        for l in nonzero:
            S.RemoveEisenstein(l)
            S.log("lam", l, "removed", S.stats[l]["eisenstein_removed"], "Eisenstein series")
    res = {"j": j, "k": k, "dimM_formula": int(DimM(j, k)), "qs": qs, "time_basis": tb,
           "chi5_power": S.r, "pieces": {}}
    primes = [q for q in qs if q in (3, 5, 7, 11, 13, 17, 19, 23)]
    for l in lams:
        d = {"m": len(S.cusp[l]), "rank_M": S.stats[l]["rank_M"], "complete": l not in incomplete,
             "dim_M_piece": S.stats[l]["cusp"] if S.r >= 1 else None,
             "stats": {
            kk: v for kk, v in S.stats[l].items() if kk != "hecke"}}
        if l in S.hecke and len(S.cusp[l]) > 0:
            d["hecke"] = {str(q): [[str(x) for x in r] for r in S.hecke[l][q].rows()]
                          for q in S.hecke[l]}
            d["hecke_stats"] = {str(q): v for q, v in S.stats[l]["hecke"].items()}
            d["eigenforms"] = S.HeckeDecomposition(l, primes)
            for f in d["eigenforms"]:
                if "eigenvalues" in f:
                    f["eigenvalues"] = {str(q): v for q, v in f["eigenvalues"].items()}
        res["pieces"][LamKey(l)] = d
    # dimension of M_{j,k} found: for P / chi5, the forms P divisible by chi5
    key = "cusp" if S.r >= 1 else "rank_M"
    res["rank_M_total"] = sum(int(IrrepDim(l)) * S.stats[l][key] for l in lams)
    res["time_total"] = time.time() - t0
    os.makedirs(outdir, exist_ok=True)
    with open(os.path.join(outdir, "{}_{}.json".format(j, k)), "w") as f:
        json.dump(res, f, indent=1)
    WriteSpaces(os.path.join(outdir, "basis_{}_{}.in".format(j, k)),
                [("{}_{}_{}".format(j, k, LamKey(l)), j, k, S.cusp[l]) for l in nonzero
                 if len(S.cusp[l]) > 0])
    print("({},{}) done in {:.0f}s: m = {}, rank of M = {} (Thm 12.1: {})".format(
        j, k, res["time_total"], {LamKey(l): len(S.cusp[l]) for l in lams},
        res["rank_M_total"], res["dimM_formula"]), flush=True)
    return res

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", default=None)
    ap.add_argument("--qs", default="3,5,7,9,11,13")
    ap.add_argument("--out", default=os.path.join(DATA, "level2"))
    ap.add_argument("--prec", type=int, default=600)
    ap.add_argument("--chi5", default=None, help="chi5 powers to try, e.g. 2,3")
    ap.add_argument("spaces", nargs="+")
    a = ap.parse_args()
    qs = [int(q) for q in a.qs.split(",")]
    T = MultiplierTable()
    for s in a.spaces:
        j, k = [int(x) for x in s.split(",")]
        try:
            RunSpace(j, k, qs, a.ref, a.out, T, a.prec,
                     None if a.chi5 is None else [int(x) for x in a.chi5.split(",")])
        except Exception as e:
            print("({},{}) FAILED: {}".format(j, k, e), flush=True)
