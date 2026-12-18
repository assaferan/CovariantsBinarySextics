"""
Compare the output of level2_run.py with the Compositio data.

Usage (from the scripts directory):

    sage -python level2_check.py --ref REFDIR [--out ../data/level2] J,K [J,K ...]

For each space and each s[lam]:
  * the multiplicity m of s[lam] in S_{j,k}(Gamma[2]) against dimLift + dimNonLift;
  * for each odd prime p computed, the trace of T(p) on the multiplicity space
    against the Compositio trace at q = p. When the piece contains lifts, the
    Compositio traces (if any) are compared both as the total trace and as
    the trace on the non-lifts, the lifts being computed from their motive
    (C[N,w]: newforms of level N and weight w; C^{+-}: the part with
    Atkin-Lehner sign +-1, or with sign of the functional equation +-1;
    L^a: p^a); the interpretation that matches is reported;
  * for q = 9, the Compositio trace of Frobenius at 9 against
        tr(T(3)^2) - 2*3*tr(T_1(9)) - 2*m*(3^w + 3^(w-2)),   w = 2k + j - 3,
    which follows from the spinor Euler factor
        1 - l(p) X + (l(p)^2 - l(p^2) - p^(w-1)) X^2 - ...
    and T(p)^2 = T_0(p^2) + (p+1) T_1(p^2) + (p^2+1)(p+1) T_2(p^2), with
    T_2(p^2) acting as p^(w-3).
  * the total rank of M_{j,k} against CvdGG Thm 12.1.
"""

import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from Level2 import DATA, LamKey, IrrepDim

def LamFromKey(s):
    return tuple(int(x) for x in s.split(","))
from level2_compositio import LoadReference, MotiveTrace
from sage.all import QQ, Matrix, Partitions

def Check(j, k, refdir, outdir, verbose=True):
    with open(os.path.join(outdir, "{}_{}.json".format(j, k))) as f:
        res = json.load(f)
    ref = LoadReference(refdir, j, k) or {}
    w = 2 * k + j - 3
    report = {"space": (j, k), "ok": True, "lines": [], "unchecked": []}
    def line(s, ok=True):
        report["lines"].append(("" if ok else "MISMATCH ") + s)
        if not ok:
            report["ok"] = False
    if res["rank_M_total"] != res["dimM_formula"]:
        line("rank of M {} != Thm 12.1 {}".format(res["rank_M_total"], res["dimM_formula"]), False)
    for lam in [tuple(l) for l in Partitions(6)]:
        key = LamKey(lam)
        piece = res["pieces"].get(key, {"m": 0})
        r = ref.get(lam, {"lift": 0, "nonlift": 0, "traces": {}, "motive": "0"})
        m = piece["m"]
        mref = r["lift"] + r["nonlift"]
        if m != mref:
            line("s[{}]: m = {}, Compositio {}{}".format(key, m, mref,
                 "" if piece.get("complete", True) else " (incomplete: monomials do not span)"), False)
            continue
        if m == 0:
            continue
        if "hecke" not in piece:
            line("s[{}]: no Hecke matrices".format(key), False)
            continue
        H = {int(q): Matrix(QQ, [[QQ(x) for x in row] for row in M])
             for q, M in piece["hecke"].items()}
        for q in sorted(H):
            if q == 9:
                continue
            tr = H[q].trace()
            ok = None
            how = ""
            if q in r["traces"]:
                if r["lift"] == 0:
                    ok = (tr == r["traces"][q])
                    how = "trace"
                else:
                    lifts = {c: MotiveTrace(r["motive"], q, c) for c in ("AL", "eps")}
                    if tr == r["traces"][q]:
                        ok, how = True, "total trace"
                    else:
                        good = [c for c in lifts if tr == r["traces"][q] + lifts[c]]
                        ok = bool(good)
                        how = "non-lift trace + lifts ({})".format(",".join(good) or "none")
            elif r["lift"] == r["nonlift"] + r["lift"] and r["motive"] not in ("", "0"):
                lifts = {c: MotiveTrace(r["motive"], q, c) for c in ("AL", "eps")}
                good = [c for c in lifts if tr == lifts[c]]
                ok = bool(good)
                how = "lift motive {} ({})".format(r["motive"].replace("\\", ""), ",".join(good) or "none")
            if ok is None:
                report["unchecked"].append("s[{}] T({}) = {}".format(key, q, tr))
                continue
            line("s[{}] m={} T({}): trace {} vs {}: {}".format(
                key, m, q, tr, r["traces"].get(q, "motive"), how), ok)
        if 3 in H and 9 in H:
            t9 = (H[3] * H[3]).trace() - 6 * H[9].trace() - 2 * m * (3**w + 3**(w - 2))
            if 9 in r["traces"] and r["lift"] == 0:
                line("s[{}] q=9: {} vs {}".format(key, t9, r["traces"][9]), t9 == r["traces"][9])
            elif r["lift"] > 0:
                lifts = {c: MotiveTrace(r["motive"], 9, c) for c in ("AL", "eps")}
                ref9 = r["traces"].get(9, 0)
                good = [c for c in lifts if t9 == ref9 + lifts[c]]
                line("s[{}] q=9: {} vs {} + lifts: {}".format(key, t9, ref9, ",".join(good) or "none"),
                     bool(good))
            else:
                report["unchecked"].append("s[{}] q=9 Frobenius trace {}".format(key, t9))
    precs = [v["prec"] for p in res["pieces"].values() for v in p.get("hecke_stats", {}).values()]
    report["summary"] = "({},{}) dim S = {}, m = {}, route = {}, basis {:.0f}s, total {:.0f}s, max precision {}: {}".format(
        j, k, sum(p["m"] * int(IrrepDim(LamFromKey(l))) for l, p in res["pieces"].items()),
        {l: p["m"] for l, p in res["pieces"].items() if p["m"] > 0},
        ("P/chi5^{}".format(res["chi5_power"]) if res.get("chi5_power") else "monomials"), res["time_basis"], res["time_total"],
        max(precs) if precs else None, "OK" if report["ok"] else "MISMATCH")
    if verbose:
        print("({},{}): {}".format(j, k, "OK" if report["ok"] else "MISMATCH"))
        for s in report["lines"]:
            print("   ", s)
        for s in report["unchecked"]:
            print("    unchecked:", s)
    return report

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", default=os.path.join(DATA, "level2"))
    ap.add_argument("spaces", nargs="+")
    a = ap.parse_args()
    allok = True
    summary = []
    for s in a.spaces:
        j, k = [int(x) for x in s.split(",")]
        rep = Check(j, k, a.ref, a.out)
        allok = rep["ok"] and allok
        summary.append(rep["summary"])
    print()
    for s in summary:
        print(s)
    print("ALL OK" if allok else "SOME MISMATCHES")
