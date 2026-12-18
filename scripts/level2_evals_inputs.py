"""
Input files of "level2.exe evals" for level2_hecke.py.

Usage:
    python3 level2_evals_inputs.py --ref REFDIR --out DIR J,K [J,K ...]

Collects the pieces s[lam], lam != (6), of ../data/level2/basis_J_K.in into
    DIR/need.in   pieces with at least two non-lift dimensions (Compositio),
                  whose eigenvalues must be recognised numerically (run at
                  256 bits);
    DIR/rest.in   the other pieces, whose eigenvalues for large p come from
                  the Compositio traces or the lift motives and are only
                  checked numerically (run at 128 bits);
    DIR/all.in    all pieces (small p and T_1(p^2), at 256 bits).
Then run level2_slp.py on each file.
"""

import argparse
import json
import os

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")


def blocks(fn):
    lines = open(fn).read().split("\n")
    i, res = 0, {}
    while i < len(lines):
        if lines[i].startswith("SPACE"):
            t = lines[i].split()
            m, f = int(t[4]), int(t[5])
            res[t[1]] = "\n".join(lines[i:i + 1 + m + f]) + "\n"
            i += 1 + m + f
        else:
            i += 1
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--ref", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("spaces", nargs="+")
    a = ap.parse_args()
    need, rest = [], []
    for s in a.spaces:
        j, k = [int(x) for x in s.split(",")]
        ref = {}
        with open(os.path.join(a.ref, "e_{}_{}.json".format(j, k))) as f:
            for e in json.load(f):
                ref[e["character"].replace(" ", "")] = int(e["dimNonLift"])
        for label, b in blocks(os.path.join(DATA, "level2", "basis_{}_{}.in".format(j, k))).items():
            lam = label.split("_")[2]
            if lam == "6" or lam not in ref:
                continue
            (need if ref[lam] >= 2 else rest).append(b)
    os.makedirs(a.out, exist_ok=True)
    for name, bl in (("need", need), ("rest", rest), ("all", need + rest)):
        with open(os.path.join(a.out, name + ".in"), "w") as f:
            f.write("".join(bl))
        print(name, len(bl), "pieces")


if __name__ == "__main__":
    main()
