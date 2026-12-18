"""
Straight-line program for evaluating all the monomials of a level2.exe input
file at once (used by level2.exe evals).

Usage:  python3 level2_slp.py spaces.in spaces.slp [ntries]

A monomial is a product of powers of the 16 factors (theta constants and
first coordinates of gradients). The distinct monomials of all spaces of the
input are evaluated along a balanced binary tree over the 16
characteristics: the node of a subset I of characteristics holds the
distinct products prod_{c in I} fac_c^(e_c) that occur, each obtained from
its two children with one multiplication (none when one side is trivial).
Products are shared between the forms, the pieces and the spaces of the
file. The order of the characteristics at the leaves is chosen among ntries
random orders (default 200) to minimise the number of multiplications.

Output format:
    SLP nleaves nmul
    nleaves lines "c e": node i is fac_c^e (taken from the table of powers)
    nmul lines "a b": node nleaves + i is node a times node b
    for each space: "MONMAP label nmon i_1 ... i_nmon", the node of each
    monomial in the order of the input
"""

import random
import sys


def read_spaces(fn):
    lines = [l for l in open(fn).read().split("\n")]
    i = 0
    res = []
    while i < len(lines):
        l = lines[i]
        if l.startswith("SPACE"):
            t = l.split()
            m, f = int(t[4]), int(t[5])
            mons = [tuple(int(x) for x in lines[i + 1 + r].split()) for r in range(m)]
            res.append((t[1], mons))
            i += 1 + m + f
        else:
            i += 1
    return res


def count(mons, order):
    def rec(idx):
        if len(idx) == 1:
            return 0
        h = len(idx) // 2
        L, R = idx[:h], idx[h:]
        combos = set()
        for x in mons:
            a = tuple(x[c] for c in L)
            b = tuple(x[c] for c in R)
            if any(a) and any(b):
                combos.add((a, b))
        return rec(L) + rec(R) + len(combos)
    return rec(order)


def build(mons, order):
    leaves = []
    muls = []
    leaf_index = {}
    node_of = {}  # (tuple of chars, exps) -> node index (leaf indices first, fixed up later)

    def node(idx, e):
        """node of the product over the chars idx with exponents e (not all 0)"""
        key = (idx, e)
        if key in node_of:
            return node_of[key]
        if len(idx) == 1:
            res = ("L", len(leaves))
            leaves.append((idx[0], e[0]))
        else:
            h = len(idx) // 2
            a, b = e[:h], e[h:]
            if not any(b):
                res = node(idx[:h], a)
            elif not any(a):
                res = node(idx[h:], b)
            else:
                na = node(idx[:h], a)
                nb = node(idx[h:], b)
                res = ("M", len(muls))
                muls.append((na, nb))
        node_of[key] = res
        return res

    order = tuple(order)
    mon_node = {}
    for x in mons:
        e = tuple(x[c] for c in order)
        mon_node[x] = node(order, e)
    nl = len(leaves)

    def fix(n):
        return n[1] if n[0] == "L" else nl + n[1]
    return leaves, [(fix(a), fix(b)) for a, b in muls], {x: fix(n) for x, n in mon_node.items()}


def main():
    fin, fout = sys.argv[1], sys.argv[2]
    ntries = int(sys.argv[3]) if len(sys.argv) > 3 else 200
    spaces = read_spaces(fin)
    allm = sorted(set(m for _, ms in spaces for m in ms))
    rng = random.Random(1)
    base = list(range(16))
    best, border = None, None
    for t in range(ntries):
        o = base[:]
        if t > 0:
            rng.shuffle(o)
        c = count(allm, o)
        if best is None or c < best:
            best, border = c, o
    leaves, muls, mon_node = build(allm, border)
    with open(fout, "w") as f:
        f.write("SLP {} {}\n".format(len(leaves), len(muls)))
        for c, e in leaves:
            f.write("{} {}\n".format(c, e))
        for a, b in muls:
            f.write("{} {}\n".format(a, b))
        for label, ms in spaces:
            f.write("MONMAP {} {} {}\n".format(label, len(ms), " ".join(str(mon_node[m]) for m in ms)))
    print("{} spaces, {} distinct monomials, {} leaves, {} multiplications".format(
        len(spaces), len(allm), len(leaves), len(muls)))


if __name__ == "__main__":
    main()
