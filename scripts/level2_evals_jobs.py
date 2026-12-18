"""
Job list for "level2.exe evals": one line per chunk of cosets, to be run in
parallel, e.g.

    python3 level2_evals_jobs.py --exe ./level2.exe --out OUTDIR --prec 256 \
        --npts 1 --chunk 100000 --in need.in --slp need.slp \
        [--in2 rest.in --slp2 rest.slp --prec2 128] 41-199 > jobs.sh
    xargs -P 64 -L 1 -a jobs.sh nice -n 10 sh -c

Each line runs one chunk, unless its output file already exists and is
complete (ends with END), so that the list can be rerun after an
interruption. q: odd primes in a range "a-b", or a comma-separated list of
primes and squares of primes (T_1(p^2)).
"""

import argparse

from sympy import isprime, primerange


def ncosets(q):
    if isprime(q):
        return 1 + q + q**2 + q**3
    p = int(round(q ** 0.5))
    assert p * p == q and isprime(p)
    return p + p**2 + p**3 + p**4


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--prec", type=int, default=256)
    ap.add_argument("--npts", type=int, default=1)
    ap.add_argument("--chunk", type=int, default=100000)
    ap.add_argument("--in", dest="fin", required=True)
    ap.add_argument("--slp", required=True)
    ap.add_argument("--in2")
    ap.add_argument("--slp2")
    ap.add_argument("--prec2", type=int)
    ap.add_argument("qs")
    a = ap.parse_args()
    if "-" in a.qs:
        lo, hi = [int(x) for x in a.qs.split("-")]
        qs = sorted(primerange(max(3, lo), hi + 1), reverse=True)
    else:
        qs = [int(x) for x in a.qs.split(",")]
    env = "NPTS={} PREC={}".format(a.npts, a.prec)
    extra = ""
    if a.in2:
        env += " PREC2={}".format(a.prec2 or a.prec)
        extra = " {} {}".format(a.in2, a.slp2)
    for q in qs:
        n = ncosets(q)
        for c0 in range(0, n, a.chunk):
            c1 = min(n, c0 + a.chunk)
            out = "{}/q{}_{}_{}.txt".format(a.out, q, c0, c1)
            print("'grep -qs ^END$ {o} || {env} {exe} evals {q} {c0} {c1} {fin} {o} {slp}{extra} > {o}.log 2>&1'".format(
                o=out, env=env, exe=a.exe, q=q, c0=c0, c1=c1, fin=a.fin, slp=a.slp, extra=extra))


if __name__ == "__main__":
    main()
