# Hecke eigenvalues of Siegel cusp forms on Gamma[2]

`J_K.json` holds, for the space S_{j,k}(Gamma[2]) of vector-valued Siegel cusp
forms of degree 2 and weight Sym^j ⊗ det^k, and for each S6 = Sp(4,F_2)
irreducible representation s[lam] other than the trivial s[6], the Hecke
eigenforms of the multiplicity space of s[lam], up to Galois conjugacy, with
exact eigenvalues. They are written by `scripts/level2_hecke.py`, from the
eigenforms and Hecke matrices of `data/level2` and the numerical values of
`level2.exe evals` (see "Method").

## Normalisation

* `w = 2k + j - 3` (the motivic weight).
* T(p), p odd prime: the operator of `hecke.c`, with the coset
  representatives made congruent to 1 mod 2, i.e.
  T(p) f = p^(2k+j-3) * sum_alpha f|_{j,k} alpha over the p^3+p^2+p+1 cosets
  alpha of Gamma[2] diag(1,1,p,p) Gamma[2], where
  f|_{j,k} alpha (tau) = det(C tau + D)^(-k) Sym^j(C tau + D)^(-1) f(alpha tau)
  (alpha has similitude factor p). With this normalisation the eigenvalues
  are algebraic integers and satisfy |lambda_p| <= 4 p^(w/2) for non-lifts
  (Ramanujan, proved by Weissauer).
* T_1(p^2), p odd prime: the operator of the double coset of
  diag(1, p, p^2, p) of `hecke.c`, normalised by p^(4k+2j-6) = p^(2w), with
  the same correction mod 2.
* T(p^2) = T_0(p^2) + T_1(p^2) + T_2(p^2), where T_2(p^2) acts as the scalar
  p^(w-3); from T(p)^2 = T_0(p^2) + (p+1) T_1(p^2) + (p^2+1)(p+1) T_2(p^2):

      lambda(p^2) = lambda_p^2 - p lambda_1(p^2) - (p^w + p^(w-1) + p^(w-2)).

* Spinor Euler factor and the Compositio traces. The Frobenius polynomial at
  p of an eigenform is

      X^4 - a1 X^3 + a2 X^2 - a3 X + a4,
      a1 = lambda_p, a2 = p lambda_1(p^2) + p^w + p^(w-2)
                        (= lambda_p^2 - lambda(p^2) - p^(w-1)),
      a3 = p^w lambda_p, a4 = p^(2w),

  and the trace of Frobenius at q = p^e (what smf.compositio.nl lists per
  piece, summed over the eigenforms of the piece and over Galois conjugates)
  is the power sum s_e of its roots. In particular

      t(p)   = lambda_p,
      t(p^2) = lambda_p^2 - 2 p lambda_1(p^2) - 2 (p^w + p^(w-2)),

  the relation already used for q = 9 in milestone 1; t(p^3), t(p^4) follow
  from Newton's identities. The Compositio polynomials (p = 3, 5, 7) are the
  products of these Frobenius polynomials over the eigenforms (norms to Q).

## Schema

    {
      "j": J, "k": K, "w": 2K+J-3,
      "pieces": {
        "<lam, e.g. 3,2,1>": {
          "lambda": "3,2,1",
          "irrep_dim": dim s[lam],
          "m": dimension of the multiplicity space (= number of eigenforms
               counted with their Galois conjugates),
          "m_lift_compositio", "m_nonlift_compositio": Compositio's counts,
          "lift_motive_compositio": Compositio's motive of the lifts, or null,
          "compositio_traces_count": "non-lifts" or "all": whether the
               Compositio traces of this piece are those of the non-lifts only
               (decided at p <= 13),
          "orbits": [
            {
              "index": 0, 1, ...,
              "degree": [K:Q],
              "field": coefficients (constant term first, as strings) of the
                       defining polynomial of the Hecke field K; the
                       eigenvalues are given in the power basis 1, a, a^2, ...
                       of a root a of this polynomial,
              "field_reduction": "rational", "polredabs", or
                       "polredbest (polredabs failed)",
              "is_lift": true for Saito-Kurokawa / Yoshida type lifts,
              "lift": description of the classical newforms of the lift,
              "lmfdb_multiplicity": dim s[lam] (the eigenform occurs with
                       this multiplicity in S_{j,k}(Gamma[2])),
              "eigenvalues": {"p": [c_0, ..., c_{d-1}]} for odd primes
                       p < 200, lambda_p = sum c_i a^i, c_i rational strings,
              "eigenvalues_T1": {"p^2": [...]} for p = 3, 5, 7, 11, 13:
                       eigenvalue of T_1(p^2),
              "eigenvalues_Tp2": {"p^2": [...]}: eigenvalue of T(p^2),
              "sources": {"q": [...]}: where each value comes from and how it
                       was checked (see below),
              "ramanujan_max_ratio": max over p and embeddings of
                       |lambda_p| / (4 p^(w/2)),
              "notes": [...]
            }, ...
          ],
          "verification": [{"q", "ours", "compositio", "ok", "sum_over",
                            "note"}] for every q < 200 listed by Compositio,
          "compositio_polynomials": [{"p", "ok", "convention"}],
          "numerical_recognition": {"q": [message per orbit]}
        }
      }
    }

Sources of a value:
* `milestone-1 exact matrix`: from the exact Hecke matrices of `data/level2`
  (p <= 13 and T_1(9));
* `numerical (n points)`: recognised from the values of T f / f at n base
  points in all complex embeddings, computed in ball arithmetic (theta
  constants in acb, the monomials in nfloat with a rigorous error bound
  under the stated nfloat accuracy assumption); the integral-basis
  coordinates must be the unique integers in their balls and the result
  must lie in all balls;
* `Compositio trace`: for a rational non-lift eigenform alone among the
  non-lifts of its piece, lambda_p is the Compositio trace (minus the lifts
  where the traces count them); the comparison with that same trace in
  `verification` is then marked `taken_from_compositio` and is no check;
* `lift motive`: lambda_p = a_p(g) + p^a + p^(a-1) (Saito-Kurokawa type) or
  a_p(g1) + p^b a_p(g2) (Yoshida type) from Sage's newforms g, g1, g2, matched
  to the eigenform by its exact eigenvalues at p <= 13;
* `checked numerically (low precision, ...)`: a value from one of the last
  two sources lies in the numerical ball of a 128-bit computation (relative
  radius < 1e-3);
* `consistent with the numerical ball (wide ...)` (lifts) and
  `consistent with the numerical ball, which excludes every truncation or sign
  alternative` (Compositio traces): the 128-bit ball contains the value but is
  wider than 1e-3 relative (the nfloat error bound is pessimistic at large p;
  the midpoints agree with the values to 13 digits or more). For a Compositio
  trace the ball must in addition exclude the value with the sign flipped and
  with any leading digit d or d0 prepended;
* a Compositio trace for which no numerical value was computed is not used
  (see "Status").
* `Compositio trace with the leading digit restored ...`: see "Compositio
  data defects".

## Status

Every orbit (lifts included) of the 27 spaces of milestone 1 has lambda_p for all odd
p < 200 and lambda_1(p^2), lambda(p^2) for p = 3, 5, 7, 11, 13, and
|lambda_p| <= 0.77 * 4 p^(w/2) for every non-lift in all embeddings.
Of the 4929 Compositio traces for q < 200, 4852 agree with ours and the other
77 are defects of the Compositio data (see below). Not all 4852 agreements are
independent checks: for 294 of them, in (0,13), (0,15), (0,17), (4,5), (6,5)
and (8,5), our trace is (partly) built from a value read off that same
Compositio trace (source `Compositio trace`, see above), so it agrees by
construction. Such entries of `verification` carry `"taken_from_compositio":
true`. The values behind them are checked only against the 128-bit numerical
balls, as described under their sources.

For (0,17), s[2,2,1,1] (Hecke field of degree 6) the values for
89 <= p < 200 come from a separate 320-bit run of that piece (at 256 bits
the integral-basis coordinates were not determined; at 320 bits the largest
coordinate radius is 1.1e-7, at p = 199).
For (8,5), s[3,3] the value at p = 199 comes from a separate 256-bit run of
that piece (the 128-bit ball was too wide).

Further spaces, inside the completeness box (2k+j-3)(j+1) <= 67: (0,14),
(2,10), (2,11). Same content and checks as above (Compositio: 367/371,
416/424 and 472/477 checks agree, of which 28, 15 and 0 are taken from the
site and not independently checked; the others are defects of the Compositio
data of the kind described below; non-lift Ramanujan ratios <= 0.75). Their
milestone-1 data (bases and exact matrices for p <= 13) was computed with
`level2_run.py` of the branch `level2`; (0,14) is reached as P / chi5 and
needs the scalar-weight Eisenstein removal of `Level2.RemoveEisenstein`
(Siegel Eisenstein series). Multiplicities: sum of m * dim s[lam] over the
pieces here is 204, 204 and 216; with s[6] (m = 1 for (0,14), 0 otherwise)
this is the dimension 205, 204, 216 of S_{j,k}(Gamma[2]).

Likewise (0,16), (0,18), (0,19), (0,20), the remaining scalar weights of the
box (Compositio: 420/424, 416/424, 417/424 and 470/477 checks agree, of
which 60, 33, 99 and 34 are taken from the site and not independently
checked; the others are values that lost their first character; non-lift Ramanujan
ratios <= 0.83). Sum of m * dim s[lam] over the pieces here: 318, 467, 295,
653; with s[6] (m = 2, 2, 0, 3) the dimensions 320, 469, 295, 656. The
pieces needing recognition were computed at 448 bits (Hecke fields up to
degree 8). In (0,20), s[4,2] two non-lift eigenforms share all eigenvalues
(a rational eigensystem of multiplicity 2): they are two orbits, one per
basis vector of the eigenspace, with equal eigenvalues at every p < 200.

## Method

For each eigenform orbit, the eigenvector v over K comes from the exact
milestone-1 matrices (row i of M gives T f_i in the basis f_j of
`data/level2/basis_J_K.in`; f = sum v_i f_i with v M = lambda v). For every
q, `level2.exe evals` computes f_i(tau) and (T f_i)(tau) at fixed base points
tau; lambda^sigma = sum sigma(v_i) (T f_i)(tau) / sum sigma(v_i) f_i(tau) in
every embedding sigma, and lambda is recognised in K. One base point is used
for p >= 41 and two for p <= 37 and T_1(p^2).

For 6_6, s[2,2,2] the matrices of `data/level2/6_6.json` are those of the
basis forms scaled by (1, 1/5): `RemoveEisenstein` in `Level2.py` normalises
the forms of the cusp part to primitive integral combinations but computes
the matrices with the unnormalised rows. Traces and eigenvalues are
unaffected; the eigenvectors are not. `level2_hecke.py` determines such a
diagonal scaling from the numerical values of T(3) and corrects the
matrices (it found no other piece affected).

## Compositio data defects

Some values of smf.compositio.nl have lost their first character (a leading
digit or the minus sign; also the leading `x` of some polynomials), e.g. for
(8,5), s[4,1,1] the trace at q = 25 is given as 0377314900 where the
eigenvalues give 60377314900, and the trace at q = 23 of (0,10), s[3,2,1] as
91255528880 for 491255528880. All such mismatches are listed in the
`verification` entries with a note, and in the report of `level2_hecke.py`.
When a value for p >= 41 is taken from a Compositio trace, it is checked
against the 128-bit numerical value, and a truncated trace (at a prime q
only) is completed by the only leading digit (or sign) that fits the
numerical ball. If the ball is wider than 1e-3 relative, the completion is
made only when the Compositio value itself lies outside the ball and exactly
one completion lies in it; if the Compositio value lies in such a wide ball
the value is undetermined and not used (this does not occur in the 34
spaces). Over the 27 spaces there are 77 such (piece, q) defects in the traces
(the minus sign or a leading digit lost) and 5 polynomials without their
leading `x`; no other disagreement with Compositio was found.
