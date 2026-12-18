/* Vector-valued Siegel modular forms of genus 2 and level 2 (Gamma[2]) as
linear combinations of the monomials

    Sym^j(G_i1, ..., G_ij) * theta_r1 * ... * theta_rl,      l = 2k - j,

of Clery, van der Geer and Grushevsky (arXiv:1306.6018, Section 16), where the
G_i are the gradients at z = 0 of the six odd theta functions and the theta_r
are the ten even theta constants. Forms are evaluated numerically with FLINT's
acb_theta_jet; only the first coordinate of Sym^j is used, which determines the
form.

A theta characteristic is the integer ab = 8 a1 + 4 a2 + 2 b1 + b2 in [0, 16),
as in acb_theta. A monomial is written as its vector of 16 exponents: the
exponent of an even characteristic is the power of that theta constant, the
exponent of an odd characteristic the number of times its gradient occurs.
Exponents of theta constants may be negative (forms divided by chi5).

Usage:

./level2.exe mult filename_in filename_out

    Each line of filename_in holds the 16 entries of a matrix M in Sp4(Z), row
    by row. For each M and each characteristic n, finds the characteristic m
    and the 8th root of unity zeta = exp(2 pi i e/8) such that

        theta_n(M tau) = zeta * s * theta_m(tau)               (n even),
        (C tau + D)^{-1} G_n(M tau) = zeta * s * G_m(tau)      (n odd),

    where s is the principal square root of det(C tau + D) at a fixed base
    point. Prints one line per matrix: the 16 pairs "m e". Since a monomial has
    2k factors, the branch of s cancels out of the product of the zetas, and
    f|_{j,k} M is the product of the zetas times the monomial with each
    characteristic n replaced by m. The second base point is used as a check.

./level2.exe rank N filename_in filename_out

    For each space of forms in filename_in, evaluates the forms at N base
    points and prints the indices of a maximal independent subset, chosen
    greedily in the order of the input.

./level2.exe hecke q filename_in filename_out

    For each space in filename_in, whose forms must be a basis of a space
    stable under the Hecke operators, prints the matrix of T(p) (q = p prime)
    or T_1(p^2) (q = p^2), p odd, with the normalisations of hecke.c: the row
    of index i gives T f_i in terms of the f_j. The coset representatives of
    hecke.c are multiplied on the left by elements of Sp4(Z) to make them
    congruent to 1 mod 2 (level2_coset). The rational matrix is checked at two
    more base points, so that a basis of a space which is not Hecke stable is
    detected.

./level2.exe eigen q filename_in filename_out

    As hecke, but each space consists of a single form, assumed to be an
    eigenform with rational coefficients; prints its eigenvalue only, using
    one base point.

./level2.exe evals q c0 c1 filename_in filename_out slp [filename_in2 slp2]

    For each form of each space, its values at one or two base points (env
    NPTS) and the partial sums over the cosets c0 <= c < c1 of T(p) or
    T_1(p^2) of its slash at these points, as exact balls; the sums over all
    chunks give T f at the base points, from which level2_hecke.py gets the
    Hecke eigenvalues of known eigenforms. slp is the straight-line program
    written by level2_slp.py for filename_in; a second group of spaces
    (filename_in2, slp2) may be evaluated at the precision PREC2, sharing the
    theta constants. See level2_evals below.

Format of filename_in for rank, hecke, eigen and evals: a sequence of spaces, each of
which is

    SPACE label j k nmon nforms
    nmon lines with 16 exponents each (the monomials)
    nforms lines "nterms i_1 c_1 ... i_nterms c_nterms": the form
        c_1 * monomial i_1 + ... (integer coefficients)

The environment variable PREC gives the initial precision (default 300). */

#include <gmp.h>    /* before the flint headers, for their mpz functions */
#include "fmpq.h"
#include "fmpq_mat.h"
#include "hecke.c"
#include "rational.c"
#include "gr.h"
#include "nfloat.h"     /* FLINT >= 3.1, for mode evals */

static const slong L2_ODD[6] = {5, 7, 10, 11, 13, 14};
static const slong L2_EVEN[10] = {0, 1, 2, 3, 4, 6, 8, 9, 12, 15};

static int
l2_is_odd(slong ab)
{
    return ((ab >> 3) * ((ab >> 1) & 1) + ((ab >> 2) & 1) * (ab & 1)) % 2;
}

/* ---------- Spaces of forms ---------- */

/* Monomials are evaluated as products of three parts: the gradients, the
   first five even theta constants and the last five. Distinct parts are
   evaluated once per point. */
typedef struct
{
    char label[512];
    slong j, k;
    slong nmon, nforms;
    slong* exps;      /* nmon x 16 */
    slong* nterms;
    slong** idx;
    fmpz** coef;
    slong nparts[3];
    slong* parts[3];  /* nparts[i] x (6, 5, 5) exponents */
    slong* mon_part;  /* nmon x 3 */
}
l2_space_struct;

static const slong l2_part_len[3] = {6, 5, 5};

static slong
l2_part_char(slong part, slong i)
{
    return (part == 0 ? L2_ODD[i] : L2_EVEN[5 * (part - 1) + i]);
}

static slong
l2_find_or_add(slong* list, slong* nb, const slong* e, slong len)
{
    slong i;
    for (i = 0; i < *nb; i++)
    {
        if (memcmp(list + i * len, e, len * sizeof(slong)) == 0)
        {
            return i;
        }
    }
    memcpy(list + (*nb) * len, e, len * sizeof(slong));
    (*nb)++;
    return *nb - 1;
}

static void
l2_space_split(l2_space_struct* S)
{
    slong i, part, t, e[6];
    for (part = 0; part < 3; part++)
    {
        S->parts[part] = flint_malloc(FLINT_MAX(1, S->nmon) * l2_part_len[part] * sizeof(slong));
        S->nparts[part] = 0;
    }
    S->mon_part = flint_malloc(FLINT_MAX(1, S->nmon) * 3 * sizeof(slong));
    for (i = 0; i < S->nmon; i++)
    {
        for (part = 0; part < 3; part++)
        {
            for (t = 0; t < l2_part_len[part]; t++)
            {
                e[t] = S->exps[16 * i + l2_part_char(part, t)];
            }
            S->mon_part[3 * i + part] = l2_find_or_add(S->parts[part], &S->nparts[part],
                e, l2_part_len[part]);
        }
    }
}

static int
l2_read_line(char** str, size_t* n, FILE* f)
{
    ssize_t r;
    do
    {
        r = getline(str, n, f);
        if (r < 0)
        {
            return 0;
        }
    }
    while ((*str)[0] == '\n' || (*str)[0] == '#');
    return 1;
}

static slong
l2_read_spaces(l2_space_struct** res, const char* filename)
{
    FILE* f = fopen(filename, "r");
    char* str = NULL;
    char* s;
    char* end;
    size_t n = 0;
    slong nb = 0, alloc = 0, i, t, off;
    l2_space_struct* S;

    if (f == NULL)
    {
        flint_printf("Error: could not read file %s\n", filename);
        flint_abort();
    }
    *res = NULL;
    while (l2_read_line(&str, &n, f))
    {
        if (nb == alloc)
        {
            alloc = FLINT_MAX(1, 2 * alloc);
            *res = flint_realloc(*res, alloc * sizeof(l2_space_struct));
        }
        S = (*res) + nb;
        if (sscanf(str, "SPACE %511s %ld %ld %ld %ld", S->label, &S->j, &S->k,
                &S->nmon, &S->nforms) != 5)
        {
            flint_printf("Error: expected a SPACE line, got %s\n", str);
            flint_abort();
        }
        S->exps = flint_malloc(FLINT_MAX(1, S->nmon) * 16 * sizeof(slong));
        for (i = 0; i < S->nmon; i++)
        {
            if (!l2_read_line(&str, &n, f))
            {
                flint_printf("Error: file ended in the monomials of %s\n", S->label);
                flint_abort();
            }
            s = str;
            for (t = 0; t < 16; t++)
            {
                S->exps[16 * i + t] = strtol(s, &end, 10);
                if (end == s)
                {
                    flint_printf("Error: bad monomial line in %s\n", S->label);
                    flint_abort();
                }
                s = end;
            }
        }
        S->nterms = flint_malloc(FLINT_MAX(1, S->nforms) * sizeof(slong));
        S->idx = flint_malloc(FLINT_MAX(1, S->nforms) * sizeof(slong*));
        S->coef = flint_malloc(FLINT_MAX(1, S->nforms) * sizeof(fmpz*));
        for (i = 0; i < S->nforms; i++)
        {
            if (!l2_read_line(&str, &n, f))
            {
                flint_printf("Error: file ended in the forms of %s\n", S->label);
                flint_abort();
            }
            s = str;
            S->nterms[i] = strtol(s, &end, 10);
            s = end;
            S->idx[i] = flint_malloc(FLINT_MAX(1, S->nterms[i]) * sizeof(slong));
            S->coef[i] = _fmpz_vec_init(FLINT_MAX(1, S->nterms[i]));
            for (t = 0; t < S->nterms[i]; t++)
            {
                char buf[4096];
                S->idx[i][t] = strtol(s, &end, 10);
                s = end;
                if (sscanf(s, " %4095s%ln", buf, &off) != 1
                    || fmpz_set_str(S->coef[i] + t, buf, 10) != 0)
                {
                    flint_printf("Error: bad form line in %s\n", S->label);
                    flint_abort();
                }
                s += off;
                if (S->idx[i][t] < 0 || S->idx[i][t] >= S->nmon)
                {
                    flint_printf("Error: monomial index out of range in %s\n", S->label);
                    flint_abort();
                }
            }
        }
        l2_space_split(S);
        nb++;
    }
    free(str);
    fclose(f);
    return nb;
}

static void
l2_space_clear(l2_space_struct* S)
{
    slong i;
    flint_free(S->exps);
    for (i = 0; i < S->nforms; i++)
    {
        flint_free(S->idx[i]);
        _fmpz_vec_clear(S->coef[i], FLINT_MAX(1, S->nterms[i]));
    }
    flint_free(S->nterms);
    flint_free(S->idx);
    flint_free(S->coef);
    for (i = 0; i < 3; i++)
    {
        flint_free(S->parts[i]);
    }
    flint_free(S->mon_part);
}

/* ---------- Evaluation ---------- */

/* Theta constants th[16] (zero for odd characteristics) and gradients
   grad[2 ab], grad[2 ab + 1] at tau */
static void
l2_jets(acb_ptr th, acb_ptr grad, const acb_mat_t tau, slong prec)
{
    acb_ptr z = _acb_vec_init(2);
    acb_ptr all = _acb_vec_init(16 * 3);
    slong ab;

    acb_theta_jet(all, z, 1, tau, 1, 0, 1, 0, prec);
    for (ab = 0; ab < 16; ab++)
    {
        acb_set(th + ab, all + 3 * ab);
        acb_set(grad + 2 * ab, all + 3 * ab + 1);
        acb_set(grad + 2 * ab + 1, all + 3 * ab + 2);
    }
    _acb_vec_clear(z, 2);
    _acb_vec_clear(all, 16 * 3);
}

/* Data at one point w = M tau: the 16 factors (theta constants for even
   characteristics, first coordinate of cinv * gradient for odd ones), and
   det(cinv). */
typedef struct
{
    acb_struct fac[16];
    acb_t detinv;
}
l2_point_struct;

static void
l2_point_init(l2_point_struct* P)
{
    slong i;
    for (i = 0; i < 16; i++)
    {
        acb_init(P->fac + i);
    }
    acb_init(P->detinv);
}

static void
l2_point_clear(l2_point_struct* P)
{
    slong i;
    for (i = 0; i < 16; i++)
    {
        acb_clear(P->fac + i);
    }
    acb_clear(P->detinv);
}

/* If mat is NULL, the point is tau itself. */
static void
l2_point_set(l2_point_struct* P, const fmpz_mat_t mat, const acb_mat_t tau, slong prec)
{
    acb_mat_t w, c, cinv;
    acb_ptr th = _acb_vec_init(16);
    acb_ptr grad = _acb_vec_init(32);
    acb_t t;
    slong ab;

    acb_mat_init(w, 2, 2);
    acb_mat_init(c, 2, 2);
    acb_mat_init(cinv, 2, 2);
    acb_init(t);

    if (mat == NULL)
    {
        acb_mat_set(w, tau);
        acb_mat_one(cinv);
    }
    else
    {
        acb_siegel_transform_cocycle_inv(w, c, cinv, mat, tau, prec);
    }
    acb_mat_det(P->detinv, cinv, prec);
    l2_jets(th, grad, w, prec);
    for (ab = 0; ab < 16; ab++)
    {
        if (l2_is_odd(ab))
        {
            acb_mul(P->fac + ab, acb_mat_entry(cinv, 0, 0), grad + 2 * ab, prec);
            acb_mul(t, acb_mat_entry(cinv, 0, 1), grad + 2 * ab + 1, prec);
            acb_add(P->fac + ab, P->fac + ab, t, prec);
        }
        else
        {
            acb_set(P->fac + ab, th + ab);
        }
    }

    acb_mat_clear(w);
    acb_mat_clear(c);
    acb_mat_clear(cinv);
    acb_clear(t);
    _acb_vec_clear(th, 16);
    _acb_vec_clear(grad, 32);
}

/* Values of the forms of S at the point P, without the factor det(cinv)^k.
   If scales is not NULL, also sets scales[i] to an upper bound for
   sum |c| |monomial| over the terms of form i, so that cancellation (in
   particular a form which is identically zero) can be detected. */
static void
l2_space_eval_scales(acb_ptr vals, arf_struct* scales, const l2_space_struct* S,
    const l2_point_struct* P, slong prec)
{
    acb_ptr pv[3];
    acb_ptr mon;
    acb_t t;
    slong part, i, l, e;

    acb_init(t);
    for (part = 0; part < 3; part++)
    {
        pv[part] = _acb_vec_init(FLINT_MAX(1, S->nparts[part]));
        for (i = 0; i < S->nparts[part]; i++)
        {
            acb_one(pv[part] + i);
            for (l = 0; l < l2_part_len[part]; l++)
            {
                e = S->parts[part][i * l2_part_len[part] + l];
                if (e != 0)
                {
                    /* negative exponents occur for forms divided by chi5 */
                    acb_pow_si(t, P->fac + l2_part_char(part, l), e, prec);
                    acb_mul(pv[part] + i, pv[part] + i, t, prec);
                }
            }
        }
    }
    mon = _acb_vec_init(FLINT_MAX(1, S->nmon));
    for (i = 0; i < S->nmon; i++)
    {
        acb_mul(mon + i, pv[0] + S->mon_part[3 * i], pv[1] + S->mon_part[3 * i + 1], prec);
        acb_mul(mon + i, mon + i, pv[2] + S->mon_part[3 * i + 2], prec);
    }
    for (i = 0; i < S->nforms; i++)
    {
        acb_zero(vals + i);
        for (l = 0; l < S->nterms[i]; l++)
        {
            acb_addmul_fmpz(vals + i, mon + S->idx[i][l], S->coef[i] + l, prec);
        }
        if (scales != NULL)
        {
            arf_t a, b;
            arf_init(a);
            arf_init(b);
            arf_zero(scales + i);
            for (l = 0; l < S->nterms[i]; l++)
            {
                acb_get_abs_ubound_arf(a, mon + S->idx[i][l], 53);
                arf_set_fmpz(b, S->coef[i] + l);
                arf_abs(b, b);
                arf_mul(a, a, b, 53, ARF_RND_UP);
                arf_add(scales + i, scales + i, a, 53, ARF_RND_UP);
            }
            arf_clear(a);
            arf_clear(b);
        }
    }
    for (part = 0; part < 3; part++)
    {
        _acb_vec_clear(pv[part], FLINT_MAX(1, S->nparts[part]));
    }
    _acb_vec_clear(mon, FLINT_MAX(1, S->nmon));
    acb_clear(t);
}

static void
l2_space_eval(acb_ptr vals, const l2_space_struct* S, const l2_point_struct* P, slong prec)
{
    l2_space_eval_scales(vals, NULL, S, P, prec);
}

/* ---------- Coset representatives congruent to 1 mod 2 ---------- */

static slong
l2_mod2(slong x)
{
    return ((x % 2) + 2) % 2;
}

/* Replace delta = (A B; 0 D), with A^t D = p^a, by
   alpha = diag(U, U^{-t}) (1 S; 0 1) delta, which is congruent to 1 mod 2;
   here U = A^{-1} and S = B A^t mod 2. */
static void
level2_coset(fmpz_mat_t alpha, const fmpz_mat_t delta)
{
    /* GL2(Z) lifts of the six elements of GL2(F2), and their inverses */
    static const slong lifts[6][4] = {{1,0,0,1}, {0,1,1,0}, {1,1,0,1}, {1,0,1,1}, {0,1,1,1}, {1,1,1,0}};
    static const slong linv[6][4] = {{1,0,0,1}, {0,1,1,0}, {1,-1,0,1}, {1,0,-1,1}, {-1,1,1,0}, {0,1,1,-1}};
    slong A[4], B[4], U[4] = {0}, Ui[4] = {0}, S[4], t[4], US[4];
    slong i, r, s;
    fmpz_mat_t g;

    for (r = 0; r < 2; r++)
    {
        for (s = 0; s < 2; s++)
        {
            A[2 * r + s] = fmpz_get_si(fmpz_mat_entry(delta, r, s));
            B[2 * r + s] = fmpz_get_si(fmpz_mat_entry(delta, r, s + 2));
            if (!fmpz_is_zero(fmpz_mat_entry(delta, r + 2, s)))
            {
                flint_printf("Error: (level2_coset) C is not zero\n");
                flint_abort();
            }
        }
    }
    for (i = 0; i < 6; i++)
    {
        const slong* L = lifts[i];
        t[0] = L[0] * A[0] + L[1] * A[2];
        t[1] = L[0] * A[1] + L[1] * A[3];
        t[2] = L[2] * A[0] + L[3] * A[2];
        t[3] = L[2] * A[1] + L[3] * A[3];
        if (l2_mod2(t[0]) == 1 && l2_mod2(t[3]) == 1 && l2_mod2(t[1]) == 0 && l2_mod2(t[2]) == 0)
        {
            memcpy(U, L, sizeof(U));
            memcpy(Ui, linv[i], sizeof(Ui));
            break;
        }
    }
    if (i == 6)
    {
        flint_printf("Error: (level2_coset) A is not invertible mod 2\n");
        flint_abort();
    }
    S[0] = l2_mod2(B[0] * A[0] + B[1] * A[1]);
    S[1] = l2_mod2(B[0] * A[2] + B[1] * A[3]);
    S[2] = l2_mod2(B[2] * A[0] + B[3] * A[1]);
    S[3] = l2_mod2(B[2] * A[2] + B[3] * A[3]);
    US[0] = U[0] * S[0] + U[1] * S[2];
    US[1] = U[0] * S[1] + U[1] * S[3];
    US[2] = U[2] * S[0] + U[3] * S[2];
    US[3] = U[2] * S[1] + U[3] * S[3];

    fmpz_mat_init(g, 4, 4);
    fmpz_set_si(fmpz_mat_entry(g, 0, 0), U[0]);
    fmpz_set_si(fmpz_mat_entry(g, 0, 1), U[1]);
    fmpz_set_si(fmpz_mat_entry(g, 1, 0), U[2]);
    fmpz_set_si(fmpz_mat_entry(g, 1, 1), U[3]);
    fmpz_set_si(fmpz_mat_entry(g, 0, 2), US[0]);
    fmpz_set_si(fmpz_mat_entry(g, 0, 3), US[1]);
    fmpz_set_si(fmpz_mat_entry(g, 1, 2), US[2]);
    fmpz_set_si(fmpz_mat_entry(g, 1, 3), US[3]);
    /* U^{-t} */
    fmpz_set_si(fmpz_mat_entry(g, 2, 2), Ui[0]);
    fmpz_set_si(fmpz_mat_entry(g, 2, 3), Ui[2]);
    fmpz_set_si(fmpz_mat_entry(g, 3, 2), Ui[1]);
    fmpz_set_si(fmpz_mat_entry(g, 3, 3), Ui[3]);
    fmpz_mat_mul(alpha, g, delta);
    fmpz_mat_clear(g);

    for (r = 0; r < 4; r++)
    {
        for (s = 0; s < 4; s++)
        {
            if (fmpz_fdiv_ui(fmpz_mat_entry(alpha, r, s), 2) != (ulong) (r == s))
            {
                flint_printf("Error: (level2_coset) result is not 1 mod 2\n");
                fmpz_mat_print_pretty(alpha);
                flint_abort();
            }
        }
    }
}

static void
level2_hecke_coset(fmpz_mat_t alpha, slong i, slong p, int is_T1)
{
    fmpz_mat_t delta;
    fmpz_mat_init(delta, 4, 4);
    if (is_T1)
    {
        hecke_T1_coset(delta, i, p);
    }
    else
    {
        hecke_coset(delta, i, p);
    }
    level2_coset(alpha, delta);
    fmpz_mat_clear(delta);
}

/* ---------- Mode mult ---------- */

static void
l2_base_point(acb_mat_t tau, slong i)
{
    /* two fixed points in the Siegel upper half space */
    static const double re[2][3] = {{0.1234, 0.3141, -0.2718}, {-0.3712, 0.0577, 0.4142}};
    static const double im[2][3] = {{1.1, 0.27, 1.3}, {0.93, -0.21, 1.17}};
    acb_set_d_d(acb_mat_entry(tau, 0, 0), re[i][0], im[i][0]);
    acb_set_d_d(acb_mat_entry(tau, 0, 1), re[i][1], im[i][1]);
    acb_set(acb_mat_entry(tau, 1, 0), acb_mat_entry(tau, 0, 1));
    acb_set_d_d(acb_mat_entry(tau, 1, 1), re[i][2], im[i][2]);
}

/* res[2n] = m, res[2n + 1] = e for the base point; returns 0 on failure */
static int
l2_mult_at(slong* res, const fmpz_mat_t mat, const acb_mat_t tau, slong prec)
{
    acb_mat_t w, c, cinv;
    acb_ptr th0 = _acb_vec_init(16), g0 = _acb_vec_init(32);
    acb_ptr th1 = _acb_vec_init(16), g1 = _acb_vec_init(32);
    acb_t s, r, num, den, t, z8;
    arb_t a;
    slong n, m, e, found, ok = 1;

    acb_mat_init(w, 2, 2);
    acb_mat_init(c, 2, 2);
    acb_mat_init(cinv, 2, 2);
    acb_init(s);
    acb_init(r);
    acb_init(num);
    acb_init(den);
    acb_init(t);
    acb_init(z8);
    arb_init(a);

    acb_siegel_transform_cocycle_inv(w, c, cinv, mat, tau, prec);
    acb_mat_det(s, c, prec);
    acb_sqrt(s, s, prec);
    l2_jets(th0, g0, tau, prec);
    l2_jets(th1, g1, w, prec);

    for (n = 0; n < 16 && ok; n++)
    {
        found = 0;
        for (m = 0; m < 16; m++)
        {
            if (l2_is_odd(m) != l2_is_odd(n))
            {
                continue;
            }
            if (l2_is_odd(n))
            {
                /* use both coordinates of cinv * G_n(w) = r s G_m(tau) */
                acb_mul(num, acb_mat_entry(cinv, 0, 0), g1 + 2 * n, prec);
                acb_addmul(num, acb_mat_entry(cinv, 0, 1), g1 + 2 * n + 1, prec);
                acb_mul(den, s, g0 + 2 * m, prec);
                acb_div(r, num, den, prec);
                acb_mul(num, acb_mat_entry(cinv, 1, 0), g1 + 2 * n, prec);
                acb_addmul(num, acb_mat_entry(cinv, 1, 1), g1 + 2 * n + 1, prec);
                acb_mul(den, s, g0 + 2 * m + 1, prec);
                acb_div(t, num, den, prec);
                acb_sub(t, t, r, prec);
                acb_abs(a, t, prec);
                if (!(arf_cmpabs_2exp_si(arb_midref(a), -prec / 2) < 0))
                {
                    continue;
                }
            }
            else
            {
                acb_mul(den, s, th0 + m, prec);
                acb_div(r, th1 + n, den, prec);
            }
            /* r should be an 8th root of unity */
            for (e = 0; e < 8; e++)
            {
                acb_set_si(z8, e);
                acb_div_ui(z8, z8, 4, prec);
                acb_exp_pi_i(z8, z8, prec);
                acb_sub(t, r, z8, prec);
                acb_abs(a, t, prec);
                if (arf_cmpabs_2exp_si(arb_midref(a), -prec / 2) < 0)
                {
                    if (found)
                    {
                        flint_printf("Error: (mult) two candidates for n = %wd\n", n);
                        ok = 0;
                    }
                    found = 1;
                    res[2 * n] = m;
                    res[2 * n + 1] = e;
                }
            }
        }
        if (!found)
        {
            flint_printf("Error: (mult) no candidate for n = %wd\n", n);
            ok = 0;
        }
    }

    acb_mat_clear(w);
    acb_mat_clear(c);
    acb_mat_clear(cinv);
    _acb_vec_clear(th0, 16);
    _acb_vec_clear(g0, 32);
    _acb_vec_clear(th1, 16);
    _acb_vec_clear(g1, 32);
    acb_clear(s);
    acb_clear(r);
    acb_clear(num);
    acb_clear(den);
    acb_clear(t);
    acb_clear(z8);
    arb_clear(a);
    return ok;
}

static int
level2_mult(const char* filename_in, const char* filename_out, slong prec)
{
    FILE* fin = fopen(filename_in, "r");
    FILE* fout = fopen(filename_out, "w");
    fmpz_mat_t mat;
    acb_mat_t tau0, tau1;
    slong res0[32], res1[32];
    slong n, i, nb = 0;
    char* str = NULL;
    size_t sz = 0;
    int ok = 1;

    if (fin == NULL || fout == NULL)
    {
        flint_printf("Error: could not open %s or %s\n", filename_in, filename_out);
        flint_abort();
    }
    fmpz_mat_init(mat, 4, 4);
    acb_mat_init(tau0, 2, 2);
    acb_mat_init(tau1, 2, 2);
    l2_base_point(tau0, 0);
    l2_base_point(tau1, 1);

    while (l2_read_line(&str, &sz, fin))
    {
        char* s = str;
        char* end;
        for (i = 0; i < 16; i++)
        {
            fmpz_set_si(fmpz_mat_entry(mat, i / 4, i % 4), strtol(s, &end, 10));
            s = end;
        }
        if (!l2_mult_at(res0, mat, tau0, prec) || !l2_mult_at(res1, mat, tau1, prec))
        {
            flint_printf("Error: (mult) failed for matrix number %wd\n", nb);
            ok = 0;
            break;
        }
        /* the characteristics must agree, the roots of unity up to a common sign */
        for (n = 0; n < 16; n++)
        {
            if (res0[2 * n] != res1[2 * n]
                || ((res0[2 * n + 1] - res1[2 * n + 1] - res0[1] + res1[1]) % 8 + 8) % 8 != 0)
            {
                flint_printf("Error: (mult) inconsistent at the two base points, matrix %wd\n", nb);
                ok = 0;
            }
        }
        for (n = 0; n < 16; n++)
        {
            fprintf(fout, "%ld %ld%s", res0[2 * n], res0[2 * n + 1], (n < 15 ? " " : "\n"));
        }
        nb++;
    }

    free(str);
    fclose(fin);
    fclose(fout);
    fmpz_mat_clear(mat);
    acb_mat_clear(tau0);
    acb_mat_clear(tau1);
    flint_printf("(mult) %wd matrices\n", nb);
    return ok;
}

/* ---------- Mode rank ---------- */

static void
level2_rank(slong N, const char* filename_in, const char* filename_out, slong prec)
{
    l2_space_struct* spaces;
    slong nb = l2_read_spaces(&spaces, filename_in);
    acb_mat_struct* tau = flint_malloc(N * sizeof(acb_mat_struct));
    l2_point_struct* pts = flint_malloc(N * sizeof(l2_point_struct));
    FILE* fout = fopen(filename_out, "w");
    slong i, q, r, c, cc, n, rank, br;
    acb_mat_t A;
    acb_ptr v;
    arf_struct* sc;
    arf_struct* colscale;
    acb_t f, t;
    arf_t best, cur;
    arb_t bb;
    slong* piv;

    acb_init(f);
    acb_init(t);
    arf_init(best);
    arf_init(cur);
    arb_init(bb);
    for (q = 0; q < N; q++)
    {
        acb_mat_init(&tau[q], 2, 2);
        l2_point_init(&pts[q]);
    }
    hecke_generate_base_points(tau, N, prec);
    for (q = 0; q < N; q++)
    {
        l2_point_set(&pts[q], NULL, &tau[q], prec);
    }

    for (i = 0; i < nb; i++)
    {
        n = spaces[i].nforms;
        acb_mat_init(A, N, FLINT_MAX(1, n));
        v = _acb_vec_init(FLINT_MAX(1, n));
        sc = _arf_vec_init(FLINT_MAX(1, n));
        colscale = _arf_vec_init(FLINT_MAX(1, n));
        piv = flint_malloc(FLINT_MAX(1, n) * sizeof(slong));
        for (q = 0; q < N; q++)
        {
            l2_space_eval_scales(v, sc, &spaces[i], &pts[q], prec);
            for (c = 0; c < n; c++)
            {
                acb_set(acb_mat_entry(A, q, c), v + c);
                if (arf_cmp(sc + c, colscale + c) > 0)
                {
                    arf_set(colscale + c, sc + c);
                }
            }
        }
        /* normalize each column by the size of its terms, not by its own
           size: a form which is zero up to rounding stays negligible */
        for (c = 0; c < n; c++)
        {
            arf_set(best, colscale + c);
            if (arf_is_zero(best))
            {
                continue;
            }
            arb_set_arf(bb, best);
            for (r = 0; r < N; r++)
            {
                acb_div_arb(acb_mat_entry(A, r, c), acb_mat_entry(A, r, c), bb, prec);
            }
        }
        /* greedy elimination with partial pivoting, in the order of the columns */
        rank = 0;
        for (c = 0; c < n && rank < N; c++)
        {
            br = -1;
            arf_zero(best);
            for (r = rank; r < N; r++)
            {
                acb_get_mid(t, acb_mat_entry(A, r, c));
                acb_get_abs_ubound_arf(cur, t, 53);
                if (arf_cmp(cur, best) > 0)
                {
                    arf_set(best, cur);
                    br = r;
                }
            }
            if (br < 0 || arf_cmp_2exp_si(best, -prec / 3) < 0)
            {
                continue;
            }
            acb_mat_swap_rows(A, NULL, rank, br);
            for (r = rank + 1; r < N; r++)
            {
                acb_div(f, acb_mat_entry(A, r, c), acb_mat_entry(A, rank, c), prec);
                for (cc = c; cc < n; cc++)
                {
                    acb_mul(t, f, acb_mat_entry(A, rank, cc), prec);
                    acb_sub(acb_mat_entry(A, r, cc), acb_mat_entry(A, r, cc), t, prec);
                }
            }
            piv[rank++] = c;
        }
        fprintf(fout, "%s %ld", spaces[i].label, rank);
        for (c = 0; c < rank; c++)
        {
            fprintf(fout, " %ld", piv[c]);
        }
        fprintf(fout, "\n");
        if (rank == N)
        {
            flint_printf("Warning: rank reached the number of points %wd in %s\n", N, spaces[i].label);
        }
        acb_mat_clear(A);
        _acb_vec_clear(v, FLINT_MAX(1, n));
        _arf_vec_clear(sc, FLINT_MAX(1, n));
        _arf_vec_clear(colscale, FLINT_MAX(1, n));
        flint_free(piv);
    }

    fclose(fout);
    for (q = 0; q < N; q++)
    {
        acb_mat_clear(&tau[q]);
        l2_point_clear(&pts[q]);
    }
    flint_free(tau);
    flint_free(pts);
    for (i = 0; i < nb; i++)
    {
        l2_space_clear(&spaces[i]);
    }
    flint_free(spaces);
    acb_clear(f);
    acb_clear(t);
    arf_clear(best);
    arf_clear(cur);
    arb_clear(bb);
}

/* ---------- Mode hecke ---------- */

/* Adds the slash of all forms by the coset alpha at the points to img[s]
   (d x npts) */
static void
l2_add_coset(acb_mat_struct* img, const l2_space_struct* spaces, slong nb,
    const fmpz_mat_t alpha, const acb_mat_struct* tau, slong npts, slong prec)
{
    l2_point_struct P;
    acb_t detk;
    acb_ptr v;
    slong q, s, l, maxd = 1;

    for (s = 0; s < nb; s++)
    {
        maxd = FLINT_MAX(maxd, spaces[s].nforms);
    }
    l2_point_init(&P);
    acb_init(detk);
    v = _acb_vec_init(maxd);
    for (q = 0; q < npts; q++)
    {
        l2_point_set(&P, alpha, &tau[q], prec);
        for (s = 0; s < nb; s++)
        {
            if (q >= spaces[s].nforms + 2)
            {
                continue;
            }
            l2_space_eval(v, &spaces[s], &P, prec);
            acb_pow_si(detk, P.detinv, spaces[s].k, prec);
            for (l = 0; l < spaces[s].nforms; l++)
            {
                acb_addmul(acb_mat_entry(&img[s], l, q), v + l, detk, prec);
            }
        }
    }
    l2_point_clear(&P);
    acb_clear(detk);
    _acb_vec_clear(v, maxd);
}

/* Returns 1 on success, 0 if more precision is needed, -1 if the check at
   the extra points failed although the matrix was recognised. */
static int
level2_hecke_attempt(fmpq_mat_struct* mats, const l2_space_struct* spaces, slong nb,
    slong p, int is_T1, slong prec)
{
    slong maxd = 0, npts, nbcos, s, q, i, l, d;
    acb_mat_struct* tau;
    acb_mat_struct* img;
    acb_mat_struct* src;
    l2_point_struct P;
    acb_ptr v;
    acb_mat_t S, T, X, Y;
    acb_t f;
    fmpz_mat_t alpha;
    arb_t err, nrm;
    int res = 1;

    for (s = 0; s < nb; s++)
    {
        maxd = FLINT_MAX(maxd, spaces[s].nforms);
    }
    npts = maxd + 2;
    nbcos = (is_T1 ? hecke_nb_T1(p) : hecke_nb(p));
    flint_printf("(hecke) attempt at precision %wd, %wd points, %wd cosets\n", prec, npts, nbcos);

    tau = flint_malloc(npts * sizeof(acb_mat_struct));
    for (q = 0; q < npts; q++)
    {
        acb_mat_init(&tau[q], 2, 2);
    }
    hecke_generate_base_points(tau, npts, prec);
    img = flint_malloc(nb * sizeof(acb_mat_struct));
    src = flint_malloc(nb * sizeof(acb_mat_struct));
    for (s = 0; s < nb; s++)
    {
        acb_mat_init(&img[s], spaces[s].nforms, spaces[s].nforms + 2);
        acb_mat_init(&src[s], spaces[s].nforms, spaces[s].nforms + 2);
    }
    l2_point_init(&P);
    v = _acb_vec_init(maxd + 1);
    acb_init(f);
    fmpz_mat_init(alpha, 4, 4);
    arb_init(err);
    arb_init(nrm);

    for (q = 0; q < npts; q++)
    {
        l2_point_set(&P, NULL, &tau[q], prec);
        for (s = 0; s < nb; s++)
        {
            if (q >= spaces[s].nforms + 2)
            {
                continue;
            }
            l2_space_eval(v, &spaces[s], &P, prec);
            for (l = 0; l < spaces[s].nforms; l++)
            {
                acb_set(acb_mat_entry(&src[s], l, q), v + l);
            }
        }
    }
    for (i = 0; i < nbcos; i++)
    {
        if (i % 500 == 0)
        {
            flint_printf("(hecke) coset %wd/%wd\n", i, nbcos);
        }
        level2_hecke_coset(alpha, i, p, is_T1);
        l2_add_coset(img, spaces, nb, alpha, tau, npts, prec);
    }

    for (s = 0; s < nb && res == 1; s++)
    {
        d = spaces[s].nforms;
        if (d == 0)
        {
            continue;
        }
        acb_mat_init(S, d, d);
        acb_mat_init(T, d, d);
        acb_mat_init(X, d, 2);
        acb_mat_init(Y, d, 2);
        for (i = 0; i < d; i++)
        {
            for (l = 0; l < d; l++)
            {
                acb_set(acb_mat_entry(S, i, l), acb_mat_entry(&src[s], i, l));
                acb_set(acb_mat_entry(T, i, l), acb_mat_entry(&img[s], i, l));
            }
            for (l = 0; l < 2; l++)
            {
                acb_set(acb_mat_entry(Y, i, l), acb_mat_entry(&img[s], i, d + l));
            }
        }
        hecke_rescale(f, spaces[s].k, spaces[s].j, p, is_T1, prec);
        acb_mat_scalar_mul_acb(T, T, f, prec);
        acb_mat_scalar_mul_acb(Y, Y, f, prec);
        if (!acb_mat_inv(S, S, prec))
        {
            flint_printf("(hecke) source matrix of %s not invertible at precision %wd\n",
                spaces[s].label, prec);
            res = 0;
        }
        else
        {
            acb_mat_mul(T, T, S, prec);
            for (i = 0; (i < d) && res; i++)
            {
                for (l = 0; (l < d) && res; l++)
                {
                    res = acb_get_approx_fmpq(fmpq_mat_entry(&mats[s], i, l),
                        acb_mat_entry(T, i, l), prec);
                }
            }
            if (res)
            {
                /* check at the two extra points: Y = M * (values at extra points) */
                for (i = 0; i < d; i++)
                {
                    for (l = 0; l < 2; l++)
                    {
                        acb_set(acb_mat_entry(X, i, l), acb_mat_entry(&src[s], i, d + l));
                    }
                }
                {
                    acb_mat_t Mc, Z;
                    acb_mat_init(Mc, d, d);
                    acb_mat_init(Z, d, 2);
                    for (i = 0; i < d; i++)
                    {
                        for (l = 0; l < d; l++)
                        {
                            acb_set_fmpq(acb_mat_entry(Mc, i, l), fmpq_mat_entry(&mats[s], i, l), prec);
                        }
                    }
                    acb_mat_mul(Z, Mc, X, prec);
                    acb_mat_sub(Z, Z, Y, prec);
                    arb_zero(err);
                    arb_zero(nrm);
                    for (i = 0; i < d; i++)
                    {
                        for (l = 0; l < 2; l++)
                        {
                            arb_t a;
                            arb_init(a);
                            acb_abs(a, acb_mat_entry(Z, i, l), prec);
                            arb_max(err, err, a, prec);
                            acb_abs(a, acb_mat_entry(Y, i, l), prec);
                            arb_max(nrm, nrm, a, prec);
                            arb_clear(a);
                        }
                    }
                    arb_div(err, err, nrm, prec);
                    flint_printf("(hecke) %s: relative error at the extra points ", spaces[s].label);
                    arf_printd(arb_midref(err), 5);
                    flint_printf("\n");
                    if (!(arf_cmpabs_2exp_si(arb_midref(err), -prec / 8) < 0))
                    {
                        flint_printf("Error: (hecke) %s is not Hecke stable or precision too low\n",
                            spaces[s].label);
                        res = -1;
                    }
                    acb_mat_clear(Mc);
                    acb_mat_clear(Z);
                }
            }
            else
            {
                flint_printf("(hecke) could not recognise the matrix of %s at precision %wd\n",
                    spaces[s].label, prec);
            }
        }
        acb_mat_clear(S);
        acb_mat_clear(T);
        acb_mat_clear(X);
        acb_mat_clear(Y);
    }

    for (q = 0; q < npts; q++)
    {
        acb_mat_clear(&tau[q]);
    }
    flint_free(tau);
    for (s = 0; s < nb; s++)
    {
        acb_mat_clear(&img[s]);
        acb_mat_clear(&src[s]);
    }
    flint_free(img);
    flint_free(src);
    l2_point_clear(&P);
    _acb_vec_clear(v, maxd + 1);
    acb_clear(f);
    fmpz_mat_clear(alpha);
    arb_clear(err);
    arb_clear(nrm);
    return res;
}

static int
level2_hecke(slong qq, const char* filename_in, const char* filename_out, slong prec)
{
    l2_space_struct* spaces;
    slong nb = l2_read_spaces(&spaces, filename_in);
    fmpq_mat_struct* mats = flint_malloc(FLINT_MAX(1, nb) * sizeof(fmpq_mat_struct));
    slong p, s;
    int is_T1, res = 0;
    FILE* fout;

    get_p_from_q(&p, &is_T1, qq);
    if (p == 2)
    {
        flint_printf("Error: p must be odd\n");
        flint_abort();
    }
    for (s = 0; s < nb; s++)
    {
        fmpq_mat_init(&mats[s], spaces[s].nforms, spaces[s].nforms);
    }
    while (res == 0)
    {
        res = level2_hecke_attempt(mats, spaces, nb, p, is_T1, prec);
        prec *= 2;
        if (prec > 20000 && res == 0)
        {
            flint_printf("Error: (hecke) giving up at precision %wd\n", prec);
            res = -1;
        }
    }
    if (res == 1)
    {
        fout = fopen(filename_out, "w");
        for (s = 0; s < nb; s++)
        {
            fprintf(fout, "%s\n", spaces[s].label);
            fmpq_mat_fprint_pretty(fout, &mats[s]);
            fprintf(fout, "\n\n");
        }
        fclose(fout);
    }
    for (s = 0; s < nb; s++)
    {
        fmpq_mat_clear(&mats[s]);
        l2_space_clear(&spaces[s]);
    }
    flint_free(mats);
    flint_free(spaces);
    return res == 1;
}

/* ---------- Mode eigen ---------- */

static int
level2_eigen(slong qq, const char* filename_in, const char* filename_out, slong prec)
{
    l2_space_struct* spaces;
    slong nb = l2_read_spaces(&spaces, filename_in);
    slong p, s, i, nbcos;
    int is_T1, done = 0;
    acb_mat_t tau;
    acb_ptr src, img, v;
    l2_point_struct P;
    fmpz_mat_t alpha;
    acb_t f, detk;
    fmpq_t* res;
    FILE* fout;

    get_p_from_q(&p, &is_T1, qq);
    nbcos = (is_T1 ? hecke_nb_T1(p) : hecke_nb(p));
    acb_mat_init(tau, 2, 2);
    src = _acb_vec_init(FLINT_MAX(1, nb));
    img = _acb_vec_init(FLINT_MAX(1, nb));
    v = _acb_vec_init(1);
    l2_point_init(&P);
    fmpz_mat_init(alpha, 4, 4);
    acb_init(f);
    acb_init(detk);
    res = flint_malloc(FLINT_MAX(1, nb) * sizeof(fmpq_t));
    for (s = 0; s < nb; s++)
    {
        fmpq_init(res[s]);
        if (spaces[s].nforms != 1)
        {
            flint_printf("Error: (eigen) space %s must have exactly one form\n", spaces[s].label);
            flint_abort();
        }
    }

    while (!done)
    {
        flint_printf("(eigen) attempt at precision %wd\n", prec);
        hecke_generate_base_points(tau, 1, prec);
        l2_point_set(&P, NULL, tau, prec);
        for (s = 0; s < nb; s++)
        {
            l2_space_eval(src + s, &spaces[s], &P, prec);
            acb_zero(img + s);
        }
        for (i = 0; i < nbcos; i++)
        {
            level2_hecke_coset(alpha, i, p, is_T1);
            l2_point_set(&P, alpha, tau, prec);
            for (s = 0; s < nb; s++)
            {
                l2_space_eval(v, &spaces[s], &P, prec);
                acb_pow_si(detk, P.detinv, spaces[s].k, prec);
                acb_addmul(img + s, v, detk, prec);
            }
        }
        done = 1;
        for (s = 0; s < nb && done; s++)
        {
            hecke_rescale(f, spaces[s].k, spaces[s].j, p, is_T1, prec);
            acb_mul(img + s, img + s, f, prec);
            acb_div(img + s, img + s, src + s, prec);
            done = acb_get_approx_fmpq(res[s], img + s, prec);
        }
        prec *= 2;
    }
    fout = fopen(filename_out, "w");
    for (s = 0; s < nb; s++)
    {
        fprintf(fout, "%s ", spaces[s].label);
        fmpq_fprint(fout, res[s]);
        fprintf(fout, "\n");
        fmpq_clear(res[s]);
        l2_space_clear(&spaces[s]);
    }
    fclose(fout);
    flint_free(res);
    flint_free(spaces);
    acb_mat_clear(tau);
    _acb_vec_clear(src, FLINT_MAX(1, nb));
    _acb_vec_clear(img, FLINT_MAX(1, nb));
    _acb_vec_clear(v, 1);
    l2_point_clear(&P);
    fmpz_mat_clear(alpha);
    acb_clear(f);
    acb_clear(detk);
    return 1;
}

/* ---------- Mode evals ---------- */

/* Powers of the 16 factors at a point, shared by all spaces: for each
   characteristic c, pw[c][e - emin[c]] = fac[c]^e for emin[c] <= e <= emax[c]. */
typedef struct
{
    slong emin[16], emax[16];
    acb_ptr pw[16];
}
l2_powers_struct;

static void
l2_powers_init(l2_powers_struct* T, const l2_space_struct* spaces, slong nb)
{
    slong c, s, i, e;
    for (c = 0; c < 16; c++)
    {
        T->emin[c] = 0;
        T->emax[c] = 0;
    }
    for (s = 0; s < nb; s++)
    {
        for (i = 0; i < spaces[s].nmon; i++)
        {
            for (c = 0; c < 16; c++)
            {
                e = spaces[s].exps[16 * i + c];
                T->emin[c] = FLINT_MIN(T->emin[c], e);
                T->emax[c] = FLINT_MAX(T->emax[c], e);
            }
        }
    }
    for (c = 0; c < 16; c++)
    {
        T->pw[c] = _acb_vec_init(T->emax[c] - T->emin[c] + 1);
    }
}

static void
l2_powers_clear(l2_powers_struct* T)
{
    slong c;
    for (c = 0; c < 16; c++)
    {
        _acb_vec_clear(T->pw[c], T->emax[c] - T->emin[c] + 1);
    }
}

static void
l2_powers_set(l2_powers_struct* T, const l2_point_struct* P, slong prec)
{
    slong c, e;
    acb_t inv;
    acb_init(inv);
    for (c = 0; c < 16; c++)
    {
        acb_ptr z = T->pw[c] - T->emin[c];   /* z[e] = fac^e */
        acb_one(z);
        for (e = 1; e <= T->emax[c]; e++)
        {
            acb_mul(z + e, z + e - 1, P->fac + c, prec);
        }
        if (T->emin[c] < 0)
        {
            acb_inv(inv, P->fac + c, prec);
            for (e = -1; e >= T->emin[c]; e--)
            {
                acb_mul(z + e, z + e + 1, inv, prec);
            }
        }
    }
    acb_clear(inv);
}


/* Straight-line program of level2_slp.py: all monomials of all spaces */
typedef struct
{
    slong nleaves, nmul;
    slong* leaf;      /* nleaves x 2: characteristic, exponent */
    slong* mul;       /* nmul x 2 */
    slong** monmap;   /* per space: node of each monomial */
    acb_ptr node;     /* nleaves + nmul values (leaves are copies) */
}
l2_slp_struct;

static void
l2_slp_read(l2_slp_struct* L, const char* filename, const l2_space_struct* spaces, slong nb)
{
    FILE* f = fopen(filename, "r");
    char label[512];
    slong i, s, n;

    if (f == NULL || fscanf(f, " SLP %ld %ld", &L->nleaves, &L->nmul) != 2)
    {
        flint_printf("Error: could not read the SLP file %s\n", filename);
        flint_abort();
    }
    L->leaf = flint_malloc(FLINT_MAX(1, 2 * L->nleaves) * sizeof(slong));
    L->mul = flint_malloc(FLINT_MAX(1, 2 * L->nmul) * sizeof(slong));
    for (i = 0; i < 2 * L->nleaves; i++)
    {
        if (fscanf(f, " %ld", &L->leaf[i]) != 1)
        {
            flint_printf("Error: bad SLP leaves\n");
            flint_abort();
        }
    }
    for (i = 0; i < 2 * L->nmul; i++)
    {
        if (fscanf(f, " %ld", &L->mul[i]) != 1
            || L->mul[i] < 0 || L->mul[i] >= L->nleaves + i / 2)
        {
            flint_printf("Error: bad SLP multiplications\n");
            flint_abort();
        }
    }
    L->monmap = flint_malloc(FLINT_MAX(1, nb) * sizeof(slong*));
    for (s = 0; s < nb; s++)
    {
        if (fscanf(f, " MONMAP %511s %ld", label, &n) != 2
            || strcmp(label, spaces[s].label) != 0 || n != spaces[s].nmon)
        {
            flint_printf("Error: SLP file does not match the space %s\n", spaces[s].label);
            flint_abort();
        }
        L->monmap[s] = flint_malloc(FLINT_MAX(1, n) * sizeof(slong));
        for (i = 0; i < n; i++)
        {
            if (fscanf(f, " %ld", &L->monmap[s][i]) != 1
                || L->monmap[s][i] < 0 || L->monmap[s][i] >= L->nleaves + L->nmul)
            {
                flint_printf("Error: bad MONMAP line for %s\n", spaces[s].label);
                flint_abort();
            }
        }
    }
    fclose(f);
    L->node = _acb_vec_init(L->nleaves + L->nmul);
}

static void
l2_slp_clear(l2_slp_struct* L, slong nb)
{
    slong s;
    flint_free(L->leaf);
    flint_free(L->mul);
    for (s = 0; s < nb; s++)
    {
        flint_free(L->monmap[s]);
    }
    flint_free(L->monmap);
    _acb_vec_clear(L->node, L->nleaves + L->nmul);
}

/* Checks that the SLP computes the monomials of the spaces: by recomputing
   the exponent vector of every node. */
static void
l2_slp_check(const l2_slp_struct* L, const l2_space_struct* spaces, slong nb)
{
    slong n = L->nleaves + L->nmul, i, c, s;
    slong* e = flint_calloc(16 * FLINT_MAX(1, n), sizeof(slong));
    for (i = 0; i < L->nleaves; i++)
    {
        e[16 * i + L->leaf[2 * i]] = L->leaf[2 * i + 1];
    }
    for (i = 0; i < L->nmul; i++)
    {
        for (c = 0; c < 16; c++)
        {
            e[16 * (L->nleaves + i) + c] = e[16 * L->mul[2 * i] + c] + e[16 * L->mul[2 * i + 1] + c];
        }
    }
    for (s = 0; s < nb; s++)
    {
        for (i = 0; i < spaces[s].nmon; i++)
        {
            if (memcmp(e + 16 * L->monmap[s][i], spaces[s].exps + 16 * i, 16 * sizeof(slong)) != 0)
            {
                flint_printf("Error: SLP gives a wrong monomial %wd of %s\n", i, spaces[s].label);
                flint_abort();
            }
        }
    }
    flint_free(e);
}

static void
l2_slp_eval(l2_slp_struct* L, const l2_powers_struct* T, slong prec)
{
    slong i, c, e;
    for (i = 0; i < L->nleaves; i++)
    {
        c = L->leaf[2 * i];
        e = L->leaf[2 * i + 1];
        acb_set(L->node + i, T->pw[c] + (e - T->emin[c]));
    }
    for (i = 0; i < L->nmul; i++)
    {
        acb_mul(L->node + L->nleaves + i, L->node + L->mul[2 * i], L->node + L->mul[2 * i + 1], prec);
    }
}

static void
l2_space_eval_slp(acb_ptr vals, const l2_space_struct* S, const l2_slp_struct* L, slong s,
    slong prec)
{
    slong i, l;
    for (i = 0; i < S->nforms; i++)
    {
        acb_zero(vals + i);
        for (l = 0; l < S->nterms[i]; l++)
        {
            acb_addmul_fmpz(vals + i, L->node + L->monmap[s][S->idx[i][l]], S->coef[i] + l, prec);
        }
    }
}


/* The same straight-line program in fixed-precision floating point
   (nfloat_complex, FLINT >= 3.1), about three times faster than acb at 256
   bits, with a rigorous error bound computed alongside in double precision,
   under the assumption that each nfloat multiplication or addition has a
   relative error at most 8u, u = 2^-prec (nfloat is documented to be
   accurate to a few ulp).

   For each node, lg is an upper bound for log2 |node| (from upper bounds
   U = |mid| + rad of the leaves) and e a relative error bound with respect
   to that magnitude: a leaf z of the table of powers (an acb ball) has
   e = rad / U + 2u (at most 1 + 2u, also when the ball contains zero), and
   a product has e = e_a + e_b + e_a e_b + 8u. A form sum_t c_t m_t,
   evaluated by _nfloat_complex_vec_dot, gets the radius
       n * max_t |c_t| 2^lg_t (e_t + (n + 4) 8u),     n = number of terms,
   times 4 for the approximations of log2. */
typedef struct
{
    gr_ctx_t ctx;
    slong sz;
    gr_ptr node;       /* nleaves + nmul nfloat_complex */
    double* lg;        /* log2 of an upper bound for |node| */
    double* e;         /* relative error bound w.r.t. 2^lg */
    gr_ptr* coef;      /* per space: the coefficients of all its forms */
    double** flgc;     /* per space: log2 |c| of all terms */
    gr_ptr terms;      /* scratch: values of the terms of one form */
    slong maxterms;
}
l2_nslp_struct;

static void
l2_nslp_init(l2_nslp_struct* N, const l2_slp_struct* L, const l2_space_struct* spaces,
    slong nb, slong prec)
{
    slong n = L->nleaves + L->nmul, i, s, l, t;
    nfloat_complex_ctx_init(N->ctx, prec, 0);
    N->sz = N->ctx->sizeof_elem;
    N->node = gr_heap_init_vec(n, N->ctx);
    N->lg = flint_malloc(FLINT_MAX(1, n) * sizeof(double));
    N->e = flint_malloc(FLINT_MAX(1, n) * sizeof(double));
    N->coef = flint_malloc(FLINT_MAX(1, nb) * sizeof(gr_ptr));
    N->flgc = flint_malloc(FLINT_MAX(1, nb) * sizeof(double*));
    N->maxterms = 1;
    for (s = 0; s < nb; s++)
    {
        const l2_space_struct* S = &spaces[s];
        slong tot = 0;
        for (i = 0; i < S->nforms; i++)
        {
            tot += S->nterms[i];
            N->maxterms = FLINT_MAX(N->maxterms, S->nterms[i]);
        }
        N->coef[s] = gr_heap_init_vec(FLINT_MAX(1, tot), N->ctx);
        N->flgc[s] = flint_malloc(FLINT_MAX(1, tot) * sizeof(double));
        t = 0;
        for (i = 0; i < S->nforms; i++)
        {
            for (l = 0; l < S->nterms[i]; l++, t++)
            {
                if (nfloat_complex_set_fmpz(GR_ENTRY(N->coef[s], t, N->sz), S->coef[i] + l, N->ctx)
                    != GR_SUCCESS)
                {
                    flint_printf("Error: (nslp) coefficient\n");
                    flint_abort();
                }
                N->flgc[s][t] = log2(fabs(fmpz_get_d(S->coef[i] + l))) + 1e-9;
            }
        }
    }
    N->terms = gr_heap_init_vec(N->maxterms, N->ctx);
}

static void
l2_nslp_clear(l2_nslp_struct* N, const l2_slp_struct* L, const l2_space_struct* spaces, slong nb)
{
    slong s, i, tot;
    gr_heap_clear_vec(N->node, L->nleaves + L->nmul, N->ctx);
    gr_heap_clear_vec(N->terms, N->maxterms, N->ctx);
    for (s = 0; s < nb; s++)
    {
        tot = 0;
        for (i = 0; i < spaces[s].nforms; i++)
        {
            tot += spaces[s].nterms[i];
        }
        gr_heap_clear_vec(N->coef[s], FLINT_MAX(1, tot), N->ctx);
        flint_free(N->flgc[s]);
    }
    flint_free(N->coef);
    flint_free(N->flgc);
    flint_free(N->lg);
    flint_free(N->e);
    gr_ctx_clear(N->ctx);
}

/* Evaluates the program at the point of the table T. Returns 0 if a leaf is
   not finite or out of the range of nfloat (then use acb at a higher
   precision), 1 otherwise. */
static int
l2_nslp_eval(l2_nslp_struct* N, const l2_slp_struct* L, const l2_powers_struct* T, slong prec)
{
    slong i, c, e;
    double u = ldexp(1.0, -prec), lu, lr;
    int ok = 1;
    mag_t mm, rr;
    mag_init(mm);
    mag_init(rr);
    for (i = 0; i < L->nleaves && ok; i++)
    {
        acb_srcptr z;
        c = L->leaf[2 * i];
        e = L->leaf[2 * i + 1];
        z = T->pw[c] + (e - T->emin[c]);
        if (!acb_is_finite(z)
            || nfloat_complex_set_acb(GR_ENTRY(N->node, i, N->sz), z, N->ctx) != GR_SUCCESS)
        {
            ok = 0;
            break;
        }
        acb_get_mag(mm, z);                    /* upper bound U for |z| */
        mag_hypot(rr, arb_radref(acb_realref(z)), arb_radref(acb_imagref(z)));
        if (mag_is_zero(mm))
        {
            /* z is exactly zero */
            N->lg[i] = -1e300;
            N->e[i] = 0;
            continue;
        }
        lu = mag_get_d_log2_approx(mm);
        N->lg[i] = lu + 1;
        if (mag_is_zero(rr))
        {
            N->e[i] = 2 * u;
        }
        else
        {
            lr = mag_get_d_log2_approx(rr);
            N->e[i] = FLINT_MIN(1.0, exp2(lr - lu + 1)) + 2 * u;
        }
    }
    for (i = 0; i < L->nmul && ok; i++)
    {
        slong a = L->mul[2 * i], b = L->mul[2 * i + 1];
        nfloat_complex_mul(GR_ENTRY(N->node, L->nleaves + i, N->sz),
            GR_ENTRY(N->node, a, N->sz), GR_ENTRY(N->node, b, N->sz), N->ctx);
        N->lg[L->nleaves + i] = N->lg[a] + N->lg[b] + 1e-9;
        N->e[L->nleaves + i] = N->e[a] + N->e[b] + N->e[a] * N->e[b] + 8 * u;
    }
    mag_clear(mm);
    mag_clear(rr);
    return ok;
}

static void
l2_space_eval_nslp(acb_ptr vals, const l2_space_struct* S, const l2_slp_struct* L,
    l2_nslp_struct* N, slong s, slong prec)
{
    slong i, l, t = 0, nd, n;
    double lmax, x, u = ldexp(1.0, -prec);
    gr_ptr res = gr_heap_init(N->ctx);
    mag_t rad;
    mag_init(rad);
    for (i = 0; i < S->nforms; i++)
    {
        n = S->nterms[i];
        lmax = -1e300;
        for (l = 0; l < n; l++)
        {
            nd = L->monmap[s][S->idx[i][l]];
            nfloat_complex_set(GR_ENTRY(N->terms, l, N->sz), GR_ENTRY(N->node, nd, N->sz), N->ctx);
            if (N->lg[nd] > -1e299)
            {
                x = N->lg[nd] + N->flgc[s][t + l] + log2(N->e[nd] + (n + 4) * 8 * u);
                lmax = FLINT_MAX(lmax, x);
            }
        }
        _nfloat_complex_vec_dot(res, NULL, 0, N->terms, GR_ENTRY(N->coef[s], t, N->sz), n, N->ctx);
        t += n;
        nfloat_complex_get_acb(vals + i, res, N->ctx);
        if (lmax > -1e299)
        {
            mag_set_d(rad, exp2(lmax + log2((double) n) + 2));
            acb_add_error_mag(vals + i, rad);
        }
    }
    gr_heap_clear(res, N->ctx);
    mag_clear(rad);
}

/* Prints the ball x exactly as four integers "m e rm re": the midpoint is
   m * 2^e and the radius is at most rm * 2^re. */
static void
l2_fprint_arb(FILE* f, const arb_t x)
{
    fmpz_t m, e;
    arf_t r;
    fmpz_init(m);
    fmpz_init(e);
    arf_init(r);
    arf_get_fmpz_2exp(m, e, arb_midref(x));
    fmpz_fprint(f, m);
    fprintf(f, " ");
    fmpz_fprint(f, e);
    fprintf(f, " ");
    arf_set_mag(r, arb_radref(x));
    arf_get_fmpz_2exp(m, e, r);
    fmpz_fprint(f, m);
    fprintf(f, " ");
    fmpz_fprint(f, e);
    fmpz_clear(m);
    fmpz_clear(e);
    arf_clear(r);
}

/* A group of spaces evaluated at a common working precision */
typedef struct
{
    l2_space_struct* spaces;
    slong nb, prec, maxd;
    l2_slp_struct L;
    l2_nslp_struct NS;
    acb_ptr* src;
    acb_ptr* img;
    acb_ptr* con;
    arf_struct* scale[2];
}
l2_group_struct;

static void
l2_group_init(l2_group_struct* G, const char* fin, const char* slp, slong prec, int use_nfloat)
{
    slong s;
    G->nb = l2_read_spaces(&G->spaces, fin);
    G->prec = prec;
    G->maxd = 1;
    l2_slp_read(&G->L, slp, G->spaces, G->nb);
    l2_slp_check(&G->L, G->spaces, G->nb);
    if (use_nfloat)
    {
        l2_nslp_init(&G->NS, &G->L, G->spaces, G->nb, prec);
    }
    G->src = flint_malloc(FLINT_MAX(1, G->nb) * sizeof(acb_ptr));
    G->img = flint_malloc(FLINT_MAX(1, G->nb) * sizeof(acb_ptr));
    G->con = flint_malloc(FLINT_MAX(1, G->nb) * sizeof(acb_ptr));
    for (s = 0; s < G->nb; s++)
    {
        G->maxd = FLINT_MAX(G->maxd, G->spaces[s].nforms);
        G->src[s] = _acb_vec_init(2 * FLINT_MAX(1, G->spaces[s].nforms));
        G->img[s] = _acb_vec_init(2 * FLINT_MAX(1, G->spaces[s].nforms));
        G->con[s] = _acb_vec_init(FLINT_MAX(1, G->spaces[s].nforms));
    }
    G->scale[0] = _arf_vec_init(FLINT_MAX(1, G->nb));
    G->scale[1] = _arf_vec_init(FLINT_MAX(1, G->nb));
}

static void
l2_group_clear(l2_group_struct* G, int use_nfloat)
{
    slong s;
    if (use_nfloat)
    {
        l2_nslp_clear(&G->NS, &G->L, G->spaces, G->nb);
    }
    l2_slp_clear(&G->L, G->nb);
    for (s = 0; s < G->nb; s++)
    {
        _acb_vec_clear(G->src[s], 2 * FLINT_MAX(1, G->spaces[s].nforms));
        _acb_vec_clear(G->img[s], 2 * FLINT_MAX(1, G->spaces[s].nforms));
        _acb_vec_clear(G->con[s], FLINT_MAX(1, G->spaces[s].nforms));
        l2_space_clear(&G->spaces[s]);
    }
    _arf_vec_clear(G->scale[0], FLINT_MAX(1, G->nb));
    _arf_vec_clear(G->scale[1], FLINT_MAX(1, G->nb));
    flint_free(G->src);
    flint_free(G->img);
    flint_free(G->con);
    flint_free(G->spaces);
}

/* For each space, each form f_i and each of the first npts (1 or 2, env
   NPTS, default 2) base points tau of l2_base_point: f_i(tau) and the
   partial sum over the cosets alpha of number c0 <= c < c1 of T(p) (q = p)
   or T_1(p^2) (q = p^2) of det(C tau + D)^(-k) f_i(alpha tau) (first
   coordinate of Sym^j), without the factor p^(2k+j-3) (resp. p^(4k+2j-6))
   of hecke_rescale. The partial sums of all chunks of cosets add up to the
   value of T f_i at tau, up to that factor.

   The spaces come in one or two groups: (in, slp) at the precision PREC,
   and optionally (in2, slp2) at the precision PREC2 (default PREC), which
   share the theta constants (computed at the larger precision). The
   monomials are evaluated with the straight-line programs of level2_slp.py,
   in nfloat at the precision of the group when possible, otherwise in acb.
   The contribution of a coset at a point is accepted if, for every space s
   of a group of precision P, its radius is at most 2^(-(P - tol)) times the
   largest |f_i(tau)| of s (tol: env L2_TOL, default 64); otherwise
   (typically for cosets where alpha tau has a large imaginary part, so that
   some theta constants are tiny and the forms P / chi5 are 0 / 0 at the
   working precision) that coset is redone in acb at doubled precision, up
   to 2^15 bits. The number of such cosets and the largest precision used
   are printed.

   Output: a header line "EVALS q c0 c1 prec npts [prec2]", then per form and
   point a line "label i point re(f) im(f) re(Tf) im(Tf)", each part a ball
   printed by l2_fprint_arb, then "END". The file is written under a
   temporary name and renamed, so that an existing output file is
   complete. */
static int
level2_evals(slong qq, slong c0, slong c1, const char* fin1, const char* slp1,
    const char* fin2, const char* slp2, const char* filename_out, slong prec, slong prec2)
{
    l2_group_struct G[2];
    slong ng = (fin2 != NULL ? 2 : 1), g;
    slong p, s, i, l, q, nbcos, maxd = 1, npts = 2, tol = 64, cur, maxprec, base, nretry = 0;
    int is_T1, ok;
    acb_mat_t tau[2];
    acb_ptr v;
    l2_point_struct P;
    fmpz_mat_t alpha;
    acb_t detk;
    mag_t m;
    arf_t r;
    FILE* fout;
    char tmpname[4096];
    l2_powers_struct T;
    l2_space_struct* all;
    int use_nfloat = (getenv("L2_ACB_SLP") == NULL);

    if (getenv("NPTS") != NULL)
    {
        npts = FLINT_MIN(2, FLINT_MAX(1, strtol(getenv("NPTS"), NULL, 10)));
    }
    if (getenv("L2_TOL") != NULL)
    {
        tol = strtol(getenv("L2_TOL"), NULL, 10);
    }
    get_p_from_q(&p, &is_T1, qq);
    if (p == 2)
    {
        flint_printf("Error: p must be odd\n");
        flint_abort();
    }
    nbcos = (is_T1 ? hecke_nb_T1(p) : hecke_nb(p));
    c1 = FLINT_MIN(c1, nbcos);
    c0 = FLINT_MAX(c0, 0);
    l2_group_init(&G[0], fin1, slp1, prec, use_nfloat);
    if (ng == 2)
    {
        l2_group_init(&G[1], fin2, slp2, prec2, use_nfloat);
    }
    base = FLINT_MAX(prec, ng == 2 ? prec2 : 0);
    maxprec = base;
    /* table of powers for all spaces */
    all = flint_malloc((G[0].nb + (ng == 2 ? G[1].nb : 0) + 1) * sizeof(l2_space_struct));
    memcpy(all, G[0].spaces, G[0].nb * sizeof(l2_space_struct));
    if (ng == 2)
    {
        memcpy(all + G[0].nb, G[1].spaces, G[1].nb * sizeof(l2_space_struct));
    }
    l2_powers_init(&T, all, G[0].nb + (ng == 2 ? G[1].nb : 0));
    flint_free(all);
    for (g = 0; g < ng; g++)
    {
        maxd = FLINT_MAX(maxd, G[g].maxd);
    }
    v = _acb_vec_init(maxd);
    l2_point_init(&P);
    fmpz_mat_init(alpha, 4, 4);
    acb_init(detk);
    mag_init(m);
    arf_init(r);

    /* values at the base points, in acb at the base precision;
       scale[q][s] = 2^(-(prec_group - tol)) max_i |f_i(tau_q)| */
    for (q = 0; q < 2; q++)
    {
        acb_mat_init(tau[q], 2, 2);
        l2_base_point(tau[q], q);
    }
    for (q = 0; q < npts; q++)
    {
        l2_point_set(&P, NULL, tau[q], base);
        l2_powers_set(&T, &P, base);
        for (g = 0; g < ng; g++)
        {
            l2_slp_eval(&G[g].L, &T, base);
            for (s = 0; s < G[g].nb; s++)
            {
                l2_space_eval_slp(v, &G[g].spaces[s], &G[g].L, s, base);
                arf_zero(G[g].scale[q] + s);
                for (l = 0; l < G[g].spaces[s].nforms; l++)
                {
                    acb_set(G[g].src[s] + 2 * l + q, v + l);
                    acb_get_mag_lower(m, v + l);
                    arf_set_mag(r, m);
                    arf_max(G[g].scale[q] + s, G[g].scale[q] + s, r);
                }
                arf_mul_2exp_si(G[g].scale[q] + s, G[g].scale[q] + s, -(G[g].prec - tol));
            }
        }
    }

    for (i = c0; i < c1; i++)
    {
        level2_hecke_coset(alpha, i, p, is_T1);
        for (q = 0; q < npts; q++)
        {
            for (cur = base; ; cur *= 2)
            {
                if (cur > 32768)
                {
                    flint_printf("Error: (evals) coset %wd at point %wd needs more than %wd bits\n",
                        i, q, cur / 2);
                    flint_abort();
                }
                l2_point_set(&P, alpha, tau[q], cur);
                l2_powers_set(&T, &P, cur);
                ok = 1;
                for (g = 0; g < ng && ok; g++)
                {
                    int nf = (cur == base && use_nfloat ? l2_nslp_eval(&G[g].NS, &G[g].L, &T, G[g].prec) : 0);
                    slong wp = (nf ? G[g].prec : cur);
                    if (!nf)
                    {
                        l2_slp_eval(&G[g].L, &T, cur);
                    }
                    for (s = 0; s < G[g].nb; s++)
                    {
                        if (nf)
                            l2_space_eval_nslp(v, &G[g].spaces[s], &G[g].L, &G[g].NS, s, G[g].prec);
                        else
                            l2_space_eval_slp(v, &G[g].spaces[s], &G[g].L, s, cur);
                        acb_pow_si(detk, P.detinv, G[g].spaces[s].k, cur);
                        for (l = 0; l < G[g].spaces[s].nforms; l++)
                        {
                            acb_mul(G[g].con[s] + l, v + l, detk, wp);
                            if (!acb_is_finite(G[g].con[s] + l))
                            {
                                ok = 0;
                                continue;
                            }
                            mag_hypot(m, arb_radref(acb_realref(G[g].con[s] + l)),
                                arb_radref(acb_imagref(G[g].con[s] + l)));
                            arf_set_mag(r, m);
                            if (arf_cmp(r, G[g].scale[q] + s) > 0)
                            {
                                ok = 0;
                            }
                        }
                    }
                }
                if (ok)
                {
                    break;
                }
                if (cur == base)
                {
                    nretry++;
                }
            }
            maxprec = FLINT_MAX(maxprec, cur);
            for (g = 0; g < ng; g++)
            {
                for (s = 0; s < G[g].nb; s++)
                {
                    for (l = 0; l < G[g].spaces[s].nforms; l++)
                    {
                        acb_add(G[g].img[s] + 2 * l + q, G[g].img[s] + 2 * l + q, G[g].con[s] + l, base);
                    }
                }
            }
        }
    }
    flint_printf("(evals) q = %wd, cosets %wd to %wd: %wd evaluations redone at higher precision, up to %wd bits\n",
        qq, c0, c1, nretry, maxprec);

    flint_sprintf(tmpname, "%s.tmp", filename_out);
    fout = fopen(tmpname, "w");
    if (fout == NULL)
    {
        flint_printf("Error: could not write %s\n", tmpname);
        flint_abort();
    }
    if (ng == 2)
        fprintf(fout, "EVALS %ld %ld %ld %ld %ld %ld\n", qq, c0, c1, prec, npts, prec2);
    else
        fprintf(fout, "EVALS %ld %ld %ld %ld %ld\n", qq, c0, c1, prec, npts);
    for (g = 0; g < ng; g++)
    {
        for (s = 0; s < G[g].nb; s++)
        {
            for (l = 0; l < G[g].spaces[s].nforms; l++)
            {
                for (q = 0; q < npts; q++)
                {
                    fprintf(fout, "%s %ld %ld ", G[g].spaces[s].label, l, q);
                    l2_fprint_arb(fout, acb_realref(G[g].src[s] + 2 * l + q));
                    fprintf(fout, " ");
                    l2_fprint_arb(fout, acb_imagref(G[g].src[s] + 2 * l + q));
                    fprintf(fout, " ");
                    l2_fprint_arb(fout, acb_realref(G[g].img[s] + 2 * l + q));
                    fprintf(fout, " ");
                    l2_fprint_arb(fout, acb_imagref(G[g].img[s] + 2 * l + q));
                    fprintf(fout, "\n");
                }
            }
        }
    }
    fprintf(fout, "END\n");
    fclose(fout);
    if (rename(tmpname, filename_out) != 0)
    {
        flint_printf("Error: could not rename %s\n", tmpname);
        flint_abort();
    }

    for (g = 0; g < ng; g++)
    {
        l2_group_clear(&G[g], use_nfloat);
    }
    l2_powers_clear(&T);
    _acb_vec_clear(v, maxd);
    l2_point_clear(&P);
    fmpz_mat_clear(alpha);
    acb_clear(detk);
    mag_clear(m);
    arf_clear(r);
    acb_mat_clear(tau[0]);
    acb_mat_clear(tau[1]);
    return 1;
}

/* ---------- Main ---------- */

int main(int argc, const char* argv[])
{
    slong prec = 300;
    int ok = 1;

    if (getenv("PREC") != NULL)
    {
        prec = strtol(getenv("PREC"), NULL, 10);
    }
    if (argc == 4 && strcmp(argv[1], "mult") == 0)
    {
        ok = level2_mult(argv[2], argv[3], FLINT_MAX(prec, 200));
    }
    else if (argc == 5 && strcmp(argv[1], "rank") == 0)
    {
        level2_rank(strtol(argv[2], NULL, 10), argv[3], argv[4], prec);
    }
    else if (argc == 5 && strcmp(argv[1], "hecke") == 0)
    {
        ok = level2_hecke(strtol(argv[2], NULL, 10), argv[3], argv[4], prec);
    }
    else if (argc == 5 && strcmp(argv[1], "eigen") == 0)
    {
        ok = level2_eigen(strtol(argv[2], NULL, 10), argv[3], argv[4], prec);
    }
    else if ((argc == 8 || argc == 10) && strcmp(argv[1], "evals") == 0)
    {
        slong prec2 = (getenv("PREC2") != NULL ? strtol(getenv("PREC2"), NULL, 10) : prec);
        ok = level2_evals(strtol(argv[2], NULL, 10), strtol(argv[3], NULL, 10),
            strtol(argv[4], NULL, 10), argv[5], argv[7], (argc == 10 ? argv[8] : NULL),
            (argc == 10 ? argv[9] : NULL), argv[6], prec, prec2);
    }
    else
    {
        flint_printf("Usage: level2.exe mult in out | rank N in out | hecke q in out | eigen q in out"
            " | evals q c0 c1 in out slp [in2 slp2]\n");
        return 1;
    }
    flint_cleanup();
    return (ok ? 0 : 1);
}
