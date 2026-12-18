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

Format of filename_in for rank, hecke and eigen: a sequence of spaces, each of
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
    else
    {
        flint_printf("Usage: level2.exe mult in out | rank N in out | hecke q in out | eigen q in out\n");
        return 1;
    }
    flint_cleanup();
    return (ok ? 0 : 1);
}
