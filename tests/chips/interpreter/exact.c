/* The eleven layers of the machine in exact arithmetic.
 *
 * Every number is m * 2^e with integers m, e (m odd, or 0).  Sums and products are exact.  The operations of the layer that are not
 * sums or products are taken in their ideal form, and the program stops with an error as soon as a value leaves the range in which
 * the ideal form is the correctly rounded result:
 *
 *   norm of the residual stream   x / rms(x) = x * 2^-37 when the 62 constant columns hold 2^40 and the squares of all other columns
 *                                 together stay below 2^56 (then every order of adding the squares gives 62 * 2^80);
 *   sums (linear maps, conv)      exact in 32-bit floating point in any order: the sum of the absolute values is at most 2^24 times
 *                                 the common power of two of the terms; and the result is a bfloat16 number;
 *   silu(x)                       max(x, 0) for x = 0, x >= 18 or x <= -104;
 *   sigmoid(x)                    1 for x >= 18, 0 for x <= -104;
 *   exp(-softplus(x))             1 for x <= -104, 1/2 for x = 0, 0 for x >= 104;
 *   a write to a state row        the key is one-hot (a power of two >= 8), so the row becomes the new value; the difference to the
 *                                 old value has at most 24 bits;
 *   a read                        the query has one or two equal entries; the constant columns 0 and 1 of the row(s) hold the same
 *                                 power of two R, the squares of the other columns stay below 2^-25 R^2; with one entry the data are
 *                                 powers of two, with two entries they have at most 8 bits: the result is data * 8 / R;
 *   a sum that is not exact       allowed only in front of silu when it is at most -104 for every order of adding (closed gate);
 *   an open gate, or the sum of   its correctly rounded value is found (the same for every order of adding, ties to even) and the
 *   the units of one column, that rounded computation is followed to the residual stream: there the exact and the rounded computation
 *   is not a bfloat16 number      must agree in every column (the errors cancel exactly), otherwise the program stops.
 *
 * Below the range (an addition for conversations, where a mark is halved at every token of a long text): a number smaller than 2^-126 in size has fewer digits in the 16-bit format, or none.
 * ex_low chooses what becomes of such a result in the attention part: 0 stop with an error, 1 the nearest multiple of 2^-133, ties to even, as the standard IEEE 754 asks, 2 zero, 3 and 4 the
 * number 2^-126 or -2^-126, the largest of this size, whatever the sign.  n_low counts the results that were changed, low_col says in which columns of the residual stream they arrived.
 */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { NL = 11, H = 3968, OFF = 2560, NB = 62, NK = 16, NV = 32, D = 128, NU = 9216, NCH = 2 * NK * D + NV * D, MAXROW = 4096 };
enum { E_NONE, E_CONST, E_NORM, E_SUM, E_REP, E_SILU, E_SIGMOID, E_DECAY, E_KEY, E_QUERY, E_WRITE, E_READ, E_ADD, E_ROW, E_ROUND, E_CANCEL };

typedef struct { int32_t m, e; } num;
typedef struct { int16_t m, e; } snum;              /* the same with small fields: bfloat16 numbers only */
typedef struct { uint16_t c; int16_t m, e; } ent;    /* one non-zero weight: column, value */
typedef struct { int32_t *ptr; ent *w; } csr;
typedef struct {
    csr qkv, z, a, b, out, gate, up, down;
    const int32_t *convm, *conve;      /* NCH x 4, the last one is lag 0 */
    const int32_t *dtm, *dte;          /* dt_bias */
    const uint8_t *vh_live, *unit;     /* value heads and units with a way from input to output */
    int nchan;
    int32_t *chan;                     /* the channels (query, key, value) with a projection row */
} layer;

typedef struct {
    int64_t n_open[NL][NU];            /* positions with an open gate */
    int64_t n_write[NL][NV], n_read[NL][NV], n_empty[NL][NV], n_half[NL][NV], n_clear[NL][NV];
    int64_t n_col[NL][NV][D];          /* positions where a value column gave a non-zero output */
    int64_t n_q[NL][NK][D], n_k[NL][NK][D];  /* positions where a query / key entry was hot */
    int64_t n_wide[NL][8];             /* sums settled by the closed-gate rule, by kind */
    int64_t n_twohot[NL];
    int64_t n_rounded[NL][NU];         /* open gates whose exact value is not a bfloat16 number */
    int64_t n_bent[NL][H];             /* columns whose update in the feed-forward part went through a rounding that cancels */
    double min_open, max_closed;       /* the smallest open and the largest closed non-zero silu input */
    int64_t max_abs[NL][8];            /* largest (sum of absolute values) / (common power of two) of an exact sum, by kind; the limit is 2^24 */
    double max_square;                 /* largest bound of the squares outside the constant columns, as a share of 2^56 */
    double max_data;                   /* largest share of data squares in a read, relative to 2^-25 R^2 */
} stats;

typedef struct {
    layer L[NL];
    num *S;                            /* NL x NV x D x D: the recurrent states */
    int rows[NL][NV];                  /* rows from this one on are empty */
    num *hist;                         /* NL x 3 x NCH: the last three projections, newest first */
    stats *st;
    int code, el, ekind, eidx, epos;   /* the first error */
    num eval;
    int64_t n_pos;
    int shared;                        /* the weights belong to another machine */
    double *best;                      /* for the search for inputs only: the largest gate of every unit so far, NL x NU, */
    int64_t *who, cand;                /* the candidate that gave it, the candidate at work */
    int low;                           /* what becomes of numbers below the range */
    int64_t n_low;
    uint8_t low_col[H];
    num *dump;                         /* the residual stream after the attention part of layer dump_l at each position */
    int dump_l, dump_n;
} machine;

enum { K_QKV, K_CONV, K_Z, K_AB, K_OUT, K_GATE, K_UP, K_DOWN };

/* ---- exact wide sums (only when the terms span too many powers of two for 64 bits) */
typedef struct { uint64_t w[12]; } wide;           /* two's complement, bit 0 is 2^-320 */
static void w_add(wide *x, int64_t v, int e)
{
    int s = e + 320, i = s >> 6, r = s & 63;
    __int128 t = (__int128)v * ((__int128)1 << r); /* |v| < 2^40, r < 64: fits */
    uint64_t part[2] = {(uint64_t)t, (uint64_t)(t >> 64)};
    uint64_t ext = v < 0 ? ~(uint64_t)0 : 0;
    unsigned __int128 c = 0;
    if (s < 0 || i > 9) abort();
    for (int k = i; k < 12; k++) {
        c += (unsigned __int128)x->w[k] + (k - i < 2 ? part[k - i] : ext);
        x->w[k] = (uint64_t)c;
        c >>= 64;
    }
}
static int w_sign(const wide *x)
{
    if (x->w[11] >> 63) return -1;
    for (int k = 0; k < 12; k++) if (x->w[k]) return 1;
    return 0;
}

static inline int64_t shl(int64_t v, int n) { return v * ((int64_t)1 << n); }
static inline num canon(int64_t s, int e)
{
    num y = {0, 0};
    if (s) { int t = __builtin_ctzll((uint64_t)s); y.m = (int32_t)(s >> t); y.e = e + t; }
    return y;
}
static inline int bitlen(int32_t m) { return m ? 32 - __builtin_clz((uint32_t)(m < 0 ? -m : m)) : 0; }
static inline int is_bf16(num y) { return !y.m || (y.m < 256 && y.m > -256 && y.e >= -133 && y.e + bitlen(y.m) <= 128); }
static inline int is_low(num y) { return y.m && y.e + bitlen(y.m) <= -126; }          /* smaller than 2^-126, and not 0 */
/* a number below the range as a 16-bit result */
static num low16(machine *M, num y)
{
    num z = {0, 0};
    M->n_low++;
    if (M->low == 2) return z;
    if (M->low >= 3) { z.m = M->low == 3 ? 1 : -1; z.e = -126; return z; }
    int s = -133 - y.e;
    if (s <= 0) return y;
    if (s > 30) return z;
    int32_t a = y.m < 0 ? -y.m : y.m, q = a >> s, rest = a & (int32_t)(((int64_t)1 << s) - 1), half = (int32_t)((int64_t)1 << (s - 1));
    if (rest > half || (rest == half && (q & 1))) q++;
    if (!q) return z;
    int t = __builtin_ctz((uint32_t)q);
    z.m = (y.m < 0 ? -q : q) >> t;
    z.e = -133 + t;
    return z;
}
static inline int cmp_int(num y, int v)             /* sign of y - v, v a small integer */
{
    if (y.m == 0) return v < 0 ? 1 : v > 0 ? -1 : 0;
    if (y.e >= 31) return y.m > 0 ? 1 : -1;
    if (y.e >= 0) { int64_t t = shl(y.m, y.e) - v; return t > 0 ? 1 : t < 0 ? -1 : 0; }
    if (y.e < -30) { if (v) return v > 0 ? -1 : 1; return y.m > 0 ? 1 : -1; }   /* |y| < 2^25 * 2^-30 < 1 */
    int64_t t = y.m - shl(v, -y.e);
    return t > 0 ? 1 : t < 0 ? -1 : 0;
}
static double pow2[1025];                             /* 2^-512 to 2^512, for the statistics only */
static double dbl(num y) { return y.e < -512 || y.e > 512 ? (y.m < 0 ? -1e300 : 1e300) : (double)y.m * pow2[y.e + 512]; }

/* The sum of n products p[i] * 2^e[i] (each |p| < 2^17, odd).  0: exact in any order (y is the sum); 1: at most -104 in any order;
 * 2: neither. */
static int sum_terms(int n, const int32_t *p, const int32_t *e, num *y, int64_t *most)
{
    int lo = INT_MAX, hi = INT_MIN;
    y->m = y->e = 0;
    if (!n) return 0;
    for (int i = 0; i < n; i++) { if (e[i] < lo) lo = e[i]; if (e[i] > hi) hi = e[i]; }
    if (hi - lo <= 24) {
        int64_t s = 0, a = 0;
        for (int i = 0; i < n; i++) { int64_t t = shl(p[i], e[i] - lo); s += t; a += t < 0 ? -t : t; }
        if (a <= (1 << 24)) {
            if (a > *most) *most = a;
            *y = canon(s, lo);
            return 0;
        }
    }
    /* the error of n additions in 32-bit floating point is below n * 2^-23 * (sum of absolute values) for any order; the absolute
     * values together must stay below 2^127, so that nothing overflows */
    wide w, a;
    memset(&w, 0, sizeof w);
    memset(&a, 0, sizeof a);
    w_add(&w, 104, 0);
    w_add(&a, -1, 127);
    for (int i = 0; i < n; i++) {
        int64_t t = p[i] < 0 ? -(int64_t)p[i] : p[i];
        w_add(&w, p[i], e[i]);
        w_add(&w, t * n, e[i] - 23);
        w_add(&a, t, e[i]);
    }
    return w_sign(&w) <= 0 && w_sign(&a) < 0 ? 1 : 2;
}

static void w_neg(wide *x)
{
    unsigned __int128 c = 1;
    for (int k = 0; k < 12; k++) { c += (uint64_t)~x->w[k]; x->w[k] = (uint64_t)c; c >>= 64; }
}
static inline int w_bit(const wide *x, int i) { return (int)(x->w[i >> 6] >> (i & 63) & 1); }

/* The nearest number with at most `bits` significant bits, ties to even (8 bits: bfloat16, 24 bits: 32-bit floating point). */
static num w_round(wide x, int bits)
{
    int neg = w_sign(&x) < 0, top = 767;
    num r = {0, 0};
    if (neg) w_neg(&x);
    else if (!w_sign(&x)) return r;
    while (!w_bit(&x, top)) top--;
    int lo = top - bits + 1;                         /* the lowest bit that is kept */
    if (lo < 0) lo = 0;
    int64_t m = 0;
    for (int i = top; i >= lo; i--) m = m << 1 | w_bit(&x, i);
    if (lo > 0 && w_bit(&x, lo - 1)) {
        int rest = 0;
        for (int i = lo - 2; i >= 0 && !rest; i--) rest = w_bit(&x, i);
        if (rest || (m & 1)) m++;
    }
    return canon(neg ? -m : m, lo - 320);
}
static inline int same(num a, num b) { return a.m == b.m && a.e == b.e; }

/* The bfloat16 number that a linear map returns for a sum that is not itself a bfloat16 number, and the exact sum.  exact_sum: the
 * additions are exact in any order.  Returns 0 when the result depends on the order of adding. */
static int round_sum(int n, const int32_t *p, const int32_t *e, int exact_sum, num *r, wide *s)
{
    memset(s, 0, sizeof *s);
    for (int i = 0; i < n; i++) w_add(s, p[i], e[i]);
    wide a = *s, b = *s;
    if (!exact_sum) for (int i = 0; i < n; i++) {
        int64_t t = (p[i] < 0 ? -(int64_t)p[i] : p[i]) * (int64_t)n;
        w_add(&a, -t, e[i] - 23);
        w_add(&b, t, e[i] - 23);
    }
    *r = w_round(a, 8);
    return same(*r, w_round(b, 8)) && is_bf16(*r);
}

/* Row r of a sparse matrix times x.  First try in one pass: all terms within 2^40 of each other. */
static inline int lin(const csr *A, int r, const snum *x, num *y, int64_t *most)
{
    const ent *k = A->w + A->ptr[r], *end = A->w + A->ptr[r + 1];
    int64_t s = 0, a = 0;
    int base = 0, lo = INT_MAX;
    for (; k < end; k++) if (x[k->c].m) { base = k->e + x[k->c].e - 20; break; }
    if (k == end) { y->m = y->e = 0; return 0; }
    for (; k < end; k++) {
        snum v = x[k->c];
        if (!v.m) continue;
        int f = k->e + v.e, sh = f - base;
        if ((unsigned)sh > 34) goto apart;
        int64_t t = shl(k->m * v.m, sh);
        s += t;
        a += t < 0 ? -t : t;
        if (f < lo) lo = f;
    }
    a >>= lo - base;
    if (a <= (1 << 24)) {
        if (a > *most) *most = a;
        *y = canon(s, base);
        return 0;
    }
apart:;
    int32_t p[MAXROW], e[MAXROW];
    int n = 0;
    for (k = A->w + A->ptr[r]; k < end; k++) if (x[k->c].m) { p[n] = k->m * x[k->c].m; e[n++] = k->e + x[k->c].e; }
    return sum_terms(n, p, e, y, most);
}

static int fail(machine *M, int code, int l, int kind, int idx, num v)
{
    if (!M->code) { M->code = code; M->el = l; M->ekind = kind; M->eidx = idx; M->epos = (int)M->n_pos; M->eval = v; }
    return 1;
}

/* silu in its ideal form.  c = the class of the sum in front of it.  Returns 1 on error. */
static inline int silu(machine *M, int l, int kind, int idx, int c, num x, num *y)
{
    stats *st = M->st;
    y->m = y->e = 0;
    if (c == 1) { st->n_wide[l][kind]++; return 0; }
    if (c == 2) return fail(M, E_SUM, l, kind, idx, x);
    if (!x.m) return 0;
    if (x.m < 0) {
        if (cmp_int(x, -104) > 0) return fail(M, E_SILU, l, kind, idx, x);
        double d = dbl(x);
        if (d > st->max_closed) st->max_closed = d;
        return 0;
    }
    if (cmp_int(x, 18) < 0) return fail(M, E_SILU, l, kind, idx, x);
    if (!is_bf16(x)) return fail(M, E_REP, l, kind, idx, x);
    double d = dbl(x);
    if (d < st->min_open) st->min_open = d;
    *y = x;
    return 0;
}

/* The norm: checks its range and gives the normed values (only the exponents move). */
static int norm(machine *M, int l, int which, const num *x, snum *xn)
{
    int zero = 1, full = 1;
    for (int i = OFF; i < OFF + NB; i++) { if (x[i].m) zero = 0; if (x[i].m != 1 || x[i].e != 40) full = 0; }
    unsigned __int128 sq = 0;                       /* a bound of the squares, in units of 2^-40 */
    for (int i = 0; i < H; i++) {
        xn[i].m = (int16_t)x[i].m;
        xn[i].e = (int16_t)(x[i].e - 37);
        if (!x[i].m || (i >= OFF && i < OFF + NB)) continue;
        if (zero) return fail(M, E_CONST, l, which, i, x[i]);
        int k = 2 * (x[i].e + bitlen(x[i].m)) + 40; /* x^2 < 2^(k-40) */
        if (k > 100) return fail(M, E_NORM, l, which, i, x[i]);
        sq += (unsigned __int128)1 << (k < 0 ? 0 : k);
    }
    if (!zero && !full) return fail(M, E_CONST, l, which, OFF, x[OFF]);
    double r = (double)sq / 0x1p96;
    if (r > M->st->max_square) M->st->max_square = r;
    if (sq >= (unsigned __int128)1 << 96) { num v = {0, 0}; return fail(M, E_NORM, l, which, -1, v); }
    return 0;
}

static inline int sum_fits(num a, num b)             /* a + b can be formed exactly and is a bfloat16 number */
{
    if (!a.m || !b.m) return 1;
    int lo = a.e < b.e ? a.e : b.e, hi = a.e < b.e ? b.e : a.e;
    return hi - lo <= 40 && is_bf16(canon(shl(a.m, a.e - lo) + shl(b.m, b.e - lo), lo));
}

static int add_to(machine *M, int l, int kind, num *x, int i, num y)
{
    if (!y.m) return 0;
    if (M->low && is_low(y)) { y = low16(M, y); M->low_col[i] = 1; if (!y.m) return 0; }
    if (!is_bf16(y)) return fail(M, E_REP, l, kind, i, y);
    if (!x[i].m) { x[i] = y; return 0; }
    int lo = x[i].e < y.e ? x[i].e : y.e, hi = x[i].e < y.e ? y.e : x[i].e;
    if (hi - lo > 40) return fail(M, E_ADD, l, kind, i, y);
    num s = canon(shl(x[i].m, x[i].e - lo) + shl(y.m, y.e - lo), lo);
    if (M->low && is_low(s)) { s = low16(M, s); M->low_col[i] = 1; }
    if (!is_bf16(s)) return fail(M, E_ADD, l, kind, i, s);
    x[i] = s;
    return 0;
}

static int attention(machine *M, int l, num *x)
{
    layer *W = &M->L[l];
    stats *st = M->st;
    snum xn[H], ov[NV * D];
    num chan[NCH], y;
    num *h = M->hist + (size_t)l * 3 * NCH, *S = M->S + (size_t)l * NV * D * D;
    if (norm(M, l, 0, x, xn)) return 1;
    /* queries, keys, values: projection, convolution over the last four tokens, silu */
    memset(chan, 0, sizeof chan);
    for (int i = 0; i < W->nchan; i++) {
        num p = {0, 0};
        int c = W->chan[i];
        const int32_t *cm = W->convm + 4 * c, *ce = W->conve + 4 * c;
        int cl = lin(&W->qkv, c, xn, &p, &st->max_abs[l][K_QKV]);
        if (cl == 0 && is_bf16(p)) {
            int32_t tp[4], te[4];
            int n = 0;
            for (int lag = 0; lag < 4; lag++) {
                num v = lag ? h[(lag - 1) * NCH + c] : p;
                if (!v.m || !cm[3 - lag]) continue;
                tp[n] = v.m * cm[3 - lag];
                te[n++] = v.e + ce[3 - lag];
            }
            num s;
            int c2 = sum_terms(n, tp, te, &s, &st->max_abs[l][K_CONV]);
            if (silu(M, l, K_CONV, c, c2, s, &chan[c])) return 1;
        } else {                                    /* not a bfloat16 number: only a closed gate, and only without lags */
            if (cm[0] || cm[1] || cm[2] || cm[3] != 1 || ce[3] != 0) return fail(M, E_REP, l, K_QKV, c, p);
            if (silu(M, l, K_QKV, c, cl, p, &chan[c])) return 1;
            if (chan[c].m) return fail(M, E_REP, l, K_QKV, c, p);
            p.m = p.e = 0;
        }
        h[2 * NCH + c] = h[NCH + c];
        h[NCH + c] = h[c];
        h[c] = p;
    }
    memset(ov, 0, sizeof ov);
    for (int j = 0; j < NK; j++) {
        if (!W->vh_live[2 * j] && !W->vh_live[2 * j + 1]) continue;
        const num *q = chan + j * D, *k = chan + NK * D + j * D;
        int nq = 0, nk = 0, qr[2] = {0, 0}, kr = 0;
        for (int i = 0; i < D; i++) {
            if (q[i].m) {
                if (nq == 2) return fail(M, E_QUERY, l, K_QKV, j * D + i, q[i]);
                if (nq && (q[i].m != q[qr[0]].m || q[i].e != q[qr[0]].e)) return fail(M, E_QUERY, l, K_QKV, j * D + i, q[i]);
                qr[nq++] = i;
                st->n_q[l][j][i]++;
            }
            if (k[i].m) {
                if (nk++) return fail(M, E_KEY, l, K_QKV, NK * D + j * D + i, k[i]);
                kr = i;
                st->n_k[l][j][i]++;
            }
        }
        if (nq && (q[qr[0]].m != 1 || q[qr[0]].e < 3 || q[qr[0]].e > 60)) return fail(M, E_QUERY, l, K_QKV, j * D + qr[0], q[qr[0]]);
        if (nk && (k[kr].m != 1 || k[kr].e < 3 || k[kr].e > 60)) return fail(M, E_KEY, l, K_QKV, NK * D + j * D + kr, k[kr]);
        for (int g = 2 * j; g < 2 * j + 2; g++) {
            if (!W->vh_live[g]) continue;
            num *T = S + (size_t)g * D * D;
            /* decay */
            int32_t tp[2], te[2];
            int n = 0;
            if (lin(&W->a, g, xn, &y, &st->max_abs[l][K_AB]) || !is_bf16(y)) return fail(M, E_SUM, l, K_AB, g, y);
            if (y.m) { tp[n] = y.m; te[n++] = y.e; }
            if (W->dtm[g]) { tp[n] = W->dtm[g]; te[n++] = W->dte[g]; }
            if (sum_terms(n, tp, te, &y, &st->max_abs[l][K_AB])) return fail(M, E_SUM, l, K_AB, g, y);
            if (cmp_int(y, 0) == 0) {
                for (int i = 0; i < M->rows[l][g] * D; i++) if (T[i].m) T[i].e--;
                st->n_half[l][g]++;
            } else if (cmp_int(y, 104) >= 0) {
                memset(T, 0, sizeof(num) * D * M->rows[l][g]);
                M->rows[l][g] = 0;
                st->n_clear[l][g]++;
            } else if (cmp_int(y, -104) > 0) return fail(M, E_DECAY, l, K_AB, g, y);
            /* write */
            if (nk) {
                if (lin(&W->b, g, xn, &y, &st->max_abs[l][K_AB]) || !is_bf16(y)) return fail(M, E_SUM, l, K_AB, NV + g, y);
                if (cmp_int(y, 18) >= 0) {
                    const num *v = chan + 2 * NK * D + g * D;
                    num *R = T + (size_t)kr * D;
                    for (int c = 0; c < D; c++) {
                        if (v[c].m && R[c].m) {
                            int lo = v[c].e < R[c].e ? v[c].e : R[c].e, hi = v[c].e < R[c].e ? R[c].e : v[c].e;
                            if (hi - lo > 30) return fail(M, E_WRITE, l, K_QKV, g * D + c, v[c]);
                            int64_t d = shl(v[c].m, v[c].e - lo) - shl(R[c].m, R[c].e - lo);
                            if (d > (1 << 24) || d < -(1 << 24)) return fail(M, E_WRITE, l, K_QKV, g * D + c, v[c]);
                        }
                        R[c] = v[c];
                    }
                    if (M->rows[l][g] <= kr) M->rows[l][g] = kr + 1;
                    st->n_write[l][g]++;
                } else if (cmp_int(y, -104) > 0) return fail(M, E_SIGMOID, l, K_AB, NV + g, y);
            }
            /* read */
            if (nq) {
                num o[D];
                __int128 dat = 0;
                for (int c = 0; c < D; c++) {
                    num u = T[qr[0] * D + c];
                    if (nq == 2) {
                        num w = T[qr[1] * D + c];
                        if (!u.m) u = w;
                        else if (w.m) {
                            int lo = u.e < w.e ? u.e : w.e, hi = u.e < w.e ? w.e : u.e;
                            if (hi - lo > 30) return fail(M, E_READ, l, K_QKV, g * D + c, u);
                            u = canon(shl(u.m, u.e - lo) + shl(w.m, w.e - lo), lo);
                        }
                    }
                    if (u.m && (nq == 1 ? u.m != 1 : !is_bf16(u) && !(M->low && is_low(u)))) return fail(M, E_READ, l, K_QKV, g * D + c, u);
                    o[c] = u;
                }
                if (o[0].m != o[1].m || o[0].e != o[1].e || (o[0].m && (o[0].m != 1 || o[0].e < 10)))
                    return fail(M, E_READ, l, K_QKV, g * D, o[0]);
                for (int c = 2; c < D; c++) {
                    if (!o[c].m) continue;
                    if (!o[0].m) return fail(M, E_READ, l, K_QKV, g * D + c, o[c]);
                    int t = 2 * (o[c].e + bitlen(o[c].m)) - 2 * o[0].e + 25 + 60;   /* square < 2^(t-60) of the limit */
                    if (t > 60) return fail(M, E_READ, l, K_QKV, g * D + c, o[c]);
                    dat += (__int128)1 << (t < 0 ? 0 : t);
                }
                double r = (double)dat / 0x1p60;
                if (r > st->max_data) st->max_data = r;
                if (dat > (__int128)1 << 60) return fail(M, E_READ, l, K_QKV, g * D, o[0]);
                if (o[0].m) st->n_read[l][g]++; else st->n_empty[l][g]++;
                if (nq == 2 && !(g & 1)) st->n_twohot[l]++;
                /* the output gates (without a query the output is 0 whatever they are) */
                for (int c = 0; c < D; c++) {
                    int zr = g * D + c;
                    if (W->z.ptr[zr + 1] == W->z.ptr[zr]) continue;
                    num z;
                    int cl = lin(&W->z, zr, xn, &z, &st->max_abs[l][K_Z]);
                    if (silu(M, l, K_Z, zr, cl, z, &z)) return 1;
                    if (!z.m || !o[c].m) continue;
                    num v = {z.m * o[c].m, z.e + o[c].e + 3 - o[0].e}, r = {o[c].m, o[c].e + 3 - o[0].e};
                    if (M->low && is_low(r)) {       /* the value that was read, after the norm, is a 16-bit number before the gate multiplies it */
                        r = low16(M, r);
                        if (!r.m) continue;
                        v.m = z.m * r.m;
                        v.e = z.e + r.e;
                    }
                    if (M->low && is_low(v)) { v = low16(M, canon(v.m, v.e)); if (!v.m) continue; }
                    if (!is_bf16(v)) return fail(M, E_REP, l, K_Z, zr, v);
                    v = canon(v.m, v.e);
                    ov[zr].m = (int16_t)v.m;
                    ov[zr].e = (int16_t)v.e;
                    st->n_col[l][g][c]++;
                }
            }
        }
    }
    for (int i = 0; i < H; i++) {
        if (W->out.ptr[i + 1] == W->out.ptr[i]) continue;
        if (lin(&W->out, i, ov, &y, &st->max_abs[l][K_OUT])) return fail(M, E_SUM, l, K_OUT, i, y);
        if (add_to(M, l, K_OUT, x, i, y)) return 1;
    }
    return 0;
}

static int feedforward(machine *M, int l, num *x)
{
    layer *W = &M->L[l];
    stats *st = M->st;
    snum xn[H], uv[NU];
    int32_t dm[NU], de[NU];
    num y;
    int rounded = 0;
    if (norm(M, l, 1, x, xn)) return 1;
    memset(uv, 0, sizeof uv);
    for (int u = 0; u < NU; u++) {
        if (!W->unit[u]) continue;
        num g, err = {0, 0};
        int cl = lin(&W->gate, u, xn, &g, &st->max_abs[l][K_GATE]);
        if (M->best && cl == 0) {
            double d = dbl(g);
            if (d > M->best[l * NU + u]) { M->best[l * NU + u] = d; M->who[l * NU + u] = M->cand; }
        }
        if (cl == 2 || (cl == 0 && g.m > 0 && !is_bf16(g))) {       /* open, but not a bfloat16 number */
            int32_t p[MAXROW], e[MAXROW];
            int n = 0;
            for (const ent *k = W->gate.w + W->gate.ptr[u]; k < W->gate.w + W->gate.ptr[u + 1]; k++)
                if (xn[k->c].m) { p[n] = k->m * xn[k->c].m; e[n++] = k->e + xn[k->c].e; }
            wide w;
            if (!round_sum(n, p, e, cl == 0, &g, &w)) return fail(M, E_ROUND, l, K_GATE, u, g);
            cl = 0;
            w_add(&w, -(int64_t)g.m, g.e);
            err = w_round(w, 30);                    /* exact - rounded; exact itself, which is checked */
            w_add(&w, -(int64_t)err.m, err.e);
            if (w_sign(&w)) return fail(M, E_ROUND, l, K_GATE, u, g);
            if (err.m) {
                if (!rounded) { memset(dm, 0, sizeof dm); memset(de, 0, sizeof de); }
                rounded = 1;
                st->n_rounded[l][u]++;
            }
        }
        if (silu(M, l, K_GATE, u, cl, g, &g)) return 1;
        if (!g.m) continue;
        st->n_open[l][u]++;
        if (lin(&W->up, u, xn, &y, &st->max_abs[l][K_UP]) || !is_bf16(y)) return fail(M, E_SUM, l, K_UP, u, y);
        if (!y.m) continue;
        num v = canon((int64_t)g.m * y.m, g.e + y.e);
        if (!is_bf16(v)) return fail(M, E_REP, l, K_UP, u, v);
        uv[u].m = (int16_t)v.m;
        uv[u].e = (int16_t)v.e;
        if (err.m) {
            v = canon((int64_t)err.m * y.m, err.e + y.e);
            dm[u] = v.m;
            de[u] = v.e;
        }
    }
    for (int i = 0; i < H; i++) {
        if (W->down.ptr[i + 1] == W->down.ptr[i]) continue;
        int32_t p[MAXROW], e[MAXROW];
        int n = 0, bent = 0;
        const ent *k0 = W->down.w + W->down.ptr[i], *k1 = W->down.w + W->down.ptr[i + 1];
        for (const ent *k = k0; k < k1; k++) {
            if (uv[k->c].m) { p[n] = k->m * uv[k->c].m; e[n++] = k->e + uv[k->c].e; }
            if (rounded && dm[k->c]) bent = 1;
        }
        int cl = sum_terms(n, p, e, &y, &st->max_abs[l][K_DOWN]);
        if (cl == 0 && !bent && is_bf16(y) && sum_fits(x[i], y)) {
            if (add_to(M, l, K_DOWN, x, i, y)) return 1;
            continue;
        }
        /* Something is rounded on the way: follow the rounded computation (the sum, then the addition to the stream) and compare its
         * result with the exact one, which includes the errors of the rounded gates. */
        wide w, v;
        num r;
        if (!round_sum(n, p, e, cl == 0, &r, &w)) return fail(M, E_ROUND, l, K_DOWN, i, y);
        memset(&v, 0, sizeof v);
        if (x[i].m) { w_add(&w, x[i].m, x[i].e); w_add(&v, x[i].m, x[i].e); }
        if (r.m) w_add(&v, r.m, r.e);
        for (const ent *k = k0; bent && k < k1; k++) if (dm[k->c]) w_add(&w, (int64_t)k->m * dm[k->c], k->e + de[k->c]);
        num t = w_round(v, 24), z = w_round(v, 8);   /* 32-bit addition, then bfloat16; rounding once gives the same */
        wide q;
        memset(&q, 0, sizeof q);
        if (t.m) w_add(&q, t.m, t.e);
        if (!same(w_round(q, 8), z)) return fail(M, E_ROUND, l, K_DOWN, i, z);
        if (z.m) w_add(&w, -(int64_t)z.m, z.e);
        if (w_sign(&w) || !is_bf16(z)) return fail(M, E_CANCEL, l, K_DOWN, i, z);
        x[i] = z;
        st->n_bent[l][i]++;
    }
    return 0;
}

static uint16_t to_bf16(num y)
{
    if (!y.m) return 0;
    uint32_t a = (uint32_t)(y.m < 0 ? -y.m : y.m), s = y.m < 0 ? 0x8000u : 0;
    int b = bitlen(y.m), E = y.e + b - 1;
    if (E >= -126) return (uint16_t)(s | (uint32_t)(E + 127) << 7 | (a << (8 - b) & 0x7F));
    return (uint16_t)(s | a << (y.e + 133));
}

/* ---- interface */
machine *ex_new(void)
{
    machine *M = calloc(1, sizeof *M);
    for (int i = -512; i <= 512; i++) pow2[i + 512] = __builtin_ldexp(1.0, i);
    M->S = calloc((size_t)NL * NV * D * D, sizeof(num));
    M->hist = calloc((size_t)NL * 3 * NCH, sizeof(num));
    M->st = calloc(1, sizeof(stats));
    M->st->min_open = 1e300;
    M->st->max_closed = -1e300;
    return M;
}
/* a second machine on the same weights */
machine *ex_clone(const machine *P)
{
    machine *M = ex_new();
    memcpy(M->L, P->L, sizeof M->L);
    M->shared = 1;
    return M;
}
void ex_free(machine *M)
{
    for (int l = 0; l < NL && !M->shared; l++) {
        layer *W = &M->L[l];
        csr *t[8] = {&W->qkv, &W->z, &W->a, &W->b, &W->out, &W->gate, &W->up, &W->down};
        for (int k = 0; k < 8; k++) { free(t[k]->ptr); free(t[k]->w); }
        free(W->chan);
    }
    free(M->S); free(M->hist); free(M->st); free(M); }

int ex_matrix(machine *M, int l, int kind, const int64_t *ptr, const int32_t *col, const int32_t *wm, const int32_t *we, int rows)
{
    layer *W = &M->L[l];
    csr A = {malloc(sizeof(int32_t) * (rows + 1)), malloc(sizeof(ent) * (ptr[rows] + 1))};
    for (int r = 0; r <= rows; r++) {
        A.ptr[r] = (int32_t)ptr[r];
        if (r && ptr[r] - ptr[r - 1] > MAXROW) return E_ROW;
    }
    for (int64_t k = 0; k < ptr[rows]; k++) { ent t = {(uint16_t)col[k], (int16_t)wm[k], (int16_t)we[k]}; A.w[k] = t; }
    csr *t[8] = {&W->qkv, &W->z, &W->a, &W->b, &W->out, &W->gate, &W->up, &W->down};
    *t[kind] = A;
    return 0;
}
void ex_rest(machine *M, int l, const int32_t *cm, const int32_t *ce, const int32_t *dm, const int32_t *de, const uint8_t *vh,
             const uint8_t *unit)
{
    layer *W = &M->L[l];
    W->convm = cm; W->conve = ce; W->dtm = dm; W->dte = de; W->vh_live = vh; W->unit = unit;
    W->chan = calloc(NCH, sizeof(int32_t));
    for (int c = 0; c < NCH; c++) if (W->qkv.ptr[c + 1] > W->qkv.ptr[c]) W->chan[W->nchan++] = c;
}
/* the start: states from integers, empty windows */
void ex_reset(machine *M)
{
    memset(M->S, 0, sizeof(num) * NL * NV * D * D);
    memset(M->hist, 0, sizeof(num) * NL * 3 * NCH);
    memset(M->rows, 0, sizeof M->rows);
    M->code = 0;
    M->n_pos = 0;
}
void ex_state(machine *M, int l, const int32_t *v)
{
    num *S = M->S + (size_t)l * NV * D * D;
    for (size_t i = 0; i < (size_t)NV * D * D; i++) S[i] = canon(v[i], 0);
    for (int g = 0; g < NV; g++) M->rows[l][g] = D;
}
/* the same from numbers m * 2^e */
void ex_state_me(machine *M, int l, const int32_t *m, const int32_t *e)
{
    num *S = M->S + (size_t)l * NV * D * D;
    for (size_t i = 0; i < (size_t)NV * D * D; i++) S[i] = canon(m[i], e[i]);
    for (int g = 0; g < NV; g++) M->rows[l][g] = D;
}
void ex_get_state(machine *M, int l, int32_t *m, int32_t *e)
{
    num *S = M->S + (size_t)l * NV * D * D;
    for (size_t i = 0; i < (size_t)NV * D * D; i++) { m[i] = S[i].m; e[i] = S[i].e; }
}
void ex_low(machine *M, int mode) { M->low = mode; }
int64_t ex_n_low(const machine *M, uint8_t *cols) { memcpy(cols, M->low_col, H); return M->n_low; }
/* n positions: rows = their embedding rows as (m, e); out = n x NL x (H - OFF) bfloat16 patterns after each layer.  Returns the number
 * of positions done (less than n after an error). */
int ex_run(machine *M, int n, const int32_t *rm, const int32_t *re, uint16_t *out)
{
    num x[H];
    for (int t = 0; t < n; t++) {
        for (int i = 0; i < H; i++) { x[i].m = rm[(size_t)t * H + i]; x[i].e = re[(size_t)t * H + i]; }
        for (int l = 0; l < NL; l++) {
            if (attention(M, l, x)) return t;
            if (M->dump && l == M->dump_l) memcpy(M->dump + (size_t)M->dump_n++ * H, x, sizeof x);
            if (feedforward(M, l, x)) return t;
            for (int i = 0; i < OFF; i++)          /* the text columns pass unchanged */
                if (x[i].m != rm[(size_t)t * H + i] || x[i].e != re[(size_t)t * H + i]) { fail(M, E_ADD, l, -1, i, x[i]); return t; }
            uint16_t *o = out + ((size_t)t * NL + l) * (H - OFF);
            for (int i = OFF; i < H; i++) o[i - OFF] = to_bf16(x[i]);
        }
        M->n_pos++;
    }
    return n;
}
/* ---- the search for inputs that open a unit (no part of the comparison) */
void ex_dump(machine *M, num *buf, int l) { M->dump = buf; M->dump_l = l; M->dump_n = 0; }
/* The feed-forward parts of layers first to 10 alone (no memory is read), on n variants of one residual stream x0: in variant i the
 * columns cols[0..nc) hold the bits of bits[i][...] (0 or 1).  best / who: largest gate of every unit and the variant that gave it. */
int ex_probe(machine *M, const num *x0, int first, int n, int nc, const int32_t *cols, const uint8_t *bits, double *best, int64_t *who, int64_t id0,
             int32_t *bad)
{
    num x[H], one = {1, 0}, zero = {0, 0};
    int nbad = 0;
    M->best = best;
    M->who = who;
    for (int i = 0; i < n; i++) {
        memcpy(x, x0, sizeof x);
        for (int j = 0; j < nc; j++) x[cols[j]] = bits[(size_t)i * nc + j] ? one : zero;
        M->cand = id0 + i;
        M->code = 0;
        bad[i] = 0;
        for (int l = first; l < NL; l++) if (feedforward(M, l, x)) { bad[i] = M->code; nbad++; break; }
    }
    M->best = NULL;
    return nbad;
}
void ex_error(machine *M, int *out, double *v)
{
    out[0] = M->code; out[1] = M->el; out[2] = M->ekind; out[3] = M->eidx; out[4] = M->epos;
    *v = dbl(M->eval);
}
stats *ex_stats(machine *M) { return M->st; }
int64_t ex_stats_size(void) { return sizeof(stats); }
