/* Checks the rule for rows on the output of a matrix product, exactly.
 *
 * A row has the terms t = w * x with bfloat16 numbers w and x.  The rule: the output is the rounded value of a number s with
 *   |s - sum t| <= (number of terms that are not 0) * 2^-23 * (sum of |t|),
 * and s = sum t when all terms are multiples of one power of two 2^e and their sizes add up to at most 2^24 * 2^e.
 * Everything here is integer arithmetic: a term is p * 2^e with |p| < 2^16; sums are kept in 128 bits, or in 768 bits when the exponents spread too far.
 */
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <string.h>

typedef struct { uint64_t w[12]; } wide;             /* two's complement, bit 0 is 2^-330 */
enum { BASE = 330 };
static void w_add(wide *x, __int128 v, int e)
{
    int s = e + BASE, i = s >> 6, r = s & 63;
    unsigned __int128 u = (unsigned __int128)v;
    uint64_t p[3] = {(uint64_t)u << r, 0, 0};
    p[1] = (uint64_t)(u >> 64) << r | (r ? (uint64_t)u >> (64 - r) : 0);
    uint64_t ext = v < 0 ? ~(uint64_t)0 : 0;
    p[2] = (r ? ext << r | (uint64_t)(u >> 64) >> (64 - r) : ext);
    unsigned __int128 c = 0;
    for (int k = i; k < 12; k++) {
        c += (unsigned __int128)x->w[k] + (k - i < 3 ? p[k - i] : ext);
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
static wide w_neg(wide x)
{
    unsigned __int128 c = 1;
    for (int k = 0; k < 12; k++) { c += (uint64_t)~x.w[k]; x.w[k] = (uint64_t)c; c >>= 64; }
    return x;
}
static wide w_sum(wide a, wide b)
{
    unsigned __int128 c = 0;
    for (int k = 0; k < 12; k++) { c += (unsigned __int128)a.w[k] + b.w[k]; a.w[k] = (uint64_t)c; c >>= 64; }
    return a;
}
static int w_bit(const wide *x, int i) { return (int)(x->w[i >> 6] >> (i & 63) & 1); }
static double w_dbl(wide x)
{
    int neg = w_sign(&x) < 0;
    if (neg) x = w_neg(x);
    double d = 0;
    for (int k = 11; k >= 0; k--) d += ldexp((double)x.w[k], 64 * k - BASE);
    return neg ? -d : d;
}
/* nearest bfloat16 pattern, ties to even; numbers below 2^-133 round as the format says; too large: infinity */
static uint16_t w_bf16(wide x)
{
    int sg = w_sign(&x);
    if (!sg) return 0;
    uint16_t s = sg < 0 ? 0x8000 : 0;
    if (sg < 0) x = w_neg(x);
    int top = 767;
    while (!w_bit(&x, top)) top--;
    int lo = top - 7, least = BASE - 133;
    if (lo < least) lo = least;                          /* below the normal numbers the last place is 2^-133 */
    uint32_t m = 0;
    for (int i = top; i >= lo; i--) m = m << 1 | (uint32_t)w_bit(&x, i);
    if (lo > 0 && w_bit(&x, lo - 1)) {
        int rest = 0;
        for (int i = lo - 2; i >= 0 && !rest; i--) rest = w_bit(&x, i);
        if (rest || (m & 1)) m++;
    }
    int e = lo - BASE;                                   /* value m * 2^e */
    if (m == 256) { m = 128; e++; }
    if (m < 128) return s | (uint16_t)m;                 /* e = -133 */
    if (e + 7 + 127 >= 255) return s | 0x7F80;
    return s | (uint16_t)((e + 7 + 127) << 7 | (m & 0x7F));
}
static inline void part(uint16_t b, int *m, int *e)      /* value = m * 2^e, m odd or 0 */
{
    int x = b >> 7 & 0xFF, f = b & 0x7F;
    *m = x ? f | 128 : f;
    *e = (x ? x : 1) - 134;
    if (*m) { int t = __builtin_ctz((unsigned)*m); *m >>= t; *e += t; }
    if (b & 0x8000) *m = -*m;
}
static inline int less(uint16_t a, uint16_t b)           /* a < b as numbers */
{
    int x = a & 0x8000 ? -(a & 0x7FFF) : a, y = b & 0x8000 ? -(b & 0x7FFF) : b;
    return x < y;
}

typedef struct {
    int64_t rows, exact, inexact, zero, bad_exact, bad_bound, tiny;
    int64_t first_bad;
    double worst;                                        /* largest |s - sum| that the output needs, as a share of the bound */
    int64_t max_nz;
} result;

/* rows r of w (R x C, row by row), x: C numbers, out: R numbers.  idx: the rows to look at, or NULL for all. */
void check_rows(int64_t R, int64_t C, const uint16_t *w, const uint16_t *x, const uint16_t *out, result *res, uint8_t *why)
{
    int xm[16384], xe[16384];
    int32_t nzx[16384];
    int nx = 0;
    for (int64_t c = 0; c < C; c++) { part(x[c], &xm[c], &xe[c]); if (xm[c]) nzx[nx++] = (int32_t)c; }
    for (int64_t r = 0; r < R; r++) {
        const uint16_t *a = w + r * C;
        int lo = INT_MAX, hi = INT_MIN;
        int64_t n = 0;
        static _Thread_local int32_t p[16384], e[16384];
        for (int i = 0; i < nx; i++) {
            int c = nzx[i], m, k;
            if (!(a[c] & 0x7FFF)) continue;
            part(a[c], &m, &k);
            p[n] = m * xm[c];
            k += xe[c];
            e[n++] = k;
            if (k < lo) lo = k;
            if (k > hi) hi = k;
        }
        res->rows++;
        if (n > res->max_nz) res->max_nz = n;
        uint16_t o = out[r], z = (o & 0x7FFF) ? o : 0;
        int code = 0;
        if (!n) { res->zero++; if (z) { res->bad_exact++; code = 1; } if (why) why[r] = (uint8_t)code; if (code && res->first_bad < 0) res->first_bad = r; continue; }
        if (lo < -149) res->tiny++;
        wide S, A;
        memset(&S, 0, sizeof S);
        memset(&A, 0, sizeof A);
        int exact24 = 0;
        if (hi - lo <= 90) {
            __int128 s = 0, t = 0;
            for (int64_t i = 0; i < n; i++) { __int128 v = (__int128)p[i] * ((__int128)1 << (e[i] - lo)); s += v; t += v < 0 ? -v : v; }
            exact24 = t <= (1 << 24);
            w_add(&S, s, lo);
            w_add(&A, t, lo);
        } else for (int64_t i = 0; i < n; i++) { w_add(&S, p[i], e[i]); w_add(&A, p[i] < 0 ? -p[i] : p[i], e[i]); }
        uint16_t g = w_bf16(S);
        if (exact24) {
            res->exact++;
            if (g != z && !(!(g & 0x7FFF) && !z)) { res->bad_exact++; code = 1; }
        } else {
            res->inexact++;
            /* bound = n * 2^-23 * A, formed exactly */
            wide E;
            memset(&E, 0, sizeof E);
            for (int k = 11; k >= 0; k--) if (A.w[k]) w_add(&E, (__int128)A.w[k] * (__int128)n, 64 * k - BASE - 23);
            uint16_t l = w_bf16(w_sum(S, w_neg(E))), h = w_bf16(w_sum(S, E));
            if (less(z, l) || less(h, z)) { res->bad_bound++; code = 2; }
            if (z != g) {                                /* how far must s move from the true sum to round to the output? */
                int m, k;
                part(z, &m, &k);
                double o1 = ldexp((double)m, k), tr = w_dbl(S), ulp = ldexp(1.0, ((z >> 7 & 0xFF) ? (z >> 7 & 0xFF) : 1) - 134);
                double d = fabs(o1 - tr) - ulp / 2, b = w_dbl(E);
                if (d > 0 && b > 0 && d / b > res->worst) res->worst = d / b;
            }
        }
        if (why) why[r] = (uint8_t)code;
        if (code && res->first_bad < 0) res->first_bad = r;
    }
}

/* the same for the convolution: every channel has its own 4 inputs.  w, x: R x 4 */
void check_conv(int64_t R, const uint16_t *w, const uint16_t *x, const uint16_t *out, result *res, uint8_t *why)
{
    for (int64_t r = 0; r < R; r++) {
        result one;
        memset(&one, 0, sizeof one);
        one.first_bad = -1;
        uint8_t y = 0;
        check_rows(1, 4, w + 4 * r, x + 4 * r, out + r, &one, &y);
        res->rows++; res->exact += one.exact; res->inexact += one.inexact; res->zero += one.zero; res->bad_exact += one.bad_exact; res->bad_bound += one.bad_bound;
        if (one.worst > res->worst) res->worst = one.worst;
        if (one.max_nz > res->max_nz) res->max_nz = one.max_nz;
        if (y && res->first_bad < 0) res->first_bad = r;
        if (why) why[r] = y;
    }
}

/* correctly rounded bfloat16 of the 32-bit numbers with these patterns (integers only): the reference for rounding */
void round_f32(int64_t n, const uint32_t *x, uint16_t *y)
{
    for (int64_t i = 0; i < n; i++) {
        uint32_t u = x[i], a = u & 0x7FFFFFFF, q = a >> 16, rest = a & 0xFFFF;
        if (rest > 0x8000 || (rest == 0x8000 && (q & 1))) q++;     /* a carry into the exponent is right by the layout of the format */
        y[i] = (uint16_t)(q | (u >> 16 & 0x8000));
    }
}
