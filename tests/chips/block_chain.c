/* One block addition of NVIDIA's matrix units (A100 and the Ada cards; model of Khattak and Mikaitis, arXiv:2512.07004) is a possible result of additions in 32 bits, two at a time.
 *   gcc -O3 -march=native -fopenmp block_chain.c -o block_chain && ./block_chain [millions of cases]
 * The block: up to N products of 16-bit numbers (at most 16 significant bits each) and the running sum c (24 bits) are added in one go: every term is cut to 23 + X places behind the largest
 * exponent E, the cut terms are added, and the sum is cut to 24 bits.  A100, Ada: N = 8, X = 1.  H100, B200: N = 16, X = 2.
 * For every case this program builds a chain of additions y = op(y + t) and checks each step with whole numbers: y is the true value, or the true value x has more than 24 significant bits
 * and |y - x| <= |x| / 2^23.  The chain: a largest term; the products that lose bits; c; the terms that lose nothing (exact); the last step also cuts to 24 bits.
 * The loss of c is taken over by the last of the product steps that lose bits, if c's own step cannot bear it. */
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef __int128 I;
static inline uint64_t next(uint64_t *s) { uint64_t z = (*s += 0x9E3779B97F4A7C15ull); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull; z = (z ^ (z >> 27)) * 0x94D049BB133111EBull; return z ^ (z >> 31); }
static inline I ab(I x) { return x < 0 ? -x : x; }
static inline int top(I x) { unsigned __int128 u = (unsigned __int128)ab(x); uint64_t h = (uint64_t)(u >> 64); return h ? 127 - __builtin_clzll(h) : (uint64_t)u ? 63 - __builtin_clzll((uint64_t)u) : -1; }
static inline int low(I x) { unsigned __int128 u = (unsigned __int128)ab(x); uint64_t l = (uint64_t)u; return l ? __builtin_ctzll(l) : 64 + __builtin_ctzll((uint64_t)(u >> 64)); }
static inline int bits24(I x) { return x == 0 || top(x) - low(x) < 24; }                     /* (2^24 times a power of two has one bit and is covered) */
static inline I cut(I x, int place) { I q = (ab(x) >> place) << place; return x < 0 ? -q : q; }   /* towards zero, to a multiple of 2^place */
static inline int step(I x, I y) { return y == x || (!bits24(x) && ab(y - x) <= ab(x) >> 23); }      /* Op32: |y - x| 2^23 <= |x| */

enum { E = 90 };                                          /* the largest exponent; unit 2^0 = 2^(E - 90) */
static int chain(const I *t, int n, int ic, int X, I *d_)
{
    int g = E - 23 - X, m = -1, k = 0;
    I s = 0, y, closs = 0;
    for (int i = 0; i < n; i++) s += cut(t[i], g);
    I d = s ? cut(s, top(s) - 23 > 0 ? top(s) - 23 : 0) : 0;
    *d_ = d;
    for (int i = 0; i < n; i++) if (top(t[i]) >= E && (m < 0 || i != ic)) { m = i; if (i != ic) break; }     /* a largest term, a product if there is one */
    if (m < 0) return -1;
    int order[20];
    for (int i = 0; i < n; i++) if (i != m && i != ic && cut(t[i], g) != t[i]) order[k++] = i;       /* products that lose bits */
    int lossy = k, c = ic >= 0 && ic != m;
    if (c) order[k++] = ic;
    for (int i = 0; i < n; i++) if (i != m && i != ic && cut(t[i], g) == t[i]) order[k++] = i;
    if (c) closs = t[ic] - cut(t[ic], g);
    for (int early = 0; early < (closs && lossy ? 2 : 1); early++) {
        int ok = 1;
        y = t[m];
        for (int j = 0; j < k && ok; j++) {
            int i = order[j];
            I x = y + t[i], z = x - (i == ic ? (early ? 0 : closs) : t[i] - cut(t[i], g)) - (early && j == lossy - 1 ? closs : 0);
            if (j == k - 1) z = d;                         /* the last step also cuts to 24 bits */
            ok = step(x, z);
            y = z;
        }
        if (k == 0) ok = y == d;
        if (ok && y == d) return 0;
    }
    return 1;
}

int main(int argc, char **argv)
{
    long N = (long)((argc > 1 ? atof(argv[1]) : 100) * 1e6);
    static const struct { const char *name; int n, X; } U[] = {{"A100, Ada: 8 products and c, 1 extra bit", 8, 1}, {"H100, B200: 16 products and c, 2 extra bits", 16, 2}, {"V100: 4 products and c, no extra bit", 4, 0}};
    int rc = 0;
    for (int u = 0; u < 3; u++) {
        long bad = 0, used = 0, hard = 0;
        I ft[20]; int fn = 0, fic = -1;
#pragma omp parallel reduction(+ : bad, used, hard)
        {
            uint64_t sd = 99 + 1000003 * (uint64_t)omp_get_thread_num();
#pragma omp for schedule(static)
            for (long r = 0; r < N; r++) {
                I t[20];
                int n = 0, ic = -1, kind = (int)(r % 5);
                int np = 1 + (int)(next(&sd) % U[u].n);
                for (int i = 0; i < np; i++) {
                    uint64_t z = next(&sd);
                    int e = i == 0 ? 0 : kind == 0 ? (int)(z % 60) : kind == 1 ? 7 + (int)(z % 20) : kind == 2 ? (int)(z % 12) : kind == 3 ? 8 + (int)(z % 4) : (int)(z % 30);
                    uint32_t a = 128 + (uint32_t)(z >> 8 & 127), b = 128 + (uint32_t)(z >> 15 & 127);
                    if (kind == 3 || (z >> 40 & 7) == 0) { a = 255 - (uint32_t)(z >> 44 & 1); b = 255 - (uint32_t)(z >> 45 & 1); }     /* many ones: the largest losses */
                    if (i == 0 && (z >> 50 & 3) == 0) a = b = 128;              /* the largest term as small as it can be */
                    I p = (I)(a * b) << (E - 14 - e);                            /* the product of 1.xxxxxxx and 1.xxxxxxx: in [1, 4) times 2^(E - e) */
                    int neg = i == 0 ? 0 : kind == 3 ? (z >> 55 & 15) != 0 : (int)(z >> 55 & 1);
                    t[n++] = neg ? -p : p;
                }
                uint64_t z = next(&sd);
                if (z & 3) {                                                     /* the running sum */
                    int e = kind == 3 ? 1 + (int)(z >> 8 & 3) : (int)((z >> 8) % 50);
                    uint32_t q = 1u << 23 | (uint32_t)(z >> 20 & 0x7FFFFF);
                    if ((z >> 50 & 3) == 0) q = (1u << 24) - 1 - (uint32_t)(z >> 52 & 7);
                    ic = n;
                    I c = (I)q << (E - 23 - e);
                    t[n++] = kind == 3 || z >> 60 & 1 ? -c : c;
                }
                I d;
                int w = chain(t, n, ic, U[u].X, &d);
                if (w < 0) continue;
                used++;
                I s = 0;
                for (int i = 0; i < n; i++) s += t[i];
                hard += s != d;
                if (w) {
                    bad++;
#pragma omp critical
                    if (!fn) { fn = n; fic = ic; for (int i = 0; i < n; i++) ft[i] = t[i]; }
                }
            }
        }
        printf("%-45s %ld cases, %ld with a result that is not the exact sum, no chain found: %ld\n", U[u].name, used, hard, bad);
        if (fn) { printf("  first, in units of 2^(E - 90), high and low half:"); for (int i = 0; i < fn; i++) printf(" %s%s%llx:%016llx", i == fic ? "c=" : "", ft[i] < 0 ? "-" : "", (unsigned long long)(ab(ft[i]) >> 64), (unsigned long long)ab(ft[i])); printf("\n"); }
        if (u < 2 && bad) rc = 1;
    }
    return rc;
}
