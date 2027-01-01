/* Hill climbing for the columns of the remainder's plus form (a help for choosing programs, no part of any comparison).
 *   remsearch SECONDS SEED
 * For a signed remainder a rem b with a negative quotient, at every place of its record: Q = the quotient's digits so far (all of them at
 * the end), f_k = digit k of a + column k of Q * b (b as its raw 32 bits), t_k = f_k mod 16 + f_(k-1) div 16.  Reports the largest t_k,
 * and the largest f_k over all four division instructions. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t s;
static inline uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s * 0x9E3779B97F4A7C15ull; }

static void eval(uint32_t a, uint32_t b, int sgn, int nd, int *f)
{
    uint32_t ua = sgn && a >> 31 ? -a : a, ub = sgn && b >> 31 ? -b : b;
    uint32_t q = ub ? ua / ub : 0xFFFFFFFFu;
    q = nd >= 8 ? q : nd <= 0 ? 0 : q >> 4 * (8 - nd);
    for (int k = 0; k < 8; k++) f[k] = a >> 4 * k & 15;
    for (int i = 0; i < 8; i++) {
        int x = q >> 4 * i & 15;
        if (!x) continue;
        for (int j = 0; i + j < 8; j++) {
            int p = x * (b >> 4 * j & 15);
            f[i + j] += p & 15;
            if (i + j < 7) f[i + j + 1] += p >> 4;
        }
    }
}

int main(int argc, char **argv)
{
    double T = atof(argv[1]);
    (void)argc;
    s = strtoull(argv[2], 0, 10) * 0x2545F4914F6CDD1Dull + 88172645463325252ull;
    time_t t0 = time(0);
    int bt[8] = {0}, bf[8] = {0};
    uint32_t At[8][3] = {{0}}, Af[8][3] = {{0}};
    uint64_t n = 0;
    while (difftime(time(0), t0) < T) {
        for (int k = 2; k < 8; k++) for (int what = 0; what < 2; what++) {
            uint32_t a, b;
            int nd = rnd() % 3 ? 8 : 2 + rnd() % 7, sg = what ? rnd() & 1 : 1;
            a = (uint32_t)rnd(); b = (uint32_t)rnd() >> rnd() % 28;
            if (!what) { if (a >> 31) b &= 0x7FFFFFFF; else b = -(b & 0x7FFFFFFF); }
            else if (rnd() & 1) b = -b;
            long best = -1;
            for (int it = 0; it < 4000; it++) {
                uint32_t a2 = a, b2 = b;
                switch (rnd() % 6) {
                case 0: a2 ^= 1u << rnd() % 32; break;
                case 1: b2 ^= 1u << rnd() % 32; break;
                case 2: a2 ^= (uint32_t)(rnd() & 15) << 4 * (rnd() & 7); break;
                case 3: b2 ^= (uint32_t)(rnd() & 15) << 4 * (rnd() & 7); break;
                case 4: a2 += (int)(rnd() % 9) - 4; b2 ^= (uint32_t)(rnd() & 15) << 4 * (rnd() & 7); break;
                default: a2 = a2 + (uint32_t)((int)(rnd() % 33) - 16) * b2; break;
                }
                if (!what && (a2 >> 31) == (b2 >> 31)) continue;
                if (!b2) continue;
                int f[8];
                eval(a2, b2, sg, nd, f);
                int t = (f[k] & 15) + (f[k - 1] >> 4);
                long v = what ? f[k] * 4 : t * 64 + f[k - 1] % 64 * 0 + (f[k - 1] & 15) * 2;
                n++;
                if (v + (long)(rnd() % 5) >= best) { a = a2; b = b2; best = v; }
                if (!what && t > bt[k]) { bt[k] = t; At[k][0] = a2; At[k][1] = b2; At[k][2] = nd; }
                if (what && f[k] > bf[k]) { bf[k] = f[k]; Af[k][0] = a2; Af[k][1] = b2; Af[k][2] = nd | sg << 8; }
            }
        }
    }
    for (int k = 2; k < 8; k++)
        printf("%d t %d rem %u %u nd %u | f %d %s %u %u nd %u\n", k, bt[k], At[k][0], At[k][1], At[k][2], bf[k], Af[k][2] >> 8 ? "div" : "divu", Af[k][0], Af[k][1],
               Af[k][2] & 255);
    fprintf(stderr, "%llu candidates\n", (unsigned long long)n);
    return 0;
}
