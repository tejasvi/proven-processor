/* All cases of the last open units: can place 5 of a signed remainder's last adder reach 22?   remenum FIRST STEP
 * a rem b with a negative quotient; Q = the quotient's first nd digits (nd = 1 to 7; with all eight digits the sum there is at most 16, see
 * reasons.py).  t_5 = (digit 5 of a + column 5 of Q b) mod 16 + (digit 4 of a + column 4 of Q b) div 16, b as its raw 32 bits.
 * Every pair (Q, |b|) with Q |b| <= 2^31 / 16^(8 - nd) is tried; where column 4 is at least 97, every remainder and every lower digit too. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int col(uint32_t q, uint32_t b, int k)
{
    int e = 0;
    for (int i = 0; i <= k; i++) {
        int x = q >> 4 * i & 15;
        e += x * (b >> 4 * (k - i) & 15) & 15;
        if (i < k) e += x * (b >> 4 * (k - 1 - i) & 15) >> 4;
    }
    return e;
}

int main(int argc, char **argv)
{
    uint32_t first = (uint32_t)atoi(argv[1]), step = (uint32_t)atoi(argv[2]);
    (void)argc;
    uint64_t pairs = 0, large = 0;
    int top = 0;
    for (int nd = 1; nd <= 7; nd++) {
        uint64_t lim = 0x80000000ull >> 4 * (8 - nd);
        for (uint64_t u = 1 + first; u <= lim; u += step) for (uint64_t q = 1; q * u <= lim; q++) {
            pairs++;
            for (int neg = 0; neg < 2; neg++) {
                uint32_t b = neg ? -(uint32_t)u : (uint32_t)u;
                int e4 = col((uint32_t)q, b, 4);
                if (e4 < 97) continue;
                large++;
                int e5 = col((uint32_t)q, b, 5);
                for (uint64_t r = 0; r < u; r++) {
                    uint64_t base = (q * u + r) << 4 * (8 - nd);
                    if (base > 0x80000000ull) break;
                    for (int x = 0; x < (nd <= 3 ? 256 : 1); x++) {
                        uint64_t m = base + ((uint64_t)x << 16);
                        uint32_t a = neg ? (uint32_t)m : -(uint32_t)m;
                        int t = ((e5 + (int)(a >> 20 & 15)) & 15) + ((e4 + (int)(a >> 16 & 15)) >> 4);
                        if (t > top) { top = t; fprintf(stderr, "t %d a %u b %u nd %d\n", t, a, b, nd); }
                    }
                }
            }
        }
    }
    printf("%llu pairs, %llu with a large column, largest t %d\n", (unsigned long long)pairs, (unsigned long long)large, top);
    return 0;
}
