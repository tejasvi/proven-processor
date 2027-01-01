/* The 16-bit dot product and the conversion to 16 bits of an x86 processor, asked directly.
 *   gcc -O3 -march=native -fopenmp dot_x86.c -o dot_x86 && ./dot_x86 [billions of cases]
 * VDPBF16PS: is srcdest + a1 b1 + a0 b0 computed as two fused multiply-adds in 32 bits, each rounded to the nearest number (ties to even), the upper pair first?
 * VCVTNEPS2BF16: is every 32-bit number turned into the nearest 16-bit number, ties to even?
 * Numbers below 2^-126 count as 0 in both, before and after; such cases are counted apart. */
#include <immintrin.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static inline uint64_t next(uint64_t *s) { uint64_t z = (*s += 0x9E3779B97F4A7C15ull); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull; z = (z ^ (z >> 27)) * 0x94D049BB133111EBull; return z ^ (z >> 31); }

int main(int argc, char **argv)
{
    double want = argc > 1 ? atof(argv[1]) : 10;
    long rounds = (long)(want * 1e9 / 16);
    long n = 0, bad = 0, badlow = 0, inexact = 0, same_other_order = 0;
    uint32_t first[5] = {0};
#pragma omp parallel reduction(+ : n, bad, badlow, inexact, same_other_order)
    {
        uint64_t seed = 12345 + 777 * (uint64_t)omp_get_thread_num();
        const __m512i hi = _mm512_set1_epi32((int)0xFFFF0000), ex = _mm512_set1_epi32(0x7F800000);
#pragma omp for schedule(static)
        for (long r = 0; r < rounds; r++) {
            uint32_t a[16], b[16], c[16];
            int kind = (int)(r & 3);
            for (int i = 0; i < 16; i++) {
                uint64_t x = next(&seed), y = next(&seed);
                /* exponents: everywhere in the middle of the range; or close together, so that the additions round and cancel */
                int w = kind == 0 ? 60 : kind == 1 ? 24 : kind == 2 ? 8 : 2;
                uint32_t e1 = 127 - w / 2 + x % w, e2 = 127 - w / 2 + (x >> 8) % w, e3 = 127 - w / 2 + (x >> 16) % w, e4 = 127 - w / 2 + (x >> 24) % w;
                uint32_t m = (uint32_t)y;
                a[i] = ((uint32_t)(x >> 60) & 1) << 31 | e1 << 23 | (m & 127) << 16 | ((uint32_t)(x >> 61) & 1) << 15 | e2 << 7 | (m >> 7 & 127);
                b[i] = ((uint32_t)(x >> 62) & 1) << 31 | e3 << 23 | (m >> 14 & 127) << 16 | e4 << 7 | (m >> 21 & 127);
                uint32_t e5 = 127 - w + (uint32_t)((x >> 32) % (2 * w));
                c[i] = (uint32_t)(x >> 63) << 31 | e5 << 23 | ((uint32_t)(y >> 32) & 0x7FFFFF);
                if (kind == 3 && (x >> 40 & 3) == 0) {                          /* the running sum is minus the upper product, or next to it */
                    union { float f; uint32_t u; } p, q, s;
                    p.u = a[i] & 0xFFFF0000u; q.u = b[i] & 0xFFFF0000u; s.f = -(p.f * q.f); s.u += (uint32_t)(y >> 60) - 8;
                    c[i] = s.u;
                }
            }
            __m512i A = _mm512_loadu_si512(a), B = _mm512_loadu_si512(b);
            __m512 C = _mm512_loadu_ps((float *)c);
            __m512 y = _mm512_dpbf16_ps(C, (__m512bh)A, (__m512bh)B);
            __m512 a1 = _mm512_castsi512_ps(_mm512_and_si512(A, hi)), b1 = _mm512_castsi512_ps(_mm512_and_si512(B, hi));
            __m512 a0 = _mm512_castsi512_ps(_mm512_slli_epi32(A, 16)), b0 = _mm512_castsi512_ps(_mm512_slli_epi32(B, 16));
            __m512 t = _mm512_fmadd_ps(a1, b1, C), z = _mm512_fmadd_ps(a0, b0, t);              /* ordinary fused multiply-adds, rounding to nearest */
            __m512 t2 = _mm512_fmadd_ps(a0, b0, C), z2 = _mm512_fmadd_ps(a1, b1, t2);           /* the other order */
            __mmask16 d = _mm512_cmpneq_epi32_mask(_mm512_castps_si512(y), _mm512_castps_si512(z));
            __mmask16 low = _mm512_testn_epi32_mask(_mm512_castps_si512(z), ex) | _mm512_testn_epi32_mask(_mm512_castps_si512(t), ex);
            __mmask16 o = _mm512_cmpneq_epi32_mask(_mm512_castps_si512(z), _mm512_castps_si512(z2));
            n += 16;
            inexact += __builtin_popcount(o);
            same_other_order += __builtin_popcount(o & _mm512_cmpeq_epi32_mask(_mm512_castps_si512(y), _mm512_castps_si512(z2)));
            badlow += __builtin_popcount(d & low);
            d &= (__mmask16)~low;
            if (d) {
                bad += __builtin_popcount(d);
#pragma omp critical
                if (!first[4]) { int i = __builtin_ctz(d); float yy[16], zz[16]; _mm512_storeu_ps(yy, y); _mm512_storeu_ps(zz, z); first[0] = c[i]; first[1] = a[i]; first[2] = b[i]; first[3] = ((uint32_t *)yy)[i]; first[4] = ((uint32_t *)zz)[i]; }
            }
        }
    }
    printf("VDPBF16PS: %ld cases, %ld differ from two fused multiply-adds to nearest (upper pair first); results below 2^-126: %ld differ\n", n, bad, badlow);
    printf("  cases in which the order of the pair matters: %ld, of these equal to the other order: %ld\n", inexact, same_other_order);
    if (first[4]) printf("  first: sum %08x a %08x b %08x result %08x expected %08x\n", first[0], first[1], first[2], first[3], first[4]);
    long m = 0, cb = 0, cl = 0, cl0 = 0;
#pragma omp parallel for reduction(+ : m, cb, cl, cl0)
    for (long u = 0; u < 1l << 28; u++) {
        uint32_t x[16]; uint16_t y[16];
        for (int i = 0; i < 16; i++) x[i] = (uint32_t)(16 * u + i);
        _mm256_storeu_si256((__m256i *)y, (__m256i)_mm512_cvtneps_pbh(_mm512_loadu_ps((float *)x)));
        for (int i = 0; i < 16; i++) {
            uint32_t v = x[i] & 0x7FFFFFFF;
            if (v >= 0x7F800000) continue;
            uint32_t q = v >> 16, rest = v & 0xFFFF;
            q += rest > 0x8000 || (rest == 0x8000 && (q & 1));
            uint16_t w = (uint16_t)(q | (x[i] >> 16 & 0x8000));
            if (v < 0x00800000) { cl++; cl0 += (y[i] & 0x7FFF) == 0; continue; }
            m++; cb += y[i] != w;
        }
    }
    printf("VCVTNEPS2BF16: %ld numbers of size 2^-126 or more, %ld are not turned into the nearest 16-bit number (ties to even); %ld smaller ones, %ld of them become 0\n", m, cb, cl, cl0);
    return bad || cb;
}
