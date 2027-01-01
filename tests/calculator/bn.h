// The digit file in plain C.  The published calculator keeps its numbers in 8 registers of 128 decimal digits, which live in the processor and are used through six instructions of their own
// (custom-0 and custom-1).  This file gives calc.c the same functions with the same meaning, written with ordinary loads, stores and arithmetic.  calc.c is used as it is.
//   BN_OPS(n, off, m, d, s, ovw) = d | s << 3 | ovw << 6 | n << 7 | off << 13 | m << 20
//   bn_mac: for i < n: v = (ovw ? 0 : D[i+off]) + S[i] * m + c; D[i+off] = v % 10; returns c
//   bn_msb: for i < n: v = D[i+off] - S[i] * m - b;          D[i+off] = v % 10; returns b
//   bn_ld:  for i < n: D[i+off] = end[-1-i] - '0'             (ASCII digits ending at end - 1)
//   bn_get: returns D[off]
//   bn_scan: the length of the ASCII digit run at s (at most 63)
// calc.c calls them with m at most 9 and i + off below 64.
#pragma once
#include <stdint.h>
#include "rt.h"

#define BN_OPS(n, off, m, d, s, ovw)                                                        \
    ((uint32_t)(d) | (uint32_t)(s) << 3 | (uint32_t)(ovw) << 6 | (uint32_t)(n) << 7 |         \
     (uint32_t)(off) << 13 | (uint32_t)(m) << 20)
#define BN_OFF(off) ((uint32_t)(off) << 13)
#define BN_M(m) ((uint32_t)(m) << 20)

static uint32_t bn_d[8][128];  // a digit a word: the machine stores a word with one token, a byte with four

__attribute__((noinline)) static uint32_t bn_mac(uint32_t ops) {
    uint32_t m = ops >> 20 & 15, c = 0;
    uint32_t *d = bn_d[ops & 7] + (ops >> 13 & 127);
    const uint32_t *s = bn_d[ops >> 3 & 7], *e = s + (ops >> 7 & 63);
    if (!(ops >> 6 & 1)) {
        for (; s != e; s++, d++) {
            uint32_t v = *d + *s * m + c;
            c = v / 10;
            *d = v - c * 10;
        }
    } else if (!m) {
        for (; s != e; s++, d++) *d = 0;
    } else {
        for (; s != e; s++, d++) {
            uint32_t v = *s * m + c;
            c = v / 10;
            *d = v - c * 10;
        }
    }
    return c;
}

__attribute__((noinline)) static uint32_t bn_msb(uint32_t ops) {
    uint32_t m = ops >> 20 & 15, b = 0;
    uint32_t *d = bn_d[ops & 7] + (ops >> 13 & 127);
    const uint32_t *s = bn_d[ops >> 3 & 7], *e = s + (ops >> 7 & 63);
    for (; s != e; s++, d++) {
        uint32_t v = *d + 90 - *s * m - b;  // 0 .. 99: the borrow is 9 - v / 10
        uint32_t q = v / 10;
        b = 9 - q;
        *d = v - q * 10;
    }
    return b;
}

__attribute__((noinline)) static void bn_ld(const char *end, uint32_t ops) {
    uint32_t *d = bn_d[ops & 7] + (ops >> 13 & 127), *e = d + (ops >> 7 & 63);
    while (d != e) *d++ = (uint32_t)(*--end - '0');
}

static inline uint32_t bn_get(uint32_t ops) { return bn_d[ops & 7][ops >> 13 & 127]; }

__attribute__((noinline)) static uint32_t bn_scan(const char *s) {
    uint32_t n = 0;
    while (n < 63 && (uint32_t)(s[n] - '0') < 10) n++;
    return n;
}

// print the top `len` digits of register r (len <= 128), most significant first
__attribute__((noinline)) static void bn_print(int r, int len) {
    for (const uint32_t *d = bn_d[r] + len; d != bn_d[r];) rv_putchar((char)('0' + *--d));
}
