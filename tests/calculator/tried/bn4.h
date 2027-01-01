// The digit file in plain C, four digits a word: the same functions as in bn.h, for calc.c as it is, with fewer steps for long numbers.
// A register is 32 words of four decimal digits each, the lowest first.  A row that starts at digit 4 q + r is worked out word by word from word q on, with the multiplier m * 10^r.
// So a row also touches the digits beside its own in the first and the last word.  For calc.c this makes no difference: the digits of a register at and above the length of its number are 0, a row with ovw = 1 and m > 0
// goes to digits that are 0, and a row that subtracts too much is added back at once.  bn_msb returns a number that is not 0 when the result is negative, and bn_mac one that is not 0 when it is no longer negative.
#pragma once
#include <stdint.h>
#include "rt.h"

#define BN_OPS(n, off, m, d, s, ovw)                                                        \
    ((uint32_t)(d) | (uint32_t)(s) << 3 | (uint32_t)(ovw) << 6 | (uint32_t)(n) << 7 |         \
     (uint32_t)(off) << 13 | (uint32_t)(m) << 20)
#define BN_OFF(off) ((uint32_t)(off) << 13)
#define BN_M(m) ((uint32_t)(m) << 20)

static uint32_t bn_d[8][32];
static const uint16_t bn_ten[4] = {1, 10, 100, 1000};

__attribute__((noinline)) static uint32_t bn_mac(uint32_t ops) {
    uint32_t off = ops >> 13 & 127, m = ops >> 20 & 15, c = 0;
    uint32_t *d = bn_d[ops & 7] + (off >> 2);
    const uint32_t *s = bn_d[ops >> 3 & 7], *e = s + (((off & 3) + (ops >> 7 & 63) + 3) >> 2);
    if (!m) {  // (with ovw = 1: zeros)
        for (; s != e; s++, d++) *d = 0;
        return 0;
    }
    m *= bn_ten[off & 3];
    if (m == 1) {
        for (; s != e; s++, d++) {
            uint32_t v = *d + *s + c;
            c = v > 9999;
            *d = c ? v - 10000 : v;
        }
        return c;
    }
    for (; s != e; s++, d++) {
        uint32_t v = *d + *s * m + c;
        c = v / 10000;
        *d = v - c * 10000;
    }
    return c;
}

__attribute__((noinline)) static uint32_t bn_msb(uint32_t ops) {
    uint32_t off = ops >> 13 & 127, m = (ops >> 20 & 15) * bn_ten[off & 3], b = 0;
    uint32_t *d = bn_d[ops & 7] + (off >> 2);
    const uint32_t *s = bn_d[ops >> 3 & 7], *e = s + (((off & 3) + (ops >> 7 & 63) + 3) >> 2);
    for (; s != e; s++, d++) {
        uint32_t v = *s * m + b, x = *d;  // x - v: take as many ten thousands as are needed
        b = v / 10000;
        v -= b * 10000;
        if (x < v) x += 10000, b++;
        *d = x - v;
    }
    return b;
}

__attribute__((noinline)) static void bn_ld(const char *end, uint32_t ops) {  // (off = 0)
    uint32_t *d = bn_d[ops & 7];
    for (int n = ops >> 7 & 63; n > 0; n -= 4, end -= 4) {
        uint32_t v = 0;
        for (const char *p = end - (n < 4 ? n : 4); p != end; p++) v = v * 10 + (uint32_t)(*p - '0');
        *d++ = v;
    }
}

__attribute__((noinline)) static uint32_t bn_digit(uint32_t r, uint32_t i) { return bn_d[r][i >> 2] / bn_ten[i & 3] % 10; }
static inline uint32_t bn_get(uint32_t ops) { return bn_digit(ops & 7, ops >> 13 & 127); }

__attribute__((noinline)) static uint32_t bn_scan(const char *s) {
    uint32_t n = 0;
    while (n < 63 && (uint32_t)(s[n] - '0') < 10) n++;
    return n;
}

// print the top `len` digits of register r (len <= 128), most significant first
__attribute__((noinline)) static void bn_print(int r, int len) {
    while (len--) rv_putchar((char)('0' + bn_digit(r, len)));
}
