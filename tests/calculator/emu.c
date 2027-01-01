/* emu.c: runs the calculator as the chat program runs it, and counts the machine's tokens.

   emu FILE.elf fresh|chain < CASES > RESULTS

   An emulator of RV32I, M and Zba with the machine's memory map (RAM 32 KB at 0, text buffer 2 KB at 0x8000, read-only data at 0x20000, code at 0x40000) and its two calls, print (a7 = 1) and stop (a7 = 93).  The
   six instructions of the machine's own (custom-0, custom-1) are there too, so that the original calculator runs as well; they are counted apart.
   First the program runs to its first stop call, as the chat program does before it loads it.  A case is one tool call: its number, a tab, and the text buffer's rows from row 1 on, 32 hexadecimal digits each.  fresh: every
   case starts from the first stop; chain: all cases are calls of one conversation, the state is kept.
   A result: number, tab, printed bytes in hexadecimal (4 digits each, the marks are 0100 to 0103), then instructions, own instructions, machine tokens (with the start token and the last one), printed characters, the lowest
   stack pointer, and the fault (- if there is none). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t x[32], pc;
    int n;
    uint8_t ram[0x8000], text[0x800], dig[8][128];
} state;
static uint32_t rom[65536];
static uint8_t drom[0x20000];
static state S, P;
static uint64_t ins, own, tok, at_word[65536]; /* tokens by instruction word, printed with EMU_PROFILE=file */
static uint32_t low;
static int out[1 << 20], nout;
static const char *fault;

static int32_t sx(uint32_t v, int b) { return (int32_t)(v << (32 - b)) >> (32 - b); }
static int value(uint32_t v) { int32_t s = (int32_t)v; return s >= -16384 && s < 16384 ? 1 : s >= -(1 << 29) && s < 1 << 29 ? 2 : 3; }
static int hex(uint32_t v) { int n = 0; while (v) n++, v >>= 4; return n; }
static uint8_t *at(uint32_t a, int n, int store) {
    if (a + n <= 0x8000 && a < 0x8000) return S.ram + a;
    if (store) return 0;
    if (a >= 0x8000 && a + n <= 0x8800) return S.text + a - 0x8000;
    if (a >= 0x20000 && a + n <= 0x40000) return drom + a - 0x20000;
    return 0;
}
static int put(int c) { if (nout < 1 << 20) out[nout++] = c & 511; return 1; }

/* one instruction; 0 when the program stopped */
static int step(void) {
    if (S.n == 63) tok++, S.n = 0; /* a token that repeats the program counter */
    uint32_t i = (S.pc - 0x40000) >> 2;
    if (S.pc < 0x40000 || i >= 65536) { fault = "program counter"; return 0; }
    uint32_t w = rom[i], o = w & 127, rd = w >> 7 & 31, f3 = w >> 12 & 7, r1 = w >> 15 & 31, r2 = w >> 20 & 31, f7 = w >> 25;
    uint32_t a = S.x[r1], b = S.x[r2], v = 0, next = S.pc + 4;
    int32_t imm = (int32_t)w >> 20;
    int t = 0, jump = 0, write = 0;
    ins++;
    switch (o) {
    case 0x37: v = w & 0xFFFFF000; write = 1; break;
    case 0x17: v = S.pc + (w & 0xFFFFF000); write = 1; break;
    case 0x6F:
        next = S.pc + sx((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21);
        if (rd) S.x[rd] = S.pc + 4;
        jump = 1;
        break;
    case 0x67:
        if (f3) goto illegal;
        next = (a + imm) & ~1u;
        if (rd) S.x[rd] = S.pc + 4;
        jump = 1;
        break;
    case 0x63: {
        int y;
        switch (f3) {
        case 0: y = a == b; break;
        case 1: y = a != b; break;
        case 4: y = (int32_t)a < (int32_t)b; break;
        case 5: y = (int32_t)a >= (int32_t)b; break;
        case 6: y = a < b; break;
        case 7: y = a >= b; break;
        default: goto illegal;
        }
        if (y) next = S.pc + sx((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13), jump = 1;
        else t = 1;
        break;
    }
    case 0x03: {
        int n = 1 << (f3 & 3);
        if (f3 == 3 || f3 > 5) goto illegal;
        uint32_t e = a + imm;
        if (e % n) { fault = "misaligned load"; return 0; }
        uint8_t *m = at(e, n, 0);
        if (!m) { fault = "load out of range"; return 0; }
        v = n == 1 ? m[0] : n == 2 ? (uint32_t)m[0] | m[1] << 8 : (uint32_t)m[0] | m[1] << 8 | m[2] << 16 | (uint32_t)m[3] << 24;
        if (f3 < 2) v = sx(v, 8 * n);
        write = 1;
        break;
    }
    case 0x23: {
        int n = 1 << f3;
        if (f3 > 2) goto illegal;
        uint32_t e = a + sx(f7 << 5 | rd, 12);
        if (e % n) { fault = "misaligned store"; return 0; }
        uint8_t *m = at(e, n, 1);
        if (!m) { fault = "store out of range"; return 0; }
        for (int k = 0; k < n; k++) m[k] = b >> 8 * k;
        t = n == 4 ? 1 : 4;
        break;
    }
    case 0x13:
        write = 1;
        switch (f3) {
        case 0: v = a + imm; break;
        case 2: v = (int32_t)a < imm; break;
        case 3: v = a < (uint32_t)imm; break;
        case 4: v = a ^ imm; break;
        case 6: v = a | imm; break;
        case 7: v = a & imm; break;
        case 1: if (f7) goto illegal; v = a << r2; break;
        case 5: if (f7 != 0 && f7 != 32) goto illegal; v = f7 ? (uint32_t)((int32_t)a >> r2) : a >> r2; break;
        }
        break;
    case 0x33:
        write = 1;
        if (f7 == 0) switch (f3) {
            case 0: v = a + b; break;
            case 1: v = a << (b & 31); break;
            case 2: v = (int32_t)a < (int32_t)b; break;
            case 3: v = a < b; break;
            case 4: v = a ^ b; break;
            case 5: v = a >> (b & 31); break;
            case 6: v = a | b; break;
            case 7: v = a & b; break;
        } else if (f7 == 32 && f3 == 0) v = a - b;
        else if (f7 == 32 && f3 == 5) v = (uint32_t)((int32_t)a >> (b & 31));
        else if (f7 == 16 && (f3 == 2 || f3 == 4 || f3 == 6)) v = (a << f3 / 2) + b;
        else if (f7 == 1 && f3 == 0) v = a * b;
        else if (f7 == 1 && f3 == 1) v = (uint64_t)((int64_t)(int32_t)a * (int32_t)b) >> 32;
        else if (f7 == 1 && f3 == 2) v = (uint64_t)((int64_t)(int32_t)a * (int64_t)(uint64_t)b) >> 32;
        else if (f7 == 1 && f3 == 3) v = (uint64_t)a * b >> 32;
        else if (f7 == 1) {
            int sg = !(f3 & 1), over = sg && a == 0x80000000u && b == ~0u;
            v = f3 < 6 ? (b == 0 ? ~0u : over ? a : sg ? (uint32_t)((int32_t)a / (int32_t)b) : a / b) : (b == 0 ? a : over ? 0 : sg ? (uint32_t)((int32_t)a % (int32_t)b) : a % b);
            if (rd) { /* the start, one token a digit of the quotient in base 16, and the value */
                int k0 = b == 0 ? 0 : 7 - hex(a) + hex(sg && b >> 31 ? ~b : b);
                k0 = k0 < 0 ? 0 : k0 > 8 ? 8 : k0;
                t = 1 + 8 - k0;
            }
        } else goto illegal;
        break;
    case 0x73:
        if (w != 0x73) { fault = w == 0x100073 ? "ebreak" : "illegal"; return 0; }
        if (S.x[17] == 1) t = put(S.x[10]);
        else if (S.x[17] == 93) { S.pc += 4; S.n++; tok++; return 0; }
        else { fault = "unknown call"; return 0; }
        break;
    case 0x0F: t = 1; break;
    case 0x2B: /* print a digit */
        if (f3) goto illegal;
        own++;
        t = put('0' + S.dig[rd & 7][w >> 20 & 127]);
        break;
    case 0x0B: {
        if (f7 || f3 > 4) goto illegal;
        own++;
        write = 1;
        int to = b & 7, fr = b >> 3 & 7, ov = b >> 6 & 1, n = b >> 7 & 63, off = b >> 13 & 127, m = b >> 20 & 15, c = 0;
        if (m > 9) m = 9;
        if (f3 == 4) {
            while (c < 63 && S.ram[(a + c) & 0x7FFF] >= '0' && S.ram[(a + c) & 0x7FFF] <= '9') c++;
            v = c, t = c;
        } else if (f3 == 3) v = S.dig[to][off];
        else {
            for (int k = 0; k < n; k++) {
                int r = k + off, d = r < 128 ? S.dig[to][r] : 0, u;
                if (r > 62) fprintf(stderr, "digit %d\n", r);
                if (f3 == 2) { u = S.ram[(a - 1 - k) & 0x7FFF] & 15; if (u > 9) u = 9; }
                else if (f3 == 0) { u = (ov ? 0 : d) + S.dig[fr][k] * m + c; c = u / 10; u %= 10; }
                else { u = d - S.dig[fr][k] * m - c; c = 0; while (u < 0) u += 10, c++; }
                if (r < 128) S.dig[to][r] = u;
            }
            v = c, t = n;
        }
        break;
    }
    default:
    illegal:
        fault = "illegal instruction";
        return 0;
    }
    if (write) {
        if (rd) S.x[rd] = v;
        t = rd ? t + value(v) : 1 + (o == 0x0B ? t : 0);
    }
    if (jump) {
        if (next & 3 || next < 0x40000 || next >= 0x80000) { fault = "jump"; return 0; }
        t = 1, S.n = 0;
    } else S.n++;
    S.pc = next;
    if (S.x[2] < low) low = S.x[2];
    tok += t;
    at_word[i] += t;
    return 1;
}

static void run(void) {
    ins = own = nout = 0, tok = 1, fault = 0, low = ~0u;
    while (ins < 200000000 && step());
    if (ins >= 200000000) fault = "no end";
}

int main(int argc, char **argv) {
    static uint8_t f[1 << 21];
    FILE *h = fopen(argv[1], "rb");
    size_t size = fread(f, 1, sizeof f, h);
    fclose(h);
    (void)size;
    uint32_t entry = *(uint32_t *)(f + 24), ph = *(uint32_t *)(f + 28), ps = *(uint16_t *)(f + 42), pn = *(uint16_t *)(f + 44);
    for (uint32_t i = 0; i < pn; i++) {
        uint32_t *p = (uint32_t *)(f + ph + i * ps), off = p[1], va = p[2], fs = p[4];
        if (p[0] != 1) continue;
        uint8_t *to = va < 0x8000 ? S.ram + va : va >= 0x40000 ? (uint8_t *)rom + va - 0x40000 : drom + va - 0x20000;
        memcpy(to, f + off, fs);
    }
    S.pc = entry, S.x[2] = 0x8000;
    run();
    if (fault) { fprintf(stderr, "before the first stop: %s at %x\n", fault, S.pc); return 1; }
    fprintf(stderr, "first stop after %llu instructions\n", (unsigned long long)ins);
    P = S;
    int chain = !strcmp(argv[2], "chain");
    static char line[1 << 16];
    while (fgets(line, sizeof line, stdin)) {
        char *t = strchr(line, '\t');
        if (!t) continue;
        *t++ = 0;
        if (!chain) S = P;
        memset(S.text, 0, sizeof S.text);
        int row = 0;
        for (size_t k = 0; t[k] > ' '; k += 32) {
            row = row < 80 ? row + 1 : 80; /* the last row takes every further token */
            for (int j = 0; j < 16; j++) { unsigned y; sscanf(t + k + 2 * j, "%2x", &y); S.text[16 * row + j] = y; }
        }
        run();
        printf("%s\t", line);
        for (int k = 0; k < nout; k++) printf("%04x", out[k]);
        printf("\t%llu\t%llu\t%llu\t%d\t%x\t%s\n", (unsigned long long)ins, (unsigned long long)own, (unsigned long long)tok, nout, low, fault ? fault : "-");
        if (fault && chain) return 1;
    }
    if (getenv("EMU_PROFILE")) {
        FILE *q = fopen(getenv("EMU_PROFILE"), "w");
        for (int k = 0; k < 65536; k++)
            if (at_word[k]) fprintf(q, "%x %llu\n", 0x40000 + 4 * k, (unsigned long long)at_word[k]);
        fclose(q);
    }
    return 0;
}
