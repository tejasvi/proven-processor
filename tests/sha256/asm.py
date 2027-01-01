#!/usr/bin/env python3
"""asm.py sha256.s   a small assembler for the instructions of this program, and a test: a simple RV32I interpreter runs the words on messages of 0 to 55 bytes and compares the digest with hashlib.
Prints the words as a Lean list with the assembler text beside each."""
import hashlib
import random
import re
import struct
import sys

REG = {n: i for i, n in enumerate("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split())}
R = {"add": (0, 0), "sll": (1, 0), "xor": (4, 0), "srl": (5, 0), "or": (6, 0), "and": (7, 0), "sub": (0, 32)}
I = {"addi": 0, "xori": 4, "ori": 6, "andi": 7}


def assemble(text):
    lines, labels = [], {}
    for l in text.split("\n"):
        l, _, c = l.partition("#")
        if not l.strip():
            continue
        m = re.match(r"(\w+):", l)
        if m:
            labels[m[1]] = 4 * len(lines)
            l = l[m.end():]
        lines.append((" ".join(l.split()), m[1] if m else None, c.strip()))
    out = []
    for i, (l, lab, c) in enumerate(lines):
        op, _, args = l.partition(" ")
        a = [x.strip() for x in args.split(",")] if args else []
        mem = lambda s: (int(re.match(r"(-?\d+)\((\w+)\)", s)[1]), REG[re.match(r"(-?\d+)\((\w+)\)", s)[2]])
        if op in R:
            f3, f7 = R[op]
            w = f7 << 25 | REG[a[2]] << 20 | REG[a[1]] << 15 | f3 << 12 | REG[a[0]] << 7 | 0x33
        elif op in I:
            w = (int(a[2]) & 0xFFF) << 20 | REG[a[1]] << 15 | I[op] << 12 | REG[a[0]] << 7 | 0x13
        elif op in ("slli", "srli"):
            w = int(a[2]) << 20 | REG[a[1]] << 15 | (1 if op == "slli" else 5) << 12 | REG[a[0]] << 7 | 0x13
        elif op in ("lw", "lbu"):
            o, b = mem(a[1])
            w = (o & 0xFFF) << 20 | b << 15 | (2 if op == "lw" else 4) << 12 | REG[a[0]] << 7 | 0x03
        elif op == "sw":
            o, b = mem(a[1])
            o &= 0xFFF
            w = (o >> 5) << 25 | REG[a[0]] << 20 | b << 15 | 2 << 12 | (o & 31) << 7 | 0x23
        elif op == "bne":
            o = labels[a[2]] - 4 * i
            o &= 0x1FFF
            w = (o >> 12) << 31 | (o >> 5 & 63) << 25 | REG[a[1]] << 20 | REG[a[0]] << 15 | 1 << 12 | (o >> 1 & 15) << 8 | (o >> 11 & 1) << 7 | 0x63
        elif op == "lui":
            w = int(a[1], 0) << 12 | REG[a[0]] << 7 | 0x37
        elif op == "ebreak":
            w = 0x00100073
        else:
            raise SystemExit("unknown: " + l)
        out.append((w, l, lab, c))
    return out


M32 = 0xFFFFFFFF
frac = lambda n, r: int((n ** r % 1) * 2 ** 32)


def consts():
    """K and H from their definition: the first 32 bits of the fractional parts of the cube and square roots of the first primes, by whole numbers."""
    primes = [p for p in range(2, 312) if all(p % q for q in range(2, int(p**0.5) + 1))]

    def root(n, k):                                       # floor(n^(1/k) * 2^32)
        lo, hi = 0, 1 << 40
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if mid**k <= n << 32 * k else (lo, mid)
        return lo
    return [root(p, 3) & M32 for p in primes[:64]], [root(p, 2) & M32 for p in primes[:8]]


def run(words, block):
    K, H = consts()
    mem = {i: b for i, b in enumerate(block)}
    for i, k in enumerate(K + H):
        for j in range(4):
            mem[0x20000 + 4 * i + j] = k >> 8 * j & 255
    x, pc, n, vals = [0] * 32, 0, 0, []
    sx = lambda v, b: v - (1 << b) if v >> b - 1 else v
    while True:
        w = words[pc // 4]
        o, rd, f3, r1, r2, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
        imm, nxt, v = sx(w >> 20, 12), pc + 4, None
        if w == 0x100073:
            return n, x, mem, vals
        n += 1
        if o == 0x33 or o == 0x13:
            a, b = x[r1], x[r2] if o == 0x33 else imm & M32
            v = {0: a + b, 1: a << (b & 31), 4: a ^ b, 5: a >> (b & 31), 6: a | b, 7: a & b}[f3] & M32
            assert o == 0x13 or f7 == 0
        elif o == 3:
            e = x[r1] + imm & M32
            k = {2: 4, 4: 1}[f3]
            assert e % k == 0
            v = sum(mem.get(e + j, 0) << 8 * j for j in range(k))
        elif o == 0x23:
            e = x[r1] + sx(f7 << 5 | rd, 12) & M32
            assert e % 4 == 0 and e < 32768
            for j in range(4):
                mem[e + j] = x[r2] >> 8 * j & 255
        elif o == 0x63:
            b = sx((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13)
            assert f3 == 1
            if x[r1] != x[r2]:
                nxt = pc + b
        elif o == 0x37:
            v = w & 0xFFFFF000
        else:
            raise SystemExit(hex(w))
        if v is not None:
            vals.append(v)
            if rd:
                x[rd] = v
        pc = nxt


def pad(m):
    return m + b"\x80" + bytes((55 - len(m)) % 64) + struct.pack(">Q", 8 * len(m))


if __name__ == "__main__":
    p = assemble(open(sys.argv[1]).read())
    words = [w for w, *_ in p]
    rnd = random.Random(1)
    steps = set()
    tests = [b"", b"abc"] + [bytes(rnd.randrange(256) for _ in range(n)) for n in range(56)]
    for m in tests:
        n, x, mem, vals = run(words, pad(m))
        steps.add(n)
        want = struct.unpack(">8I", hashlib.sha256(m).digest())
        assert tuple(x[10:18]) == want and tuple(vals[-8:]) == want, m
    K, H = consts()
    print(f"{len(words)} words, {len(tests)} messages right, steps {steps}", file=sys.stderr)
    # the tokens of a run: a value takes 1, 2 or 3 tokens, every other record 1 (refreshes not counted)
    for w, l, lab, c in p:
        print(f"{w:#010x}", l, lab or "", "#", c)
