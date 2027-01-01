"""A few ordinary programs, written with a small assembler.   python ordinary.py OUT.jsonl"""
import json
import struct
import sys

import rvhost as R

NAMES = {n: i for i, n in enumerate("zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6".split())}
ROD = R.DROM_BASE


class Asm:
    """One instruction a line: "op rd, rs1, rs2 or number or label"; "label:"; li, la, mv, call, ret, j, putc, exit are short forms."""

    def __init__(self, text, start):
        self.at, self.words, self.labels, late = start, {}, {}, []
        for line in text.split("\n"):
            line = line.split("#")[0].strip()
            if not line:
                continue
            if line.endswith(":"):
                self.labels[line[:-1]] = self.at
                continue
            op, _, rest = line.partition(" ")
            a = [x.strip() for x in rest.split(",")] if rest else []
            r = [NAMES.get(x) for x in a]
            num = lambda x: int(x, 0)
            if op == "li":
                self.put(R.li(r[0], num(a[1])))
            elif op == "mv":
                self.put([R.enc_i("addi", r[0], r[1], 0)])
            elif op == "ret":
                self.put([R.enc_i("jalr", 0, 1, 0)])
            elif op in ("j", "call"):
                late.append((self.at, "jal", 0 if op == "j" else 1, None, a[0]))
                self.put([0])
            elif op == "jal":
                late.append((self.at, "jal", r[0], None, a[1]))
                self.put([0])
            elif op == "putc":                            # print the byte in a register
                self.put([R.enc_i("addi", 10, r[0], 0), R.enc_i("addi", 17, 0, 1), R.ECALL])
            elif op == "exit":
                self.put([R.enc_i("addi", 17, 0, 93), R.ECALL])
            elif op in R.B_OPS.values():
                late.append((self.at, op, r[0], r[1], a[2]))
                self.put([0])
            elif op in R.L_OPS.values() or op in R.S_OPS.values():        # lw rd, offset(base)
                off, base = a[1][:-1].split("(")
                self.put([R.enc_i(op, r[0], NAMES[base], num(off)) if op in R.L_OPS.values() else R.enc_s(op, r[0], NAMES[base], num(off))])
            elif op in ("lui", "auipc"):
                self.put([R.enc_u(op, r[0], num(a[1]))])
            elif op in R.I_OPS.values() or op in R.SHIFTI or op == "jalr":
                self.put([R.enc_i(op, r[0], r[1], num(a[2]))])
            elif op in R.R_OPS.values():
                self.put([R.enc_r(op, r[0], r[1], r[2])])
            elif op in R.B_FILE.values():
                self.put([R.enc_file(op, r[0], r[1], r[2])])
            else:
                raise ValueError(line)
        for at, op, x, y, lab in late:
            off = 4 * (self.labels[lab] - at)
            self.words[at] = R.enc_j(x, off) if op == "jal" else R.enc_b(op, x, y, off)

    def put(self, ws):
        for w in ws:
            self.words[self.at] = w
            self.at += 1


PRINT = """
print_hex:                       # a0: value; prints 8 hexadecimal digits and a newline
  mv t3, a0
  li t4, 28
ph1:
  srl t5, t3, t4
  andi t5, t5, 15
  sltiu t6, t5, 10
  addi t5, t5, 87
  slli t6, t6, 5
  sub t5, t5, t6
  slli t6, t6, 0
  srli t6, t6, 5
  sub t5, t5, t6
  sub t5, t5, t6
  sub t5, t5, t6
  sub t5, t5, t6
  sub t5, t5, t6
  sub t5, t5, t6
  sub t5, t5, t6
  putc t5
  addi t4, t4, -4
  bge t4, zero, ph1
  li t5, 10
  putc t5
  ret
print_dec:                       # a0: unsigned value; prints it in decimal and a newline
  addi sp, sp, -16
  mv t3, sp
  li t5, 10
pd1:
  remu t4, a0, t5
  divu a0, a0, t5
  addi t4, t4, 48
  sb t4, 0(t3)
  addi t3, t3, 1
  bne a0, zero, pd1
pd2:
  addi t3, t3, -1
  lbu t4, 0(t3)
  putc t4
  bne t3, sp, pd2
  li t4, 10
  putc t4
  addi sp, sp, 16
  ret
"""

FIB = """
main:
  li a0, 9
  call fib
  call print_dec
  exit
fib:
  sltiu t0, a0, 2
  bne t0, zero, fibret
  addi sp, sp, -12
  sw ra, 0(sp)
  sw a0, 4(sp)
  addi a0, a0, -1
  call fib
  sw a0, 8(sp)
  lw a0, 4(sp)
  addi a0, a0, -2
  call fib
  lw t0, 8(sp)
  add a0, a0, t0
  lw ra, 0(sp)
  addi sp, sp, 12
fibret:
  ret
"""

SORT = """
main:                            # insertion sort of 24 signed words at 0x400
  li s0, 0x400
  li s1, 1
outer:
  slli t0, s1, 2
  add t0, t0, s0
  lw t1, 0(t0)
inner:
  beq t0, s0, place
  lw t2, -4(t0)
  bge t1, t2, place
  sw t2, 0(t0)
  addi t0, t0, -4
  j inner
place:
  sw t1, 0(t0)
  addi s1, s1, 1
  slti t0, s1, 24
  bne t0, zero, outer
  li s1, 0
show:
  slli t0, s1, 2
  add t0, t0, s0
  lw a0, 0(t0)
  call print_hex
  addi s1, s1, 6
  slti t0, s1, 24
  bne t0, zero, show
  exit
"""

CRC = """
main:                            # CRC-32 of a text in the read-only data
  li a1, 0x20040
  li a0, -1
  li a3, 0xEDB88320
byte:
  lbu a2, 0(a1)
  beq a2, zero, end
  xor a0, a0, a2
  li a4, 8
bit:
  andi a5, a0, 1
  sub a5, zero, a5
  and a5, a5, a3
  srli a0, a0, 1
  xor a0, a0, a5
  addi a4, a4, -1
  bne a4, zero, bit
  addi a1, a1, 1
  j byte
end:
  xori a0, a0, -1
  call print_hex
  exit
"""

SIEVE = """
main:                            # primes below 200: a byte per number at 0x600, then their count and their sum
  li s0, 0x600
  li s1, 200
  li t0, 2
next:
  mul t1, t0, t0
  bge t1, s1, count
  add t2, s0, t0
  lbu t2, 0(t2)
  bne t2, zero, skip
mark:
  add t2, s0, t1
  li t3, 1
  sb t3, 0(t2)
  add t1, t1, t0
  blt t1, s1, mark
skip:
  addi t0, t0, 1
  j next
count:
  li s2, 0
  li s3, 0
  li t0, 2
c1:
  add t2, s0, t0
  lbu t2, 0(t2)
  bne t2, zero, c2
  addi s2, s2, 1
  add s3, s3, t0
c2:
  addi t0, t0, 1
  bne t0, s1, c1
  mv a0, s2
  call print_dec
  mv a0, s3
  call print_dec
  exit
"""

STRINGS = """
main:                            # copy a text to RAM, turn it round in place, change the case of its letters, print it
  li a1, 0x20080
  li a2, 0x300
copy:
  lb t0, 0(a1)
  sb t0, 0(a2)
  addi a1, a1, 1
  addi a2, a2, 1
  bne t0, zero, copy
  addi a2, a2, -2
  li a1, 0x300
turn:
  bgeu a1, a2, case
  lbu t0, 0(a1)
  lbu t1, 0(a2)
  sb t1, 0(a1)
  sb t0, 0(a2)
  addi a1, a1, 1
  addi a2, a2, -1
  j turn
case:
  li a1, 0x300
case1:
  lbu t0, 0(a1)
  beq t0, zero, done
  ori t1, t0, 32
  addi t1, t1, -97
  sltiu t1, t1, 26
  slli t1, t1, 5
  xor t0, t0, t1
  putc t0
  addi a1, a1, 1
  j case1
done:
  exit
"""

GCD = """
main:                            # gcd and lcm of two numbers, an integer square root, signed division of negative numbers
  li s0, 1071030
  li s1, 462462
  mv a0, s0
  mv a1, s1
g1:
  beq a1, zero, g2
  remu t0, a0, a1
  mv a0, a1
  mv a1, t0
  j g1
g2:
  mv s2, a0
  call print_dec
  divu a0, s0, s2
  mulhu s3, a0, s1
  mul a0, a0, s1
  call print_hex
  mv a0, s3
  call print_hex
  li s4, 987654321               # square root by Newton's rule
  li a0, 65535
r1:
  divu t0, s4, a0
  add t0, t0, a0
  srli t0, t0, 1
  bgeu t0, a0, r2
  mv a0, t0
  j r1
r2:
  call print_dec
  li s5, -1000003
  li s6, 997
  div a0, s5, s6
  call print_hex
  rem a0, s5, s6
  call print_hex
  exit
"""

MATRIX = """
main:                            # product of two 4 x 4 matrices of signed half-words; the trace and a checksum
  li s0, 0x800
  li s1, 0x840
  li s2, 0x880
  li s3, 0                       # row
m1:
  li s4, 0                       # column
m2:
  li s5, 0                       # inner index
  li s6, 0
m3:
  slli t0, s3, 2
  add t0, t0, s5
  sh1add t0, t0, s0
  lh t1, 0(t0)
  sh2add t2, s5, s4
  sh1add t2, t2, s1
  lh t3, 0(t2)
  mul t1, t1, t3
  add s6, s6, t1
  addi s5, s5, 1
  slti t0, s5, 4
  bne t0, zero, m3
  slli t0, s3, 2
  add t0, t0, s4
  sh2add t0, t0, s2
  sw s6, 0(t0)
  addi s4, s4, 1
  slti t0, s4, 4
  bne t0, zero, m2
  addi s3, s3, 1
  slti t0, s3, 4
  bne t0, zero, m1
  li t0, 0
  li s7, 0
m4:
  sh2add t1, t0, s2
  lw t1, 0(t1)
  slli t2, s7, 5
  sub s7, t2, s7
  add s7, s7, t1
  addi t0, t0, 1
  slti t1, t0, 16
  bne t1, zero, m4
  mv a0, s7
  call print_hex
  exit
"""

LONGMUL = """
main:                            # a 40-digit product with the long-number instructions: d2 = d0 * d1, row by row, then the top digits
  li s0, 0                       # digit of the second factor
  li t0, 0x2002                  # clear d2: overwrite, m = 0
  li s2, 0
w1:
  li t1, 1
  slli t2, s0, 13
  or t2, t2, t1
  bget t3, zero, t2              # digit s0 of d1
  slli t4, t3, 20
  slli t5, s0, 13
  or t4, t4, t5
  li t5, 0xA02                   # d2 += d0 * m, 20 digits
  or t4, t4, t5
  bmac t6, zero, t4
  addi t5, s0, 20                # the carry goes into digit s0 + 20: it is still 0 there, so keep it in RAM and add it at the end
  li t1, 0x500
  add t1, t1, t5
  sb t6, 0(t1)
  add s2, s2, t6
  addi s0, s0, 1
  li t1, 20
  blt s0, t1, w1
  mv a0, s2
  call print_dec
  exit
"""

SHA = """
main:                            # SHA-256 of one block that stands ready at 0x700; constants at 0x20100
  li s0, 0x700
  li s1, 0x20100
  li t0, 16
s1:
  sh2add t1, t0, s0              # message schedule
  lw t2, -60(t1)
  lw t3, -8(t1)
  srli t4, t2, 7
  slli t5, t2, 25
  or t4, t4, t5
  srli t5, t2, 18
  slli t6, t2, 14
  or t5, t5, t6
  xor t4, t4, t5
  srli t5, t2, 3
  xor t4, t4, t5
  srli t2, t3, 17
  slli t5, t3, 15
  or t2, t2, t5
  srli t5, t3, 19
  slli t6, t3, 13
  or t5, t5, t6
  xor t2, t2, t5
  srli t5, t3, 10
  xor t2, t2, t5
  lw t3, -64(t1)
  add t4, t4, t3
  lw t3, -28(t1)
  add t4, t4, t3
  add t4, t4, t2
  sw t4, 0(t1)
  addi t0, t0, 1
  li t1, ROUNDS
  bne t0, t1, s1
  li t0, 0x20080
  lw a0, 128(s1)
  li s2, 0x20200
  lw a0, 0(s2)
  lw a1, 4(s2)
  lw a2, 8(s2)
  lw a3, 12(s2)
  lw a4, 16(s2)
  lw a5, 20(s2)
  lw a6, 24(s2)
  lw a7, 28(s2)
  li s3, 0
s2:
  srli t0, a4, 6
  slli t1, a4, 26
  or t0, t0, t1
  srli t1, a4, 11
  slli t2, a4, 21
  or t1, t1, t2
  xor t0, t0, t1
  srli t1, a4, 25
  slli t2, a4, 7
  or t1, t1, t2
  xor t0, t0, t1
  xor t1, a5, a6
  and t1, t1, a4
  xor t1, t1, a6
  add t0, t0, t1
  add t0, t0, a7
  sh2add t1, s3, s1
  lw t1, 0(t1)
  add t0, t0, t1
  sh2add t1, s3, s0
  lw t1, 0(t1)
  add t0, t0, t1                 # T1
  srli t1, a0, 2
  slli t2, a0, 30
  or t1, t1, t2
  srli t2, a0, 13
  slli t3, a0, 19
  or t2, t2, t3
  xor t1, t1, t2
  srli t2, a0, 22
  slli t3, a0, 10
  or t2, t2, t3
  xor t1, t1, t2
  xor t2, a0, a1
  and t2, t2, a2
  and t3, a0, a1
  xor t2, t2, t3
  add t1, t1, t2                 # T2
  mv a7, a6
  mv a6, a5
  mv a5, a4
  add a4, a3, t0
  mv a3, a2
  mv a2, a1
  mv a1, a0
  add a0, t0, t1
  addi s3, s3, 1
  li t1, ROUNDS
  bne s3, t1, s2
  lw t0, 0(s2)
  add a0, a0, t0
  lw t0, 28(s2)
  add s4, a7, t0
  call print_hex
  mv a0, s4
  call print_hex
  exit
"""


def words(b):
    b = b + bytes(-len(b) % 4)
    return list(struct.unpack(f"<{len(b) // 4}I", b))


def constants():
    """First 32 bits of the fractional parts of the cube roots of the first 64 primes, and of the square roots of the first 8."""
    primes, n = [], 2
    while len(primes) < 64:
        if all(n % p for p in primes):
            primes.append(n)
        n += 1

    def root(v, k):                                       # integer k-th root
        lo, hi = 0, 1 << 60
        while lo < hi:
            m = (lo + hi + 1) // 2
            lo, hi = (m, hi) if m**k <= v else (lo, m - 1)
        return lo
    return [root(p << 96, 3) & R.M32 for p in primes], [root(p << 64, 2) & R.M32 for p in primes[:8]]


def programs():
    text = b"The quick brown fox jumps over the lazy dog\0"
    k, h = constants()
    block = b"abc\x80" + bytes(52) + struct.pack(">Q", 24)
    rnd = [(i * 2654435761 ^ i * i * 40503 << 7) & R.M32 for i in range(1, 60)]
    ram = {str(0x700 // 4): list(struct.unpack(">16I", block)), str(0x400 // 4): rnd[:24], str(0x800 // 4): rnd[20:]}
    drom = {str(0x40 // 4): words(text[:12] + b"\0"), str(0x80 // 4): words(text), str(0x100 // 4): k, str(0x200 // 4): h}
    digits = [[(7 * i + 3) % 10 for i in range(20)] + [0] * 108, [(3 * i * i + 1) % 10 for i in range(20)] + [0] * 108] + [[0] * 128] * 6
    want = {"fib": "34\n", "crc": None, "sieve": "46\n4227\n", "sha": "ba7816bf\nf20015ad\n"}
    for i, (name, src) in enumerate((("fib", FIB), ("sort", SORT), ("crc", CRC), ("sieve", SIEVE), ("strings", STRINGS), ("gcd", GCD), ("matrix", MATRIX),
                                     ("longmul", LONGMUL), ("sha", SHA.replace("ROUNDS", "64")))):
        start = (0, 700, 5000, 20000, 33000, 40000, 50000, 60000, 64000)[i]
        a = Asm(src + PRINT, start)
        regs = [0] * 32
        regs[2] = 0x8000
        yield {"name": f"ordinary_{name}", "kind": "ordinary", "pc": R.ROM_BASE + 4 * start, "regs": regs, "rom": {str(start): [a.words[w] for w in range(start, a.at)]},
               "ram": ram, "drom": drom, "digits": digits, "max_tokens": 20000}, want.get(name)


if __name__ == "__main__":
    from run_common import emulator
    with open(sys.argv[1], "w") as f:
        for p, want in programs():
            cpu = emulator(p)
            n = len(cpu.run(20000))
            out = bytes(c for c in cpu.out if c < 256).decode()
            print(p["name"], n, "tokens", cpu.steps, "instructions, halted", cpu.halted, "fault", cpu.fault, "prints", repr(out))
            assert cpu.halted and not cpu.fault and (want is None or out == want), want
            p["max_tokens"] = n + 200
            f.write(json.dumps(p) + "\n")
