"""Own emulator of the RV32I base instructions, written from the instruction set manual, with the token records of the machine's trace format, an own
assembler and an own version of the predecoded word.  Nothing is imported from the project.

Tokens are numbered from 0 (the machine's first token)."""
M32 = 0xFFFFFFFF
FAM = [("V", 1 << 15), ("F0", 1 << 15), ("F1", 1 << 15), ("F2", 4), ("J", 1 << 16), ("R", 1 << 16), ("BYTE", 512), ("FLT", 8), ("HEX", 16), ("QS", 16), ("QD", 128),
       ("BD", 256), ("NT", 1), ("ST0", 1), ("ST1", 1), ("SS0", 1), ("SS1", 1), ("HALT", 1), ("GO", 1), ("SC", 1)]
BASE, _n = {}, 0
for _f, _s in FAM:
    BASE[_f] = _n
    _n += _s
SIZE = dict(FAM)


def tok(f, p=0):
    assert 0 <= p < SIZE[f], (f, p)
    return BASE[f] + p


def tname(t):
    for f, s in FAM:
        if BASE[f] <= t < BASE[f] + s:
            return f if s == 1 else f"{f}({t - BASE[f]})"
    return f"?{t}"


def s32(v):
    return v - (1 << 32) if v & 0x80000000 else v


def sx(v, n):
    v &= (1 << n) - 1
    return v - (1 << n) if v >> (n - 1) else v


# ---------------------------------------------------------------- assembler (R, I, S, B, U, J formats of the manual)
F3R = {"add": (0, 0), "sub": (0, 32), "sll": (1, 0), "slt": (2, 0), "sltu": (3, 0), "xor": (4, 0), "srl": (5, 0), "sra": (5, 32), "or": (6, 0), "and": (7, 0)}
F3M = {"mul": (0, 1), "mulh": (1, 1), "mulhsu": (2, 1), "mulhu": (3, 1), "div": (4, 1), "divu": (5, 1), "rem": (6, 1), "remu": (7, 1),
       "sh1add": (2, 16), "sh2add": (4, 16), "sh3add": (6, 16)}                   # M and Zba
F3I = {"addi": 0, "slti": 2, "sltiu": 3, "xori": 4, "ori": 6, "andi": 7}
F3L = {"lb": 0, "lh": 1, "lw": 2, "lbu": 4, "lhu": 5}
F3S = {"sb": 0, "sh": 1, "sw": 2}
F3B = {"beq": 0, "bne": 1, "blt": 4, "bge": 5, "bltu": 6, "bgeu": 7}


def asm(op, *a):
    if op in F3R:
        rd, r1, r2 = a
        return F3R[op][1] << 25 | r2 << 20 | r1 << 15 | F3R[op][0] << 12 | rd << 7 | 0x33
    if op in F3M:
        rd, r1, r2 = a
        return F3M[op][1] << 25 | r2 << 20 | r1 << 15 | F3M[op][0] << 12 | rd << 7 | 0x33
    if op in F3I:
        rd, r1, i = a
        return (i & 0xFFF) << 20 | r1 << 15 | F3I[op] << 12 | rd << 7 | 0x13
    if op in ("slli", "srli", "srai"):
        rd, r1, i = a
        return (32 if op == "srai" else 0) << 25 | (i & 31) << 20 | r1 << 15 | (1 if op == "slli" else 5) << 12 | rd << 7 | 0x13
    if op in F3L:
        rd, i, r1 = a
        return (i & 0xFFF) << 20 | r1 << 15 | F3L[op] << 12 | rd << 7 | 0x03
    if op in F3S:
        r2, i, r1 = a
        return (i >> 5 & 127) << 25 | r2 << 20 | r1 << 15 | F3S[op] << 12 | (i & 31) << 7 | 0x23
    if op in F3B:
        r1, r2, o = a
        return (o >> 12 & 1) << 31 | (o >> 5 & 63) << 25 | r2 << 20 | r1 << 15 | F3B[op] << 12 | (o >> 1 & 15) << 8 | (o >> 11 & 1) << 7 | 0x63
    if op in ("lui", "auipc"):
        rd, u = a
        return (u & 0xFFFFF) << 12 | rd << 7 | (0x37 if op == "lui" else 0x17)
    if op == "jal":
        rd, o = a
        return (o >> 20 & 1) << 31 | (o >> 1 & 1023) << 21 | (o >> 11 & 1) << 20 | (o >> 12 & 255) << 12 | rd << 7 | 0x6F
    if op == "jalr":
        rd, r1, i = a
        return (i & 0xFFF) << 20 | r1 << 15 | rd << 7 | 0x67
    return {"fence": 0x0FF0000F, "ebreak": 0x00100073, "ecall": 0x73}[op]


# ---------------------------------------------------------------- decoder
def dec(w):
    """(name, rd, rs1, rs2, immediate as a signed number); name None: not in the base set"""
    o, rd, f3, r1, r2, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
    if o == 0x33:
        for k, v in (*F3R.items(), *F3M.items()):
            if v == (f3, f7):
                return k, rd, r1, r2, 0
    elif o == 0x13:
        for k, v in F3I.items():
            if v == f3:
                return k, rd, r1, 0, sx(w >> 20, 12)
        if f3 == 1 and f7 == 0:
            return "slli", rd, r1, 0, r2
        if f3 == 5 and f7 in (0, 32):
            return ("srai" if f7 else "srli"), rd, r1, 0, r2
        return "illegal", 0, 0, 0, 0
    elif o == 0x03:
        for k, v in F3L.items():
            if v == f3:
                return k, rd, r1, 0, sx(w >> 20, 12)
        return "illegal", 0, 0, 0, 0
    elif o == 0x23:
        for k, v in F3S.items():
            if v == f3:
                return k, 0, r1, r2, sx(f7 << 5 | rd, 12)
        return "illegal", 0, 0, 0, 0
    elif o == 0x63:
        for k, v in F3B.items():
            if v == f3:
                return k, 0, r1, r2, sx((w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1, 13)
        return "illegal", 0, 0, 0, 0
    elif o in (0x37, 0x17):
        return ("lui" if o == 0x37 else "auipc"), rd, 0, 0, s32(w & 0xFFFFF000)
    elif o == 0x6F:
        return "jal", rd, 0, 0, sx((w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1, 21)
    elif o == 0x67 and f3 == 0:
        return "jalr", rd, r1, 0, sx(w >> 20, 12)
    elif o == 0x0F:
        return "fence", 0, 0, 0, 0
    elif w == 0x100073:
        return "ebreak", 0, 0, 0, 0
    elif w == 0:
        return "illegal", 0, 0, 0, 0
    return None, 0, 0, 0, 0


CODE0, WORDS = 0x40000, 1 << 16
UNUM = {n: i for i, n in enumerate("illegal lui auipc misa addi slti sltiu xori ori andi slli srli srai add sub sll slt sltu xor srl sra or and lb lh lw lbu lhu sb sh sw "
                                   "beq bne blt bge bltu bgeu jal jalr ecall ebreak fence mul mulh mulhsu mulhu div divu rem remu sh1add sh2add sh3add".split())}


def inside(t):
    return t % 4 == 0 and CODE0 <= t < CODE0 + 4 * WORDS


def packed(w, pc):
    """the predecoded word of a base instruction: byte 0 = number of the operation + 128 * s0; bytes 1, 2, 3 = 8 * five-bit slot + three spare bits"""
    n, rd, r1, r2, i = dec(w)
    a, b, c, s = rd, r1, r2, 0
    if n in ("lui", "auipc"):
        u = ((i if n == "lui" else pc + i) & M32) >> 12
        b, c, s = u % 32, u // 32 % 32, u // 1024
    elif n == "jal":
        t = pc + i & M32
        j = (t - CODE0 & M32) // 4 % 65536
        b, c, s = j % 32, j // 32 % 32, j // 1024 + (0 if inside(t) else 64)
    elif n in F3B:
        t = pc + i & M32
        k = (i // 4) % 2048 if i % 4 == 0 else (i >> 2) % 2048
        a, s = k % 32, k // 32 + (0 if inside(t) else 64)
    elif n in F3S:
        a, c, s = r2, i % 4096 % 32, i % 4096 // 32
    elif n in F3I or n in F3L or n in ("jalr", "slli", "srli", "srai"):
        c, s = i % 4096 % 32, i % 4096 // 32
    return UNUM[n] + 128 * (s & 1) + ((8 * a + (s >> 1 & 7)) << 8) + ((8 * b + (s >> 4 & 7)) << 16) + ((8 * c + (s >> 7 & 7)) << 24)


# ---------------------------------------------------------------- the machine
CAUSE = dict(illegal=0, ebreak=1, load_align=2, store_align=3, load_range=4, store_range=5, jump=6)


def value(v):
    s = s32(v)
    if -2 ** 14 <= s < 2 ** 14:
        return [tok("F0", v % 2 ** 15)]
    if -2 ** 29 <= s < 2 ** 29:
        return [tok("V", v % 2 ** 15), tok("F1", v // 2 ** 15 % 2 ** 15)]
    return [tok("V", v % 2 ** 15), tok("V", v // 2 ** 15 % 2 ** 15), tok("F2", v // 2 ** 30)]


def hexlen(v):
    """how many hexadecimal digits a number has"""
    n = 0
    while v:
        v //= 16
        n += 1
    return n


def quotient_record(op, a, b):
    """the tokens of a division before its result: the place of the first digit that is written (known from the lengths of the operands), then the hexadecimal
    digits of the quotient of the absolute values, the highest first; a divisor 0 has the quotient 0xFFFFFFFF"""
    signed = op in ("div", "rem")
    A = abs(s32(a)) if signed else a
    B = abs(s32(b)) if signed else b
    q = A // B if B else M32
    lb = hexlen(B - 1) if signed and s32(b) < 0 else hexlen(B)
    k0 = 0 if b == 0 else min(8, max(0, 7 - hexlen(a) + lb))
    assert q < 16 ** (8 - k0)
    return [tok("QS", k0)] + [tok("QD", 16 * k + q // 16 ** (7 - k) % 16) for k in range(k0, 8)]


class Emu:
    """rom: dict word index -> instruction word (missing: 0, which is illegal); ram, drom, text: dict or list of words; pc: address"""

    def __init__(self, rom, ram, drom, text, regs, pc, n=0):
        self.rom = rom
        self.mem = {}                                             # word address -> word, for the data memory as written
        self.ram0, self.drom, self.text = ram, drom, text
        self.x = [v & M32 for v in regs]
        self.x[0] = 0
        self.pc, self.n = pc, n
        self.touched = {"ram": {}, "drom": {}, "text": {}, "rom": set()}
        self.end = None                                            # why the run ended
        self.left = False                                          # the program counter has left the code memory

    def ramword(self, i):
        if i not in self.mem:
            self.mem[i] = self.ram0[i] if not isinstance(self.ram0, dict) else self.ram0.get(i, 0)
            self.touched["ram"][i] = self.mem[i]
        return self.mem[i]

    def record(self):
        """tokens of the next record; one instruction of the manual, or the refresh of the counter"""
        if self.n == 63:
            self.n = 0
            return [tok("R", (self.pc - CODE0) // 4 % 65536)]
        pc, x = self.pc, self.x
        if not inside(pc):
            self.left = True
            self.end = "left the code memory"
            return []
        i = (pc - CODE0) // 4
        self.touched["rom"].add(i)
        w = self.rom.get(i, 0)
        op, rd, r1, r2, imm = dec(w)
        if op is None:
            self.end = "outside the base set"
            return []
        a, b = x[r1], x[r2]

        def stop(why):
            self.end = why
            return [tok("FLT", CAUSE[why])] + [tok("HEX", int(h, 16)) for h in "%08x" % pc] + [tok("HALT")]

        def give(v):
            self.pc = pc + 4
            self.n += 1
            if rd == 0:
                return [tok("NT")]
            x[rd] = v & M32
            return value(v & M32)

        def go(t, link):
            if not inside(t):
                return stop("jump")
            if link and rd:
                x[rd] = pc + 4 & M32
            self.pc, self.n = t, 0
            return [tok("J", (t - CODE0) // 4)]
        if op in F3R or op in F3I or op in ("slli", "srli", "srai"):
            y = b if op in F3R else imm & M32
            o = op if op in F3R else {"sltiu": "sltu"}.get(op, op[:-1])
            sh = y & 31
            return give({"add": a + y, "sub": a - y, "sll": a << sh, "srl": a >> sh, "sra": s32(a) >> sh, "slt": int(s32(a) < s32(y)), "sltu": int(a < y),
                         "xor": a ^ y, "or": a | y, "and": a & y}[o])
        if op in F3M:
            sa, sb = s32(a), s32(b)
            if op in ("div", "divu", "rem", "remu"):
                if op in ("divu", "remu"):
                    q, r = (a // b, a % b) if b else (M32, a)
                elif sb == 0:
                    q, r = -1, sa
                else:
                    q = abs(sa) // abs(sb)                         # rounds towards 0; the overflow case wraps to itself
                    q = -q if (sa < 0) != (sb < 0) else q
                    r = sa - q * sb
                pre = quotient_record(op, a, b) if rd else []
                return pre + give(q if op in ("div", "divu") else r)
            return give({"mul": a * b, "mulh": sa * sb >> 32, "mulhsu": sa * b >> 32, "mulhu": a * b >> 32, "sh1add": 2 * a + b, "sh2add": 4 * a + b, "sh3add": 8 * a + b}[op])
        if op == "lui":
            return give(imm)
        if op == "auipc":
            return give(pc + imm)
        if op in F3B:
            t = {"beq": a == b, "bne": a != b, "blt": s32(a) < s32(b), "bge": s32(a) >= s32(b), "bltu": a < b, "bgeu": a >= b}[op]
            if t:
                return go(pc + imm & M32, False)
            self.pc = pc + 4
            self.n += 1
            return [tok("NT")]
        if op == "jal":
            return go(pc + imm & M32, True)
        if op == "jalr":
            return go((a + imm & M32) & ~1, True)
        if op in F3L or op in F3S:
            e, k = a + imm & M32, 1 << (F3L.get(op, F3S.get(op)) & 3)
            if e % k:
                return stop("load_align" if op in F3L else "store_align")
            if op in F3S:
                if e >= 0x8000:
                    return stop("store_range")
                old = self.ramword(e // 4)
                l = 8 * (e % 4)
                mask = ((1 << 8 * k) - 1) << l
                new = (old & ~mask & M32) | (b << l & mask)
                self.mem[e // 4] = new
                self.pc = pc + 4
                self.n += 1
                h = e // 64 % 2
                if k == 4:
                    return [tok("ST%d" % h)]
                return [tok("V", new % 2 ** 15), tok("V", new // 2 ** 15 % 2 ** 15), tok("V", new // 2 ** 30), tok("SS%d" % h)]
            if e < 0x8000:
                m = self.ramword(e // 4)
            elif 0x20000 <= e < 0x40000:
                q = (e - 0x20000) // 4
                m = self.drom[q] if not isinstance(self.drom, dict) else self.drom.get(q, 0)
                self.touched["drom"][q] = m
            elif 0x8000 <= e < 0x8800:                             # the text buffer: 80 rows of 16 bytes from 0x8010; the rest reads 0
                q = (e - 0x8000) // 4
                m = self.text.get(q, 0) if isinstance(self.text, dict) else self.text[q]
                self.touched["text"][q] = m
            else:
                return stop("load_range")
            v = m >> 8 * (e % 4) & ((1 << 8 * k) - 1)
            return give(v if op in ("lbu", "lhu", "lw") else sx(v, 8 * k))
        if op == "fence":
            self.pc = pc + 4
            self.n += 1
            return [tok("NT")]
        return stop(op)                                            # illegal, ebreak

    def run(self, limit):
        out = []
        while self.end is None and len(out) < limit:
            out += self.record()
        return out
