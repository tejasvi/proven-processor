"""The host's side of the machine, written from its format description: instruction decoding, the pre-decoded words of the code
memory, the initial recurrent states, the token table, and a plain RV32IM + Zba emulator that writes the expected token records.

Address map: RAM 32 KB at 0, text buffer 2 KB at 0x8000 (loads only), read-only data 128 KB at 0x20000, code 256 KB at 0x40000.
"""
import numpy as np

M32 = 0xFFFFFFFF
TOK0 = 248320                       # the machine's first token id in the model's vocabulary
RAM_WORDS, DROM_WORDS, ROM_WORDS = 1 << 13, 1 << 15, 1 << 16
TEXT_BASE, TEXT_BYTES, DROM_BASE, ROM_BASE = 0x8000, 0x800, 0x20000, 0x40000

# ---- tokens
FAMILIES = [("V", 1 << 15), ("F0", 1 << 15), ("F1", 1 << 15), ("F2", 4), ("J", 1 << 16), ("R", 1 << 16), ("BYTE", 512), ("FLT", 8),
            ("HEX", 16), ("QS", 16), ("QD", 128), ("BD", 256), ("NT", 1), ("ST0", 1), ("ST1", 1), ("SS0", 1), ("SS1", 1), ("HALT", 1),
            ("GO", 1), ("SC", 1)]
BASE, SIZE = {}, {}
_n = 0
for _f, _s in FAMILIES:
    BASE[_f], SIZE[_f] = _n, _s
    _n += _s
N_TOK = _n                          # 230,324


def T(family, payload=0):
    assert 0 <= payload < SIZE[family], (family, payload)
    return BASE[family] + payload


def name(t):
    """A readable name of a machine token number (counted from TOK0)."""
    for f, s in FAMILIES:
        if BASE[f] <= t < BASE[f] + s:
            return f if s == 1 else f"{f}({t - BASE[f]})"
    return f"?{t}"


def split(t):
    for f, s in FAMILIES:
        if BASE[f] <= t < BASE[f] + s:
            return f, t - BASE[f]
    return None, t


# ---- instructions
UOP = {n: i for i, n in enumerate(
    "illegal lui auipc misa addi slti sltiu xori ori andi slli srli srai add sub sll slt sltu xor srl sra or and lb lh lw lbu lhu sb sh sw "
    "beq bne blt bge bltu bgeu jal jalr ecall ebreak fence mul mulh mulhsu mulhu div divu rem remu sh1add sh2add sh3add".split())}
UOP.update(bmac=64, bmsb=65, bld=66, bget=67, bprd=68, bscan=69)
R_OPS = {(0, 0): "add", (0, 1): "sll", (0, 2): "slt", (0, 3): "sltu", (0, 4): "xor", (0, 5): "srl", (0, 6): "or", (0, 7): "and",
         (32, 0): "sub", (32, 5): "sra", (1, 0): "mul", (1, 1): "mulh", (1, 2): "mulhsu", (1, 3): "mulhu", (1, 4): "div", (1, 5): "divu",
         (1, 6): "rem", (1, 7): "remu", (16, 2): "sh1add", (16, 4): "sh2add", (16, 6): "sh3add"}
I_OPS = {0: "addi", 2: "slti", 3: "sltiu", 4: "xori", 6: "ori", 7: "andi"}
L_OPS = {0: "lb", 1: "lh", 2: "lw", 4: "lbu", 5: "lhu"}
S_OPS = {0: "sb", 1: "sh", 2: "sw"}
B_OPS = {0: "beq", 1: "bne", 4: "blt", 5: "bge", 6: "bltu", 7: "bgeu"}
B_FILE = {0: "bmac", 1: "bmsb", 2: "bld", 3: "bget", 4: "bscan"}
SHIFTI = {"slli", "srli", "srai"}
CSR_ZERO, CSR_MISA = {0xC00, 0xC01, 0xC02, 0xC80, 0xC81, 0xC82, 0xF14}, 0x301
MISA = 0x40001100


def sext(v, bits):
    v &= (1 << bits) - 1
    return v - (1 << bits) if v >> bits - 1 else v


def decode(w):
    """(name, rd, rs1, rs2, immediate) of a 32-bit instruction word; the name is 'illegal' for everything the machine refuses."""
    op, rd, f3, r1, r2, f7 = w & 127, w >> 7 & 31, w >> 12 & 7, w >> 15 & 31, w >> 20 & 31, w >> 25
    if op == 0x37 or op == 0x17:
        return ("lui" if op == 0x37 else "auipc"), rd, 0, 0, w & 0xFFFFF000
    if op == 0x6F:
        imm = (w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1
        return "jal", rd, 0, 0, sext(imm, 21)
    if op == 0x67 and f3 == 0:
        return "jalr", rd, r1, 0, sext(w >> 20, 12)
    if op == 0x63 and f3 in B_OPS:
        imm = (w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1
        return B_OPS[f3], 0, r1, r2, sext(imm, 13)
    if op == 0x03 and f3 in L_OPS:
        return L_OPS[f3], rd, r1, 0, sext(w >> 20, 12)
    if op == 0x23 and f3 in S_OPS:
        return S_OPS[f3], 0, r1, r2, sext(f7 << 5 | rd, 12)
    if op == 0x13:
        if f3 in I_OPS:
            return I_OPS[f3], rd, r1, 0, sext(w >> 20, 12)
        if f3 == 1 and f7 == 0:
            return "slli", rd, r1, 0, r2
        if f3 == 5 and f7 in (0, 32):
            return ("srai" if f7 else "srli"), rd, r1, 0, r2
    if op == 0x33 and (f7, f3) in R_OPS:
        return R_OPS[f7, f3], rd, r1, r2, 0
    if op == 0x0F:
        return "fence", 0, 0, 0, 0
    if w == 0x73:
        return "ecall", 0, 0, 0, 0
    if w == 0x100073:
        return "ebreak", 0, 0, 0, 0
    if op == 0x73 and f3 in (2, 3, 6, 7) and r1 == 0:  # a CSR read without a write
        csr = w >> 20
        if csr in CSR_ZERO:
            return "csr0", rd, 0, 0, 0
        if csr == CSR_MISA:
            return "misa", rd, 0, 0, MISA
    if op == 0x0B and f7 == 0 and f3 in B_FILE:
        return B_FILE[f3], rd, r1, r2, 0
    if op == 0x2B and f3 == 0:
        return "bprd", 0, 0, 0, (rd & 7) << 7 | (w >> 20 & 127)
    return "illegal", 0, 0, 0, 0


def in_code(a):
    return a % 4 == 0 and ROM_BASE <= a < ROM_BASE + 4 * ROM_WORDS


def rom_word(w, pc):
    """The word that stands in the machine's code memory for instruction word w at address pc.
    Byte 0: operation number, spare bit 0 in bit 7; bytes 1, 2, 3: a 5-bit register slot (RD, RS1, RS2) in bits 3 to 7 and the spare
    bits 1-3, 4-6, 7-9 in bits 0 to 2."""
    op, rd, r1, r2, imm = decode(w)
    spare = 0
    if op == "csr0":
        op, r1, r2 = "lui", 0, 0
    elif op == "misa":
        r1 = r2 = 0
    elif op in ("lui", "auipc"):
        up = ((imm + (pc if op == "auipc" else 0)) & M32) >> 12
        r1, r2, spare = up & 31, up >> 5 & 31, up >> 10
    elif op == "jal":
        t = (pc + imm) & M32
        i = (t - ROM_BASE) >> 2 & 0xFFFF
        r1, r2, spare = i & 31, i >> 5 & 31, i >> 10 | (0 if in_code(t) else 64)
    elif op in B_OPS.values():
        t = (pc + imm) & M32
        o = imm >> 2 & 0x7FF
        rd, spare = o & 31, o >> 5 | (0 if in_code(t) else 64)
    elif op in S_OPS.values():
        rd, r2, spare = r2, imm & 31, imm >> 5 & 127
    elif op in I_OPS.values() or op in L_OPS.values() or op == "jalr" or op in SHIFTI:
        r2, spare = imm & 31, imm >> 5 & 127
    elif op == "ecall":
        r1, r2 = 17, 10
    elif op == "bprd":
        rd, r2, spare = 0, imm & 31, (imm >> 5 & 3) | (imm >> 7) << 7
    return (UOP[op] | (spare & 1) << 7 | (rd << 3 | spare >> 1 & 7) << 8 | (r1 << 3 | spare >> 4 & 7) << 16
            | (r2 << 3 | spare >> 7 & 7) << 24)


# ---- the initial recurrent states (integers): layer -> 32 value heads x 128 rows x 128 columns
A_REF, A_BIT = 1 << 24, 1 << 7
REG_COL = []                        # the first column of each register bit in the register heads
_c = 2
for _i in range(32):
    REG_COL.append(_c)
    _c += (3 if _i < 15 else 2 if _i < 30 else 1) + (1 if 2 <= _i < 20 else 0)


def byte_table(S, words, first_head):
    """32-bit words as bytes: head, value head, row pair and column from the word index."""
    w = np.arange(len(words))
    head, x, p, half, k = w >> 11, w >> 10 & 1, w >> 4 & 63, w >> 3 & 1, w & 7
    for h in range(len(words) >> 11):
        S[(2 * (first_head + h)):(2 * (first_head + h) + 2), :, :2] = A_REF
    for b in range(4):
        S[2 * (first_head + head) + x, p + 64 * half, 2 + 32 * half + 4 * k + b] = words >> (8 * b) & 255


def initial_states(regs, ram, rom, drom, pc_word, digits=None, n=0):
    """regs: 32 values; ram, rom (pre-decoded), drom: arrays of 32-bit words; pc_word: the word index of the program counter;
    digits: 8 x 128 decimal digits of the long-number registers; n: how many instructions have passed since the last jump."""
    S = {L: np.zeros((32, 128, 128), dtype=np.int32) for L in range(11)}
    ram, rom, drom = (np.asarray(x, dtype=np.int64) for x in (ram, rom, drom))
    assert len(ram) == RAM_WORDS and len(rom) == ROM_WORDS and len(drom) == DROM_WORDS
    # layer 0: program counter (anchor = where the last jump went), the count 2^-n since then, two counters at 2^0
    pc_word -= n
    S[0][0, 0, :2] = A_REF
    for i in range(16):
        S[0][0, 0, 2 + i] = A_BIT * (pc_word >> i & 1)
    for h in (2, 4, 6):
        S[0][h, 0, 2] = A_BIT
        S[0][h, 1, :2] = A_REF
    if n:
        S[0] = S[0].astype(np.float64)
        S[0][2, 0, 2] = A_BIT * 2.0**-n
    # layers 2 and 3: code; layer 8: read-only data
    byte_table(S[2], rom[:1 << 15], 0)
    byte_table(S[3], rom[1 << 15:], 0)
    byte_table(S[8], drom, 0)
    # layer 4: registers (three read ports), quotient rows
    for port in (0, 2, 4):
        for r in range(1, 32):
            S[4][port, r, :2] = A_REF
            for i in range(32):
                S[4][port, r, REG_COL[i]] = A_BIT * (int(regs[r]) >> i & 1)
    S[4][6:14, 0, :2] = A_REF
    # layer 5: the long-number digits, two read ports
    d = np.zeros((8, 128), dtype=np.int64) if digits is None else np.asarray(digits)
    for port in (0, 8):
        S[5][port:port + 8, :, :2] = A_REF
        for b in range(4):
            S[5][port:port + 8, :, 2 + b] = A_BIT * (d >> b & 1)
    # layers 6 and 7: RAM (rows of zero words stay empty)
    w = np.nonzero(ram)[0]
    L, h, x, row = 6 + (w >> 12), w & 15, w >> 4 & 1, w >> 5 & 127
    for l_ in (6, 7):
        m = L == l_
        S[l_][2 * h[m] + x[m], row[m], 0] = A_REF
        S[l_][2 * h[m] + x[m], row[m], 1] = A_REF
        for i in range(32):
            S[l_][2 * h[m] + x[m], row[m], 2 + i] = A_BIT * (ram[w[m]] >> i & 1)
    return S


# ---- the emulator
FAULT = {"illegal": 0, "ebreak": 1, "misaligned load": 2, "misaligned store": 3, "load range": 4, "store range": 5, "jump": 6, "ecall": 7}


def value_tokens(v):
    v &= M32
    s = sext(v, 32)
    if -(1 << 14) <= s < 1 << 14:
        return [T("F0", v & 0x7FFF)]
    if -(1 << 29) <= s < 1 << 29:
        return [T("V", v & 0x7FFF), T("F1", v >> 15 & 0x7FFF)]
    return [T("V", v & 0x7FFF), T("V", v >> 15 & 0x7FFF), T("F2", v >> 30)]


def hexlen(v):
    return (v.bit_length() + 3) // 4


def alu(op, a, b):
    sa, sb = sext(a, 32), sext(b, 32)
    if op == "add": return a + b & M32
    if op == "sub": return a - b & M32
    if op == "sll": return a << (b & 31) & M32
    if op == "srl": return a >> (b & 31)
    if op == "sra": return sa >> (b & 31) & M32
    if op == "slt": return int(sa < sb)
    if op == "sltu": return int(a < b)
    if op == "xor": return a ^ b
    if op == "or": return a | b
    if op == "and": return a & b
    if op == "mul": return a * b & M32
    if op == "mulh": return (sa * sb >> 32) & M32
    if op == "mulhsu": return (sa * b >> 32) & M32
    if op == "mulhu": return a * b >> 32
    if op == "divu": return a // b if b else M32
    if op == "remu": return a % b if b else a
    if op in ("div", "rem"):
        if b == 0:
            return M32 if op == "div" else a
        q = abs(sa) // abs(sb) * (-1 if (sa < 0) != (sb < 0) else 1)   # rounds to zero; the overflow case wraps
        return (q if op == "div" else sa - q * sb) & M32
    if op in ("sh1add", "sh2add", "sh3add"): return (a << int(op[2])) + b & M32
    raise ValueError(op)


class Cpu:
    """rom: raw instruction words (a dict word index -> word; missing = 0, an illegal instruction)."""

    def __init__(self, rom, ram, drom, regs, pc, digits=None, text=None, printable=None, n=0):
        self.rom, self.ram, self.drom = rom, bytearray(np.asarray(ram, dtype="<u4").tobytes()), np.asarray(drom, dtype="<u4").tobytes()
        self.x = [int(v) & M32 for v in regs]
        self.x[0] = 0
        self.anchor, self.n = (pc - ROM_BASE >> 2) - n, n    # the program counter as the trace carries it
        self.dig = [[0] * 128 for _ in range(8)] if digits is None else [list(map(int, r)) for r in digits]
        self.text = bytearray(TEXT_BYTES) if text is None else bytearray(text)
        self.printable = printable                        # text token ids of the echo of a printed byte
        self.halted, self.steps, self.fault, self.out, self.count = False, 0, None, [], {}
        self.edge = None

    def load(self, a, n):
        if a < len(self.ram):
            return self.ram, a
        if TEXT_BASE <= a < TEXT_BASE + TEXT_BYTES:
            return self.text, a - TEXT_BASE
        if DROM_BASE <= a < DROM_BASE + 4 * DROM_WORDS:
            return self.drom, a - DROM_BASE
        return None, 0

    def record(self):
        """The tokens of the next record (machine tokens as numbers from 0; an echo of a printed byte as ('text', id))."""
        if self.n == 63:
            self.anchor, self.n = self.anchor + 63, 0
            if self.anchor >= ROM_WORDS:
                self.edge = "refresh past the end"
            return [T("R", self.anchor & 0xFFFF)]
        w = self.anchor + self.n
        if w >= ROM_WORDS:
            self.edge = "program counter past the end"
        pc = ROM_BASE + 4 * w
        op, rd, r1, r2, imm = decode(self.rom.get(w, 0))
        x, a, b = self.x, self.x[r1], self.x[r2]
        self.steps += 1
        self.count[op] = self.count.get(op, 0) + 1

        def fault(why):
            self.halted, self.fault = True, (why, pc)
            return [T("FLT", FAULT[why])] + [T("HEX", pc >> 28 - 4 * i & 15) for i in range(8)] + [T("HALT")]

        def write(v):
            self.n += 1
            if not rd:
                return [T("NT")]
            x[rd] = v & M32
            return value_tokens(v)

        def jump(t, link):
            if not in_code(t):
                return fault("jump")
            if link and rd:
                x[rd] = pc + 4 & M32
            self.anchor, self.n = (t - ROM_BASE) >> 2, 0
            return [T("J", self.anchor)]

        if op in ("lui", "csr0", "misa"):
            return write(imm)
        if op == "auipc":
            return write(pc + imm)
        if op == "jal":
            return jump(pc + imm & M32, True)
        if op == "jalr":
            return jump(a + imm & M32 & ~1, True)
        if op in B_OPS.values():
            sa, sb = sext(a, 32), sext(b, 32)
            if {"beq": a == b, "bne": a != b, "blt": sa < sb, "bge": sa >= sb, "bltu": a < b, "bgeu": a >= b}[op]:
                return jump(pc + imm & M32, False)
            self.n += 1
            return [T("NT")]
        if op in L_OPS.values():
            ea, n = a + imm & M32, {"b": 1, "h": 2, "w": 4}[op[1]]
            if ea % n:
                return fault("misaligned load")
            mem, o = self.load(ea, n)
            if mem is None:
                return fault("load range")
            v = int.from_bytes(mem[o:o + n], "little")
            return write(v if op.endswith("u") else sext(v, 8 * n))
        if op in S_OPS.values():
            ea, n = a + imm & M32, {"b": 1, "h": 2, "w": 4}[op[1]]
            if ea % n:
                return fault("misaligned store")
            if ea >= len(self.ram):
                return fault("store range")
            self.ram[ea:ea + n] = (b & (1 << 8 * n) - 1).to_bytes(n, "little")
            self.n += 1
            half = ea >> 6 & 1
            if n == 4:
                return [T(f"ST{half}")]
            v = int.from_bytes(self.ram[ea & ~3:(ea & ~3) + 4], "little")
            return [T("V", v & 0x7FFF), T("V", v >> 15 & 0x7FFF), T("V", v >> 30), T(f"SS{half}")]
        if op == "ecall":
            if x[17] == 1:
                return self.put(x[10] & 511)
            if x[17] == 93:
                self.halted = True
                self.n += 1
                return [T("HALT")]
            return fault("ecall")
        if op in ("ebreak", "illegal"):
            return fault(op)
        if op == "fence":
            self.n += 1
            return [T("NT")]
        if op in B_FILE.values() or op == "bprd":
            return self.digit_op(op, rd, a, b, imm)
        if op in ("div", "divu", "rem", "remu"):
            v = alu(op, a, b)
            if not rd:
                return write(v)
            neg = op in ("div", "rem")
            ua = -a & M32 if neg and a >> 31 else a
            ub = -b & M32 if neg and b >> 31 else b
            q = ua // ub if ub else M32
            # the first digit computed: from the hexadecimal lengths of a and of b (of ~b for a negative b), all eight for b = 0
            k0 = 0 if b == 0 else min(8, max(0, 7 - hexlen(a) + hexlen(~b & M32 if neg and b >> 31 else b)))
            return [T("QS", k0)] + [T("QD", k << 4 | q >> 28 - 4 * k & 15) for k in range(k0, 8)] + write(v)
        if op in SHIFTI or op in I_OPS.values():
            return write(alu(op.replace("i", "", 1) if op != "sltiu" else "sltu", a, imm & M32))
        return write(alu(op, a, b))

    def put(self, c):
        self.out.append(c)
        self.n += 1
        r = [T("BYTE", c)]
        if self.printable is not None:
            r.append(("text", self.printable[c] if c < len(self.printable) else -1))
        return r

    def digit_op(self, op, rd, a, b, imm):
        d = self.dig

        def mem(i):
            return self.ram[i & 0x7FFF]

        def end(toks, v):
            self.n += 1
            if not rd:
                return toks + [T("NT")]
            self.x[rd] = v
            return toks + value_tokens(v)

        if op == "bprd":
            return self.put(48 + d[imm >> 7][imm & 127])
        if op == "bscan":
            n = 0
            while n < 63 and 48 <= mem(a + n) <= 57:
                n += 1
            return end([T("SC")] * n, n)
        to, fr, ovw, n, off, m = b & 7, b >> 3 & 7, b >> 6 & 1, b >> 7 & 63, b >> 13 & 127, min(b >> 20 & 15, 9)
        if op == "bget":
            return end([], d[to][off])
        toks, c = [], 0
        for i in range(n):
            r = i + off
            old = d[to][r] if r < 128 else 0
            if op == "bld":
                v, c = min(mem(a - 1 - i) & 15, 9), 0
            elif op == "bmac":
                c, v = divmod((0 if ovw else old) + d[fr][i] * m + c, 10)
            else:
                q, v = divmod(old - d[fr][i] * m - c, 10)
                c = -q
            c &= 15                                       # four bits (only digits above 9 could need more)
            if r < 128:
                d[to][r] = v
            toks.append(T("BD", v | c << 4))
        return end(toks, c)

    def run(self, max_tokens):
        out = [T("GO")]
        while not self.halted and len(out) < max_tokens:
            out += self.record()
        return out


# ---- writing instructions
def enc_r(op, rd, r1, r2):
    f7, f3 = next(k for k, v in R_OPS.items() if v == op)
    return f7 << 25 | r2 << 20 | r1 << 15 | f3 << 12 | rd << 7 | 0x33


def enc_i(op, rd, r1, imm):
    if op in SHIFTI:
        return (32 if op == "srai" else 0) << 25 | (imm & 31) << 20 | r1 << 15 | (1 if op == "slli" else 5) << 12 | rd << 7 | 0x13
    t, o = (I_OPS, 0x13) if op in I_OPS.values() else (L_OPS, 0x03) if op in L_OPS.values() else ({0: "jalr"}, 0x67)
    return (imm & 0xFFF) << 20 | r1 << 15 | next(k for k, v in t.items() if v == op) << 12 | rd << 7 | o


def enc_s(op, src, base, imm):
    return (imm >> 5 & 127) << 25 | src << 20 | base << 15 | next(k for k, v in S_OPS.items() if v == op) << 12 | (imm & 31) << 7 | 0x23


def enc_b(op, r1, r2, off):
    return ((off >> 12 & 1) << 31 | (off >> 5 & 63) << 25 | r2 << 20 | r1 << 15 | next(k for k, v in B_OPS.items() if v == op) << 12
            | (off >> 1 & 15) << 8 | (off >> 11 & 1) << 7 | 0x63)


def enc_u(op, rd, upper):
    return (upper & 0xFFFFF) << 12 | rd << 7 | (0x37 if op == "lui" else 0x17)


def enc_j(rd, off):
    return (off >> 20 & 1) << 31 | (off >> 1 & 1023) << 21 | (off >> 11 & 1) << 20 | (off >> 12 & 255) << 12 | rd << 7 | 0x6F


def enc_file(op, rd, r1, r2):
    return r2 << 20 | r1 << 15 | next(k for k, v in B_FILE.items() if v == op) << 12 | rd << 7 | 0x0B


def enc_bprd(dreg, k):
    return (k & 127) << 20 | (dreg & 7) << 7 | 0x2B


ECALL, EBREAK, FENCE, NOP = 0x73, 0x100073, 0x0FF0000F, 0x13


def li(rd, v):
    """One or two instructions that load a 32-bit value."""
    v &= M32
    lo = sext(v, 12)
    up = (v - lo & M32) >> 12
    if not up:
        return [enc_i("addi", rd, 0, lo)]
    return [enc_u("lui", rd, up)] + ([enc_i("addi", rd, rd, lo)] if lo else [])
