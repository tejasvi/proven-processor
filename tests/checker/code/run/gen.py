"""Own programs in the base set, chosen to be nasty; own emulator; input for the Lean step function.
usage: python3 gen.py OUT_DIR SEED PER_KIND
writes progs.pkl (for the model), lean_in.txt (only the memory words that the program touches; all others read 0xDEADBEEF there), expect.pkl"""
import os, pickle, random, sys
sys.path.insert(0, sys.path[0])
import emu
from emu import asm as A

out, seed, per = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
os.makedirs(out, exist_ok=True)
R = random.Random(seed)
M32 = 0xFFFFFFFF
EDGE = [0, 1, 2, 3, 4, 31, 32, 33, 0x7F, 0x80, 0xFF, 0x100, 0x3FFF, 0x4000, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x1FFFFFFF, 0x20000000, 0x3FFFFFFF, 0x40000000, 0x7FFFFFFF, 0x80000000,
        0x80000001, 0xDFFFFFFF, 0xE0000000, 0xFFFF7FFF, 0xFFFF8000, 0xFFFFBFFF, 0xFFFFC000, 0xFFFFFFFE, 0xFFFFFFFF, 0x55555555, 0xAAAAAAAA]


def val():
    k = R.random()
    return R.choice(EDGE) if k < 0.4 else R.getrandbits(32) if k < 0.75 else R.getrandbits(R.randrange(1, 32))


def regs():
    return [0] + [val() for _ in range(31)]


reg = lambda: R.randrange(32)
imm12 = lambda: R.choice([0, 1, -1, 2047, -2048, 31, 32, -32, 7]) if R.random() < 0.3 else R.randrange(-2048, 2048)


def alu(rd=None):
    rd = reg() if rd is None else rd
    k = R.choice([*emu.F3R, *emu.F3R, *emu.F3I, "slli", "srli", "srai", "lui", "auipc"])
    if k in emu.F3R:
        return A(k, rd, reg(), reg())
    if k in emu.F3I:
        return A(k, rd, reg(), imm12())
    if k in ("lui", "auipc"):
        return A(k, rd, R.choice([0, 1, 0x80000, 0xFFFFF, 0x7FFFF, R.getrandbits(20)]))
    return A(k, rd, reg(), R.randrange(32))


class Prog:
    def __init__(self, kind, start=None):
        self.kind, self.rom, self.regs, self.n0 = kind, {}, regs(), 0
        self.w = self.start = R.randrange(100, 60000) if start is None else start
        self.ram, self.drom, self.text = {}, {}, {}

    def put(self, *ws):
        for w in ws:
            assert self.w not in self.rom and 0 <= self.w < 65536
            self.rom[self.w] = w
            self.w += 1

    def at(self, w):
        self.w = w

    def pc(self, w=None):
        return 0x40000 + 4 * (self.w if w is None else w)

    def li(self, rd, v):
        v &= M32
        lo = emu.sx(v, 12)
        self.put(A("lui", rd, (v - lo & M32) >> 12), A("addi", rd, rd, lo))


def fill(p, frac=0.8):
    for i in range(8192):
        if R.random() < frac:
            p.ram[i] = R.choice(EDGE) if R.random() < 0.2 else R.getrandbits(32)
    for i in range(0, 32768):
        if R.random() < frac:
            p.drom[i] = R.getrandbits(32)


def end(p):
    p.put(R.choice([A("ebreak"), 0, A("jalr", reg(), 0, 2), A("sb", reg(), -1, 0), A("lw", reg(), -4, 0)]))


def k_alu():
    p = Prog("alu")
    p.put(*[alu() for _ in range(R.randrange(60, 140))])
    end(p)
    return p


def k_x0():
    """register 0 as target and source of everything"""
    p = Prog("x0")
    fill(p, 0.3)
    p.regs[1], p.regs[2] = 4 * R.randrange(8192), 0x20000 + 4 * R.randrange(32768)
    for _ in range(50):
        c = R.randrange(9)
        if c == 0:
            p.put(alu(0))
        elif c == 1:
            p.put(A(R.choice(["lb", "lh", "lw", "lbu", "lhu"]), 0, 0, R.choice([1, 2])))
        elif c == 2:
            p.put(A(R.choice([*emu.F3R]), R.randrange(3, 32), 0, reg()), A(R.choice([*emu.F3R]), R.randrange(3, 32), reg(), 0))
        elif c == 3:
            p.put(A(R.choice(["sb", "sh", "sw"]), 0, 4 * R.randrange(500), 0))
        elif c == 4:
            p.put(A("lw", R.randrange(3, 32), 4 * R.randrange(500), 0))
        elif c == 5:
            p.put(A("jal", 0, 4))
        elif c == 6:
            t = p.pc() + 8                                          # auipc x3, then a jump without a link to the next word
            p.put(A("auipc", 3, 0), A("jalr", 0, 3, 8 + R.randrange(2)))
        elif c == 7:
            p.put(A(R.choice([*emu.F3B]), 0, 0, 4), A(R.choice([*emu.F3B]), R.randrange(1, 32), 0, 4))
        else:
            p.put(A("lui", 0, R.getrandbits(20)), A("auipc", 0, R.getrandbits(20)), A("fence"))
    end(p)
    return p


BORDER = [0x0, 0x4, 0x3C, 0x40, 0x44, 0x7C, 0x80, 0x3FF8, 0x3FFC, 0x4000, 0x4004, 0x7FC0, 0x7FF0, 0x7FF8, 0x7FFC]


def k_mem():
    p = Prog("mem")
    fill(p, R.choice([0.0, 0.3, 0.9]))
    for i in range(1, 10):
        p.regs[i] = R.choice(BORDER) if R.random() < 0.6 else 4 * R.randrange(8192)
    for i in range(10, 14):
        p.regs[i] = 0x20000 + R.choice([0, 4, 0x1FFFC, 0x1FFF8, 4 * R.randrange(32768)])
    p.regs[14] = 0x8000 + 4 * R.randrange(512)
    stay = lambda e, lo, hi, k: lo <= e and e + k <= hi and e % k == 0
    for _ in range(R.randrange(40, 90)):
        c = R.random()
        base = R.randrange(1, 10) if c < 0.75 else R.randrange(10, 14) if c < 0.95 else 14
        b = p.regs[base]
        lo, hi = (0, 0x8000) if base < 10 else (0x20000, 0x40000) if base < 14 else (0x8000, 0x8800)
        while True:
            op = R.choice(["lb", "lh", "lw", "lbu", "lhu"] + (["sb", "sh", "sw"] * 2 if base < 10 else []))
            k = 1 << (emu.F3L.get(op, emu.F3S.get(op)) & 3)
            i = R.choice([0, 1, 2, 3, 4, -4, 8, 60, 64, -64]) if R.random() < 0.6 else R.randrange(-2048, 2048)
            if stay(b + i, lo, hi, k):
                break
        r = R.randrange(15, 32) if op[0] == "l" else reg()
        p.put(A(op, r, i, base))
        if R.random() < 0.25:
            p.put(A(R.choice(["add", "xor", "sub"]), R.randrange(15, 32), R.randrange(15, 32), R.randrange(15, 32)))
    end(p)
    return p


def k_border():
    """one access at an interesting address; the program has to end with the right fault or to go on"""
    p = Prog("border")
    fill(p, 0.5)
    e = R.choice([0x7FFC, 0x7FFD, 0x7FFE, 0x7FFF, 0x8000, 0x8001, 0x8002, 0x8004, 0x800F, 0x8010, 0x850C, 0x850F, 0x8510, 0x87FC, 0x87FF, 0x8800, 0x8801, 0x8802, 0xFFFF, 0x10000, 0x10001,
                  0x1FFFC, 0x1FFFF, 0x20000, 0x20001, 0x3FFFC, 0x3FFFF, 0x40000, 0x40001, 0x40004, 0x7FFFC, 0x80000, 0x7FFFFFFC, 0x80000000, 0x80007FFC, 0xFFFF8000, 0xFFFFFFFC, 0xFFFFFFFF,
                  0x00100000, 0x00020000 | 1 << 18, 0x00020000 | 1 << 31, 0x8010 | 1 << 16, 0x8010 | 1 << 20, 0x7FFC | 1 << 15 | 1 << 16, 0x0, 0x1, 0x2, 0x3])
    for op in R.sample(["lb", "lh", "lw", "lbu", "lhu", "sb", "sh", "sw"], 8):
        i = imm12()
        p.li(1, e - i)
        p.put(A(op, R.choice([0, 2, 3, 4, 5]) if op[0] == "l" else reg(), i, 1), A("addi", 6, 6, 1))
        e2 = R.choice([e, e, e ^ 1, e ^ 2])
        e = e2
    end(p)
    return p


def k_jump():
    """loops, calls, tables, all conditions with near and equal operands"""
    p = Prog("jump")
    cnt = R.randrange(2, 8)
    p.li(5, cnt)
    top = p.w
    for _ in range(R.randrange(1, 12)):
        p.put(alu(R.randrange(6, 20)))
    p.put(A("addi", 5, 5, -1), A(R.choice(["bne", "bltu", "blt"]) if False else "bne", 5, 0, 4 * (top - p.w - 1)))
    for _ in range(R.randrange(8, 20)):
        a, b = val(), val()
        if R.random() < 0.5:
            b = (a + R.randrange(-1, 2)) & M32
        r1, r2 = R.sample(range(20, 30), 2)
        p.li(r1, a)
        p.li(r2, b)
        skip = R.randrange(1, 4)
        p.put(A(R.choice([*emu.F3B]), r1, r2, 4 * (skip + 1)), *[alu(R.randrange(6, 20)) for _ in range(skip)])
    # a call and a return, with odd targets
    ret = p.w
    p.put(A("jal", 1, 4 * 3), alu(R.randrange(6, 20)), A("jal", 0, 4 * 4))
    p.put(alu(R.randrange(6, 20)), alu(R.randrange(6, 20)), A("jalr", R.choice([0, 2, 1]), 1, R.randrange(2)))
    p.put(alu(R.randrange(6, 20)))
    # a far computed jump
    far = R.choice([0, 1, 65535, 65534, 65000, 40, R.randrange(100, 60000)])
    while any(far + i in p.rom for i in range(4)):
        far += 7
    imm = imm12()
    p.li(3, 0x40000 + 4 * far - imm + R.randrange(2))
    p.put(A("jalr", R.choice([0, 3, 4]), 3, imm))
    if far < 65534:
        p.at(far)
        p.put(alu(R.randrange(6, 20)))
        end(p)
    elif far == 65535:
        p.at(far)
        end(p)
    else:
        p.at(far)
        p.put(alu(R.randrange(6, 20)))
        end(p)
    return p


def k_badjump():
    """targets outside the code memory or not a multiple of four, static and computed"""
    c = R.randrange(7)
    near0, nearend = R.randrange(1, 300), 65535 - R.randrange(1, 300)
    p = Prog("badjump", near0 if c in (0, 1) else nearend if c in (2, 3) else None)
    p.put(alu(R.randrange(6, 20)))
    if c == 0:
        p.put(A("beq", 0, 0, -4 * (p.w + R.randrange(1, 100))))
    elif c == 1:
        p.put(A("jal", R.choice([0, 1]), -4 * (p.w + R.randrange(1, 100))))
    elif c == 2:
        p.put(A("bne", 1, 0, 4 * (65536 - p.w + R.randrange(0, 100))) if p.regs[1] else A("beq", 0, 0, 4 * (65536 - p.w + R.randrange(0, 100))))
    elif c == 3:
        p.put(A("jal", R.choice([0, 1]), 4 * (65536 - p.w + R.randrange(0, 1000))))
    elif c == 4:
        p.put(A("beq", 0, 0, 4 * R.randrange(-100, 100) + 2))
    elif c == 5:
        p.put(A("jal", R.choice([0, 1]), 4 * R.randrange(-20000, 20000) + 2))
    else:
        t = R.choice([0x3FFFC, 0x3FFFF, 0x40002, 0x40003, 0x7FFFE, 0x80000, 0x80001, 0xC0000, 0, 4, 0xFFFFFFFC, 0x80040000, 0x140000, 0x40000 | 1 << 24])
        i = imm12()
        p.li(3, t - i)
        p.put(A("jalr", R.choice([0, 1, 3]), 3, i))
    # a not-taken branch with a bad target must go on
    if R.random() < 0.5:
        w = p.w - 1
        old = p.rom.pop(w)
        p.at(w)
        p.put(A("bne", 0, 0, 4 * R.randrange(-100, 100) + 2), A("bltu", 1, 0, -4 * min(p.w + 5, 1000)), A("fence"))
        t = emu.dec(old)
        if t[0] in ("jalr",):
            p.put(old)
        else:
            p.put(A("beq", 0, 0, 2))
    if p.w < 65536 and p.w not in p.rom:
        p.put(A("ebreak"))
    return p


def k_refresh():
    """the counter: straight pieces around 63, faults, branches and stores next to the refresh, a start with the counter above 0"""
    p = Prog("refresh")
    p.n0 = R.choice([0, 0, 1, 30, 61, 62, 63])
    fill(p, 0.2)
    m = R.choice([60, 61, 62, 63, 64, 65, 125, 126, 127, 189, 190]) - (p.n0 if R.random() < 0.5 else 0)
    for i in range(max(m, 1)):
        c = R.random()
        p.put(alu(R.randrange(1, 32)) if c < 0.7 else A(R.choice(["sw", "sh", "sb"]), reg(), 4 * R.randrange(500), 0) if c < 0.85 else A("lw", reg(), 4 * R.randrange(500), 0) if c < 0.95 else A("bne", 0, 0, 8))
    c = R.randrange(7)
    if c == 0:
        p.put(A("jal", 1, 8), A("ebreak"), alu(2), A("jalr", 1, 1, 0))
    elif c == 1:
        p.put(A("beq", 0, 0, 8), A("ebreak"), alu(2))
    elif c == 2:
        p.put(A("sb", 1, 5, 0), A("lb", 1, 5, 0))
    elif c == 3:
        p.put(A("lh", 1, 1, 0))
    elif c == 4:
        p.put(A("jalr", 1, 0, 0))
    elif c == 5:
        p.put(A("auipc", 1, 0), A("jalr", 1, 1, 8), alu(2))
    end(p)
    return p


def k_last():
    """the last words of the code memory: calls, faults and links there"""
    c = R.randrange(8)
    p = Prog("last", 65536 - R.choice([1, 2, 3, 5, 9, 40, 62, 63, 64, 70]) if c < 5 else None)
    if c < 5:
        while p.w < 65535:
            p.put(alu(R.randrange(3, 32)))
        back = R.randrange(100, 200)
        if c == 0:
            p.put(A("ebreak"))
        elif c == 1:
            p.put(A("jal", R.choice([0, 1, 2]), 4 * (65500 - 65535)) if 65500 not in p.rom else A("ebreak"))
            if 65500 not in p.rom:
                p.at(65500)
                p.put(A("sub", 4, 1, 2), A("ebreak"))
        elif c == 2:
            p.put(A("sw", 1, 2047, 0))
        elif c == 3:
            p.put(A("beq", 0, 0, 4))                                # target just behind the end: a fault
        else:
            p.put(A("lw", 1, 1, 0))
    else:
        d = R.randrange(3)
        t = 65535 - d
        p.li(1, 0x40000 + 4 * t)
        p.put(A("jalr", 2, 1, 0))
        p.at(t)
        while p.w < 65535:
            p.put(alu(R.randrange(3, 32)))
        p.put([A("ebreak"), A("jalr", 5, 2, 0), 0][c - 5])
        if c == 6:
            p.at(emu.CODE0 * 0 + p.start + 3)
            p.put(A("ebreak"))
    return p


def k_storeload():
    """stores and loads of the same few words close together"""
    p = Prog("storeload")
    fill(p, R.choice([0.0, 0.5]))
    b = R.choice([0x0, 0x3C, 0x7FF0, 0x3FF8, 4 * R.randrange(8000)])
    p.regs[1] = b
    for _ in range(R.randrange(40, 80)):
        op = R.choice(["sb", "sh", "sw", "lb", "lh", "lw", "lbu", "lhu"])
        k = 1 << (emu.F3L.get(op, emu.F3S.get(op)) & 3)
        p.put(A(op, R.randrange(2, 32), k * R.randrange(16 // k), 1))
    end(p)
    return p


def k_wrap():
    """programs that run past the last word of the code memory (outside the domain of the claim; the machine is known to go on at the first word)"""
    p = Prog("wrap", 65536 - R.choice([1, 2, 3, 5, 9, 40, 61, 62, 63, 64, 70]))
    c = R.randrange(5)
    while p.w < 65535:
        p.put(alu(R.randrange(3, 32)))
    p.put([alu(3), A("sw", 1, 40, 0), A("bne", 0, 0, 8), A("fence"), A("jal", 1, 4 * (100 - 65535))][c])
    if c < 4:
        p.at(0)
        p.put(alu(4), A("auipc", 5, 1), A("jal", 6, 8), A("ebreak"), alu(7))
        p.put(R.choice([A("ebreak"), A("lw", 1, 1, 0), A("jalr", 0, 0, 0)]))
    return p


def k_muldiv():
    """multiplications, divisions and shifted additions with operands at the edges, near and equal ones, register 0 as target and source"""
    p = Prog("muldiv")
    for i in range(1, 32):
        c = R.random()
        p.regs[i] = R.choice(EDGE) if c < 0.4 else R.getrandbits(R.randrange(1, 33)) if c < 0.8 else (-R.getrandbits(R.randrange(1, 32))) & M32
    for i in range(0, 8, 2):
        q = R.getrandbits(R.randrange(1, 17))
        p.regs[20 + i] = q * R.randrange(1, 1 << R.randrange(1, 16)) + R.choice([-1, 0, 1]) & M32       # near multiples
        p.regs[21 + i] = q
    for _ in range(R.randrange(30, 50)):
        op = R.choice([*emu.F3M, "div", "divu", "rem", "remu"])
        p.put(A(op, R.choice([0, *range(1, 16)]), R.choice([0, reg(), reg(), reg(), reg(), reg()]), R.choice([0, reg(), reg(), reg(), reg(), reg()])))
        if R.random() < 0.15:
            p.put(alu(R.randrange(1, 32)))
    end(p)
    return p


def k_loop():
    """programs that never end"""
    p = Prog("loop")
    c = R.randrange(6)
    if c == 0:
        p.put(A("jal", R.choice([0, 1]), 0))
    elif c == 1:
        p.put(A("beq", 0, 0, 0))
    elif c == 2:
        p.li(5, p.pc() + 8)
        p.put(A("jalr", R.choice([0, 5]), 5, 0))
    elif c == 3:
        top = p.w
        for _ in range(R.choice([1, 5, 61, 62, 63])):
            p.put(alu(R.randrange(1, 32)))
        p.put(A("jal", 1, 4 * (top - p.w)))
    elif c == 4:
        p.regs[1], p.regs[2] = 4 * R.randrange(100), 0
        top = p.w
        p.put(A("lw", 3, 0, 1), A("addi", 3, 3, R.randrange(1, 5000)), A("sw", 3, 0, 1), A("addi", 2, 2, 1), A("sb", 2, 5, 1), A("lbu", 4, 5, 1), A("jal", 0, 4 * (top - p.w - 6)))
    else:
        p.put(A("fence"), A("jal", 0, -4))
    return p


PAIRS = [(op, a, b) for op in emu.F3M for a in (0, 1, 2, 0xF, 0x10, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 0xFFFFFFF0, 0x12345678) for b in (0, 1, 2, 0x10, 0x7FFFFFFF, 0x80000000, 0x80000001, 0xFFFFFFFF, 0xFFFFFFFE)]
R.shuffle(PAIRS)


def k_divedge():
    """every M and Zba operation on every pair of 11 x 9 edge values, the overflow case and the divisor 0 among them"""
    p = Prog("divedge")
    for _ in range(34):
        if PAIRS:
            op, a, b = PAIRS.pop()
            p.li(1, a)
            p.li(2, b)
            p.put(A(op, 3, 1, 2))
    end(p)
    return p


KINDS = [k_divedge] if os.environ.get("ONLY") == "divedge" else [k_muldiv, k_loop, k_wrap, k_alu, k_x0, k_mem, k_border, k_jump, k_badjump, k_refresh, k_last, k_storeload]
progs, exp = [], []
lean = open(f"{out}/lean_in.txt", "w")
for kf in KINDS:
    for i in range(per):
        p = kf()
        name = f"{p.kind}{seed}_{i:03d}"
        e = emu.Emu(p.rom, p.ram, p.drom, p.text, p.regs, 0x40000 + 4 * p.start, p.n0)
        t = e.run(250 if p.kind == "loop" else 700)
        assert e.end not in ("outside the base set", None) or p.kind == "loop", (name, e.end, hex(e.pc))
        progs.append(dict(name=name, regs=p.regs, start=p.start, n0=p.n0, rom={w: emu.packed(v, 0x40000 + 4 * w) for w, v in p.rom.items()}, raw=p.rom, ram=p.ram, drom=p.drom, text=p.text))
        exp.append(dict(name=name, toks=t, end=e.end, regs=e.x, mem=dict(e.mem), pc=e.pc, n=e.n))
        lean.write(f"P {name} {p.start - p.n0} {p.n0} {len(t) + (0 if p.kind == 'loop' else 60)}\nG {' '.join(map(str, p.regs))}\n")
        for w in sorted(set(p.rom) if e.left else set(e.touched['rom'])):
            lean.write(f"C {w} {emu.packed(p.rom.get(w, 0), 0x40000 + 4 * w)}\n")
        for c, k in (("M", "ram"), ("D", "drom"), ("Q", "text")):
            for w, v in e.touched[k].items():
                lean.write(f"{c} {w} {v}\n")
        lean.write("E\n")
pickle.dump(progs, open(f"{out}/progs.pkl", "wb"))
pickle.dump(exp, open(f"{out}/expect.pkl", "wb"))
from collections import Counter
print("programs", len(progs), "tokens", sum(len(x["toks"]) for x in exp), "longest", max(len(x["toks"]) for x in exp))
print("ends:", dict(Counter(x["end"] for x in exp)))
