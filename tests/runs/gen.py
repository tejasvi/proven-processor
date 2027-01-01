"""Random programs for the comparison of circuit and model.

    python gen.py KIND FIRST_SEED COUNT TOKENS OUT.jsonl [KIND FIRST COUNT TOKENS ...]

Every program is written while the emulator executes it, so that addresses, branches and loops can be chosen from the actual register
values.  Kinds: alu, mem, div, jump, digits, mix, fault, long."""
import json
import os
import random
import sys

import rvhost as R
from run_common import emulator

M32 = R.M32
SPECIAL = [0, 1, 2, 3, 7, 8, 15, 16, 255, 256, 0x7FFF, 0x8000, 0xFFFF, 0x10000, 0x3FFF, 0x4000, 0x1FFFFFFF, 0x20000000, 0x7FFFFFFF, 0x80000000, 0x80000001,
           0xFFFFFFFF, 0xFFFFFFFE, 0xFFFFC000, 0xFFFFBFFF, 0xE0000000, 0xDFFFFFFF, 0x55555555, 0xAAAAAAAA, 0xF0F0F0F0, 0x0F0F0F0F, 0xFFFF0000,
           0x0000FFFF, 0x01010101, 0x10101010, 0x11111111, 0x88888888, 0x77777777, 0xEEEEEEEE, 0x99999999, 0x66666666]
RR = [op for op in R.R_OPS.values() if op not in ("div", "divu", "rem", "remu", "mul", "mulh", "mulhsu", "mulhu")]
MUL, DIV = ["mul", "mulh", "mulhsu", "mulhu"], ["div", "divu", "rem", "remu"]
IMM = list(R.I_OPS.values()) + ["slli", "srli", "srai"]
WEIGHTS = {  # kind -> weights of the instruction groups
    "alu": dict(rr=30, ri=26, up=5, mul=16, li=7, csr=1, fence=1, brn=5, loop=1.0, jump=1),
    "mem": dict(rr=6, ri=6, up=1, li=8, load=36, store=30, ptr=5, jump=2, brn=2),
    "div": dict(rr=6, ri=6, li=22, div=50, jump=2, mul=4),
    "jump": dict(rr=8, ri=10, up=5, li=10, brn=18, jump=36, call=6, loop=1.5),
    "digits": dict(ri=4, li=6, file=34, prt=8, jump=1, store=4, load=2, div=7),
    "mix": dict(rr=16, ri=16, up=3, mul=8, div=6, li=8, load=14, store=12, ptr=2, brn=6, jump=5, call=1, loop=0.4, csr=0.5, fence=0.5, prt=1.5, file=1.5),
    "text": dict(rr=6, ri=6, li=6, load=60, store=4, ptr=6, prt=14, jump=1),
    "hexdigits": dict(ri=4, li=4, file=40, jump=1),
    "scan": dict(ri=2, li=2, file=40, jump=1),
    "words": dict(rr=4, ri=4, li=3, load=60, ptr=8, jump=1),
    "cross": dict(rr=24, ri=24, up=8, li=8, brn=4, csr=1, load=4, store=4),
    "long": dict(rr=30, ri=30, up=4, mul=10, div=6, li=8, load=12, store=8, ptr=1, brn=5, csr=1, fence=1),
}


_TEXT = None


def text_bytes():
    global _TEXT
    if _TEXT is None:
        import numpy as np
        _TEXT = np.load(os.environ.get("TEXT_BYTES", "text_bytes.npy"))
    return _TEXT


def value(g):
    k = g.random()
    if k < 0.30:
        return g.getrandbits(32)
    if k < 0.50:
        n = g.randrange(1, 32)
        return g.randrange(-(1 << n), 1 << n) & M32
    if k < 0.65:
        return g.choice(SPECIAL)
    if k < 0.80:                                   # few non-zero hexadecimal digits
        v = 0
        for _ in range(g.randrange(1, 5)):
            v |= g.randrange(16) << 4 * g.randrange(8)
        return v
    if k < 0.90:                                   # digits F and 0 mostly
        return sum(g.choice((0, 15, 15, 0, g.randrange(16))) << 4 * i for i in range(8))
    return ((1 << g.randrange(32)) + g.randrange(-2, 3)) & M32


class Gen:
    def __init__(self, kind, seed, tokens):
        self.g = g = random.Random(f"{kind}/{seed}")
        self.kind, self.want = kind, tokens
        self.p = {"name": f"{kind}{seed:04d}", "kind": kind, "seed": seed, "regs": [0] + [value(g) for _ in range(31)], "rom": {},
                  "fill": {"ram": g.getrandbits(30), "drom": g.getrandbits(30)}}
        regs = list(range(1, 32))
        g.shuffle(regs)
        self.ptr = regs[:3]                         # registers that keep addresses: RAM, RAM, read-only data
        self.data = [r for r in regs[3:] if r not in (10, 17)]
        self.used = set()
        self.at, self.end = self.free(g.randrange(8, 60))
        self.p["pc"] = R.ROM_BASE + 4 * self.at
        if kind == "words":                         # read-only data with small, large and special words, reached by all loads
            self.spots = [g.randrange(0, R.DROM_WORDS - 16) for _ in range(12)]
            self.p["drom"] = {str(a): [value(g) for _ in range(16)] for a in self.spots}
        self.p["regs"][self.ptr[0]] = self.address(0)
        self.p["regs"][self.ptr[1]] = self.address(0)
        self.p["regs"][self.ptr[2]] = self.address(1)
        if kind == "text":
            self.text(g)
        if kind == "scan":                          # every byte of the RAM is a digit: scans and loads of digits from any address
            self.p["fill"]["ram_digits"] = 1
        if kind == "words":
            for i in range(3):
                self.p["regs"][self.ptr[i]] = self.address(1)
        if kind in ("digits", "mix", "hexdigits"):
            top = 16 if kind == "hexdigits" else 10     # hexdigits: digits above 9, which no program can write itself
            self.p["digits"] = [[g.randrange(top) if g.random() < 0.7 else g.choice((0, top - 1)) for _ in range(128)] for _ in range(8)]
            self.strings = {}
            for a in (512, 1000, 3000, 7000):       # runs of ASCII digits of several lengths in RAM
                n = g.choice((0, 1, 2, 5, 17, 40, 62, 63, 64, 70))
                b = [g.randrange(1, 48)] + [48 + g.randrange(10) for _ in range(n)] + [g.randrange(58, 256)]
                b += [g.randrange(256) for _ in range(-len(b) % 4)]
                self.strings[a] = n
                self.p.setdefault("ram", {})[str(a)] = [int.from_bytes(bytes(b[i:i + 4]), "little") for i in range(0, len(b), 4)]
        self.cpu = emulator(self.p)
        self.cpu.rom = self.rom = {}
        self.toks = 1

    def text(self, g):
        """A tool call in front of the run: its tokens' bytes fill the text buffer (row i: the i-th token, at most 16 bytes, 80 rows)."""
        rows = text_bytes()
        n = g.choice((0, 1, 5, 20, 40, 60, 79, 80, 81, 86))
        ids = [g.randrange(0, 248040) for _ in range(n)]
        self.p["prefix"] = [198]
        self.p["after"] = [248058] + ids + [248059]
        self.p["text_rows"] = {str(min(i + 1, 80)): [int(b) for b in rows[t]] for i, t in enumerate(ids)}
        self.p["regs"][self.ptr[1]] = self.address(2)
        self.p["regs"][self.ptr[2]] = self.address(2)

    # ---- places in the code memory
    def free(self, n, near=None):
        g = self.g
        for _ in range(1000):
            a = g.randrange(0, R.ROM_WORDS - n) if near is None else near + g.randrange(-1000, 1000 - n)
            if 0 <= a and a + n <= R.ROM_WORDS and not any((a + i) in self.used for i in range(n)):
                self.used.update(range(a, a + n))
                return a, a + n
        raise RuntimeError("no room")

    def address(self, where):
        g = self.g
        if where == 0:
            return g.choice([g.randrange(0, 0x8000), g.randrange(0, 0x8000), g.randrange(-1500, 1500) & M32, g.randrange(0x7000, 0x8700)])
        if where == 2 or self.kind == "text":
            return g.randrange(0x8000 - 600, 0x8600)
        if self.kind == "words":
            return R.DROM_BASE + 4 * g.choice(self.spots) + g.randrange(64)
        return g.randrange(0x20000 - 1000, 0x40000 + 1000)

    @property
    def x(self):
        return self.cpu.x

    # ---- one instruction: write it at the program counter and execute it
    def emit(self, w, run=True):
        assert self.at == self.cpu.anchor + self.cpu.n, (self.at, self.cpu.anchor + self.cpu.n)
        assert self.at not in self.rom, self.at
        self.rom[self.at] = w
        self.step()

    def step(self):
        s = self.cpu.steps
        while self.cpu.steps == s:
            self.toks += len(self.cpu.record())
        self.at = self.cpu.anchor + self.cpu.n

    def go(self, a):
        """Jump to word a by a random kind of jump."""
        g, off = self.g, 4 * (a - self.at)
        link = g.choice([0, 0, 1, g.choice(self.data)])
        k = g.random()
        if -4096 <= off < 4094 and k < 0.5:
            r1, r2 = g.randrange(32), g.randrange(32)
            x, y = self.x[r1], self.x[r2]
            sx, sy = R.sext(x, 32), R.sext(y, 32)
            ops = [o for o, c in (("beq", x == y), ("bne", x != y), ("blt", sx < sy), ("bge", sx >= sy), ("bltu", x < y), ("bgeu", x >= y)) if c]
            self.emit(R.enc_b(g.choice(ops), r1, r2, off))
        elif k < 0.8 or self.end - self.at < 4:
            self.emit(R.enc_j(link, off))
        else:
            imm = g.randrange(-2048, 2048)
            r = g.choice(self.data)
            t = R.ROM_BASE + 4 * a + g.randrange(2)  # an odd target: the lowest bit is dropped
            for w in R.li(r, t - imm):
                self.emit(w)
            self.emit(R.enc_i("jalr", link, r, imm))
        assert self.at == a, (self.at, a)

    def room(self, n):
        """Make sure that n more words fit here; otherwise jump to a new place."""
        if self.at + n + 5 > self.end:
            near = self.at if self.g.random() < 0.4 else None
            a, e = self.free(n + self.g.randrange(8, 60), near)
            self.go(a)
            self.end = e

    def rd(self):
        return 0 if self.g.random() < 0.03 else self.g.choice(self.data)

    # ---- groups
    def one(self, k):
        g = self.g
        if k == "rr":
            self.emit(R.enc_r(g.choice(RR), self.rd(), g.randrange(32), g.randrange(32)))
        elif k == "ri":
            self.emit(R.enc_i(g.choice(IMM), self.rd(), g.randrange(32), g.choice([g.randrange(-2048, 2048), g.randrange(-2048, 2048), g.randrange(-20, 20), 2047, -2048])))
        elif k == "up":
            self.emit(R.enc_u(g.choice(("lui", "auipc")), self.rd(), g.choice([g.getrandbits(20), g.getrandbits(20), 0xFFFFF, 0x80000, 0])))
        elif k in ("mul", "div"):
            self.emit(R.enc_r(g.choice(MUL if k == "mul" else DIV), self.rd(), g.randrange(32), g.randrange(32)))
        elif k == "li":
            r = g.choice(self.data)
            for w in R.li(r, value(g)):
                self.emit(w)
        elif k == "csr":
            c = g.choice([0xC00, 0xC01, 0xC02, 0xC80, 0xC81, 0xC82, 0xF14, 0x301, 0x301])
            self.emit(c << 20 | g.choice((2, 3, 6, 7)) << 12 | self.rd() << 7 | 0x73)
        elif k == "fence":
            self.emit(g.choice([R.FENCE, 0x0FF0000F, 0x0330000F, 0x8330000F, 0x100F, 0x0010000F]))
        elif k == "brn":                              # a branch that is not taken, with any target, good or bad
            r1, r2 = g.randrange(32), g.randrange(32)
            x, y = self.x[r1], self.x[r2]
            sx, sy = R.sext(x, 32), R.sext(y, 32)
            ops = [o for o, c in (("beq", x == y), ("bne", x != y), ("blt", sx < sy), ("bge", sx >= sy), ("bltu", x < y), ("bgeu", x >= y)) if not c]
            self.emit(R.enc_b(g.choice(ops), r1, r2, 2 * g.randrange(-2048, 2048)))
        elif k == "jump":
            a, e = self.free(g.randrange(6, 40), self.at if g.random() < 0.6 else None)
            self.go(a)
            self.end = e
        elif k == "call":
            a, e = self.free(12, self.at if g.random() < 0.5 else None)
            back, end = self.at + 1, self.end
            self.emit(R.enc_j(1, 4 * (a - self.at)))
            for _ in range(g.randrange(1, 5)):
                self.emit(R.enc_i(g.choice(IMM), g.choice([r for r in self.data if r != 1]), g.randrange(32), g.randrange(-2048, 2048)))
            self.emit(R.enc_i("jalr", 0, 1, 0))
            assert self.at == back
            self.end = end
        elif k == "loop":
            c = g.choice(self.data)
            others = [r for r in self.data if r != c]
            self.room(14)
            self.emit(R.enc_i("addi", c, 0, g.randrange(2, 9)))
            top = self.at
            for _ in range(g.randrange(1, 6)):
                self.emit(R.enc_r(g.choice(RR + MUL), g.choice(others), g.randrange(32), g.randrange(32)) if g.random() < 0.6 else
                          R.enc_i(g.choice(IMM), g.choice(others), g.randrange(32), g.randrange(-2048, 2048)))
            self.emit(R.enc_i("addi", c, c, -1))
            back = self.at
            self.emit(R.enc_b("bne", c, 0, 4 * (top - self.at)))
            while self.at != back + 1:
                self.step()
        elif k == "ptr":
            i = g.randrange(3)
            for w in R.li(self.ptr[i], self.address(i == 2)):
                self.emit(w)
        elif k in ("load", "store"):
            op = g.choice(("lb", "lh", "lw", "lbu", "lhu") if k == "load" else ("sb", "sh", "sw"))
            n = {"b": 1, "h": 2, "w": 4}[op[1]]
            areas = [(0, 0x8000)] + ([(0x8000, 0x8800), (0x20000, 0x40000), (0x20000, 0x40000)] if k == "load" else [])
            if self.kind == "text" and k == "load":
                areas = [(0x8010, 0x8510)] * 6 + [(0x8000, 0x8800)]
            for _ in range(60):
                b, (lo, hi) = g.choice(self.ptr + [0]), g.choice(areas)
                imm = g.randrange(-2048, 2048) if self.kind != "words" else g.randrange(-40, 40)
                a = self.x[b] + imm & M32
                if lo <= a < hi and a % n == 0:
                    self.emit(R.enc_i(op, self.rd(), b, imm) if k == "load" else R.enc_s(op, g.randrange(32), b, imm))
                    return
            self.one("ptr")
        elif k == "prt":
            c = g.randrange(0, 256) if g.random() < 0.95 else g.randrange(256, 260)
            for w in R.li(10, c | (g.getrandbits(20) << 9 if g.random() < 0.3 else 0)) + R.li(17, 1) + [R.ECALL]:
                self.emit(w)
        elif k == "file":
            self.file()

    def file(self):
        """An instruction on the long-number registers."""
        g = self.g
        op = g.choice(("bmac", "bmac", "bmac", "bmsb", "bmsb", "bld", "bget", "bget", "bscan", "bprd"))
        if op == "bprd":
            self.emit(R.enc_bprd(g.randrange(8), g.randrange(128)))
            return
        r1, r2 = g.sample(self.data, 2)
        n, off = 63 if self.kind == "scan" else g.choice((0, 1, 3, 8, 20, 62, 63, g.randrange(64))), g.choice((0, 1, 5, 64, 100, 127, g.randrange(128)))
        word = g.choice((0, 0, 255, g.randrange(256))) << 24    # (the instructions do not look at the top eight bits)
        word |= g.randrange(8) | g.randrange(8) << 3 | g.randrange(2) << 6 | n << 7 | off << 13 | g.choice((0, 1, 2, 5, 8, 9, 9, g.randrange(16))) << 20
        if self.kind == "scan":
            op = g.choice(("bld", "bscan"))
        if op in ("bld", "bscan"):
            if self.kind == "scan" or g.random() < 0.3:   # any address; often one whose low digits let a carry run far
                v = g.getrandbits(32)
                if self.kind == "scan" and g.random() < 0.15:
                    v = v & ~0xFFFF | g.choice((0x7FE0, 0x7FF0, 0x8000, 0x8010, 0x7FC0)) | g.randrange(16)
                elif g.random() < 0.6:
                    v = v & ~0xFFFF | (g.randrange(16) << 12 | g.choice((0xF, 0, g.randrange(16))) << 8 | g.choice((0xF, 0xE, 0xD, 0xC, 0, 1, 2, 3)) << 4 | g.randrange(16))
            else:
                a = g.choice(list(self.strings))
                v = 4 * a + 1 + (self.strings[a] if op == "bld" else 0) + g.choice((0, 0, 0, 1, 2, -1))
                v += g.choice((0, 0, 0x8000, 0xFFFF8000))  # these instructions take their address modulo 32 KB
            for w in R.li(r1, v):
                self.emit(w)
        for w in R.li(r2, word):
            self.emit(w)
        self.emit(R.enc_file(op, 0 if self.kind == "scan" and g.random() < 0.3 else self.rd(), r1, r2))

    def stop(self):
        self.room(4)
        for w in R.li(17, 93) + [R.ECALL]:
            self.emit(w)

    def build(self):
        g = self.g
        w = WEIGHTS[self.kind]
        if self.kind in ("long", "cross"):            # one straight piece of code without any jump
            self.at, self.end = self.free(self.want + 20)
            if self.kind == "cross":                  # it starts one word before a multiple of a power of two (128 to 32,768 words)
                k = 7 + self.p["seed"] % 9
                self.at = (1 << k) * g.randrange(1, 1 << 16 - k) - 1
                self.end = min(self.at + self.want + 20, R.ROM_WORDS)
            self.p["pc"] = R.ROM_BASE + 4 * self.at
            self.cpu.anchor = self.at
        ks, ws = list(w), list(w.values())
        while self.toks < self.want:
            if self.kind not in ("long", "cross"):
                self.room(9)
            elif self.at + 12 > self.end:
                break
            self.one(g.choices(ks, ws)[0])
        if self.kind in ("long", "cross"):
            self.end = self.at + 100
        self.stop()
        return self.done()

    def done(self):
        assert self.cpu.halted and self.cpu.edge is None
        seg = {}
        for a in sorted(self.rom):
            if seg and a == last + 1:
                seg[first].append(self.rom[a])
            else:
                first = str(a)
                seg[first] = [self.rom[a]]
            last = a
        self.p["rom"] = seg
        self.p["max_tokens"] = self.toks + 80
        return self.p


# ---- faults of every kind
def fault_program(seed):
    G = Gen("alu", 100000 + seed, 60)
    g = G.g
    G.p.update(name=f"fault{seed:04d}", kind="fault", seed=seed)
    for _ in range(g.randrange(0, 12)):
        G.one(g.choice(("rr", "ri", "up", "mul")))
    kinds = ["illegal", "zero", "ebreak", "lh1", "lhu1", "lw1", "lw2", "lw3", "sh1", "sw1", "sw2", "sw3", "loadrange", "loadrange", "storerange", "storerange",
             "jalbad", "jalout", "branchbad", "branchout", "jalr2", "jalrout", "jalrout", "ecall", "csrw", "shamt"]
    k = kinds[seed % len(kinds)]
    G.p["what"] = k
    G.room(6)
    r = g.choice(G.data)

    def load(v):
        for w in R.li(r, v):
            G.emit(w)
    imm = g.randrange(-2048, 2048)
    if k == "illegal":
        w = next(w for w in iter(lambda: g.getrandbits(32), None) if R.decode(w)[0] == "illegal")
        G.emit(w)
    elif k == "zero":
        G.emit(0)
    elif k == "ebreak":
        G.emit(R.EBREAK)
    elif k[-1] in "123" and k[:-1] in ("lh", "lhu", "lw", "sh", "sw"):
        op, o = k[:-1], int(k[-1])
        where = g.choice((0, 0, 0x20000, 0x8000, 0x90000000))      # misaligned comes before out of range
        a = where + 4 * g.randrange(0, 0x1C0) + o + (2 if op[1] == "h" and g.random() < 0.5 else 0)
        load(a - imm)
        G.emit(R.enc_i(op, G.rd(), r, imm) if op[0] == "l" else R.enc_s(op, g.randrange(32), r, imm))
    elif k == "loadrange":
        a = g.choice((0x8800, 0x8FFC, 0x10000, 0x1FFFC, 0x40000, 0x7FFFC, 0x80000, 0x80000000, 0xFFFFFFFC, 0xFFFF8000, 4 * g.randrange(0x10000, 1 << 30), 0x48000, 0x28000 + (1 << g.randrange(18, 32))))
        load(a - imm)
        G.emit(R.enc_i(g.choice(("lw", "lb", "lh", "lbu", "lhu")), G.rd(), r, imm))
    elif k == "storerange":
        a = g.choice((0x8000, 0x8010, 0x87FC, 0x10000, 0x20000, 0x3FFFC, 0x40000, 0x7FFFC, 0x80000000, 0xFFFFFFFC, 0x100 + (1 << g.randrange(15, 32)), 4 * g.randrange(0x2000, 1 << 30)))
        load(a - imm)
        G.emit(R.enc_s(g.choice(("sb", "sh", "sw")), g.randrange(32), r, imm))
    elif k == "jalbad":
        G.emit(R.enc_j(g.choice((0, 1)), 4 * g.randrange(-100, 100) + 2))
    elif k == "jalout":
        down = 4 * G.at + 4 * g.randrange(1, 40000)
        up = 4 * (R.ROM_WORDS - G.at) + 4 * g.randrange(0, 40000)
        G.emit(R.enc_j(g.choice((0, 1)), -down if g.random() < 0.5 else up))
    elif k in ("branchbad", "branchout"):
        if k == "branchout":                          # near one end of the code memory
            low = g.random() < 0.5
            a = g.randrange(2, 800) if low else R.ROM_WORDS - g.randrange(8, 800)
            while any((a + i) in G.used for i in range(6)):
                a += 7
            G.used.update(range(a, a + 6))
            G.end = G.at + 100
            G.emit(R.enc_j(0, 4 * (a - G.at)))
            off = -4 * (G.at + g.randrange(1, 100)) if low else 4 * (R.ROM_WORDS - G.at + g.randrange(0, 100))
        else:
            off = 4 * g.randrange(-500, 500) + 2
        r1, r2 = g.randrange(32), g.randrange(32)
        x, y = G.x[r1], G.x[r2]
        sx, sy = R.sext(x, 32), R.sext(y, 32)
        G.emit(R.enc_b(g.choice([o for o, c in (("beq", x == y), ("bne", x != y), ("blt", sx < sy), ("bge", sx >= sy), ("bltu", x < y), ("bgeu", x >= y)) if c]), r1, r2, off))
    elif k in ("jalr2", "jalrout"):
        t = R.ROM_BASE + 4 * g.randrange(R.ROM_WORDS) + 2 if k == "jalr2" else \
            g.choice((0, 4, 0x20000, 0x3FFFC, 0x80000, 0x80004, 0xC0000, 0xFFFFFFFC, 0x40000 + (1 << g.randrange(19, 32)), 4 * g.randrange(0x20000, 1 << 30)))
        load(t + g.randrange(2) - imm)
        G.emit(R.enc_i("jalr", g.choice((0, 1, r)), r, imm))
    elif k == "ecall":
        for w in R.li(17, g.choice((0, 2, 64, 92, 94, 95, 125, 0x10001, 0x1000005D, 0x80000001, 0xFFFFFFFF, g.getrandbits(32)))):
            G.emit(w)
        G.emit(R.ECALL)
    elif k == "csrw":
        c = g.choice((0xC00, 0xC02, 0x301, 0x300, 0x305, 0xF14, 0xC03, 0x342))
        f3, r1 = g.choice(((1, 0), (1, 5), (2, 6), (3, 7), (5, 0), (6, 1), (7, 3))) if c in (0xC00, 0xC02, 0x301, 0xF14) else (g.choice((1, 2, 3, 5, 6, 7)), g.choice((0, 4)))
        G.emit(c << 20 | r1 << 15 | f3 << 12 | G.rd() << 7 | 0x73)
    elif k == "shamt":
        G.emit(1 << 25 | g.randrange(32) << 20 | g.randrange(32) << 15 | g.choice((1, 5)) << 12 | G.rd() << 7 | 0x13)
    assert G.cpu.halted and G.cpu.fault, (k, G.cpu.fault)
    G.p["fault"] = [G.cpu.fault[0], G.cpu.fault[1]]
    return G.done()


# ---- a jump in the last word of the code memory (its link is the address after the end)
def last_word_program(seed):
    g = random.Random(f"last/{seed}")
    regs = [0] + [value(g) for _ in range(31)]
    if seed % 5 == 4:                                 # the last word prints a digit; the machine then goes on at the first word (it should stop)
        code = [R.enc_i("addi", 9, 0, 9), R.enc_bprd(g.randrange(8), g.randrange(32, 64) | g.choice((0, 64)))]
        first = R.ROM_WORDS - 2
        return {"name": f"last{seed:04d}", "kind": "last", "seed": seed, "pc": R.ROM_BASE + 4 * first, "regs": regs, "passes_the_end": 1,
                "digits": [[g.randrange(10) for _ in range(128)] for _ in range(8)],
                "rom": {str(first): code, "0": [R.enc_i("addi", 6, 0, 5)] + R.li(17, 93) + [R.ECALL]}, "max_tokens": 60}
    jal = seed % 2 == 0
    bit = seed // 2 % 2
    link = g.choice((1, 5, 29))
    to = g.randrange(20, 60) * 1024 + g.randrange(0, 1000)
    to = (to & ~1024) | (1024 if bit else 0)          # bit 10 of the target word (or bit 5 of the immediate) both ways
    off = 4 * (to - (R.ROM_WORDS - 1))
    rom, code = {}, []
    if jal:
        code = [R.enc_i("addi", 9, 0, 9), R.enc_j(link, off)]
    else:
        imm = (g.randrange(-2048, 2048) & ~32) | (32 if bit else 0)
        code = R.li(8, R.ROM_BASE + 4 * to - imm)
        code += [R.enc_i("jalr", link, 8, imm)]
    first = R.ROM_WORDS - len(code)
    rom[str(first)] = code
    rom[str(to)] = [R.enc_i("addi", 6, link, 0), R.enc_r("sub", 7, 6, 9)] + R.li(17, 93) + [R.ECALL]
    p = {"name": f"last{seed:04d}", "kind": "last", "seed": seed, "pc": R.ROM_BASE + 4 * first, "regs": regs, "rom": rom, "max_tokens": 60}
    return p


# ---- corners: branch targets with long carries, AUIPC results that fit into few bits, all jump kinds at both ends of the code memory
def corner_program(seed):
    G = Gen("alu", 200000 + seed, 60)
    g = G.g
    G.p.update(name=f"corner{seed:04d}", kind="corner", seed=seed)
    G.used = set()
    k = seed % 4
    if k == 0:                                        # a taken branch to one of the first 16 words (the 16-bit offset wraps)
        a = 16 * g.randrange(1, 60) + g.randrange(16)
        to = g.randrange(0, 16)
    elif k == 1:                                      # a forward branch across a multiple of 4,096 words
        b = 4096 * g.randrange(1, 16)
        a, to = b - g.randrange(1, 900), b + g.randrange(0, 16)
    else:
        a, to = g.randrange(100, 60000), None
    G.at, G.end = a, a + 40
    G.used.update(range(a, a + 40))
    G.p["pc"] = R.ROM_BASE + 4 * a
    G.cpu.anchor = a
    if to is not None:
        r1, r2 = g.randrange(32), g.randrange(32)
        x, y = G.x[r1], G.x[r2]
        sx, sy = R.sext(x, 32), R.sext(y, 32)
        G.emit(R.enc_b(g.choice([o for o, c in (("beq", x == y), ("bne", x != y), ("blt", sx < sy), ("bge", sx >= sy), ("bltu", x < y), ("bgeu", x >= y)) if c]), r1, r2, 4 * (to - a)))
        G.end = G.at + 40
    page = (R.ROM_BASE + 4 * G.at) >> 12
    for d in (0, 1, 2, 3, -1, -2, -3, -4, -5, 4, 0x1FFFF, 0x20000, -0x20000, -0x20001, 0x40000, -0x40000):
        G.emit(R.enc_u("auipc", g.choice(G.data), d - page))
    for d in (0, 1, 3, 4, -1, -4, -5, 0x1FFFF, 0x20000, -0x20000, -0x20001):
        G.emit(R.enc_u("lui", g.choice(G.data), d))
    G.stop()
    return G.done()


# ---- values that stand unused in the machine: the digits of an old quotient while a long-number instruction runs
def stale_program(seed):
    """DIVU q, x, 1 leaves the digits of x in the quotient's rows; BMAC then runs with b in its second register.  For one m the pair (x, b) makes
    16 x' + m times b end in a long run of zeros below its top digit."""
    G = Gen("digits", 300000 + seed, 60)
    g = G.g
    G.p.update(name=f"stale{seed:04d}", kind="stale", seed=seed)
    one, x, b = g.sample(G.data, 3)
    G.room(20)
    for m in range(1 + seed % 3, 16, 3):
        while True:
            v = g.getrandbits(32) | 1
            if not 12 <= v >> 7 & 63 <= 20:
                continue
            inv = pow(v, -1, 1 << 40)
            hit = None
            for top in range(8, 16):
                for r in range(32):
                    y = -(top << 36 | r) * inv & (1 << 40) - 1
                    if y < 1 << 32 and y & 15 == m:
                        hit = y >> 4
            if hit is not None:
                break
        G.room(14)
        for w in [R.enc_i("addi", one, 0, 1)] + R.li(x, g.randrange(1, 16) << 28 | hit) + R.li(b, v):
            G.emit(w)
        G.emit(R.enc_r("divu", g.choice([r for r in G.data if r not in (one, x, b)]), x, one))
        G.emit(R.enc_file("bmac", 0, 0, b))
    G.stop()
    return G.done()


# ---- the largest sums of the long-number instructions: all digits 15 (only the host can write such digits), multiplier 9
def hexmax_program(seed):
    G = Gen("hexdigits", 400000 + seed, 60)
    g = G.g
    G.p.update(name=f"hexmax{seed:04d}", kind="hexmax", seed=seed)
    G.p["digits"] = [[15] * 128 for _ in range(8)]
    G.cpu.dig = [[15] * 128 for _ in range(8)]
    r = g.choice(G.data)
    for i, op in enumerate(("bmac", "bmac", "bmsb", "bmsb")):
        for w in R.li(r, 2 * i | (2 * i + 1) << 3 | (seed & 1) << 6 | 6 << 7 | 9 << 20):
            G.emit(w)
        G.emit(R.enc_file(op, 0, 0, r))
    G.stop()
    return G.done()


# ---- operand pairs that a search has chosen for rare units
def pair_programs(path, first=0):
    """path: {"layer.unit": [instruction, a, b, ...]}; 15 pairs a program, all in registers from the start."""
    seen, pairs = set(), []
    for op, a, b, *_ in json.load(open(path)).values():
        if (op, a, b) not in seen:
            seen.add((op, a, b))
            pairs.append((op, a, b))
    for i in range(0, len(pairs), 15):
        regs, code = [0] * 32, []
        for j, (op, a, b) in enumerate(pairs[i:i + 15]):
            regs[2 * j + 1], regs[2 * j + 2] = a, b
            code.append(R.enc_b(op, 2 * j + 1, 2 * j + 2, 4) if op in R.B_OPS.values() else R.enc_r(op, 31, 2 * j + 1, 2 * j + 2))
        code += [R.EBREAK]
        g = random.Random(f"pairs/{first}/{i}")
        at = g.randrange(0, R.ROM_WORDS - 20)
        yield {"name": f"pairs{first + i // 15:04d}", "kind": "pairs", "seed": i // 15, "pc": R.ROM_BASE + 4 * at, "regs": regs, "rom": {str(at): code},
               "max_tokens": 400}


def make(kind, seed, tokens):
    return fault_program(seed) if kind == "fault" else last_word_program(seed) if kind == "last" else corner_program(seed) if kind == "corner" else stale_program(seed) \
        if kind == "stale" else hexmax_program(seed) if kind == "hexmax" else Gen(kind, seed, tokens).build()


if __name__ == "__main__":
    a = sys.argv[1:]
    out = a.pop(4)
    n = t = 0
    with open(out, "w") as f:
        while a:
            kind, first, count, tokens = a[0], int(a[1]), a[2], int(a[3])   # (pairs: the count is the file of pairs)
            a = a[4:]
            for p in (pair_programs(count, first) if kind == "pairs" else (make(kind, s, tokens) for s in range(first, first + int(count)))):
                f.write(json.dumps(p) + "\n")
                n, t = n + 1, t + p["max_tokens"]
    print(n, "programs, at most", t, "tokens")
