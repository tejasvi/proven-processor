"""Random RV32IM + Zba programs and a minimal ELF writer."""
import struct

ALU = [(0, 0), (0x20, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0x20, 5), (0, 6), (0, 7)]   # add sub sll slt sltu xor srl sra or and
MUL = [(1, f) for f in range(8)]
ZBA = [(0x10, 2), (0x10, 4), (0x10, 6)]


def r_type(f7, f3, rd, a, b, op=0x33):
    return f7 << 25 | b << 20 | a << 15 | f3 << 12 | rd << 7 | op


def i_type(imm, f3, rd, a, op):
    return (imm & 0xFFF) << 20 | a << 15 | f3 << 12 | rd << 7 | op


def s_type(imm, f3, a, b):
    return (imm >> 5 & 127) << 25 | b << 20 | a << 15 | f3 << 12 | (imm & 31) << 7 | 0x23


def b_type(imm, f3, a, b):
    return (imm >> 12 & 1) << 31 | (imm >> 5 & 63) << 25 | b << 20 | a << 15 | f3 << 12 | (imm >> 1 & 15) << 8 | (imm >> 11 & 1) << 7 | 0x63


def j_type(imm, rd):
    return (imm >> 20 & 1) << 31 | (imm >> 1 & 1023) << 21 | (imm >> 11 & 1) << 20 | (imm >> 12 & 255) << 12 | rd << 7 | 0x6F


def li(rd, v):
    v &= 0xFFFFFFFF
    lo = (v & 0xFFF) - ((v & 0x800) << 1)
    return [((v - lo) >> 12 & 0xFFFFF) << 12 | rd << 7 | 0x37, i_type(lo, 0, rd, rd, 0x13)]


EDGE = [0, 1, 2, 3, 0xFFFFFFFF, 0xFFFFFFFE, 0x80000000, 0x80000001, 0x7FFFFFFF, 0x7FFFFFFE, 0x55555555, 0xAAAAAAAA, 31, 32, 0xFFFF, 0x10000]
RAMP, DATAP, CODEP = 31, 30, 29        # registers that mostly keep a RAM, a data and a code address
TEXTP = 28                             # in text programs: a register that mostly keeps an address in the middle of the text page
ENDS = (0x8000, 0x8800, 0x9000)        # the text buffer begins, the text buffer ends, its page ends


def value(rng):
    k = rng.randrange(4)
    if k == 0:
        return rng.choice(EDGE)
    if k == 1:
        return rng.getrandbits(rng.randrange(1, 33))
    return rng.getrandbits(32)


def start(rng, base, n, more={}):
    """62 instructions that fill x1..x31"""
    w = []
    for r in range(1, 32):
        v = {RAMP: rng.randrange(0x800, 0x7800) & ~3, DATAP: 0x20800 + (rng.randrange(0, 0x1F000) & ~3), CODEP: base + 4 * (62 + rng.randrange(n)), **more}.get(r)
        w += li(r, value(rng) if v is None else v)
    return w


def classes():
    """(fixed bits, mask of the free bits) of single instruction words: every opcode, funct3 and funct7 (three words each), and the words whose rs2 or immediate field selects the
    instruction: all funct12 of opcode 0x73, all immediates of opcode 0x0F, all rs2 of the shifts and of opcode 0x33, words of 16 bits"""
    c = []
    for op in range(32):
        for f3 in range(8):
            for f7 in range(128):
                c += [(f7 << 25 | f3 << 12 | op << 2 | 3, 31 << 20 | 31 << 15 | 31 << 7)] * 3
    for i in range(4096):
        c.append((i << 20 | 0x73, 0))
        c += [(i << 20 | f3 << 12 | 0x73, 31 << 15 | 31 << 7) for f3 in (1, 2, 3, 5, 6, 7)]
        c += [(i << 20 | f3 << 12 | 0x73, 31 << 7) for f3 in (2, 3, 6, 7)]
        c += [(i << 20 | 2 << 12 | 0x0F, 31 << 15), (i << 20 | 0x0F, 0), (i << 20 | 1 << 12 | 0x0F, 31 << 15 | 31 << 7), (i << 20 | 6 << 12 | 0x13, 31 << 15)]
    for f7 in range(128):
        for r in range(32):
            c += [(f7 << 25 | r << 20 | f3 << 12 | op, 31 << 15 | 31 << 7) for op in (0x13, 0x33) for f3 in (1, 4, 5)]
    c += [(i << 2 | j, 0xFFFF << 16) for i in range(0, 16384, 3) for j in range(3)]
    return c


def one_word(rng, base, c):
    """the start, one word of class c, three more instructions"""
    w = c[0] | rng.getrandbits(32) & c[1]
    return start(rng, base, 4) + [w] + [r_type(*rng.choice(ALU), rng.randrange(1, 29), rng.randrange(32), rng.randrange(32)) for _ in range(3)]


def program(rng, base, n):
    """n random instructions at address base after a start that fills the registers; mostly valid accesses and forward jumps"""
    w = start(rng, base, n)
    while len(w) < 62 + n:
        k = rng.random()
        rd = rng.randrange(0, 29) if rng.random() < 0.97 else rng.randrange(32)
        a, b = rng.randrange(32), rng.randrange(32)
        if k < 0.22:
            w.append(r_type(*rng.choice(ALU), rd, a, b))
        elif k < 0.38:
            w.append(r_type(*rng.choice(MUL), rd, a, b))
        elif k < 0.44:
            w.append(r_type(*rng.choice(ZBA), rd, a, b))
        elif k < 0.60:
            f3 = rng.randrange(8)
            imm = rng.getrandbits(12)
            if f3 == 1:
                imm &= 31
            elif f3 == 5:
                imm = imm & 31 | rng.choice((0, 0x400))
            w.append(i_type(imm, f3, rd, a, 0x13))
        elif k < 0.65:
            w.append(rng.getrandbits(20) << 12 | rd << 7 | rng.choice((0x37, 0x17)))
        elif k < 0.76:
            f3 = rng.choice((0, 1, 2, 4, 5))
            imm = (rng.randrange(-2048, 2048)) & ~((1, 2, 4)[f3 & 3] - 1) if rng.random() < 0.985 else rng.randrange(-2048, 2048)
            w.append(i_type(imm, f3, rd, rng.choice((RAMP, DATAP)) if rng.random() < 0.99 else a, 0x03))
        elif k < 0.86:
            f3 = rng.randrange(3)
            imm = (rng.randrange(-2048, 2048)) & ~((1 << f3) - 1) if rng.random() < 0.985 else rng.randrange(-2048, 2048)
            w.append(s_type(imm, f3, RAMP if rng.random() < 0.985 else rng.randrange(32), b))
        elif k < 0.95:
            off = 4 * rng.randrange(1, 8) if rng.random() < 0.97 else 2 * rng.randrange(-2048, 2048)
            w.append(b_type(off, rng.choice((0, 1, 4, 5, 6, 7)), a, b))
        elif k < 0.975:
            off = 4 * rng.randrange(1, 8) if rng.random() < 0.9 else 2 * rng.randrange(-(1 << 19), 1 << 19)
            w.append(j_type(off, rd))
        elif k < 0.985:
            w.append(i_type(4 * rng.randrange(-16, 17) if rng.random() < 0.7 else rng.getrandbits(12), 0, rd, CODEP if rng.random() < 0.9 else a, 0x67))
        elif k < 0.992:
            w.append(rng.getrandbits(20) << 12 & 0xFFFF8000 | rd << 7 | 0x0F)
        elif k < 0.994:
            w.append(rng.choice((0x73, 0x00100073)))
        elif k < 0.997:
            w.append(rng.getrandbits(30) << 2 | 3)
        else:
            w.append(rng.getrandbits(32))
    return w


def text_program(rng, base, n):
    """n instructions after a start that fills the registers: loads of every width from the text buffer, most of them within 8 bytes of its two ends or of the end of its page; between them calculations
    and loads and stores in RAM; rarely a store into the text page, a jump into it, or a load that is not aligned"""
    mid = rng.randrange(0x8100, 0x8700) if rng.random() < 0.7 else rng.randrange(0x8810, 0x8F00)     # from the first all of the buffer can be reached, from the second the end of its page
    w = start(rng, base, n, {TEXTP: mid})
    while len(w) < 62 + n:
        k = rng.random()
        rd = rng.randrange(0, 28)
        a, b = rng.randrange(32), rng.randrange(32)
        e = rng.choice(ENDS[:2]) if rng.random() < 0.9 else ENDS[2]
        near = e + rng.randrange(-8, 8 if e < ENDS[2] or rng.random() < 0.03 else 0)
        if k < 0.45:
            f3 = rng.choice((0, 1, 2, 4, 5))
            t = near if rng.random() < 0.7 else rng.randrange(0x8000, 0x8800)
            if rng.random() < 0.997:
                t &= ~((1, 2, 4)[f3 & 3] - 1)
            if not -2048 <= t - mid < 2048:
                continue
            w.append(i_type(t - mid, f3, rd, TEXTP, 0x03))
        elif k < 0.75:
            w.append(r_type(*rng.choice(ALU + MUL + ZBA), rd, a, b))
        elif k < 0.85:
            f3 = rng.randrange(3)
            w.append(s_type(rng.randrange(-2048, 2048) & ~((1 << f3) - 1), f3, RAMP, b))
        elif k < 0.95:
            f3 = rng.choice((0, 1, 2, 4, 5))
            w.append(i_type(rng.randrange(-2048, 2048) & ~((1, 2, 4)[f3 & 3] - 1), f3, rd, RAMP, 0x03))
        elif k < 0.965:
            f3 = rng.randrange(3)
            t = near & ~((1 << f3) - 1)
            if -2048 <= t - mid < 2048:
                w.append(s_type(t - mid, f3, TEXTP, b))
        elif k < 0.97:
            t = near & ~3 if rng.random() < 0.8 else near
            if -2048 <= t - mid < 2048:
                w.append(i_type(t - mid, 0, rd, TEXTP, 0x67))
        else:
            w.append(b_type(4 * rng.randrange(1, 8), rng.choice((0, 1, 4, 5, 6, 7)), a, b))
    return w


def elf(entry, segments):
    """segments: list of (address, bytes, flags)"""
    n = len(segments)
    off = 52 + 32 * n
    head = b"\x7fELF" + bytes([1, 1, 1]) + bytes(9) + struct.pack("<HHIIIIIHHHHHH", 2, 243, 1, entry, 52, 0, 0, 52, 32, n, 40, 0, 0)
    ph, body = b"", b""
    for a, d, f in segments:
        ph += struct.pack("<IIIIIIII", 1, off + len(body), a, a, len(d), len(d), f, 4)
        body += d
    return head + ph + body
