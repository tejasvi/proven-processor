"""words.py FILE.elf...: the instruction words of a program, by kind, and whether the official model of the theorem knows all of them (RV32I, M, Zba, ecall, ebreak)

Also: every segment lies in one of the three memories, and every direct jump and branch goes to a word of the program."""
import collections
import struct
import sys

R = {(0, 0): "add", (0, 1): "sll", (0, 2): "slt", (0, 3): "sltu", (0, 4): "xor", (0, 5): "srl", (0, 6): "or", (0, 7): "and", (32, 0): "sub", (32, 5): "sra"}
M = dict(enumerate("mul mulh mulhsu mulhu div divu rem remu".split()))
Z = {2: "sh1add", 4: "sh2add", 6: "sh3add"}
REGIONS = {"RAM": (0, 0x8000), "read-only data": (0x20000, 0x20000), "code": (0x40000, 0x40000)}


def kind(w):
    """(class, name) of a word, or ("outside", ...)"""
    o, f3, f7 = w & 127, w >> 12 & 7, w >> 25
    if o == 0x37: return "RV32I", "lui"
    if o == 0x17: return "RV32I", "auipc"
    if o == 0x6F: return "RV32I", "jal"
    if o == 0x67 and f3 == 0: return "RV32I", "jalr"
    if o == 0x63 and f3 not in (2, 3): return "RV32I", ["beq", "bne", "", "", "blt", "bge", "bltu", "bgeu"][f3]
    if o == 0x03 and f3 in (0, 1, 2, 4, 5): return "RV32I", ["lb", "lh", "lw", "", "lbu", "lhu"][f3]
    if o == 0x23 and f3 < 3: return "RV32I", ["sb", "sh", "sw"][f3]
    if o == 0x13:
        if f3 == 1: return ("RV32I", "slli") if f7 == 0 else ("outside", hex(w))
        if f3 == 5: return ("RV32I", "srli" if f7 == 0 else "srai") if f7 in (0, 32) else ("outside", hex(w))
        return "RV32I", ["addi", "", "slti", "sltiu", "xori", "", "ori", "andi"][f3]
    if o == 0x33:
        if (f7, f3) in R: return "RV32I", R[f7, f3]
        if f7 == 1: return "M", M[f3]
        if f7 == 16 and f3 in Z: return "Zba", Z[f3]
    if w == 0x73: return "call", "ecall"
    if w == 0x100073: return "call", "ebreak"
    if o == 0x0B or o == 0x2B: return "own instruction of the machine", "custom-" + str((o - 0x0B) // 32)
    return "outside", hex(w)


def target(w, pc):
    o = w & 127
    if o == 0x6F:
        i = (w >> 31) << 20 | (w >> 12 & 255) << 12 | (w >> 20 & 1) << 11 | (w >> 21 & 1023) << 1
        return pc + i - (i >> 20 << 21)
    if o == 0x63:
        i = (w >> 31) << 12 | (w >> 7 & 1) << 11 | (w >> 25 & 63) << 5 | (w >> 8 & 15) << 1
        return pc + i - (i >> 12 << 13)


def segments(b):
    assert b[:4] == b"\x7fELF" and b[4] == 1
    entry, off = struct.unpack_from("<II", b, 0x18)
    size, n = struct.unpack_from("<HH", b, 0x2A)
    for i in range(n):
        t, o, v, _, f, m, fl, _ = struct.unpack_from("<8I", b, off + i * size)
        if t == 1 and m:
            yield v, b[o:o + f], m, fl


for path in sys.argv[1:]:
    b = open(path, "rb").read()
    c, k, bad = collections.Counter(), collections.defaultdict(collections.Counter), []
    for v, data, m, fl in segments(b):
        r = [n for n, (a, s) in REGIONS.items() if a <= v and v + m <= a + s]
        print(f"{path}: segment {v:#x} to {v + m:#x} in {r[0] if r else 'NO MEMORY'}")
        if r == ["code"]:
            words = struct.unpack(f"<{len(data) // 4}I", data[:len(data) // 4 * 4])
            for i, w in enumerate(words):
                a, n = kind(w)
                c[a] += 1
                k[a][n] += 1
                t = target(w, v + 4 * i)
                if t is not None and not (v <= t < v + len(data) and t % 4 == 0):
                    bad.append(hex(v + 4 * i))
    print(f"{path}: {sum(c.values())} words: " + ", ".join(f"{n} {a}" for a, n in c.most_common()) + f"; jumps to outside the program: {bad if bad else 'none'}")
    for a in k:
        print("   ", a + ":", " ".join(f"{n}:{x}" for n, x in k[a].most_common(60)))
    print("    all words known to the official model of the theorem:", not (set(c) - {"RV32I", "M", "Zba", "call"}))
