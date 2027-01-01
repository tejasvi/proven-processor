"""Instruction words with addresses, and the word that the author's own host code stores for them.   usage: python3 rom_words.py AUTHOR_DIR RUN_CODE_DIR OUT.txt N SEED"""
import random, sys
sys.path.insert(0, sys.argv[1]), sys.path.insert(0, sys.argv[2])
import emu
from chipformer.rv import ref
R = random.Random(int(sys.argv[5]))
OPC = [0x37, 0x17, 0x6F, 0x67, 0x63, 0x03, 0x23, 0x13, 0x33, 0x0F, 0x73, 0x0B, 0x2B]
r5 = lambda: R.randrange(32)


def word():
    c = R.random()
    if c < 0.15:
        return R.getrandbits(32)
    if c < 0.45:
        return R.getrandbits(25) << 7 | R.choice(OPC)
    if c < 0.55:                                                   # register operations with the function fields that exist
        return R.choice([0, 32, 1, 16, 0, 32, 1, 16, R.randrange(128)]) << 25 | r5() << 20 | r5() << 15 | R.randrange(8) << 12 | r5() << 7 | 0x33
    if c < 0.60:
        return R.choice([0, 32, R.randrange(128)]) << 25 | r5() << 20 | r5() << 15 | R.choice([1, 5]) << 12 | r5() << 7 | 0x13
    if c < 0.62:
        return R.choice([0x73, 0x100073, 0x30200073, 0x10500073, 0, 0xFFFFFFFF, 0x0FF0000F, 0x8330000F, 0x0000100F, 0x00200073, 0x10200073, 0x12000073])
    k = R.choice([*emu.F3R, *emu.F3I, *emu.F3M, "slli", "srli", "srai", *emu.F3L, *emu.F3S, *emu.F3B, "lui", "auipc", "jal", "jal", "jalr"])
    if k in emu.F3R or k in emu.F3M or k in ("slli", "srli", "srai"):
        return emu.asm(k, r5(), r5(), r5())
    if k in emu.F3I or k == "jalr":
        return emu.asm(k, r5(), r5(), R.randrange(-2048, 2048))
    if k in emu.F3L or k in emu.F3S:
        return emu.asm(k, r5(), R.randrange(-2048, 2048), r5())
    if k in emu.F3B:
        return emu.asm(k, r5(), r5(), 2 * R.randrange(-2048, 2048))
    if k in ("lui", "auipc"):
        return emu.asm(k, r5(), R.getrandbits(20))
    return emu.asm(k, r5(), 2 * R.choice([R.randrange(-(1 << 19), 1 << 19), R.randrange(-(1 << 17), 1 << 17)]))


with open(sys.argv[3], "w") as f:
    for _ in range(int(sys.argv[4])):
        w, i = word(), R.choice([R.randrange(65536), R.randrange(65536), R.randrange(300), 65535 - R.randrange(300)])
        f.write(f"{w} {i} {ref.rom_word(w, 0x40000 + 4 * i)}\n")
