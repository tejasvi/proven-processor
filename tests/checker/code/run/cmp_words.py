"""My predecoded words against the harness's decoder and the author's, on random base instructions.  usage: python3 cmp_words.py HARNESS_DIR AUTHOR_DIR"""
import random, sys
sys.path.insert(0, sys.argv[1]), sys.path.insert(0, sys.argv[2])
import emu, rvhost
from chipformer.rv import ref
rng = random.Random(5)
r = lambda: rng.randrange(32)


def rnd():
    k = rng.choice([*emu.F3R, *emu.F3I, "slli", "srli", "srai", *emu.F3L, *emu.F3S, *emu.F3B, "lui", "auipc", "jal", "jalr", "fence", "ebreak"])
    if k in emu.F3R or k in ("slli", "srli", "srai"):
        return emu.asm(k, r(), r(), r())
    if k in emu.F3I or k == "jalr":
        return emu.asm(k, r(), r(), rng.randrange(-2048, 2048))
    if k in emu.F3L or k in emu.F3S:
        return emu.asm(k, r(), rng.randrange(-2048, 2048), r())
    if k in emu.F3B:
        return emu.asm(k, r(), r(), 2 * rng.randrange(-2048, 2048))
    if k in ("lui", "auipc"):
        return emu.asm(k, r(), rng.randrange(1 << 20))
    return emu.asm(k, r(), 2 * rng.randrange(-(1 << 19), 1 << 19)) if k == "jal" else emu.asm(k)


n, bad, badd = 200000, [], []
for _ in range(n):
    w, pc = rnd(), 0x40000 + 4 * rng.choice([rng.randrange(65536), rng.randrange(65500, 65536), rng.randrange(40)])
    a, b, c = emu.packed(w, pc), rvhost.rom_word(w, pc), ref.rom_word(w, pc)
    if a != b:
        bad.append((hex(w), hex(pc), emu.dec(w), hex(a), hex(b)))
    if a != c:
        badd.append((hex(w), hex(pc), emu.dec(w), hex(a), hex(c)))
print("random base instructions", n, "; my word differs from the harness:", len(bad), bad[:4], "; from the author's decoder:", len(badd), badd[:4])
print("same token numbers as the harness:", emu.BASE == rvhost.BASE)
