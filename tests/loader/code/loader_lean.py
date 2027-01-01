"""loader_rows.py against loadS of proofs/src/Chip/Written.lean itself: both are evaluated at the same random cells of states whose content is given by formulas.

usage: loader_lean.py make OUT.lean SEED STATES CELLS      writes a Lean file that prints the values of loadS at the cells
       loader_lean.py compare SEED STATES CELLS < OUTPUT   compares its output with loader_rows.py
"""
import random
import sys
from fractions import Fraction

import numpy as np

mode = sys.argv[1]
seed, states, cells = map(int, sys.argv[3 if mode == "make" else 2:][:3])
r = random.Random(seed)
TABLES = [(1, j, 0) for j in (0, 1, 4, 5)] + [(3, 0, 0)] + [(l, j, x) for l in (5, 7, 13, 15, 17) for j in range(16) for x in range(2)] + [(9, j, 0) for j in range(3)]
TABLES += [(9, j, x) for j in range(3, 7) for x in range(2)] + [(11, j, x) for j in range(8) for x in range(2)] + [(19, 0, x) for x in range(2)]
SMALL = [t for t in TABLES if t[0] in (1, 3, 9, 19)]
ST = []
for _ in range(states):
    lin = [(r.getrandbits(31) * 2 + 1, r.getrandbits(32)) for _ in range(5)]
    n = r.randrange(64)
    cs = []
    for _ in range(cells):
        l, j, x = r.choice(SMALL) if r.random() < 0.4 else r.choice(TABLES)
        row = r.choice([0, 1, r.randrange(32), r.randrange(128)])
        cs.append((l, j, x, row, r.choice([0, 1, 2, r.randrange(70), r.randrange(128)])))
    ST.append((lin, r.randrange(65536), n, cs))
if mode == "make":
    with open(sys.argv[2], "w") as f:
        f.write("import Chip.Written\nopen Chip\n\ndef w32 (a b i : ℕ) : M.Word := BitVec.ofNat 32 (a * i + b)\n")
        for k, (lin, anc, n, cs) in enumerate(ST):
            f.write(f"def e{k} : M.Env := ⟨w32 {lin[0][0]} {lin[0][1]}, w32 {lin[1][0]} {lin[1][1]}, fun i => if 4 ≤ i ∧ i < 324 then w32 {lin[2][0]} {lin[2][1]} i else 0⟩\n")
            f.write(f"def s{k} : M.State := ⟨w32 {lin[3][0]} {lin[3][1]}, fun i => if i % 3 = 0 then 0 else w32 {lin[4][0]} {lin[4][1]} i, {anc}, {n}⟩\n")
            with open(f"{sys.argv[2]}.{k}.cells", "w") as g:
                g.write("\n".join(" ".join(map(str, c)) for c in cs))
            f.write(f"#eval show IO Unit from do\n  let t ← IO.FS.readFile \"{sys.argv[2]}.{k}.cells\"\n"
                    "  let v := (t.splitOn \"\\n\").map fun ln => match (ln.splitOn \" \").map (fun w => w.toNat!) with\n"
                    f"    | [l, j, x, r, c] => let q := loadS e{k} s{k} l j x 2 r c; s!\"{{q.num}}/{{q.den}}\"\n    | _ => \"bad\"\n  IO.println (\" \".intercalate v)\n")
else:
    import loader_rows as LR

    out = [ln.split() for ln in sys.stdin.read().split("\n") if "/" in ln and ln[0].isdigit()]
    assert len(out) == states, len(out)
    bad = tot = nonzero = free = 0
    kinds = {}
    for (lin, anc, n, cs), got in zip(ST, out):
        f = lambda k, m: np.array([(lin[k][0] * i + lin[k][1]) % 2**32 for i in range(m)], dtype=np.int64)
        text = f(2, 512)
        text[:4] = text[324:] = 0
        ram = f(4, 8192)
        ram[::3] = 0
        S = LR.load_states(f(0, 65536), f(1, 32768), text, f(3, 32), ram, anc, n)
        assert len(got) == len(cs)
        for (l, j, x, a, c), g in zip(cs, got):
            v = S[(l - 1) // 2, 2 * j + x, a, c]
            tot += 1
            nonzero += v != 0
            if Fraction(g) != Fraction(float(v)):
                if (l, j, x) == (1, 1, 0) and a >= 2 and c < 2 and v == 0 and Fraction(g) == 2**24:
                    free += 1  # rows 2..127 of the counter: Written says nothing of them; loadS has the constants there, the host writes row 1 only
                    continue
                bad += 1
                kinds[l, j, x] = kinds.get((l, j, x), 0) + 1
                if bad < 6:
                    print("DIFFERENT", (l, j, x, a, c), g, v)
    print("states", states, "cells", tot, "not 0:", nonzero, "different", bad, kinds, "- free rows of the counter that loadS fills and the host leaves empty:", free)
