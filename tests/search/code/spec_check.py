"""My two writings of the instruction set against each other: the formulas of spec.py (used by the solver) and isa.h (used by the exact
evaluator), record by record on random and border states.      usage: spec_check.py CIRCUIT.txt RUN_EXACT WORK_DIR COUNT"""
import os
import random
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spec as SP  # noqa: E402
from aig import Aig  # noqa: E402
from programs import program, random_state  # noqa: E402

circuit, exe, work, count = sys.argv[1:5]
os.makedirs(work, exist_ok=True)
rnd = random.Random(11)
g = Aig()
M32 = 0xFFFFFFFF
cases, texts, want = [], [], []


def alu(op, a, b):
    s = lambda x: x - (1 << 32) if x >> 31 else x
    if op == "MUL":
        return a * b & M32
    if op in ("MULH", "MULHSU", "MULHU"):
        return ((s(a) if op != "MULHU" else a) * (s(b) if op == "MULH" else b) >> 32) & M32
    if op in ("DIVU", "REMU"):
        return (M32 if b == 0 else a // b) if op == "DIVU" else (a if b == 0 else a % b)
    if b == 0:
        return M32 if op == "DIV" else a
    q = abs(s(a)) // abs(s(b)) * (1 if (s(a) < 0) == (s(b) < 0) else -1)
    return q & M32 if op == "DIV" else (s(a) - q * s(b)) & M32


for op in SP.U:
    if op == "MISA":
        continue
    for _ in range(int(count)):
        v = random_state(op, rnd)
        x = {k: int(y, 16) for k, y in v.items()}
        if op == "ECALL":
            x["A"] = rnd.choice([1, 93, 0, 2, x["A"]])
            v["A"] = hex(x["A"])
        t = program(op, v, 0)
        texts.append(t)
        w = {k: g.const(x[k], n) for k, n in (("rd", 5), ("rs1", 5), ("rs2", 5), ("imm12", 12), ("imm20", 20), ("immb", 12), ("immj", 20))}
        pc = [0, 0] + g.const(x["w"], 16) + [1] + [0] * 13
        regs = {int(ln.split()[1], 16): int(ln.split()[2], 16) for ln in t.split("\n") if ln.startswith("reg")}
        a, b = (regs.get(17, 0), regs.get(10, 0)) if op == "ECALL" else (regs.get(x["rs1"], 0), regs.get(x["rs2"], 0))
        if op in SP.MULDIV:
            f = {"rdnz": int(x["rd"] != 0)}
            rec = SP.Record()
            SP.value_record(g, rec, 1, f["rdnz"], g.const(alu(op, a, b), 32))
        else:
            f = SP.rom_fields(g, op, w, pc)
            ea_text = 0
            for ln in t.split("\n"):
                if ln.startswith("text"):
                    ea_text = x["text"]
            st = {"a": g.const(a, 32), "b": g.const(b, 32), "pc": pc, "ram": g.const(x["ram"], 32), "rodata": g.const(x["ro"], 32),
                  "text": g.const(ea_text, 32)}
            rec = SP.record(g, op, f, st)
        toks = []
        for j in sorted(rec.at):
            on = [(fam, pay) for c, fam, pay in rec.at[j] if c == 1]
            assert all(c in (0, 1) for c, *_ in rec.at[j]) and len(on) <= 1
            if on:
                assert j == len(toks), (op, j)
                p = sum(y << i for i, y in enumerate(on[0][1]))
                toks.append(on[0][0] + (f"({p})" if on[0][0] not in ("NT", "ST0", "ST1", "SS0", "SS1", "HALT") else ""))
        want.append((op, toks))
open(f"{work}/spec.txt", "w").write("end\n".join(texts))
out = subprocess.run([exe, circuit, "refs", f"{work}/spec.txt"], capture_output=True, text=True).stdout.strip().split("\n")
bad, n = 0, 0
for ln, (op, toks), t in zip(out, want, texts):
    got = ln.split()[1:]
    if op in SP.MULDIV:
        got = [y for y in got if y[:2] not in ("QS", "QD")]
    n += 1
    if got != toks:
        bad += 1
        if bad < 5:
            print("DIFFERENT", op, got, toks, t)
assert len(out) == len(want)
print("records compared", n, "different", bad)
