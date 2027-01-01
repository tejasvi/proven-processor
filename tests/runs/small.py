"""Looks for short programs that a processor gets wrong.

    python small.py MODEL_DIR OUT.jsonl KIND FIRST LAST [--no-onednn] [--wide]

KIND li: x5 = A;  add: x5 = A, x5 = x5 + 1;  sum: x5 = A, x6 = B, x7 = x5 + x6 for random A and B below 100;  mul: x5 = A, x6 = B, x7 = x5 * x6 for A and B from 2
to 12 (number 11 (A - 2) + B - 2);  one: one instruction of a random kind with random registers.  The first 11 layers run on the processor, one token at a time,
greedy by the last norm and the output head; the tokens are compared with the emulator's."""
import argparse
import json
import random

import torch

import run_real as RR
import rvhost as R
from run_common import emulator

ap = argparse.ArgumentParser()
for k in ("model", "out", "kind"):
    ap.add_argument(k)
ap.add_argument("first", type=int)
ap.add_argument("last", type=int)
ap.add_argument("--no-onednn", action="store_true")
ap.add_argument("--wide", action="store_true")
a = ap.parse_args()
r = RR.Real(a.model, dev="cpu", onednn=not a.no_onednn, wide=a.wide)
out = open(a.out, "a")
halt = R.enc_i("addi", 17, 0, 93), 0x73                       # x17 = 93, ecall: the end


def prog(k):
    g = random.Random(f"{a.kind}/{k}")
    if a.kind == "li":
        code, n = [R.enc_i("addi", 5, 0, k)], 2
    elif a.kind == "add":
        code, n = [R.enc_i("addi", 5, 0, k), R.enc_i("addi", 5, 5, 1)], 3
    elif a.kind == "mul":
        code, n = [R.enc_i("addi", 5, 0, 2 + k // 11), R.enc_i("addi", 6, 0, 2 + k % 11), R.enc_r("mul", 7, 5, 6)], 4
    elif a.kind == "one":
        op = g.choice(list(R.R_OPS.values()) + list(R.I_OPS.values()) + ["slli", "srli", "srai", "lui", "auipc", "jal"])
        regs = [0] * 32
        regs[5], regs[6] = g.randrange(1, 100), g.randrange(1, 100)
        w = (R.enc_r(op, 7, 5, 6) if op in R.R_OPS.values() else R.enc_u(op, 7, g.randrange(1, 32)) if op in ("lui", "auipc") else R.enc_j(7, 8) if op == "jal" else
             R.enc_i(op, 7, 5, g.randrange(1, 32)))
        return {"name": f"one{k} {op} x5={regs[5]} x6={regs[6]}", "pc": R.ROM_BASE, "regs": regs, "rom": {"0": [w] + list(halt) * 3}, "max_tokens": 3}
    else:
        code, n = [R.enc_i("addi", 5, 0, g.randrange(100)), R.enc_i("addi", 6, 0, g.randrange(100)), R.enc_r("add", 7, 5, 6)], 4
    return {"name": f"{a.kind}{k}", "pc": R.ROM_BASE, "regs": [0] * 32, "rom": {"0": code + list(halt)}, "max_tokens": n}


with torch.no_grad():
    for k in range(a.first, a.last):
        p = prog(k)
        o = r.generate([p], p["max_tokens"], by_head=True)[0]
        got = [int(t) for t in o["ids"][1:]] + [int(o["win"][-1])]
        want = [x[1] if isinstance(x, tuple) else R.TOK0 + x for x in emulator(p).run(len(got))][: len(got)]
        nm = lambda t: R.name(t - R.TOK0) if t >= R.TOK0 else f"text {t}"      # noqa: E731
        out.write(json.dumps({"name": p["name"], "right": [nm(t) for t in want], "model": [nm(t) for t in got], "equal": got == want}) + "\n")
        out.flush()
