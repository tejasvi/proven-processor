"""The lines of `StepLines` (Chip/LibStep.lean) against the library's own function for the recurrent step.

    python step_lines.py OUT.json [--device cpu|cuda] [--trials N] [--seed N]

Every trial takes query, key, value (16-bit numbers), a decay number, a write number and a state of 32-bit numbers, and does two things.
1. Runs the library: the two lines of the layer for `beta` and `g`, then `torch_recurrent_gated_delta_rule`.
2. Does the lines of `StepLines` one after the other as single operations and keeps the numbers in between.
Then it asks:
  same     are the new state and the read of 1 and 2 equal, bit for bit?
  lines    is every line true of the numbers that were kept?  Single operations: the 32-bit number nearest to the true value, in the middle the even one, worked out with whole numbers.  Sums of at most two products
           that are not 0: is the sum one that rounding each product and then their sum gives?  Longer sums: the bound that follows from `Sum32`.
  rules    do `StateRule` and `ReadRule` hold for these numbers, wherever they say something?
The proofs speak about numbers inside the range of the format.  Where a true value is not 0 and smaller than 2^-126, the smallest 32-bit number with all its digits, the line is counted as "below the range" and not judged.
"""
import argparse
import json
import platform
import random
import time
from fractions import Fraction as Fr

import numpy as np
import torch
import torch.nn.functional as F
import transformers
from transformers.models.qwen3_5 import modeling_qwen3_5 as M

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--device", default="cpu")
ap.add_argument("--trials", type=int, default=100)
ap.add_argument("--seed", type=int, default=1)
a = ap.parse_args()
dev = a.device
rng = random.Random(a.seed)
torch.manual_seed(a.seed)
N = 128
TWO = Fr(2)


def nearest(x, bits=24):
    """the number with `bits` significant bits that is nearest to the fraction x, in the middle the even one"""
    if x == 0:
        return x
    s, x = (1, x) if x > 0 else (-1, -x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if TWO ** e > x:
        e -= 1
    u = TWO ** (e - bits + 1)
    q = x / u
    n = q.numerator // q.denominator
    r = q - n
    if r > Fr(1, 2) or (r == Fr(1, 2) and n % 2 == 1):
        n += 1
    return s * n * u


def f(t):
    return [Fr(v) for v in t.detach().to(torch.float64).cpu().reshape(-1).tolist()]


def f16(values):
    return torch.tensor(values, dtype=torch.float32, device=dev).to(torch.bfloat16)


def vector(kind):
    """a query or key behind the activation: nothing, 128 in one or two rows, or any numbers"""
    v, rows = [0.0] * N, []
    if kind in (1, 2):
        rows = rng.sample(range(N), kind)
        for r in rows:
            v[r] = 128.0
    elif kind == 3:
        for i in range(N):
            if rng.random() < 0.5:
                v[i] = rng.choice([1, -0.27, 1]) * rng.random() * 2.0 ** rng.randint(-6, 9)
    return v, rows


def state():
    """128 rows and columns of 32-bit numbers: 0, 128, 2^24, halved counters with and without small errors, and any numbers"""
    u = torch.rand(N, N, dtype=torch.float64)
    k = torch.randint(0, 80, (N, N)).double()
    halved = 128.0 * 2.0 ** -k
    off = halved * (1 + (torch.rand(N, N, dtype=torch.float64) - 0.5) * 2.0 ** -17)
    some = torch.rand(N, N, dtype=torch.float64) * 2.0 ** torch.randint(-20, 25, (N, N)).double()
    s = torch.where(u < 0.15, 0.0, torch.where(u < 0.3, 128.0, torch.where(u < 0.4, 2.0 ** 24, torch.where(u < 0.5, halved, torch.where(u < 0.65, off, some)))))
    below = torch.rand(N, N, dtype=torch.float64) * 128  # between 0 and the number that is written
    s = torch.where(torch.rand(N, N) < 0.3, below, s)
    if rng.random() < 0.3:
        s = s * torch.where(torch.rand(N, N) < 0.5, 1.0, -1.0)
    return s.to(torch.float32).to(dev)


count, bad, low, notes = {}, {}, {}, []
LOW = Fr(1, 2 ** 126)


def small(x):
    return x != 0 and abs(x) < LOW


def ask(what, n, wrong, note=None):
    count[what] = count.get(what, 0) + n
    bad[what] = bad.get(what, 0) + wrong
    if wrong and len(notes) < 20:
        notes.append([what, note])


def op(what, true, got, trial):
    below = sum(small(x) for x in true)
    low["line " + what] = low.get("line " + what, 0) + below
    wrong = [i for i, (x, y) in enumerate(zip(true, got, strict=True)) if not small(x) and nearest(x) != y]
    ask("line " + what, len(got) - below, len(wrong), None if not wrong else [trial, wrong[:3], [str(float(true[i])) for i in wrong[:3]], [str(float(got[i])) for i in wrong[:3]]])


def total(what, terms, got, trial):
    nz = [t for t in terms if t != 0]
    if any(small(t) for t in nz) or small(got):
        low["line " + what] = low.get("line " + what, 0) + 1
        return
    if len(nz) <= 2:
        r = [nearest(t) for t in nz]
        ok = got == nearest(sum(r, Fr(0))) or got == nearest(sum(nz, Fr(0)))
        ask(f"line {what}, at most two products", 1, not ok, [trial, [str(float(t)) for t in nz], str(float(got))])
    else:
        ok = abs(got - sum(terms)) <= ((1 + Fr(1, 2 ** 23)) ** len(nz) - 1) * sum(abs(t) for t in terms)
        ask(f"line {what}, longer sums (bound)", 1, not ok, [trial, len(nz), str(float(got))])


root = nearest(Fr(128.0 ** 0.5))
inverse = nearest(1 / root)
roots = {"the 32-bit number for 128 ** 0.5": root, "a product with the rounded inverse of it": inverse}
found = {}
t0 = time.time()
for trial in range(a.trials):
    Q, qr = vector(rng.choice([0, 1, 1, 2, 2, 3]))
    K, kr = vector(rng.choice([0, 1, 1, 1, 1, 3]))
    V = [rng.choice([0.0, 128.0, 128.0, 2.0 ** 24, rng.random() * 300 - 0.2]) for _ in range(N)]
    dec = rng.choice([0.0, 110.0, 110.0, 238.0, rng.uniform(-300, 300)])
    wr = rng.choice([128.0, 128.0, 384.0, -128.0, -640.0, rng.uniform(-8, 8)])
    Q, K, V = f16(Q), f16(K), f16(V)
    av, bv = f16([dec]), f16([wr])
    S = state()
    A_log, dt_bias = torch.zeros(1, dtype=torch.bfloat16, device=dev), f16([-110.0])
    # the library: one value head, one token
    beta = bv.sigmoid()
    g = -A_log.float().exp() * F.softplus(av.float() + dt_bias)
    out, S2 = M.torch_recurrent_gated_delta_rule(Q.view(1, 1, 1, N), K.view(1, 1, 1, N), V.view(1, 1, 1, N), g=g.view(1, 1, 1), beta=beta.view(1, 1, 1), initial_state=S.view(1, 1, N, N).clone(),
                                                 output_final_state=True, use_qk_l2norm_in_kernel=True)
    out, S2 = out.view(N), S2.view(N, N)
    # the lines
    h = av.float() + dt_bias
    sp, e0 = F.softplus(h), A_log.float().exp()
    g1 = -e0 * sp
    unit = []
    for x in (Q.float(), K.float()):
        s = (x * x).sum(dim=-1, keepdim=True)
        t = s + 1e-6
        v = torch.rsqrt(t)
        unit.append((x, s, t, v, x * v))
    q, k = unit[0][4], unit[1][4]
    u = q / (N ** 0.5)
    d = g1.exp()
    S1 = S * d
    m = (S1 * k.unsqueeze(-1)).sum(dim=-2)
    w = V.float() - m
    bt = beta.float()
    de = w * bt
    p = k.unsqueeze(-1) * de.unsqueeze(-2)
    S3 = S1 + p
    sm = (S3 * u.unsqueeze(-1)).sum(dim=-2)
    o = sm.to(torch.bfloat16)
    bits = lambda x: x.contiguous().view(torch.int32 if x.dtype == torch.float32 else torch.int16)
    ask("same state, bit for bit", N * N, int((bits(S2) != bits(S3)).sum()), trial)
    ask("same read, bit for bit", N, int((bits(out) != bits(o)).sum()), trial)
    # every line with whole numbers
    eps = nearest(Fr(1, 10 ** 6))
    fS, fS1, fS3, fk, fu, fm, fw, fde, fV = f(S), f(S1), f(S3), f(k), f(u), f(m), f(w), f(de), f(V)
    fd, fb = f(d)[0], f(bt)[0]
    op("shift", [f(av)[0] - 110], f(h), trial)
    op("rate", [-f(e0)[0] * f(sp)[0]], f(g1), trial)
    for name, (x, s, t, v, y) in zip(("query", "key"), unit):
        fx, fs, ft, fv = f(x), f(s)[0], f(t)[0], f(v)[0]
        total(name + ", squares", [z * z for z in fx], fs, trial)
        op(name + ", plus 10^-6", [fs + eps], [ft], trial)
        op(name + ", times the inverse root", [z * fv for z in fx], f(y), trial)
        ask("value of the inverse root", 1, not (fv > 0 and abs(fv * fv * ft - 1) <= Fr(1, 2 ** 20)) or (ft == 16384 and fv != Fr(1, 128)), [trial, str(float(ft))])
    fq = f(q)
    for name, c in roots.items():
        true = [z / c for z in fq] if "product" not in name else [z * c for z in fq]
        found[name] = found.get(name, 0) + sum(nearest(x) != y for x, y in zip(true, fu))
    op("decay", [z * fd for z in fS], fS1, trial)
    for c in range(0, N, 1 if len(kr) else 8):
        total("mem", [fS1[r * N + c] * fk[r] for r in range(N)], fm[c], trial)
    op("diff", [fV[c] - fm[c] for c in range(N)], fw, trial)
    op("gate", [z * fb for z in fw], fde, trial)
    op("write, the product", [fk[r] * fde[c] for r in range(N) for c in range(N)], f(p), trial)
    op("write, the sum", [x + y for x, y in zip(fS1, f(p))], fS3, trial)
    fo, fsm = f(o), f(sm)
    for c in range(0, N, 1 if len(qr) else 8):
        total("read", [fS3[r * N + c] * fu[r] for r in range(N)], fsm[c], trial)
    ask("line read, to 16 bits", N - sum(small(x) for x in fsm), sum(not small(x) and nearest(x, 8) != y for x, y in zip(fsm, fo)), trial)
    # the two rules
    nokey, one = not any(fk), len(kr) == 1
    for r in range(N):
        keep = wr <= -128 or nokey or (one and r != kr[0])
        for c in range(N):
            x, y = fS[r * N + c], fS3[r * N + c]
            if keep and dec in (0.0, 110.0, 238.0):
                if small(x / 2):
                    low["rule for the state"] = low.get("rule for the state", 0) + 1
                    continue
                ok = y == x if dec == 0 else y == 0 if dec == 238 else abs(y - x / 2) <= abs(x) / 2 ** 21
                ask("rule for the state, keep", 1, not ok, [trial, r, c, str(float(x)), str(float(y))])
            if wr >= 128 and one and r == kr[0] and dec in (0.0, 110.0, 238.0) and x >= 0 and (fV[c] == 0 or (fV[c] in (128, 2 ** 24) and x <= fV[c])):
                ask("rule for the state, write", 1, y != fV[c], [trial, r, c, str(float(x)), str(float(fV[c])), str(float(y))])
    if not any(f(Q)):
        ask("rule for the read, no row", N, sum(x != 0 for x in fo), trial)
    if len(qr) == 1:
        kap = fu[qr[0]]
        ask("rule for the read, one row", 1, not (kap > 0 and abs(kap * kap * 128 - 1) <= Fr(1, 2 ** 20)), trial)
        cols = [c for c in range(N) if not small(kap * fS3[qr[0] * N + c])]
        low["rule for the read"] = low.get("rule for the read", 0) + N - len(cols)
        ask("rule for the read, one row", len(cols), sum(abs(fsm[c] - kap * fS3[qr[0] * N + c]) > kap * abs(fS3[qr[0] * N + c]) / 2 ** 20 for c in cols), trial)
    if len(qr) == 2:
        for c in range(N):
            x, y = fS3[qr[0] * N + c], fS3[qr[1] * N + c]
            if small(x / 16) or small(y / 16):
                low["rule for the read"] = low.get("rule for the read", 0) + 1
            elif x >= 0 and y >= 0:
                ask("rule for the read, two rows", 1, abs(fsm[c] - (x + y) / 16) > (x + y) / 2 ** 24, [trial, c, str(float(x)), str(float(y))])
name = torch.cuda.get_device_name(0) if dev.startswith("cuda") else ([x.split(":")[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")] or [platform.processor()])[0]
info = {"device": dev, "chip": name, "torch": torch.__version__, "transformers": transformers.__version__, "code path": torch.backends.cpu.get_cpu_capability(), "trials": a.trials, "seed": a.seed, "seconds": round(time.time() - t0)}
print(json.dumps(info))
for w in count:
    print(f"{w:58s} checked {count[w]:11,d}   wrong {bad[w]:6d}")
print("below the range, not judged:", {w: n for w, n in low.items() if n})
print("the division by 128 ** 0.5, numbers that differ:", found)
for n in notes:
    print("NOTE", n)
json.dump({"machine": info, "checked": count, "wrong": bad, "below the range, not judged": low, "division, numbers that differ": found, "notes": notes}, open(a.out, "w"), indent=1)
