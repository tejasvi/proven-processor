"""The lines of `LibNorm` and `LibSampler` (Chip/LibNorm.lean, Chip/LibSampler.lean) against the library's own functions.

    python norm_choice_lines.py OUT.json [--device cpu|cuda] [--trials N] [--choices N] [--seed N]

Norms.  Every trial takes a vector of 16-bit numbers (3,968 for `Qwen3_5RMSNorm`, 128 for `Qwen3_5RMSNormGated`) and weights, runs the library's own class, and does the lines of `FactorLines`, `EntryLines` and `InnerLines`
one after the other as single operations, worked out in 64 bits and rounded to 32 bits once.  It asks whether the results are equal bit for bit, whether the sum keeps the bound that follows from `Sum32`, in which of the two
forms the library divides by the number of entries, and whether the rule `NormRuleG` holds for the results.
Choice.  Every trial takes the scores of 478,656 tokens and a temperature, runs the library's own `TemperatureLogitsWarper` and softmax, and does the lines of `ArgLines` and `LibShare`.
Values of the functions (inverse root, SiLU, exponential) are taken from the library: the definitions say nothing about how they are computed.
"""
import argparse
import json
import math
import platform
import time
from fractions import Fraction as Fr

import numpy as np
import torch
import torch.nn.functional as F
import transformers
from transformers.generation.logits_process import TemperatureLogitsWarper
from transformers.models.qwen3_5 import modeling_qwen3_5 as M

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--device", default="cpu")
ap.add_argument("--trials", type=int, default=200)
ap.add_argument("--choices", type=int, default=40)
ap.add_argument("--seed", type=int, default=1)
a = ap.parse_args()
dev = a.device
rng = np.random.default_rng(a.seed)
torch.manual_seed(a.seed)
LOW = 2.0 ** -126
count, bad, notes, forms = {}, {}, [], {}


def ask(what, ok, note=None):
    ok = np.asarray(ok)
    count[what] = count.get(what, 0) + ok.size
    wrong = int(ok.size - ok.sum())
    bad[what] = bad.get(what, 0) + wrong
    if wrong and len(notes) < 20:
        notes.append([what, wrong, note])


def f32(x):
    """the 32-bit number nearest to a number that a 64-bit operation gave; for one operation on 32-bit numbers this is the same as rounding once"""
    return np.asarray(x, dtype=np.float64).astype(np.float32)


def round8(x):
    """a 32-bit number to 16 bits: nearest, in the middle the even one"""
    u = np.asarray(x, dtype=np.float32).view(np.uint32).astype(np.uint64)
    u = (u + 0x7FFF + ((u >> 16) & 1)) >> 16 << 16
    return u.astype(np.uint32).view(np.float32)


def num(t):
    return t.detach().float().cpu().numpy()


def d(x):
    return np.asarray(x, dtype=np.float64)


def same(x, y):
    return np.asarray(x, dtype=np.float32).view(np.uint32) == np.asarray(y, dtype=np.float32).view(np.uint32)


def vector(n, kind):
    if kind == 0:  # ordinary numbers
        v = rng.standard_normal(n) * 2.0 ** rng.integers(-3, 6)
    elif kind == 1:  # a stream of the machine: a few columns of 2^40, powers of two, counters, zeros
        v = np.zeros(n)
        big = rng.choice(n, max(2, n // 64), replace=False)
        v[big] = 2.0 ** 40 if n > 1000 else 16384.0
        small = rng.choice(n, n // 4, replace=False)
        v[small] = 2.0 ** rng.integers(-82, 30, small.size) * rng.choice([-1, 1], small.size)
    elif kind == 2:  # sizes from 2^-80 to 2^40
        v = rng.standard_normal(n) * 2.0 ** rng.integers(-80, 41, n).astype(float)
    else:  # all entries of one size: the longest sums
        v = rng.uniform(1, 2, n) * 2.0 ** float(rng.integers(-60, 40))
    return torch.tensor(v, dtype=torch.float32).to(torch.bfloat16).to(dev)


worst = {"sum, in parts of 2^-24": 0.0, "factor squared times mean, minus 1": 0.0, "better factor": 0.0, "results": 0.0}
EPS = np.float32(1e-6)
ask("line eps: the 32-bit number nearest to 10^-6", all(abs(Fr(float(EPS)) - Fr(1, 10 ** 6)) <= abs(Fr(float(z)) - Fr(1, 10 ** 6)) for z in (np.nextafter(EPS, np.float32(0)), np.nextafter(EPS, np.float32(1)))))


def factor(x, N, trial):
    """FactorLines: the numbers p, s, m, t, f, and what is asked about them"""
    X = x.to(torch.float32)
    v = d(num(X))
    p = num(X.pow(2))
    low = v * v < LOW
    ask("line square, from 2^-126 on: the true square", p[~low] == (v * v)[~low], trial)
    ask("line square, below: from 0 to 2^-126", (p[low] >= 0) & (p[low] <= LOW), trial)
    count["squares below 2^-126 that are not 0"] = count.get("squares below 2^-126 that are not 0", 0) + int((low & (v != 0)).sum())
    s = num(X.pow(2).sum(-1))[()]
    true = math.fsum(d(p).tolist())
    err = abs(float(s) - true) / true if true else 0.0
    worst["sum, in parts of 2^-24"] = max(worst["sum, in parts of 2^-24"], err * 2 ** 24)
    ask("line sum: the bound of Sum32", err <= (1 + 2.0 ** -23) ** int((p != 0).sum()) - 1 + 2.0 ** -50, trial)
    m = num(X.pow(2).mean(-1))[()]
    one, two = f32(float(s) / N), f32(float(s) * float(f32(1.0 / N)))
    k = f"mean of {N}: " + ("both forms" if one == two == m else "a division" if one == m else "the rounded inverse" if two == m else "neither")
    forms[k] = forms.get(k, 0) + 1
    ask("line mean: one of the two forms", bool(m == one or m == two), [trial, float(s), float(m)])
    t = f32(float(m) + float(EPS))
    f = num(torch.rsqrt(torch.tensor([float(t)], dtype=torch.float32, device=dev)))[0]
    return v, math.fsum((v * v).tolist()) / N + 1e-6, float(f)


def rule(v, big, g, f, y, trial):
    """NormRuleG: a factor right to one part in 4,096, near which all results lie.  `y`: the numbers before the rounding to 16 bits"""
    z = f * f * big - 1
    h = f * (1 - z / 3)
    w = v * h * (1 + g)
    worst["factor squared times mean, minus 1"] = max(worst["factor squared times mean, minus 1"], abs(z))
    worst["better factor"] = max(worst["better factor"], abs(h * h * big - 1))
    on = (w != 0) & (abs(w) > 2.0 ** -120)
    part = abs(d(y) - w)[on] / abs(w)[on]
    worst["results"] = max(worst["results"], float(part.max(initial=0)))
    ask("rule NormRuleG: the factor", abs(h * h * big - 1) <= 1 / 4096, trial)
    ask("rule NormRuleG: the results", part <= 1 / 4096, trial)


t0 = time.time()
plain = M.Qwen3_5RMSNorm(3968).to(torch.bfloat16).to(dev)
gated = M.Qwen3_5RMSNormGated(128).to(torch.bfloat16).to(dev)
for trial in range(a.trials):
    with torch.no_grad():
        # Qwen3_5RMSNorm
        N = 3968
        x = vector(N, trial % 4)
        g = torch.zeros(N) if trial % 3 == 0 else torch.randn(N) * 2.0 ** float(rng.integers(-4, 4))
        plain.weight.copy_(g.to(torch.bfloat16))
        out = num(plain(x))
        v, big, f = factor(x, N, trial)
        gg = d(num(plain.weight))
        p = f32(v * f)
        w = f32(1.0 + gg)
        q = f32(d(p) * d(w))
        ask("Qwen3_5RMSNorm: the lines give the library's result, bit for bit", same(round8(q), out), trial)
        rule(v, big, gg, f, q, trial)
        # Qwen3_5RMSNormGated, in the file with weights 1; here with others too
        N = 128
        x = vector(N, trial % 4)
        gate = (torch.randn(N) * 2.0 ** float(rng.integers(-2, 8))).to(torch.bfloat16).to(dev)
        gated.weight.copy_(torch.ones(N) if trial % 2 == 0 else (1 + torch.randn(N) / 4).to(torch.bfloat16))
        out = num(gated(x, gate))
        v, big, f = factor(x, N, trial)
        ww = d(num(gated.weight))
        p = f32(v * f)
        y = round8(f32(ww * d(round8(p))))
        act = num(F.silu(gate.to(torch.float32)))
        ask("Qwen3_5RMSNormGated: the lines give the library's result, bit for bit", same(round8(f32(d(y) * d(act))), out), trial)
        if trial % 2 == 0:
            rule(v, big, 0.0, f, p, trial)
norm_s = time.time() - t0

# the choice of the token
V = 478656
t0 = time.time()
for trial in range(a.choices):
    T = float([rng.uniform(2.0 ** -16, 1), rng.uniform(0.1, 2), round(float(rng.uniform(0.1, 60)), 4), 60.0, 0.6, 1.0][trial % 6])
    kind = trial % 5
    if kind == 0:
        y = rng.standard_normal(V) * 8
    elif kind == 1:  # one token far above all others, as at a token of the machine
        y = rng.standard_normal(V) * 4 - 9000
        y[int(rng.integers(V))] = 8000
    elif kind == 2:  # many equal scores
        y = rng.integers(-6, 7, V).astype(float)
    elif kind == 3:  # large scores
        y = rng.uniform(-(2.0 ** 20), 2.0 ** 20, V)
    else:  # tiny scores
        y = rng.standard_normal(V) * 2.0 ** -130
    scores = torch.tensor(y, dtype=torch.float32).to(torch.bfloat16).to(dev).float()
    Y = d(num(scores))
    z_lib = TemperatureLogitsWarper(T)(None, scores.reshape(1, V))
    z = num(z_lib)[0]
    T32 = float(f32(T))
    one, two = f32(Y / T32), f32(Y * float(f32(1.0 / T32)))
    e1, e2 = bool(same(one, z).all()), bool(same(two, z).all())
    k = "temperature: " + ("both forms" if e1 and e2 else "a division" if e1 else "the rounded inverse" if e2 else "neither")
    forms[k] = forms.get(k, 0) + 1
    ask("line divided: one of the two forms for all tokens", e1 or e2, [trial, T])
    g = z.max()
    args = f32(d(z) - float(g))
    p_lib = num(torch.softmax(z_lib, dim=-1))[0]
    e = num(torch.exp(torch.tensor(args, device=dev)))
    top = p_lib[int(z.argmax())]  # the exponential is 1 there, so this is 1 divided by the sum, rounded
    product = f32(d(e) * float(top))
    ok = same(product, p_lib)
    # the sum itself is not seen; a division by it is tried with the nine 32-bit numbers around 1 divided by the greatest result
    s, div = np.float32(1.0 / float(top)), np.zeros(1)
    for k in range(-4, 5):
        c = s
        for _ in range(abs(k)):
            c = np.nextafter(c, np.float32(np.inf if k > 0 else 0))
        o = same(f32(d(e) / float(c)), p_lib)
        if o.sum() > div.sum():
            div = o
    best = "both forms fit equally" if ok.sum() == div.sum() else "the rounded inverse fits" if ok.sum() > div.sum() else "a division fits"
    ok = ok if ok.sum() >= div.sum() else div
    near = abs(d(p_lib) - d(e) * float(top)) <= np.maximum(d(e) * float(top) * 2.0 ** -22, 2.0 ** -148)
    k = "sum of the exponentials: " + best
    forms[k] = forms.get(k, 0) + 1
    count["softmax: results equal bit for bit with torch.exp as the exponential"] = count.get("softmax: results equal bit for bit with torch.exp as the exponential", 0) + int(ok.sum())
    count["softmax: results"] = count.get("softmax: results", 0) + V
    ask("softmax: the results, up to the last two bits of the exponential", near, trial)
    true = math.fsum(d(e).tolist())
    ask("line sum of the exponentials: the bound of Sum32", abs(1.0 / float(top) - true) / true <= (1 + 2.0 ** -23) ** int((e != 0).sum() + 2) - 1, [trial, float(top), true])
    ask("rules: exponential at most 1, an argument up to -128 gives 0, the greatest gives the greatest", [bool((p_lib <= top).all()), bool((p_lib[args <= -128] == 0).all()), bool((args <= 0).all())], trial)
    err = abs(d(args) - (Y - Y.max()) / T)
    ask("rule (S3)", err <= (abs(Y) + abs(Y.max())) / (2.0 ** 20 * T) + 2.0 ** -140, trial)
res = {"device": torch.cuda.get_device_name() if dev == "cuda" else platform.processor() + " " + torch.backends.cpu.get_cpu_capability(), "torch": torch.__version__, "transformers": transformers.__version__,
       "trials": a.trials, "choices": a.choices, "seconds": [round(norm_s), round(time.time() - t0)], "asked": count, "failed": bad, "forms": forms, "worst": worst, "notes": notes}
json.dump(res, open(a.out, "w"), indent=1)
print(json.dumps(res, indent=1))
