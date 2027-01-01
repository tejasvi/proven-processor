"""The functions of `Lib` (Chip/Lib32.lean) on this machine, for every input that the file speaks about.

    python functions.py OUT.json [--device cuda|cpu] [--only NAME,NAME]

rsqrt        every 32-bit number from 2^-20 up: the greatest |rsqrt(x)^2 x - 1|, and rsqrt(16384) in tensors of 1 to 64 numbers
decay        the decay line of the layer at the decay numbers 0, 110 and 238, in tensors of 1 to 64 numbers
exp          every 32-bit number from 0 down: between 0 and 1, and 0 from -128 down; exp(0) = 1
activation   SiLU (result in 16 and in 32 bits) and sigmoid for all 65,280 finite 16-bit numbers, in tensors of several lengths
round        every finite 32-bit number turned into a 16-bit number: the nearest one, ties to even
root         the division by 128 ** 0.5 for every finite 32-bit number: which constant, and is the result the nearest number?
temperature  the same for the division of the scores by a temperature
mean         the last step of a mean of 3,968 and of 128 numbers: is the sum divided by the number of terms, or multiplied by its rounded inverse?
Judged in 64-bit arithmetic, where the product of two or the quotient of 32-bit numbers keeps more than twice their digits; the worst cases again with fractions."""
import argparse
import json
import os
import platform
import time
from fractions import Fraction

import numpy as np
import torch
import torch.nn.functional as F

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
ap.add_argument("--only", default=None)
a = ap.parse_args()
dev = a.device
STEP = 1 << 26 if dev == "cuda" else 1 << 24
rows = []


def cpu_name():
    try:
        return [x.split(":")[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")][0]
    except (OSError, IndexError):
        return platform.processor()


info = {"device": dev, "chip": torch.cuda.get_device_name(0) if dev == "cuda" else cpu_name(), "torch": torch.__version__, "cuda": torch.version.cuda if dev == "cuda" else None,
        "code path": None if dev == "cuda" else torch.backends.cpu.get_cpu_capability(), "threads": torch.get_num_threads()}


def rec(rule, what, inputs, failures, **more):
    rows.append(dict(rule=rule, what=what, inputs=int(inputs), failures=int(failures), **more))
    print(f"{rule:12s} {what:86s} inputs {int(inputs):14,d}  failures {int(failures):6d}  " + "  ".join(f"{k}: {v}" for k, v in more.items()), flush=True)
    json.dump({"machine": info, "tests": rows}, open(a.out, "w"), indent=1)


def numbers(lo, hi):
    """the 32-bit numbers with the patterns lo .. hi - 1, in pieces"""
    for u in range(lo, hi, STEP):
        v = torch.arange(u, min(hi, u + STEP), dtype=torch.int64, device=dev)
        yield torch.where(v >= 1 << 31, v - (1 << 32), v).to(torch.int32).view(torch.float32)


def pattern(x):
    return int(np.array([x], dtype=np.float32).view(np.uint32)[0])


def lengths(x, f):
    """f at the number x in tensors of 1 to 64 numbers, close together and with gaps: the different results"""
    got = set()
    for n in range(1, 65):
        t = torch.full((1, 1, n), x, dtype=torch.float32, device=dev)
        got |= set(f(t).double().reshape(-1).tolist())
        u = torch.full((1, n, 3), x, dtype=torch.float32, device=dev)
        got |= set(f(u[:, :, 1]).double().reshape(-1).tolist())
    return sorted(got)


def test_rsqrt():
    lo, hi = pattern(2.0**-20), 0x7F800000
    worst, at, least, lat, bad, n = 0.0, None, 0.0, None, 0, 0
    for x in numbers(lo, hi):
        r = torch.rsqrt(x)
        e = r.double() ** 2 * x.double() - 1
        bad += int((~(r > 0)).sum())
        n += len(x)
        i, j = int(e.argmax()), int(e.argmin())
        if float(e[i]) > worst:
            worst, at = float(e[i]), (float(x[i]), float(r[i]))
        if float(e[j]) < least:
            least, lat = float(e[j]), (float(x[j]), float(r[j]))
    ex = [abs(Fraction(r) ** 2 * Fraction(x) - 1) for x, r in (at, lat)]
    big = max(ex)
    rec("rsqrt_close", "greatest |rsqrt(x)^2 x - 1| over all x >= 2^-20", n, bad + (big > Fraction(1, 2**20)), times_2_to_minus_24=round(float(big * 2**24), 4),
        share_of_2_to_minus_20=round(float(big * 2**20), 4), above=[at[0], round(float(ex[0] * 2**24), 4)], below=[lat[0], round(float(ex[1] * 2**24), 4)])
    got = lengths(16384.0, torch.rsqrt)
    rec("rsqrt_one", "rsqrt(16384) = 1/128, tensors of 1 to 64 numbers", 128, got != [1 / 128], results=got)
    got = lengths(128.0, lambda t: torch.rsqrt((t * t)[..., :1].sum(dim=-1, keepdim=True) + 1e-6))
    rec("rsqrt_one", "the line of l2norm: rsqrt(128 * 128 + 1e-6)", 128, got != [1 / 128], results=got)


def test_decay():
    alog, dt = torch.zeros(1, device=dev), -110.0
    g = lambda t: -alog.float().exp() * F.softplus(t + dt)                                # noqa: E731
    for y, name, ok in ((0.0, "decay_keep", lambda v: v == [1.0]), (110.0, "decay_half", lambda v: all(abs(Fraction(x) - Fraction(1, 2)) <= Fraction(1, 2**23) for x in v)),
                        (238.0, "decay_clear", lambda v: v == [0.0])):
        got = lengths(y, lambda t: g(t).exp())
        rec(name, f"exp(-softplus(a - 110)) at a = {y:g}, tensors of 1 to 64 numbers", 128, not ok(got), results=got)
    for x in (-110.0, 0.0, 128.0):
        got = lengths(x, F.softplus)
        rec("softplus", f"softplus({x:g})", 128, x == -110 and got != [0.0], results=got, patterns=[hex(pattern(v)) for v in got])
    rec("exp", "exp(0)", 128, lengths(0.0, torch.exp) != [1.0] or lengths(-0.0, torch.exp) != [1.0], results=lengths(0.0, torch.exp))


def test_exp():
    n = b1 = b2 = 0
    top = 0.0
    for x in numbers(0x80000000, 0xFF800000):
        e = torch.exp(x)
        low = x <= -128
        b1 += int((~((e >= 0) & (e <= 1))).sum())
        b2 += int((low & (e != 0)).sum())
        k = e[~low]
        n += len(x)
        z = x[(e == 0)]
        if len(z):
            top = float(z.max()) if top == 0.0 else max(top, float(z.max()))
    rec("exp", "every number from 0 down: between 0 and 1", n, b1)
    rec("exp", "every number from -128 down: exactly 0", 0xFF800000 - 0xC3000000, b2, largest_number_with_the_result_0=top)


def bits16(t):
    return t.cpu().contiguous().view(torch.int16).numpy().view(np.uint16)


def test_activation():
    p = np.arange(65536, dtype=np.uint16)
    p = p[(p & 0x7F80) != 0x7F80]
    y = (p.astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    t = torch.from_numpy(p.view(np.int16).copy()).view(torch.bfloat16).to(dev)
    hi, lo = y >= 128, (y <= -128) | (y == 0)
    for what, f in (("SiLU, result in 16 bits", lambda u: F.silu(u)), ("SiLU, result in 32 bits", lambda u: F.silu(u.to(torch.float32)))):
        bad = n = 0
        for cut in (len(t), 9216, 33, 17, 16, 9, 8, 7, 3, 1) if dev == "cpu" else (len(t), 9216, 33, 1):
            m = len(t) if cut >= 33 else 2048
            idx = np.arange(len(t)) if cut >= 33 else np.random.default_rng(cut).choice(len(t), m, replace=False)
            v = np.concatenate([f(c.contiguous()).double().cpu().numpy() for c in t[torch.from_numpy(idx).to(dev)].split(cut)])
            bad += int((v[hi[idx]] != y[idx][hi[idx]]).sum() + (v[lo[idx]] != 0).sum())
            n += int(hi[idx].sum() + lo[idx].sum())
        rec("silu", what + ": y from 128 up, 0 from -128 down and at 0", n, bad)
    v = torch.sigmoid(t).double().cpu().numpy()
    rec("sigm", "sigmoid: 1 from 128 up, 0 from -128 down", int(hi.sum() + (y <= -128).sum()), int((v[hi] != 1).sum() + (v[y <= -128] != 0).sum()))


def test_round():
    n = bad = small = sbad = over = 0
    for lo, hi in ((0, 0x7F800000), (0x80000000, 0xFF800000)):
        for x in numbers(lo, hi):
            u = x.cpu().numpy().view(np.uint32)
            got = bits16(x.to(torch.bfloat16))
            q, rest = u >> 16, u & 0xFFFF
            want = (q + ((rest > 0x8000) | ((rest == 0x8000) & (q & 1 == 1)))).astype(np.uint16)     # the nearest, ties to even, with whole numbers only
            s = (u & 0x7FFFFFFF) < 0x00800000
            d = got != want
            n += int((~s).sum())
            bad += int((d & ~s).sum())
            small += int(s.sum())
            sbad += int((d & s).sum())
            over += int(((want & 0x7FFF) == 0x7F80).sum())
    rec("round8", "every 32-bit number of size 2^-126 or more: the nearest 16-bit number, ties to even", n, bad, of_these_beyond_the_largest_16_bit_number=over)
    rec("note", "numbers below 2^-126 (outside the statement): rounded in the same way", 0, 0, different=f"{sbad} of {small}")


def quotient(name, rule, value, patterns=((0x00800000, 0x7F800000),)):
    """x / value as the code writes it, for all numbers x: is it the nearest number to x / c with c = the 32-bit value, or to x * i with i = the 32-bit inverse?"""
    c = np.float32(value)
    i = np.float32(1) / c
    n = as_div = as_mul = weak = 0
    worst = 0.0
    for lo, hi in patterns:
        for x in numbers(lo, hi):
            y = x / value
            d = x.double()
            ok = (y.abs() >= 2.0**-126) & torch.isfinite(y)                              # inside the range of the format
            as_div += int(((d / float(c)).float() != y)[ok].sum())
            as_mul += int(((d * float(i)).float() != y)[ok].sum())
            e = ((y.double() * value - d) / d).abs()[ok]                                 # against the value itself, a 64-bit number
            if len(e):
                worst = max(worst, float(e.max()))
                weak += int((e > 2.0**-23).sum())
            n += int(ok.sum())
    how = "x / c, rounded once" if as_div == 0 else "x * (1 / c), two roundings" if as_mul == 0 else "neither"
    root = Fraction(float(c)) if as_div == 0 else 1 / Fraction(float(i))
    return n, how, root, worst, weak, as_div, as_mul


def test_root():
    n, how, root, worst, weak, d, m = quotient("root", "root", 128**0.5)
    e = abs(root**2 / 128 - 1)
    rec("root_close", "x / (128 ** 0.5) for every x: nearest number to x / root, with |root^2 / 128 - 1| <= 2^-22", n, min(d, m) + (e > Fraction(1, 2**22)), computed_as=how,
        root=float(root), root_error_times_2_to_24=round(float(e * 2**24), 4), not_nearest_if_divided=d, not_nearest_if_multiplied=m)


def test_temperature():
    for T in (2.0**-16, 2.0**-10 * 1.1, 0.1, 0.3, 0.6, 0.7, 0.9, 1.0, 1.1, 1.3, 2.0, 5.0, 7.7, 10.0, 31.0, 59.9, 60.0):
        n, how, root, worst, weak, d, m = quotient("temperature", "temperature", T, ((pattern(2.0**-40), pattern(2.0**21)),))
        rec("temperature", f"scores / T for T = {T:.10g}, every score from 2^-40 to 2^21", n, min(d, m), computed_as=how, greatest_error_times_2_to_24=round(worst * 2**24, 4), above_2_to_minus_23=weak)


def test_mean():
    for N in (3968, 128):
        c, i = float(N), float(np.float32(1) / np.float32(N))
        n = d = m = 0
        worst = 0.0
        B = (1 << 26 if dev == "cuda" else 1 << 24) // N
        for lo, hi in ((pattern(1.0), pattern(1.0) + (1 << 23 if N == 128 or dev == "cuda" else 1 << 21)), (pattern(2.0**86), pattern(2.0**86) + (1 << 20))):
            for u in range(lo, hi, B):
                x = torch.arange(u, min(hi, u + B), dtype=torch.int32, device=dev).view(torch.float32)
                t = torch.zeros((len(x), N), dtype=torch.float32, device=dev)
                t[:, (u // B) % N] = x                                                   # the sum of one number and zeros is that number
                y = t.mean(-1, keepdim=True)[:, 0]
                v = x.double()
                d += int(((v / c).float() != y).sum())
                m += int(((v * i).float() != y).sum())
                worst = max(worst, float(((y.double() * c - v) / v).abs().max()))
                n += len(x)
        rec("mean", f"mean of {N} numbers, last step, every number of 24 bits between 1 and 2 (processor, 3,968: a quarter) and some near 2^86", n, min(d, m),
            computed_as="sum / N, rounded once" if d == 0 else "sum * (1 / N), two roundings" if m == 0 else "neither", greatest_error_times_2_to_24=round(worst * 2**24, 4))


t0 = time.time()
with torch.no_grad():
    for k, f in (("rsqrt", test_rsqrt), ("decay", test_decay), ("exp", test_exp), ("activation", test_activation), ("round", test_round), ("root", test_root), ("temperature", test_temperature), ("mean", test_mean)):
        if a.only and k not in a.only.split(","):
            continue
        t = time.time()
        f()
        print(f"--- {k}: {time.time() - t:.1f} s", flush=True)
bad = [r for r in rows if r["failures"]]
print(f"done in {time.time() - t0:.0f} s, {len(rows)} lines, lines with failures {len(bad)}; {info}")
