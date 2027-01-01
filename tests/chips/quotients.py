"""Scores divided by a temperature, and the last step of a mean, as PyTorch computes them: a quotient rounded once, or a product with the rounded inverse?

    python quotients.py OUT.txt

1. The constant that stands for 1 / T, for all temperatures with four decimals from 2^-16 to 60: how far is it from 1 / T?
2. For the worst of them, and for usual ones, every 24-bit significand of a score: the greatest error of the quotient, and whether an exact quotient stays exact.
3. Does the larger score ever get the smaller quotient?"""
import sys

import numpy as np
import torch

dev = "cuda" if torch.cuda.is_available() else "cpu"
out = open(sys.argv[1], "w")


def say(*t):
    print(*t, flush=True)
    print(*t, file=out, flush=True)


def numbers(u, v):
    return torch.arange(u, v, dtype=torch.int32, device=dev).view(torch.float32)


say("device", dev, torch.cuda.get_device_name(0) if dev == "cuda" else "", "PyTorch", torch.__version__, "; errors in units of 2^-24, allowed by one rounding in 32 bits: 2")
T = np.round(np.arange(1, 600001) * 1e-4, 4)
T = T[T >= 2.0**-16]
c = T.astype(np.float32)
as_product = np.abs((np.float32(1) / c).astype(np.float64) * T - 1) * 2**24
as_quotient = np.abs(T / c.astype(np.float64) - 1) * 2**24
for name, e in (("product with the rounded inverse", as_product), ("quotient", as_quotient)):
    k = np.argsort(-e)[:3]
    say(f"constant, {name}: greatest error over {len(T):,} temperatures:", [(float(T[j]), round(float(e[j]), 4)) for j in k])
x = numbers(0x3F800000, 0x3F800000 + (1 << 23))


def one(name, y, c):
    q = x.double() / c
    short = (q.float().double() == q) & (q * c == x.double())
    e = (y.double() * c / x.double() - 1).abs() * 2**24
    say(f"{name}: greatest error {float(e.max()):.4f}, above 2 in {int((e > 2).sum()):,} of {len(x):,} cases; the true quotient has at most 24 bits in {int(short.sum()):,} cases, "
        f"another result in {int((y.double() != q)[short].sum()):,} of them")


worst = float(T[np.argmax(as_product)])
two = max((float(as_product[j]), float(T[j])) for j in range(len(T)) if abs(T[j] * 100 - round(T[j] * 100)) < 1e-9)[1]
turned = 0
for t in [worst, two, 0.1, 0.3, 0.7, 0.9, 1.1, 1.3, 7.7, 31.0, 59.9, 60.0, 2.0**-16]:
    one(f"scores / {t}", x / t, t)
    y = numbers(0x3F800000, 0x40000001) / t
    turned += int((y[1:] < y[:-1]).sum())
say("neighbouring scores whose quotients are turned around:", turned)
for N in (3968, 128):
    y = []
    for a in range(0, 1 << 23, 1 << 14):
        m = torch.zeros((1 << 14, N), device=dev)
        m[:, (a >> 14) % N] = x[a:a + (1 << 14)]
        y.append(m.mean(-1))
    one(f"mean of {N} numbers", torch.cat(y), float(N))
