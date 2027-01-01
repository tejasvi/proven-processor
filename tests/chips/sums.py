"""Statement (A) on this machine: is every result of a 16-bit matrix product possible if the products are added in 32 bits, two at a time, in some order, each result exact or off by at most
one part in 2^23 (`Sum32 Op32` of Chip/Lib32.lean)?

    python sums.py OUT.json [--device cuda|cpu] [--sum16 on|off] [--rounds N]

Rows with 2 to 5 products that are not 0: for each row all orders of adding are gone through, and the set of possible results is computed (single values and intervals).  A result outside of this
set is impossible under (A).  `forced`: rows for which (A) leaves one 16-bit number only.
many      rows with 6 to 9 products that are not 0.  Going through all orders takes long there, so simple orders are tried first (lanes of 1 to 32 columns, each addition to nearest), and with several tokens in one call the
          published model of the matrix unit, block by block; what it gives is a sum in the sense of `Sum32 Op32` (`blockAdd_sum` in Chip/LibBlock.lean).  Only for rows that none of these explains all orders are gone through
single    one product, sum or difference of two 32-bit numbers, as in the recurrent step: is the result the nearest 32-bit number, ties to even?
sum32     sums over rows of 32-bit numbers (`.sum`): 2 to 5 terms that are not 0, judged in the same way, but on the 32-bit result itself
unit      which adder is at work: rows whose result differs between a 32-bit addition to nearest and the block addition of NVIDIA's matrix units
control   the same judge on weaker adders, which it must catch, and on the published model of the block addition (arXiv:2512.07004), which must be possible"""
import argparse
import itertools
import json
import os
import platform

import numpy as np
import torch
import torch.nn.functional as F

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
ap.add_argument("--sum16", choices=("on", "off"), default="off")
ap.add_argument("--rounds", type=int, default=40)
ap.add_argument("--seed", type=int, default=1)
ap.add_argument("--only", default="control,unit,run,many,single,sum32")
a = ap.parse_args()
dev = a.device
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = a.sum16 == "on"
g = np.random.default_rng(a.seed)
U, TINY = 2.0**-23, 2.0**-48
rows = []


def rec(what, n, bad, **more):
    rows.append(dict(what=what, rows=int(n), impossible=int(bad), **more))
    print(f"{what:96s} rows {int(n):11,d}  impossible {int(bad):9,d}  " + "  ".join(f"{k}: {v}" for k, v in more.items()), flush=True)


def f32(x):
    return np.asarray(x, dtype=np.float64).astype(np.float32).astype(np.float64)           # to the nearest 32-bit number


def round8(v):
    v = np.asarray(v, dtype=np.float64)
    m, e = np.frexp(np.abs(v))
    s = np.ldexp(1.0, e - 8)
    return np.copysign(np.rint(np.abs(v) / s) * s, v)


# ------------------------------------------------------------------------------------------------ the judge
def add(A, B):
    """possible results of one addition: A and B are (lowest, highest); a single value if both are equal"""
    lo, hi = A[0] + B[0], A[1] + B[1]
    point = (A[0] == A[1]) & (B[0] == B[1]) & (f32(lo) == lo)                             # the true value has at most 24 significant bits: exact
    return np.where(point, lo, lo - np.abs(lo) * U), np.where(point, hi, hi + np.abs(hi) * U)


def possible(P):
    """P: rows x n products.  All ways to add them two at a time: a list of (lowest, highest)."""
    n = P.shape[1]
    sets = {frozenset([i]): [(P[:, i], P[:, i])] for i in range(n)}
    for k in range(2, n + 1):
        for S in itertools.combinations(range(n), k):
            out = []
            for r in range(1, k // 2 + 1):
                for L in itertools.combinations(S, r):
                    R = tuple(x for x in S if x not in L)
                    if 2 * r == k and L > R:
                        continue
                    out += [add(x, y) for x in sets[frozenset(L)] for y in sets[frozenset(R)]]
            sets[frozenset(S)] = out
    return sets[frozenset(range(n))]


def judge(P, out):
    """number of results that no order can give, rows with one possible 16-bit result only, and the first bad row"""
    ok = np.zeros(len(P), dtype=bool)
    lo_, hi_ = np.full(len(P), np.inf), np.full(len(P), -np.inf)
    for lo, hi in possible(P):
        l8, h8 = round8(lo - np.abs(lo) * TINY * (lo != hi)), round8(hi + np.abs(hi) * TINY * (lo != hi))
        ok |= (out >= l8) & (out <= h8)
        lo_, hi_ = np.minimum(lo_, l8), np.maximum(hi_, h8)
    bad = np.nonzero(~ok)[0]
    return len(bad), int((lo_ == hi_).sum()), (P[bad[0]].tolist(), float(out[bad[0]])) if len(bad) else None


# ------------------------------------------------------------------------------------------------ rows made to decide
def eight(n, lo, hi):
    """random numbers with 8 significant bits and exponents lo .. hi - 1"""
    return np.ldexp(g.integers(128, 256, n) / 128.0, g.integers(lo, hi, n)) * g.choice((-1.0, 1.0), n)


def make(kind, R):
    """weights (R x n), inputs (n): 16-bit numbers; the products have up to 16 bits"""
    if kind == "two":                                    # a 9-bit number, half-way between two 16-bit numbers, and a small one that decides
        W = np.stack([eight(R, 0, 1), eight(R, -30, -7)], 1)
        return W, np.array([1.0 + 2.0**-7, 1.0 + g.integers(0, 128) / 128.0])
    if kind == "two, half-way":
        k = g.integers(128, 256, R)
        return np.stack([np.ldexp(k / 128.0, 1), np.ldexp(1.0, -7) * np.ones(R), eight(R, -30, -9)], 1), np.array([1.0, 1.0, 1.0])
    if kind == "cancel 1":                               # p, -p and a small one
        p = eight(R, 0, 4)
        return np.stack([p, -p, eight(R, -32, 2)], 1), np.array([1.5, 1.5, 1.0 + g.integers(0, 128) / 128.0])
    if kind == "cancel 2":                               # p, -p and two small ones
        p = eight(R, 0, 4)
        return np.stack([p, -p, eight(R, -32, 2), eight(R, -32, 2)], 1), np.array([1.0 + 2.0**-7, 1.0 + 2.0**-7] + list(1.0 + g.integers(0, 128, 2) / 128.0))
    if kind == "cancel 3":                               # p, q, -p, -q and a small one
        p, t = eight(R, 0, 4), eight(R, -26, 4)
        return np.stack([p, t, -p, -t, eight(R, -32, 0)], 1), np.array([1.25, 1.0, 1.25, 1.0, 1.0 + g.integers(0, 128) / 128.0])
    if kind == "near 2^-24":                             # 1, two small ones round the last place of 1, and -1
        return np.stack([np.ones(R), eight(R, -26, -21), eight(R, -26, -21), -np.ones(R)], 1), np.array([1.0, 1.0, 1.0, 1.0])
    raise ValueError(kind)


KINDS = ("two", "two, half-way", "cancel 1", "cancel 2", "cancel 3", "near 2^-24")
SHAPES = (("in_proj_qkv", 8192, 3968), ("in_proj_a", 32, 3968), ("gate_proj", 9216, 3968), ("out_proj", 3968, 4096), ("down_proj", 3968, 9216))


def bf(x):
    return torch.from_numpy(np.asarray(x, dtype=np.float32)).to(dev).to(torch.bfloat16)


def run():
    for tokens in (1, 8, 64, 512) if dev == "cuda" else (1, 8):
        for nm, R, C in SHAPES:
            for kind in KINDS:
                n = bad = forced = 0
                first = None
                for _ in range(max(1, a.rounds // (1 if tokens == 1 else 4)) * (1 if R > 100 else 8)):
                    W, x = make(kind, R)
                    k = W.shape[1]
                    at = np.sort(g.choice(C, k, replace=False)) if g.random() < 0.5 else g.integers(0, C - 16) + np.sort(g.choice(16, k, replace=False))      # far apart, or close together
                    at = g.permutation(at)
                    full, v = np.zeros((R, C), dtype=np.float32), np.zeros(C, dtype=np.float32)
                    full[:, at], v[at] = W, x
                    X = np.tile(v, (tokens, 1))
                    y = F.linear(bf(X)[None], bf(full))[0].float().cpu().numpy().astype(np.float64)
                    for t in sorted({0, tokens - 1}):
                        b, f, w = judge(W * x, y[t])
                        n, bad, forced, first = n + R, bad + b, forced + f, first or w
                rec(f"{nm} {C} -> {R}, {tokens} token{'s' if tokens > 1 else ''} in one call: {kind}", n, bad, forced=f"{forced:,}", **({"first": first} if first else {}))


def make_many(kind, R, n):
    """as `make`, with n products"""
    if kind == "pairs that cancel":                      # p, -p, q, -q, ... and one or two small ones
        k = (n - 1) // 2
        p = [eight(R, -4 * i, 4) for i in range(k)]
        W = np.stack([z for q in p for z in (q, -q)] + [eight(R, -30, 0) for _ in range(n - 2 * k)], 1)
        x = np.repeat(1.0 + g.integers(0, 128, k) / 128.0, 2)
        return W, np.concatenate([x, 1.0 + g.integers(0, 128, n - 2 * k) / 128.0])
    if kind == "around the last place":                  # a number, n - 2 terms around its 24th place, and the number taken away
        b = np.ldexp(g.integers(128, 256, R) / 128.0, 0)
        return np.stack([b] + [eight(R, -27, -20) for _ in range(n - 2)] + [-b], 1), np.array([1.0] + list(1.0 + g.integers(0, 128, n - 2) / 128.0) + [1.0])
    if kind == "half-way in 16 bits":                    # a 9-bit number and terms that decide to which side it is rounded
        k = g.integers(128, 256, R)
        return np.stack([np.ldexp(k / 128.0, 1), np.ldexp(1.0, -7) * np.ones(R)] + [eight(R, -30, -12) for _ in range(n - 2)], 1), np.ones(n)
    raise ValueError(kind)


def simple(P, at, out):
    """rows that one of these orders explains: the columns in L lanes, each lane from left to right or from right to left, then the lanes one after the other or in halves; every addition to the nearest 32-bit number"""
    ok = np.zeros(len(P), dtype=bool)
    for L in (1, 2, 4, 8, 16, 32):
        for back in (False, True):
            lanes = np.zeros((len(P), L))
            for i in (np.argsort(at)[::-1] if back else np.argsort(at)):
                lanes[:, at[i] % L] = f32(lanes[:, at[i] % L] + P[:, i])
            s = np.zeros(len(P))
            for q in range(L):
                s = f32(s + lanes[:, q])
            ok |= round8(s) == out
            while lanes.shape[1] > 1:
                h = lanes.shape[1] // 2
                lanes = f32(lanes[:, :h] + lanes[:, h:])
            ok |= round8(lanes[:, 0]) == out
    return ok


def units(W, x, at, out):
    """rows that the published model explains: 8 neighbouring columns and the running sum in one addition, every number cut off 24 places behind the largest exponent (that of a product is the sum of the exponents of its
    factors), the sum cut to 24 bits; the blocks from left to right.  First result: one running sum.  Second: or the row in pieces of 192 or 576 columns, each
    piece from 0 on, the pieces then added to nearest, from left to right or from right to left (so the L4 does it for the matrix with 32 rows, with 64 and with 512 tokens)"""
    exponent = lambda v: np.where(v == 0, -(10**6), np.frexp(np.abs(v))[1] - 1)                                 # noqa: E731

    def cut(t, e):
        E = e.max(1, keepdims=True)
        q = np.ldexp(1.0, np.maximum(E, -900) - 24)
        v = (np.sign(t) * np.floor(np.abs(t) / q) * q).sum(1)
        z = np.ldexp(1.0, np.frexp(np.abs(v))[1] - 24)
        return np.sign(v) * np.floor(np.abs(v) / z) * z
    P, EP = W * x, exponent(W) + exponent(x)
    ok = np.zeros(len(P), dtype=bool)
    for width in (1 << 30, 192, 576):
        part = {}
        for b in np.unique(at // 8):
            c, k = np.nonzero(at // 8 == b)[0], b * 8 // width
            r = part.get(k, np.zeros(len(P)))
            part[k] = cut(np.column_stack([P[:, c], r]), np.column_stack([EP[:, c], exponent(r)]))
        for order in (sorted(part), sorted(part, reverse=True)):
            v = np.zeros(len(P))
            for k in order:
                v = f32(v + part[k])
            ok |= round8(v) == out
        if width == 1 << 30:
            plain = ok.copy()
    return plain, ok


def many():
    for tokens in (1, 2, 8, 64, 512) if dev == "cuda" else (1, 8):
        for nm, R, C in SHAPES:
            for kind in ("pairs that cancel", "around the last place", "half-way in 16 bits"):
                n = easy = bad = left = model = plain = 0
                first = None
                for t in range(max(1, a.rounds // (1 if tokens == 1 else 4)) * (1 if R > 100 else 8)):
                    k = 6 + t % 4
                    W, x = make_many(kind, R, k)
                    at = np.sort(g.choice(C, k, replace=False)) if g.random() < 0.5 else g.integers(0, C - 40) + np.sort(g.choice(40, k, replace=False))
                    at = g.permutation(at)
                    full, v = np.zeros((R, C), dtype=np.float32), np.zeros(C, dtype=np.float32)
                    full[:, at], v[at] = W, x
                    y = F.linear(bf(np.tile(v, (tokens, 1)))[None], bf(full))[0, tokens - 1].float().cpu().numpy().astype(np.float64)
                    ok = simple(W * x, at, y)
                    n, easy = n + R, easy + int(ok.sum())
                    if tokens > 1 and dev == "cuda":
                        u1, u = units(W, x, at, y)
                        plain, model = plain + int(u1.sum()), model + int(u.sum())
                        ok |= u
                    rest = np.nonzero(~ok)[0]
                    lim = {6: 4000, 7: 400, 8: 20, 9: 0}[k]
                    if len(rest):
                        if lim:
                            b, _, w = judge((W * x)[rest[:lim]], y[rest[:lim]])
                            bad, first = bad + b, first or w
                        left += max(0, len(rest) - lim)
                rec(f"many: {nm} {C} -> {R}, {tokens} token{'s' if tokens > 1 else ''} in one call: 6 to 9 products, {kind}", n, bad, simple_order=f"{easy:,}", block_model=f"{model:,}", block_model_with_one_running_sum=f"{plain:,}", not_gone_through=f"{left:,}", **({"first": first} if first else {}))


# ------------------------------------------------------------------------------------------------ which adder is at work
def unit():
    e = 2.0**-24
    probes = [("1, 1.5 e, -1", [1, 1.5 * e, -1], "nearest: 2 or 1.5;  block: 1;  exact: 1.5"), ("1, e, e, -1", [1, e, e, -1], "nearest, one after the other: 0;  block: 2;  exact: 2"),
              ("1, e / 2, e / 2, e, -1", [1, e / 2, e / 2, e, -1], "nearest: 0 or 2;  block: 1;  exact: 2"), ("1, 0.75 e, 0.75 e, -1", [1, 0.75 * e, 0.75 * e, -1], "nearest: 2 or 4;  block: 0;  exact: 1.5")]
    for tokens in (1, 8, 512) if dev == "cuda" else (1,):
        for nm, R, C in SHAPES:
            for name, p, expect in probes:
                seen = {}
                for place, at in (("neighbours", lambda o: o + np.arange(len(p))), ("8 apart", lambda o: o + 8 * np.arange(len(p))), ("far apart", lambda o: np.linspace(0, C - 1, len(p)).astype(int))):
                    full, v = np.zeros((R, C), dtype=np.float32), np.ones(C, dtype=np.float32)
                    for r in range(R):
                        full[r, at(8 * (r % 32))] = p
                    y = F.linear(bf(np.tile(v, (tokens, 1)))[None], bf(full))[0, 0].float().cpu().numpy() / e
                    u, c = np.unique(y, return_counts=True)
                    seen[place] = " ".join(f"{z:g}" + (f"({k})" if len(u) > 1 else "") for z, k in zip(u, c))
                rec(f"unit: {nm}, {tokens} token{'s' if tokens > 1 else ''}: {name} (e = 2^-24), results in e", R * 3, 0, expect=expect, **seen)


# ------------------------------------------------------------------------------------------------ controls
def block(P, extra=1):
    """the published model of one block addition: every term cut to 23 + extra places behind the largest exponent, added, the result cut to 24 bits (products with their exponents as they come)"""
    E = np.frexp(np.abs(P))[1] - 1.0
    E = np.where(P == 0, -1e9, E).max(1, keepdims=True)
    q = np.ldexp(1.0, (E - 23 - extra).astype(int))
    s = (np.sign(P) * np.floor(np.abs(P) / q) * q).sum(1)
    m, e = np.frexp(np.abs(s))
    z = np.ldexp(1.0, e - 24)
    return np.sign(s) * np.floor(np.abs(s) / z) * z


def control():
    """the judge on adders that are known: the first and the third must never be impossible, the others must be caught"""
    N = 200000
    tot = {}
    for kind in KINDS:
        W, x = make(kind, N)
        P = W * x

        def left_to_right(r):
            s = P[:, 0]
            for i in range(1, P.shape[1]):
                s = r(s + P[:, i])
            return s
        for name, s, must in (("32 bits to nearest, left to right", left_to_right(f32), "possible"), ("partial sums in 16 bits, left to right", left_to_right(round8), "caught"),
                              ("block addition, 1 extra bit (A100, Ada)", block(P, 1), "possible"), ("block addition, 2 extra bits (H100, B200)", block(P, 2), "possible"),
                              ("block addition with 22 places", block(P, -1), "caught"), ("block addition with 20 places", block(P, -3), "caught")):
            b, f, w = judge(P, round8(s))
            t = tot.setdefault(name, [0, 0, must])
            t[0], t[1] = t[0] + N, t[1] + b
    for name, (n, b, must) in tot.items():
        rec(f"control: {name}", n, b, must_be=must, as_it_should_be=(b == 0) == (must == "possible"))
        assert (b == 0) == (must == "possible")


# ------------------------------------------------------------------------------------------------ 32-bit numbers
def single():
    """random pairs (24 bits, sizes up to 2^30 apart; half of the sums made to end half-way between two 32-bit numbers); the true result has at most 53 bits, except far apart, where it is the larger one"""
    N = 1 << (24 if dev == "cuda" else 22)
    G = torch.Generator(device=dev).manual_seed(a.seed)
    r = lambda hi: torch.randint(0, hi, (N,), generator=G, device=dev, dtype=torch.int32)                       # noqa: E731
    num = lambda e: ((r(2) << 31) | ((127 + e) << 23) | r(1 << 23)).view(torch.float32)                         # noqa: E731
    tot = {k: [0, 0, 0] for k in ("x * y", "x + y", "x - y", "x + y, half-way", "x + number", "x * number")}
    for t in range(a.rounds):
        x, y = num(r(61) - 30), num(r(61) - 30)
        e = (x.abs().view(torch.int32) >> 23) - 127
        h = torch.ldexp(torch.ones_like(x), e - 24) * (1 - 2 * r(2)) * (2 * r(1 << 6) + 1)                     # an odd multiple of half of the last place of x
        c = float(np.float32(g.uniform(0.1, 8)))
        for k, z, v in (("x * y", x * y, x.double() * y.double()), ("x + y", x + y, x.double() + y.double()), ("x - y", x - y, x.double() - y.double()),
                        ("x + y, half-way", x + h, x.double() + h.double()), ("x + number", x + c, x.double() + c), ("x * number", x * c, x.double() * c)):
            w = v.float()
            tot[k][0] += N
            tot[k][1] += int((z != w).sum())
            tot[k][2] += int((w.double() != v).sum())
    for k, (n, b, q) in tot.items():
        rec(f"single operation in 32 bits: {k}: the nearest number, ties to even", n, b, rounded=f"{q:,}")


def sum32():
    """terms of 24 bits; the possible results are compared with the 32-bit result itself"""
    for name, shape, dim in (("state times key, sum over the 128 rows", (32, 128, 128), 1), ("squares of a stream, sum over 3,968 numbers", (1024, 3968), 1), ("squares in a head, sum over 128 numbers", (4096, 128), 1)):
        for kind in ("two", "three", "cancel", "five"):
            n = bad = exact = 0
            first = None
            for _ in range(a.rounds):
                R = shape[0] * (shape[2] if len(shape) == 3 else 1)
                k = {"two": 2, "three": 3, "cancel": 4, "five": 5}[kind]
                P = np.ldexp(g.integers(1 << 23, 1 << 24, (R, k)).astype(np.float64), g.integers(-44, -20, (R, k))) * g.choice((-1.0, 1.0), (R, k))
                if kind == "cancel":
                    P[:, 1] = -P[:, 0]
                T = torch.zeros(shape, dtype=torch.float32, device=dev)
                at = np.sort(g.choice(shape[dim], k, replace=False))
                V = torch.from_numpy(P.astype(np.float32)).to(dev)
                for c in range(k):
                    if len(shape) == 3:
                        T[:, int(at[c]), :] = V[:, c].reshape(shape[0], shape[2])
                    else:
                        T[:, int(at[c])] = V[:, c]
                s = T.sum(dim=dim).reshape(-1).double().cpu().numpy()
                ok = np.zeros(R, dtype=bool)
                for lo, hi in possible(P):
                    w = (lo != hi) * TINY
                    ok |= (s >= lo - np.abs(lo) * w) & (s <= hi + np.abs(hi) * w)
                n, bad, exact = n + R, bad + int((~ok).sum()), exact + int((s == P.sum(1)).sum())
                if not ok.all() and not first:
                    i = int(np.nonzero(~ok)[0][0])
                    first = (P[i].tolist(), float(s[i]))
            rec(f"sum32: {name}: {kind} terms", n, bad, equal_to_the_true_sum=f"{exact:,}", **({"first": first} if first else {}))


with torch.no_grad():
    for k, f in (("control", control), ("unit", unit), ("run", run), ("many", many), ("single", single), ("sum32", sum32)):
        if k in a.only.split(","):
            f()
try:
    chip = torch.cuda.get_device_name(0) if dev == "cuda" else [x.split(":")[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")][0]
except (OSError, IndexError):
    chip = platform.processor()
info = {"device": dev, "chip": chip, "torch": torch.__version__, "16-bit sums allowed": a.sum16 if dev == "cuda" else None, "variables": {k: v for k, v in os.environ.items() if k.startswith(("ONEDNN", "ATEN"))}}
json.dump({"machine": info, "tests": rows}, open(a.out, "w"), indent=1)
real = [r for r in rows if not r["what"].startswith(("control", "unit", "single"))]
print(f"{sum(r['rows'] for r in real):,} rows judged, impossible under (A): {sum(r['impossible'] for r in real):,}; {info}")
