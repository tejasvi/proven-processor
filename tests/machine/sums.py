"""Sums of products: is every result of a matrix product one that Table 1 allows?

Table 1 says: the products of a row are added in any order; each product and each sum may be rounded to 32 bits, and such a rounding gives the true number if 24 significant bits are enough for it, and otherwise a number that
is off by at most one part in 2^23.  At the end the sum is rounded to 16 bits, to the nearest number.

short rows   2 to 5 products that are not 0.  For each row all orders of adding are gone through, and every result that Table 1 allows is computed.  A result outside of this set is forbidden.
long rows    the rows of the model as they are stored, with inputs of recorded runs.  For them a consequence of Table 1 is used (theorem LibRow.rule): the sum is the true one if all products are multiples of one power of two and
             their sizes add up to at most 2^24 times it; otherwise it is off by at most (1 + 2^-23)^n - 1 times the sum of the sizes, for n products that are not 0."""
import itertools

import numpy as np
import torch
import torch.nn.functional as F

U, TINY = 2.0**-23, 2.0**-48


def f32(x):
    """to the nearest 32-bit number"""
    return np.asarray(x, dtype=np.float64).astype(np.float32).astype(np.float64)


def round8(v):
    """to the nearest 16-bit number (8 significant bits), in the middle the even one"""
    v = np.asarray(v, dtype=np.float64)
    s = np.ldexp(1.0, np.frexp(np.abs(v))[1] - 8)
    return np.copysign(np.rint(np.abs(v) / s) * s, v)


# ---- what Table 1 allows
def add(A, B):
    """all results of one addition: A, B and the result are (lowest, highest); one value if both are equal"""
    lo, hi = A[0] + B[0], A[1] + B[1]
    point = (A[0] == A[1]) & (B[0] == B[1]) & (f32(lo) == lo)            # a known number with at most 24 significant bits stays as it is
    return np.where(point, lo, lo - np.abs(lo) * U), np.where(point, hi, hi + np.abs(hi) * U)


def allowed(P):
    """P: rows x n products.  Every way to add them, two partial sums at a time: a list of (lowest, highest)"""
    n = P.shape[1]
    sets = {(i,): [(P[:, i], P[:, i])] for i in range(n)}
    for k in range(2, n + 1):
        for S in itertools.combinations(range(n), k):
            sets[S] = [add(x, y) for r in range(1, k // 2 + 1) for L in itertools.combinations(S, r) for R in [tuple(i for i in S if i not in L)] if 2 * r < k or L < R for x in sets[L] for y in sets[R]]
    return sets[tuple(range(n))]


def ends(lo, hi):
    """the 16-bit numbers at both ends of a result"""
    w = TINY * (lo != hi)
    return round8(lo - np.abs(lo) * w), round8(hi + np.abs(hi) * w)


def forbidden(P, out):
    """the rows whose result no order of adding can give"""
    ok = np.zeros(len(P), dtype=bool)
    for lo, hi in allowed(P):
        a, b = ends(lo, hi)
        ok |= (out >= a) & (out <= b)
    return np.nonzero(~ok)[0]


def list_allowed(p):
    """the 16-bit numbers that Table 1 allows for one row of products, for the message"""
    got = []
    for lo, hi in allowed(np.asarray(p, dtype=np.float64)[None]):
        a, b = ends(lo, hi)
        got.append((float(a[0]), float(b[0])))
    got = sorted(set(got))
    return [x[0] if x[0] == x[1] else list(x) for x in got]


# ---- short rows, made to decide
def eight(g, n, lo, hi):
    """random numbers with 8 significant bits and exponents lo .. hi - 1"""
    return np.ldexp(g.integers(128, 256, n) / 128.0, g.integers(lo, hi, n)) * g.choice((-1.0, 1.0), n)


KINDS = ("half-way in 16 bits, a small one decides", "the same with three products", "p, -p and a small one", "p, -p and two small ones", "p, q, -p, -q and a small one", "around the last place of 1")


def make(g, kind, R):
    """weights (R x n) and inputs (n), all 16-bit numbers"""
    i = KINDS.index(kind)
    x = lambda n: list(1.0 + g.integers(0, 128, n) / 128.0)  # noqa: E731
    if i == 0:
        return np.stack([eight(g, R, 0, 1), eight(g, R, -30, -7)], 1), np.array([1.0 + 2.0**-7] + x(1))
    if i == 1:
        return np.stack([np.ldexp(g.integers(128, 256, R) / 128.0, 1), np.full(R, 2.0**-7), eight(g, R, -30, -9)], 1), np.ones(3)
    p, t = eight(g, R, 0, 4), eight(g, R, -26, 4)
    if i == 2:
        return np.stack([p, -p, eight(g, R, -32, 2)], 1), np.array([1.5, 1.5] + x(1))
    if i == 3:
        return np.stack([p, -p, eight(g, R, -32, 2), eight(g, R, -32, 2)], 1), np.array([1.0 + 2.0**-7] * 2 + x(2))
    if i == 4:
        return np.stack([p, t, -p, -t, eight(g, R, -32, 0)], 1), np.array([1.25, 1.0, 1.25, 1.0] + x(1))
    return np.stack([np.ones(R), eight(g, R, -26, -21), eight(g, R, -26, -21), -np.ones(R)], 1), np.ones(4)


SHAPES = (("in_proj_qkv", 8192, 3968), ("in_proj_a", 32, 3968), ("gate_proj", 9216, 3968), ("out_proj", 3968, 4096), ("down_proj", 3968, 9216))


def bf(x, dev):
    return torch.from_numpy(np.asarray(x, dtype=np.float32)).to(dev).to(torch.bfloat16)


def short_rows(g, dev, rounds, tokens=1, form="tokens", shapes=SHAPES):
    """yields, for each shape of a matrix in the model, [what, rows judged, rows with a forbidden result, first such row]"""
    for name, R, C in shapes:
        n, bad, first = 0, 0, None
        for kind in KINDS:
            for _ in range(rounds * (1 if R > 100 else 8)):
                W, x = make(g, kind, R)
                k = W.shape[1]
                at = np.sort(g.choice(C, k, replace=False)) if g.random() < 0.5 else g.integers(0, C - 16) + np.sort(g.choice(16, k, replace=False))     # far apart, or close together
                at = g.permutation(at)
                full, v = np.zeros((R, C), dtype=np.float32), np.zeros(C, dtype=np.float32)
                full[:, at], v[at] = W, x
                X = bf(np.tile(v, (tokens, 1)), dev)
                y = F.linear(X[None] if form == "tokens" else X[:, None], bf(full, dev)).reshape(tokens, R).float().cpu().numpy().astype(np.float64)
                for t in sorted({0, tokens - 1}):
                    b = forbidden(W * x, y[t])
                    n, bad = n + R, bad + len(b)
                    if len(b) and first is None:
                        p = (W * x)[b[0]]
                        first = f"{name}, a row of {C:,} numbers with the products {p.tolist()} in the columns {at.tolist()} gives {y[t][b[0]]:g}; Table 1 allows {list_allowed(p)}"
        yield f"short rows, {name} ({C} -> {R})" + ("" if tokens == 1 else f", {tokens} {form} in one call"), n, bad, first


def convolution(g, dev, rounds):
    """the same for the convolution of the layers: 8,192 channels with 4 weights each"""
    N, n, bad, first = 8192, 0, 0, None
    for kind in KINDS[:4] + KINDS[5:]:
        for _ in range(rounds):
            W, x = make(g, kind, N)
            k = W.shape[1]
            at = g.permutation(4)[:k]
            w, v = np.zeros((N, 4), dtype=np.float32), np.zeros((N, 4), dtype=np.float32)
            w[:, at], v[:, at] = W, x
            y = F.conv1d(bf(v, dev)[None], bf(w, dev)[:, None], groups=N)[0, :, 0].float().cpu().numpy().astype(np.float64)
            b = forbidden(W * x, y)
            n, bad = n + N, bad + len(b)
            if len(b) and first is None:
                p = (W * x)[b[0]]
                first = f"convolution with the products {p.tolist()} gives {y[b[0]]:g}; Table 1 allows {list_allowed(p)}"
    yield "short rows, convolution (4 weights)", n, bad, first


def sums32(g, dev, rounds):
    """sums of 32-bit numbers, as in the norms and in the recurrent step: the 32-bit result itself is judged"""
    for name, shape, dim in (("state times key, over 128 rows", (32, 128, 128), 1), ("squares of a stream, over 3,968 numbers", (1024, 3968), 1), ("squares in a head, over 128 numbers", (4096, 128), 1)):
        n, bad, first = 0, 0, None
        R = shape[0] * (shape[2] if len(shape) == 3 else 1)
        for t in range(3 * rounds):
            k = (2, 3, 4, 5)[t % 4]
            P = np.ldexp(g.integers(1 << 23, 1 << 24, (R, k)).astype(np.float64), g.integers(-44, -20, (R, k))) * g.choice((-1.0, 1.0), (R, k))
            if k == 4:
                P[:, 1] = -P[:, 0]
            T = torch.zeros(shape, dtype=torch.float32, device=dev)
            V = torch.from_numpy(P.astype(np.float32)).to(dev)
            for c, at in enumerate(np.sort(g.choice(shape[dim], k, replace=False)).tolist()):
                if len(shape) == 3:
                    T[:, at, :] = V[:, c].reshape(shape[0], shape[2])
                else:
                    T[:, at] = V[:, c]
            s = T.sum(dim=dim).reshape(-1).double().cpu().numpy()
            ok = np.zeros(R, dtype=bool)
            for lo, hi in allowed(P):
                w = (lo != hi) * TINY
                ok |= (s >= lo - np.abs(lo) * w) & (s <= hi + np.abs(hi) * w)
            b = np.nonzero(~ok)[0]
            n, bad = n + R, bad + len(b)
            if len(b) and first is None:
                first = f"{name}: the numbers {P[b[0]].tolist()} give {s[b[0]]!r}"
        yield f"32-bit sums, {name}", n, bad, first


# ---- long rows: the stored numbers of the eleven layers with the inputs of recorded runs
def value(b):
    """16-bit patterns -> the numbers"""
    return (np.asarray(b, dtype=np.uint16).astype(np.uint32) << 16).view(np.float32).astype(np.float64)


def last_bit(b):
    """16-bit patterns -> the exponent of the last bit that is 1 (any large number for 0)"""
    b = np.asarray(b, dtype=np.int64)
    m, e = (b & 0x7F) | 0x80, (b >> 7) & 0xFF
    low = np.log2((m & -m).astype(np.float64)).astype(np.int64)
    return np.where(e == 0, 1 << 20, e - 134 + low)


def stored_rows(circuit, inputs, dev, positions):
    """all rows of the eight matrices of each layer that hold a number; yields [what, rows, wrong, first] for each kind of matrix"""
    z, real = np.load(circuit), np.load(inputs)
    H = 3968
    shape = {"qkv": (8192, H), "z": (4096, H), "a": (32, H), "b": (32, H), "out": (H, 4096), "gate": (9216, H), "up": (9216, H), "down": (H, 9216)}
    source = {"out": "out", "down": "down", "gate": "n2", "up": "n2"}
    total = {k: [0, 0, None] for k in shape}
    for L in range(11):
        for k, (R, C) in shape.items():
            ptr, col, val = (z[f"L{L}.{k}.{w}"].astype(np.int64 if w != "val" else np.uint16) for w in ("ptr", "col", "val"))
            if not len(col):
                continue
            rows = np.repeat(np.arange(R), np.diff(ptr))
            W = torch.zeros((R, C), dtype=torch.bfloat16, device=dev)
            W[torch.from_numpy(rows).to(dev), torch.from_numpy(col).to(dev)] = bf(value(val), dev)
            keep = np.nonzero(np.diff(ptr))[0]
            at = ptr[keep]
            w, wl = value(val), last_bit(val)
            X = real[f"L{L}.{source.get(k, 'n1')}"]
            for i in np.linspace(0, len(X) - 1, min(positions, len(X))).astype(int):
                x = X[i]
                y = F.linear(bf(value(x), dev)[None, None], W)[0, 0].float().cpu().numpy().astype(np.float64)[keep]
                p = w * value(x)[col]
                S, A = np.add.reduceat(p, at), np.add.reduceat(np.abs(p), at)
                n = np.add.reduceat((p != 0).astype(np.int64), at)
                u = np.minimum.reduceat(np.where(p != 0, wl + last_bit(x)[col], 1 << 20), at)            # all products are multiples of 2^u
                exact = A <= np.ldexp(1.0, np.minimum(24 + u, 900))
                err = np.where(exact, 0.0, A * (n * 2.0**-23 * (1 + n * 2.0**-23) + 2.0**-48))
                bad = np.nonzero((y < round8(S - err)) | (y > round8(S + err)))[0]
                t = total[k]
                t[0], t[1] = t[0] + len(keep), t[1] + len(bad)
                if len(bad) and t[2] is None:
                    j = bad[0]
                    t[2] = (f"stored row {keep[j]} of {k}_proj in layer {L + 1} of the processor, with {n[j]} products that are not 0, gives {y[j]:g}; Table 1 allows "
                            + (f"only {round8(S[j]):g}" if exact[j] else f"{round8(S[j] - err[j]):g} to {round8(S[j] + err[j]):g}"))
            del W
    for k, t in total.items():
        yield f"long rows, stored numbers, {k}", *t


# ---- planted faults: the judge must notice them, and must let the right adder pass
def planted(g):
    """partial sums rounded to 16 bits: forbidden results must come up; 32-bit sums to the nearest number: none may"""
    bad = good = 0
    for kind in KINDS:
        W, x = make(g, kind, 20000)
        P = W * x
        s = t = P[:, 0]
        for i in range(1, P.shape[1]):
            s, t = round8(s + P[:, i]), f32(t + P[:, i])
        bad, good = bad + len(forbidden(P, s)), good + len(forbidden(P, round8(t)))
    return bad > 1000 and good == 0
