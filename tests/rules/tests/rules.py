"""The rules of the machine's arithmetic (RULES.md), tested one by one on the operations that the model's code calls.

    python rules.py OUT.json [--device cuda|cpu] [--circuit circuit.npz] [--inputs inputs.npz] [--model DIR] [--quick] [--default-sum] [--no-onednn] [--wide] [--only NAME,NAME]

Every result is judged by exact integer arithmetic (rowcheck.c) or against bounds that are far coarser than float64."""
import argparse
import collections
import os
import sys
import time

import numpy as np
import torch
import torch.nn.functional as F
from transformers.activations import ACT2FN
from transformers.models.qwen3_5 import modeling_qwen3_5 as q

from common import P2, Record, bf, bits, check_conv, check_rows, machine, norm0, round_f32, tensor, value

ap = argparse.ArgumentParser()
ap.add_argument("out")
ap.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
ap.add_argument("--circuit", default=None)
ap.add_argument("--inputs", default=None)
ap.add_argument("--model", default=None, help="folder of the published weights, for the stored output head")
ap.add_argument("--quick", action="store_true")
ap.add_argument("--default-sum", action="store_true")
ap.add_argument("--no-onednn", action="store_true")
ap.add_argument("--wide", action="store_true", help="matrix products in 32 bits, results rounded to 16 bits (a way round)")
ap.add_argument("--only", default=None)
ap.add_argument("--seed", type=int, default=1)
a = ap.parse_args()
dev = a.device
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = bool(a.default_sum)
if a.no_onednn:
    torch.backends.mkldnn.set_flags(False)
rec = Record(a.out, dict(machine(dev), matrix_products_in_32_bits=a.wide))
print(rec.info)
rng = np.random.default_rng(a.seed)
ALL = np.arange(65536, dtype=np.uint16)
FIN = ALL[(ALL & 0x7F80) != 0x7F80]                      # all numbers of the format
H, D = 3968, 128


def linear(x, W):
    """the product as the layers call it; --wide: in 32 bits, the result rounded to 16 bits"""
    return F.linear(x.float(), W.float()).to(torch.bfloat16) if a.wide else F.linear(x, W)


def f32(v):
    return torch.from_numpy(np.ascontiguousarray(np.asarray(v, dtype=np.float32))).to(dev)


def inward(lo, hi):
    """the least 32-bit number >= lo and the largest <= hi"""
    a_, b_ = lo.astype(np.float32), hi.astype(np.float32)
    a_ = np.where(a_.astype(np.float64) < lo, np.nextafter(a_, np.float32(np.inf)), a_)
    b_ = np.where(b_.astype(np.float64) > hi, np.nextafter(b_, np.float32(-np.inf)), b_)
    return a_, b_


# ------------------------------------------------------------------------------------------------ rounding to 16 bits
def test_rounding():
    x = f32(value(FIN))
    n0 = (FIN & 0x7F80) != 0                             # (numbers below 2^-126 are looked at apart)
    got = norm0(bits(x.to(torch.bfloat16)))
    ok = got == norm0(FIN)
    rec.add("rb", "every bfloat16 number stays as it is", n0.sum(), (~ok & n0).sum())
    rec.add("note", "numbers below 2^-126, outside the rule: how many change", 0, 0, note=f"{int((~ok & ~n0).sum())} of {int((~n0).sum())}")
    pos = np.arange(0x0080, 0x7F7F, dtype=np.uint32)     # every pair of neighbours y, y+
    lo = pos << 16
    cand = np.concatenate([lo + d for d in (1, 0x7FFF, 0x8000, 0x8001, 0xFFFF)] + [lo + rng.integers(1, 0x10000, len(pos), dtype=np.uint32) for _ in range(16)])
    for sign in (0, 0x80000000):
        u = (cand | sign).astype(np.uint32)
        v = u.view(np.float32)
        r = bits(torch.from_numpy(v.copy()).to(dev).to(torch.bfloat16))
        rec.add("rb", f"nearest number, ties to even: ends, middle and between of every pair of neighbours{' (negative)' if sign else ''}", len(u), (r != round_f32(v)).sum())
    ties = np.array([894, 766, 511 / 512, 513 / 512, -894, 895, 895.5, 767, 1 - 2.0**-10, 1 + 2.0**-10], dtype=np.float32)
    want = np.array([896, 768, 1, 1, -896, 896, 896, 768, 1, 1], dtype=np.float64)
    bad = 0
    for n in (1, 2, 3, 7, 8, 15, 16, 17, 31, 33, 64):    # short tensors take other code than long ones
        for i in range(len(ties)):
            y = value(bits(torch.full((1, 1, n), float(ties[i]), dtype=torch.float32, device=dev).to(torch.bfloat16)))
            bad += int((y != want[i]).sum())
    rec.add("rb", "894, 766, 511/512, 513/512 and six more, in tensors of 1 to 64 numbers", 11 * len(ties), bad)
    # the rules as they are written: Short, near, unit, monotone
    z, e = np.meshgrid(np.arange(-256, 257), np.arange(-120, 101))
    y = np.unique(z * 2.0**e)                            # every short number
    rec.add("rb_short", "every number z * 2^e, |z| <= 256, -120 <= e <= 100, stays as it is", len(y), (value(bits(f32(y).to(torch.bfloat16))) != y).sum())
    lo, hi = inward(y - np.abs(y) / 600, y + np.abs(y) / 600)
    bad = sum(int((value(bits(f32(t).to(torch.bfloat16))) != y).sum()) for t in (lo, hi))
    rec.add("rb_near", "both ends of |y' - y| <= |y| / 600 round to y, for every short y", 2 * len(y), bad)
    z, e = np.meshgrid(np.concatenate([np.arange(-255, -128), np.arange(129, 256)]), np.arange(-120, 101))
    y, u = (z * 2.0**e).reshape(-1), (2.0**e / 4).reshape(-1)
    lo, hi = inward(y - u, y + u)
    bad = sum(int((value(bits(f32(t).to(torch.bfloat16))) != y).sum()) for t in (lo, hi))
    rec.add("rb_near", "a consequence, both ends of |y - z 2^e| <= 2^e / 4 round to z 2^e, for 129 <= |z| <= 255", 2 * len(y), bad)
    t = np.concatenate([cand, cand | 0x80000000]).astype(np.uint32).view(np.float32)
    t = np.sort(t)
    r = value(bits(f32(t).to(torch.bfloat16)))
    rec.add("rb_mono", "results never fall when the inputs grow: the numbers of the tests above in order", len(t) - 1, (np.diff(r) < 0).sum())
    v = rng.integers(0, 1 << 32, 1 << (20 if a.quick else 24), dtype=np.uint64).astype(np.uint32)
    e = v >> 23 & 0xFF
    v = v[(e != 0xFF) & (e != 0)]
    r = bits(torch.from_numpy(v.view(np.float32).copy()).to(dev).to(torch.bfloat16))
    rec.add("rb", "random 32-bit numbers", len(v), (r != round_f32(v.view(np.float32))).sum())


# ------------------------------------------------------------------------------------------------ activation and write gate
def test_activation():
    v = value(FIN)
    silu = ACT2FN["silu"]
    for what, f in (("silu, 16-bit input", lambda t: silu(t)), ("silu, 32-bit input (output gate of a head)", lambda t: silu(t.to(torch.float32)))):
        y = f(tensor(FIN, dev)).double().cpu().numpy()
        hi, lo = v >= 128, (v <= -128) | (v == 0)
        rec.add("silu", f"{what}: y for y >= 128", hi.sum(), (y[hi] != v[hi]).sum())
        rec.add("silu", f"{what}: 0 for y <= -128 and y = 0", lo.sum(), (y[lo] != 0).sum(),
                note="" if (y[lo] == 0).all() else f"largest size {np.abs(y[lo]).max():.3g}")
        t1 = v[(v > 0) & (y != v)].max()
        t0 = v[(v < 0) & (y != 0)].min()
        rec.add("note", f"{what}: how far beyond the rule it holds", 0, 0, note=f"y above {t1:g}, 0 below {t0:g}")
    y = torch.sigmoid(tensor(FIN, dev)).double().cpu().numpy()
    hi, lo = v >= 128, v <= -128
    rec.add("sigm", "sigmoid, 16-bit: 1 for y >= 128", hi.sum(), (y[hi] != 1).sum())
    rec.add("sigm", "sigmoid, 16-bit: 0 for y <= -128", lo.sum(), (y[lo] != 0).sum(), note="" if (y[lo] == 0).all() else f"largest {y[lo].max():.3g}")
    rec.add("note", "sigmoid: how far beyond the rule it holds", 0, 0, note=f"1 above {v[(v > 0) & (y != 1)].max():g}, 0 below {v[(v < 0) & (y != 0)].min():g}")
    bad = n = 0
    pts = [128, 384, 896, 32768, -128, -256, -384, -4096, -2.0**60, 2.0**20, 0.0]
    for size in (1, 3, 5, 8, 9, 16, 17, 31, 32, 33, 63, 9216):
        for p in pts:
            t = torch.full((1, 1, size), p, dtype=torch.bfloat16, device=dev)
            s1, s2, g = silu(t), silu(t.float()), torch.sigmoid(t)
            w = p if p >= 128 else 0.0
            bad += int((s1.double() != w).sum() + (s2.double() != w).sum())
            n += 2 * size
            if p != 0:
                bad += int((g.double() != (1.0 if p > 0 else 0.0)).sum())
                n += size
    rec.add("silu, sigm", "single values in tensors of 1 to 9,216 numbers", n, bad)


# ------------------------------------------------------------------------------------------------ rows
SHAPES = [("in_proj_qkv, q_proj", 8192, 3968), ("in_proj_z", 4096, 3968), ("in_proj_a, in_proj_b", 32, 3968), ("k_proj, v_proj", 1024, 3968), ("out_proj, o_proj", 3968, 4096),
          ("gate_proj, up_proj", 9216, 3968), ("down_proj", 3968, 9216)]


def make_rows(kind, R, Cn):
    """(weights R x C, inputs C) as patterns, with sums that are hard for a kernel that does not add in 32 bits"""
    g = rng
    if kind == "ones":
        return np.full((R, Cn), bf(1.0)), np.full(Cn, bf(1.0))
    if kind == "whole numbers":
        k = 7 if Cn <= 4096 else 3
        return bf(g.integers(-255, 256, (R, Cn)).astype(float)), bf(g.integers(0, k + 1, Cn).astype(float))
    if kind == "large terms that cancel":
        n = 3000 if Cn <= 4096 else 3600
        m = g.integers(1, 256, (R, n // 2)) * 16.0
        W = g.integers(-3, 4, (R, Cn)).astype(float)
        W[:, :n // 2], W[:, n // 2:n] = m, -m[:, g.permutation(n // 2)]
        p = g.permutation(Cn)
        return bf(W[:, p]), np.full(Cn, bf(1.0))
    if kind == "sizes that add up to 2^24":
        W = np.zeros((R, Cn))
        for r in range(R):
            c = g.choice(Cn, 25, replace=False)
            W[r, c[0]] = 2.0**23
            W[r, c[1:24]] = -(2.0 ** g.permutation(23))
            W[r, c[24]] = g.choice((-1.0, 1.0))          # the sum is 0 or 2, and the sizes add up to 2^24 exactly
        return bf(W), np.full(Cn, bf(1.0))
    if kind == "powers of two apart":
        s = 2.0 ** g.integers(-60, 61, (R, 1))           # (the products of the machine's rows lie between 2^-87 and 2^89)
        return bf(g.integers(-255, 256, (R, Cn)) * s), bf(g.integers(0, 4, Cn) * 2.0**g.integers(-27, 28))
    if kind == "sums half-way between two numbers":
        W = np.zeros((R, Cn))
        for r in range(R):
            t = (2 * g.integers(128, 256) + 1) * 2.0 ** g.integers(-3, 6)    # 9 bits, the last one 1
            k = 12
            u = g.integers(-200, 200, k) * 2.0 ** (np.floor(np.log2(t)) - 8)
            c = g.choice(Cn, 2 * k + 2, replace=False)
            W[r, c[:k]], W[r, c[k:2 * k]] = u, -u
            h = np.floor(t / 2.0 ** (np.floor(np.log2(t)) - 7)) * 2.0 ** (np.floor(np.log2(t)) - 7)
            W[r, c[-2]], W[r, c[-1]] = h, t - h
        return bf(W), np.full(Cn, bf(1.0))
    if kind == "random numbers":
        W = (g.integers(0, 2, (R, Cn)) << 15 | g.integers(115, 131, (R, Cn)) << 7 | g.integers(0, 128, (R, Cn))).astype(np.uint16)
        x = (g.integers(0, 2, Cn) << 15 | g.integers(118, 131, Cn) << 7 | g.integers(0, 128, Cn)).astype(np.uint16)
        return W, x
    if kind == "random numbers of very different size":
        W = (g.integers(0, 2, (R, Cn)) << 15 | g.integers(97, 158, (R, Cn)) << 7 | g.integers(0, 128, (R, Cn))).astype(np.uint16)
        x = (g.integers(0, 2, Cn) << 15 | g.integers(97, 158, Cn) << 7 | g.integers(0, 128, Cn)).astype(np.uint16)
        return W, x
    if kind == "random numbers that nearly cancel":      # the true sum is far smaller than its terms, so an error of the sum shows
        n = Cn // 2
        u = (g.integers(0, 2, (R, n)) << 15 | g.integers(107, 148, (R, n)) << 7 | g.integers(0, 128, (R, n))).astype(np.uint16)
        W = np.zeros((R, Cn), dtype=np.uint16)
        p = g.permutation(Cn)
        W[:, p[:n]], W[:, p[n:2 * n]] = u, u[:, ::-1] ^ 0x8000
        k = g.integers(0, Cn, R)
        W[np.arange(R), k] = (g.integers(107, 148, R) << 7 | g.integers(0, 128, R)).astype(np.uint16)
        return W, np.full(Cn, bf(1.0))
    if kind == "3 to 12 numbers that nearly cancel":     # few terms: here the allowed error is small
        W = np.zeros((R, Cn), dtype=np.uint16)
        for r in range(R):
            n = int(g.integers(3, 13))
            c = g.choice(Cn, n, replace=False)
            v = g.integers(-255, 256, n - 1) * 2.0 ** g.integers(-12, 13, n - 1)
            W[r, c[:-1]] = bf(v)
            W[r, c[-1]] = round_f32(np.array([-v.sum()], dtype=np.float32))[0]
        return W, np.full(Cn, bf(1.0))
    if kind == "counter marks":                          # two or three terms: 7 * 128 - 2^k, and 7 - 6 - 2^-k
        W = np.zeros((R, Cn))
        for r in range(R):
            c = g.choice(Cn, 3, replace=False)
            if r % 3:
                W[r, c[0]], W[r, c[1]] = (112.0 if r % 3 == 1 else 96.0), -(2.0 ** g.integers(-60, 80))
                W[r, c[0]] *= 8
            else:
                W[r, c[0]], W[r, c[1]], W[r, c[2]] = 7.0, -6.0, -(2.0 ** -float(g.integers(1, 81)))
        return bf(W), np.full(Cn, bf(1.0))
    raise ValueError(kind)


KINDS = ["ones", "whole numbers", "large terms that cancel", "sizes that add up to 2^24", "powers of two apart", "sums half-way between two numbers", "counter marks", "random numbers",
         "random numbers of very different size", "random numbers that nearly cancel", "3 to 12 numbers that nearly cancel"]


def add_rows(what, m, note=""):
    rec.add("RowRule", what, m["rows"], m["bad_exact"] + m["bad_bound"], m["worst"],
            note=f"exact-sum rows {m['exact']} (wrong {m['bad_exact']}), other rows {m['inexact']} (outside the bound {m['bad_bound']}), at most {m['max_nz']} terms" + (f"; {note}" if note else ""))


def test_rows():
    for nm, R, Cn in SHAPES:
        for kind in KINDS:
            W, x = make_rows(kind, R, Cn)
            y = bits(linear(tensor(x, dev)[None, None], tensor(W, dev)))[0, 0]
            add_rows(f"{nm} {Cn} -> {R}: {kind}", check_rows(W, x, y))
        if dev == "cuda":
            torch.cuda.empty_cache()


def test_head_rows():
    """the output head: 478,656 rows; the full product, 24,576 of its rows judged"""
    R, Cn = 478656, 3968
    if dev == "cuda" and torch.cuda.get_device_properties(0).total_memory < 9e9 or a.quick:
        return
    for kind in ("whole numbers", "random numbers"):
        n = 8192
        W, x = make_rows(kind, n, Cn)
        big = tensor(W, dev).repeat((R + n - 1) // n, 1)[:R]
        y = bits(linear(tensor(x, dev)[None, None], big))[0, 0]
        w0 = np.concatenate([np.arange(0, n), np.arange(R // 2, R // 2 + n), np.arange(R - n, R)])
        add_rows(f"lm_head 3968 -> 478656: {kind}", check_rows(W[w0 % n], x, y[w0]))
        same = (y.reshape(-1)[: R // n * n].reshape(-1, n) == y[:n]).all()
        print(f"    lm_head, {kind}: equal rows {'give' if same else 'do not always give'} equal results (no part of the rule)")
        del big
        if dev == "cuda":
            torch.cuda.empty_cache()


def test_real_head():
    """the last norm and the output head with the stored numbers, for the stream as the machine leaves it: the code of a token in 21 columns, one mark, 0 elsewhere"""
    if not a.model:
        return
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "circuit"))
    from stfile import Checkpoint
    ck = Checkpoint(a.model)
    E, g = np.array(ck.raw("model.embed_tokens.weight")), np.array(ck.raw("model.norm.weight"))
    code = np.arange(2754, 2775)
    ids = np.nonzero((E[:, code] & 0x7FFF).all(1))[0]    # the rows of the machine's tokens
    E_ = tensor(E, dev)
    mod = q.Qwen3_5RMSNorm(H, eps=1e-6).to(dev, torch.bfloat16)
    mod.weight.data.copy_(tensor(g, dev))
    pick = rng.choice(ids, 64 if a.quick else 4096 if dev == "cuda" else 256, replace=False)
    judged = 1 if a.quick else 8 if dev == "cuda" else 2
    tot, worst, big, least, wrong = None, 0.0, 0, np.inf, 0
    for i, r in enumerate(pick):
        x = np.zeros(H)
        x[2776], x[code] = 1.0, np.sign(value(E[r, code])) * 2.0**-20
        n_ = mod(tensor(bf(x), dev)[None, None])
        sc = linear(n_, E_)[0, 0]
        two = torch.topk(sc.float(), 2)
        wrong += int(two.indices[0]) != r
        least = min(least, float(two.values[0] - two.values[1]))
        if i < judged:
            nb = bits(n_)[0, 0]
            d = norm_error(x, value(g), nb)
            worst, big = max(worst, d), big + (d > 2.0**-12)
            m = check_rows(E, nb, bits(sc))
            tot = m if tot is None else {q_: (max if q_ in ("worst", "max_nz") else (lambda u, v: u + v))(tot[q_], m[q_]) for q_ in m}
    rec.add("NormRuleG", "last norm, stored gains, streams of machine tokens", H * judged, big, worst * 4096)
    add_rows("output head, all 478,656 stored rows, streams of machine tokens", tot)
    rec.add("consequence", f"the token's own row wins, by at least 8,192: {len(pick)} of the {len(ids)} machine tokens", len(pick), wrong + (least < 8192), note=f"smallest distance to the second row {least:g}")


def test_more_tokens():
    """outside the claim, which speaks of one token at a time: the same rows with 2 to 512 tokens (or programs side by side) in one call"""
    for nm, R, Cn in (("in_proj_qkv", 8192, 3968), ("in_proj_a", 32, 3968), ("gate_proj", 9216, 3968), ("down_proj", 3968, 9216)):
        for T in (2, 8, 64, 512):
            for form in ("tokens", "programs"):
                if form == "programs" and T > 64:
                    continue
                tot = None
                for kind in ("whole numbers", "large terms that cancel", "3 to 12 numbers that nearly cancel", "random numbers"):
                    W, x = make_rows(kind, R, Cn)
                    X = np.stack([x if t % 2 else np.where(rng.random(Cn) < 0.9, x, 0).astype(np.uint16) for t in range(T)])
                    X_ = tensor(X, dev)
                    y = bits(linear(X_[None] if form == "tokens" else X_[:, None], tensor(W, dev))).reshape(T, R)
                    for t in sorted({0, 1, T // 2, T - 1}):
                        m = check_rows(W, X[t], y[t])
                        tot = m if tot is None else {q_: (max if q_ in ("worst", "max_nz") else (lambda u, v: u + v))(tot[q_], m[q_]) for q_ in m}
                rec.add("more tokens", f"{nm} {Cn} -> {R}, {T} {form} in one call (outside the claim)", tot["rows"], tot["bad_exact"] + tot["bad_bound"], tot["worst"],
                        note=f"exact-sum rows {tot['exact']} (wrong {tot['bad_exact']}), other rows {tot['inexact']} (outside the bound {tot['bad_bound']})")
        if dev == "cuda":
            torch.cuda.empty_cache()


def dense(z, L, k):
    shape = {"qkv": (8192, H), "z": (4096, H), "a": (32, H), "b": (32, H), "out": (H, 4096), "gate": (9216, H), "up": (9216, H), "down": (H, 9216)}[k]
    W = np.zeros(shape, dtype=np.uint16)
    p, c, v = z[f"L{L}.{k}.ptr"], z[f"L{L}.{k}.col"], z[f"L{L}.{k}.val"]
    W[np.repeat(np.arange(len(p) - 1), np.diff(p)), c] = v
    return W


def stream_inputs(kind):
    """normed streams of the allowed form: 62 constants 8, everything else a small number times 2^-37"""
    x = np.zeros(H)
    x[2560:2622] = 8.0
    if kind == "bits":
        x[2622:] = rng.integers(0, 2, H - 2622) * P2
    elif kind == "numbers":
        x[2622:] = rng.integers(0, 256, H - 2622) * P2 * 2.0 ** -rng.integers(0, 9, H - 2622)
    return bf(x)


def test_real_rows():
    if not a.circuit:
        return
    z = np.load(a.circuit)
    inp = np.load(a.inputs) if a.inputs else None
    tot = {}
    for L in range(11):
        for k in ("qkv", "z", "a", "b", "out", "gate", "up", "down"):
            W = dense(z, L, k)
            Wt = tensor(W, dev)
            xs = [("made", x) for x in ([stream_inputs(s) for s in ("bits", "numbers")] if k not in ("out", "down") else
                                        [bf(rng.integers(0, 2, W.shape[1]).astype(float)), bf(rng.integers(0, 226, W.shape[1]).astype(float))])]
            if inp is not None:
                xs += [("real", x) for x in inp[f"L{L}." + {"out": "out", "down": "down", "gate": "n2", "up": "n2"}.get(k, "n1")][: 4 if a.quick else None]]
            for src, x in xs:
                y = bits(linear(tensor(x, dev)[None, None], Wt))[0, 0]
                m = check_rows(W, x, y)
                t = tot.setdefault((k, src), None)
                tot[k, src] = m if t is None else {q_: (max if q_ in ("worst", "max_nz") else (lambda u, v: u + v))(t[q_], m[q_]) for q_ in m}
            del Wt
    for (k, src), m in tot.items():
        add_rows(f"machine layers, stored weights, {k}: {'inputs of real runs' if src == 'real' else 'made-up streams'}", m)


# ------------------------------------------------------------------------------------------------ convolution
def test_conv():
    N = 8192
    inp = np.load(a.inputs) if a.inputs else None
    conv = {L: np.load(a.circuit)[f"L{L}.conv"].reshape(N, 4) for L in range(11)} if a.circuit else {}
    win = {L: inp[f"L{L}.window"] for L in range(11)} if inp is not None else {}
    for kind in ["whole numbers", "random numbers"] + ["stored weights"] * bool(a.circuit) + ["stored weights, windows of real runs"] * bool(a.circuit and a.inputs):
        real = [(L, i) for L in range(11) for i in range(len(win[L]))][:: 6 if a.quick else 1] if "real" in kind else []
        for turn in range(len(real) or (11 if kind == "stored weights" else 3)):
            if kind == "whole numbers":
                W, X = bf(rng.integers(-255, 256, (N, 4)).astype(float)), bf(rng.integers(-255, 256, (N, 5)).astype(float))
            elif kind == "random numbers":
                W, X = ((rng.integers(0, 2, (N, c)) << 15 | rng.integers(100, 150, (N, c)) << 7 | rng.integers(0, 128, (N, c))).astype(np.uint16) for c in (4, 5))
            elif real:
                L, i = real[turn]
                W, X = conv[L], np.concatenate([np.zeros((N, 1), dtype=np.uint16), win[L][i]], 1)
            else:
                W = conv[turn]
                X = bf(rng.choice([128.0, -128.0, 0.0, -384.0, 256.0, 16777216.0, -640.0], (N, 5)))
            for act in (None, "silu"):
                state = tensor(X[:, :4], dev)[None].clone()           # the last four numbers of every channel, the oldest first (its first one is not used)
                y = q.causal_conv1d_update(tensor(X[:, 4:], dev)[None], state, torch.nn.Parameter(tensor(W, dev)), None, activation=act)
                yb = bits(y)[0, :, 0]
                if act is None:
                    m = check_conv(W, X[:, 1:], yb)
                    keep = (bits(state)[0] == X[:, 1:]).all()
                    raw = yb
                else:
                    v = value(raw)
                    sure = (v >= 128) | (v <= -128) | (v == 0)
                    want = np.where(v >= 128, v, 0.0)
                    bad = int((value(yb)[sure] != want[sure]).sum())
            if turn == 0:
                tot, tb, tk, n = m, bad, 0 if keep else 1, int(sure.sum())
            else:
                tot = {k: (max if k in ("worst", "max_nz") else min if k == "first_bad" else (lambda u, w: u + w))(tot[k], m[k]) for k in m}
                tb, tk, n = tb + bad, tk + (0 if keep else 1), n + int(sure.sum())
        add_rows(f"convolution, 8,192 channels, 4 taps, one token: {kind}", tot)
        rec.add("silu", f"activation inside the convolution call: {kind}", n, tb)
        rec.add("kept numbers", f"the window of the convolution moves on exactly: {kind}", tot["rows"], tk)


# ------------------------------------------------------------------------------------------------ norms
def edges(p):
    """the numbers that round to the pattern p: closed interval (as float64)"""
    v = value(p)
    s = np.sign(v)
    m = np.abs(v)
    e = np.maximum((np.asarray(p, dtype=np.int64) >> 7 & 0xFF), 1) - 134
    ulp = np.ldexp(1.0, e)
    low = np.where((np.asarray(p, dtype=np.int64) & 0x7F) == 0, ulp / 4, ulp / 2)   # below a power of two the next number is half as far
    lo, hi = m - low, m + ulp / 2
    return np.where(s < 0, -hi, lo), np.where(s < 0, -lo, hi)


def norm_error(x, gain, out, eps=1e-6):
    """x: numbers (float64), out: patterns.  With f = 1 / sqrt(mean square + eps): the smallest d such that every output is the rounded value of a number within the
    share d of x f (1 + gain)."""
    f = 1 / np.sqrt(np.mean(x * x) + eps)
    c = x * f * (1 + gain)
    lo, hi = edges(out)
    d = np.zeros(len(x))
    nz = c != 0
    r1, r2 = lo[nz] / c[nz], hi[nz] / c[nz]
    r1, r2 = np.minimum(r1, r2), np.maximum(r1, r2)
    d[nz] = np.maximum(np.maximum(r1 - 1, 1 - r2), 0)
    d[~nz] = np.where((out[~nz] & 0x7FFF) == 0, 0, np.inf)
    return d.max()


def test_norm():
    mod = q.Qwen3_5RMSNorm(H, eps=1e-6).to(dev, torch.bfloat16)
    inp = np.load(a.inputs) if a.inputs else None
    cases = {}
    st = []
    for i in range(30):
        x = np.zeros(H)
        x[2560:2622] = 2.0**40
        x[2622:] = rng.integers(0, 256, H - 2622) * 2.0 ** -rng.integers(0, 60 if i % 3 == 0 else 9, H - 2622).astype(float) * (rng.random(H - 2622) < 0.5)
        if i % 5 == 4:
            x[2622:] = rng.integers(-255, 256, H - 2622) * 2.0**20                     # squares together near 2^70, the edge of the rule's use
        if i % 7 == 3:
            x[:2560] = value((rng.integers(0, 2, 2560) << 15 | rng.integers(110, 128, 2560) << 7 | rng.integers(0, 128, 2560)).astype(np.uint16))
        st.append(x)
    cases["made-up streams with 62 constants 2^40"] = st
    cases["random vectors"] = [value((rng.integers(0, 2, H) << 15 | rng.integers(110, 140, H) << 7 | rng.integers(0, 128, H)).astype(np.uint16)) for _ in range(20)]
    cases["a vector of zeros"] = [np.zeros(H)]
    e = np.zeros(H)
    e[2776] = 1
    e[2754:2775] = 2.0**-20 * rng.choice([-1, 1], 21)
    cases["the stream behind the machine (mu = 1, code +-2^-20)"] = [e]
    if inp is not None and "stream" in inp:
        cases["streams of real runs"] = [value(x) for x in inp["stream"]]
    for what, xs in cases.items():
        worst, big = 0.0, 0
        for x in xs:
            t = tensor(bf(x), dev)[None, None]
            y = bits(mod(t))[0, 0]
            d = norm_error(x, np.zeros(H), y)
            worst = max(worst, d)
            big += d > 2.0**-12
        rec.add("NormRule", f"input_layernorm, post_attention_layernorm: {what}", len(xs) * H, big, worst * 4096)
    # the last norm: gains 2^20 on the 21 code columns, 2^60 on tau, -1 elsewhere among the machine columns, random gains in the text columns
    g = np.zeros(H)
    g[:2560] = value((rng.integers(0, 2, 2560) << 15 | rng.integers(110, 130, 2560) << 7 | rng.integers(0, 128, 2560)).astype(np.uint16))
    g[2560:] = -1
    g[2754:2775], g[2777] = 2.0**20, 2.0**60
    mod.weight.data.copy_(tensor(bf(g), dev))
    worst = big = n = 0
    for x in [e] + [np.where(np.arange(H) < 2560, value((rng.integers(0, 2, H) << 15 | rng.integers(110, 135, H) << 7 | rng.integers(0, 128, H)).astype(np.uint16)), e) for _ in range(8)]:
        y = bits(mod(tensor(bf(x), dev)[None, None]))[0, 0]
        d = norm_error(x, g, y)
        worst, big, n = max(worst, d), big + (d > 2.0**-12), n + H
    rec.add("NormRuleG", "last norm with the stored gains", n, big, worst * 4096)


def test_head_norm():
    mod = q.Qwen3_5RMSNormGated(D, eps=1e-6).to(dev, torch.bfloat16)
    R = 32
    K = bf(181 * 2.0**13)                                # 2^24 / sqrt(128) in 16 bits
    open_ = torch.full((R, D), 128.0, dtype=torch.bfloat16, device=dev)

    def run(rows, what):
        """rows: n x 32 x 128 numbers.  With the gate 128 the module returns 128 times the normed number, exactly."""
        worst = big = wrong = off = 0
        for h in rows:
            y = bits(mod(tensor(bf(h), dev), open_))
            y1 = np.where((y & 0x7FFF) == 0, 0, y - (7 << 7)).astype(np.uint16)       # divided by 128
            for i in range(R):
                d = norm_error(h[i], np.zeros(D), y1[i])
                worst, big = max(worst, d), big + (d > 2.0**-12)
            z = bits(mod(tensor(bf(h), dev), -open_))
            wrong += int((norm0(z) != 0).sum())
            gate = rng.choice([128.0, 256.0, 384.0, 512.0, 640.0, 896.0, 1920.0], (R, D))
            z = bits(mod(tensor(bf(h), dev), tensor(bf(gate), dev)))
            off += int((norm0(z) != norm0(exact_round(value(y1) * gate))).sum())
        rec.add("RowRule", f"one product: normed number times open output gate: {what}", len(rows) * R * D, off)
        rec.add("NormRule", f"norm inside a head (128 numbers): {what}", len(rows) * R * D, big, worst * 4096)
        rec.add("silu", f"a closed output gate gives 0: {what}", len(rows) * R * D, wrong)
    c = value(K)
    a1, a2, a3 = np.zeros((40, R, D)), np.zeros((40, R, D)), np.zeros((20, R, D))
    a1[:, :, :2] = c
    a1[:, :, 2:] = rng.integers(0, 2, (40, R, 126)) * 181 * 2.0**-4                    # bits: 2^7 / sqrt(128)
    run(a1, "one row of bits")
    a1[:, :, 2:] = 0
    a1[:, :, 2] = 181 * 2.0 ** (-4 - np.arange(40)[:, None] * 2.0)
    run(a1, "a counter 2^-k, k up to 78")
    a2[:, :, :2] = 2.0**21                               # two rows with the constant 2^24 each: (2^24 + 2^24) / 16
    a2[:, :, 2:66] = rng.integers(0, 256, (40, R, 64)) / 16
    run(a2, "two rows of bytes")
    a3[:] = value((rng.integers(0, 2, a3.shape) << 15 | rng.integers(110, 150, a3.shape) << 7 | rng.integers(0, 128, a3.shape)).astype(np.uint16))
    run(a3, "random numbers")
    # every byte in every column against the exact quotient
    bad = 0
    for b in range(256):
        h = np.zeros((R, D))
        h[:, :2] = 2.0**21
        h[:, 2:] = b / 16
        if b > 200:
            h[:, 34:] = 0
        y = value(bits(mod(tensor(bf(h), dev), open_)))
        bad += int((y[:, 2:34] != b / 16 / 2.0**18 * 128).sum())
    rec.add("NormRule", "consequence: all 256 bytes come out exactly", 256 * R * 32, bad)


# ------------------------------------------------------------------------------------------------ the recurrent step
def step(Q, K, V, an, bn, S, const=None):
    """One token of the recurrent rule as the layer calls it.  Q, K: 16 x 128, V: 32 x 128, an, bn: 32 decay and write numbers (16 bits), S: 32 x 128 x 128 (32 bits).
    const: patterns of the stored dt_bias and A_log (all are -110 and 0)."""
    dt, alog = (tensor(c, dev) for c in const) if const else (torch.full((32,), -110.0, dtype=torch.bfloat16, device=dev), torch.zeros(32, dtype=torch.bfloat16, device=dev))
    aa, bb = tensor(bf(an), dev)[None, None], tensor(bf(bn), dev)[None, None]
    beta = bb.sigmoid()
    g = -alog.float().exp() * F.softplus(aa.float() + dt)
    o, S2 = q.torch_recurrent_gated_delta_rule(tensor(bf(Q), dev)[None, None], tensor(bf(K), dev)[None, None], tensor(bf(V), dev)[None, None], g=g, beta=beta,
                                               initial_state=f32(S)[None].clone(), output_final_state=True, use_qk_l2norm_in_kernel=True)
    return bits(o)[0, 0], S2[0].float().cpu().numpy().astype(np.float64)


def old_numbers(n, kind):
    """numbers that a state can hold: 0, 2^7, 2^24, these halved up to 100 times (with and without the error of the halvings), bytes"""
    c = rng.integers(0, 7, n)
    k = rng.integers(0, 100, n)
    v = np.select([c == 0, c == 1, c == 2, c == 3, c == 4, c == 5], [0.0, 128.0, 2.0**24, 2.0**24 / 2.0**k, 128.0 / 2.0**k, rng.integers(0, 256, n).astype(float)], 128.0 / 2.0 ** (k // 8))
    if kind == "error":
        v = v * (1 + rng.integers(-8192, 8193, n) * 2.0**-23)      # up to 1/1024 away
    return v.astype(np.float32).astype(np.float64)


class Steps:
    """Counts and judges recurrent steps by StateRule and ReadRule."""
    names = ("keep, a = 0", "keep, a = 110", "keep, a = 238", "write", "keep (any numbers), a = 0", "read none", "read one", "read two", "idle head: stays 0")

    def __init__(self):
        self.cnt = {k: [0, 0] for k in self.names}
        self.used = {"keep, a = 110": 0.0, "read one": 0.0, "read two": 0.0}
        self.first = {}
        self.other = collections.Counter()               # inputs of a form that the rules do not speak about

    def judge(self, Q, K, V, an, bn, S, S2, o, any_=False):
        """numbers before the step, the state S2 (exact values) and the read o (patterns) behind it"""
        cnt, used, first = self.cnt, self.used, self.first
        for g in range(32):
            k, qq = K[g // 2], Q[g // 2]
            kr, qr = np.nonzero(k)[0], np.nonzero(qq)[0]
            hot = len(kr) == 1 and k[kr[0]] == 128
            if an[g] == 0 and bn[g] == 0 and not V[g].any() and not S[g].any():
                self.cnt["idle head: stays 0"][0] += D * D + D      # a value head without a stored number
                self.cnt["idle head: stays 0"][1] += int((S2[g] != 0).sum() + ((o[g] & 0x7FFF) != 0).sum())
                continue
            if an[g] not in (0, 110, 238) or -128 < bn[g] < 128:
                self.other["decay or write number"] += 1
                continue
            if bn[g] >= 128 and len(kr) and not hot:
                self.other["key"] += 1
                continue
            wr = bn[g] >= 128 and hot
            keep = np.ones(D, dtype=bool)
            if wr:
                r0 = kr[0]
                keep[r0] = False
            A, B = S[g][keep], S2[g][keep]
            if an[g] == 0:
                nm, bad = ("keep (any numbers), a = 0" if any_ else "keep, a = 0"), B != A
            elif an[g] == 238:
                nm, bad = "keep, a = 238", B != 0
            else:
                nm = "keep, a = 110"
                err = np.abs(B - A / 2)
                bad = err > np.abs(A) / 2.0**21
                used[nm] = max(used[nm], np.where(A != 0, err * 2.0**21 / np.where(A == 0, 1, np.abs(A)), 0).max())
            cnt[nm][0] += bad.size
            cnt[nm][1] += int(bad.sum())
            if bad.any() and nm not in first:
                i = tuple(np.argwhere(bad)[0])
                first[nm] = (float(A[i]), float(B[i]))
            if wr:                                       # the rule for a write asks for old numbers between 0 and the new one, or the new one 0
                old = S[g, r0]
                f = (old >= 0) & ((V[g] == 0) | ((V[g] == 128) | (V[g] == 2.0**24)) & (old <= V[g]))
                if not f.all():
                    self.other["value written over a larger number"] += int((~f).sum())
                bad = S2[g, r0][f] != V[g][f]
                cnt["write"][0] += bad.size
                cnt["write"][1] += int(bad.sum())
                if bad.any() and "write" not in first:
                    i = int(np.nonzero(bad)[0][0])
                    first["write"] = (float(old[f][i]), float(V[g][f][i]), float(S2[g, r0][f][i]), float(an[g]))
            # the read, from the state behind the step
            y = o[g]
            if len(qr) == 0:
                cnt["read none"][0] += D
                cnt["read none"][1] += int(((y & 0x7FFF) != 0).sum())
            elif len(qr) > 2 or (qq[qr] != 128).any():
                self.other["query"] += 1
            elif len(qr) == 1:
                s = S2[g, qr[0]]
                lo, hi = edges(y)
                nz = s != 0
                bad = np.where(nz, False, (y & 0x7FFF) != 0)
                r1, r2 = lo[nz] / s[nz], hi[nz] / s[nz]
                r1, r2 = np.minimum(r1, r2), np.maximum(r1, r2)
                tiny = np.abs(s[nz]) < 2.0**-115         # (numbers that a 16-bit result cannot hold with 8 bits)
                r1, r2 = r1[~tiny], r2[~tiny]
                if len(r1):
                    # one factor k for all columns, within 2^-20 of 1/sqrt(128): the least extra share that makes the intervals meet
                    k0 = 2.0**-3.5
                    need = max(0.0, (r1 / k0 - 1).max(), (1 - r2 / k0).max())
                    used["read one"] = max(used["read one"], need * 2.0**20)
                    if need > 2.0**-20:
                        bad = bad | True
                cnt["read one"][0] += D
                cnt["read one"][1] += int(np.sum(bad))
            else:
                s = S2[g, qr[0]] + S2[g, qr[1]]
                pos = (S2[g, qr[0]] >= 0) & (S2[g, qr[1]] >= 0)
                w = s / 16
                lo, hi = edges(y)
                e = np.maximum(np.maximum(lo - w, w - hi), 0)
                big = pos & (np.abs(w) > 2.0**-115)
                rel = np.where(big, e / np.where(w == 0, 1, w), 0)
                used["read two"] = max(used["read two"], rel.max() * 2.0**20)
                bad = big & (rel > 2.0**-20) | pos & (w == 0) & ((y & 0x7FFF) != 0)
                if not pos.all():
                    self.other["two rows with a negative number"] += int((~pos).sum())
                cnt["read two"][0] += int(pos.sum())
                cnt["read two"][1] += int(bad.sum())

    def report(self, what):
        for nm, (n, b) in self.cnt.items():
            if n:
                rec.add("ReadRule" if nm.startswith("read") else "StateRule", f"{what}: {nm}", n, b, self.used.get(nm),
                        note=f"first case (old, new): {self.first[nm]}" if nm in self.first else "")


def test_state():
    t_ = Steps()
    for t in range(40 if a.quick else 200):
        kind = ("exact", "error")[t % 2]
        S = old_numbers(32 * D * D, kind).reshape(32, D, D)
        any_ = t % 10 == 9
        if any_:                                         # keeping a number must be exact for every number, negative ones too
            S = (rng.standard_normal((32, D, D)) * 2.0 ** rng.integers(-30, 30, (32, D, D))).astype(np.float32).astype(np.float64)
        K, Q, V = np.zeros((16, D)), np.zeros((16, D)), np.zeros((32, D))
        kr = np.where(rng.random(16) < 0.7, rng.integers(0, D, 16), -1)
        for h in range(16):
            if kr[h] >= 0:
                K[h, kr[h]] = 128
        qk = rng.integers(0, 3, 16)
        qr = np.stack([rng.choice(D, 2, replace=False) for _ in range(16)])
        for h in range(16):
            if rng.random() < 0.5 and kr[h] >= 0:
                qr[h, 0] = kr[h]                         # read the row that is written in the same step
                if qr[h, 1] == qr[h, 0]:
                    qr[h, 1] = (qr[h, 0] + 1) % D
            Q[h, qr[h, :qk[h]]] = 128
        an = rng.choice([0.0, 110.0, 238.0], 32, p=[0.4, 0.4, 0.2])
        bn = rng.choice([128.0, 128.0, 384.0, 2.0**15, -128.0, -128.0, -384.0, -(2.0**12)], 32)
        V[:] = rng.choice([0.0, 128.0, 2.0**24], (32, D))
        for g in range(32):
            if kr[g // 2] >= 0 and bn[g] > 0 and t % 3 == 0 and not any_:            # in a third of the rounds every write fits the rule
                old = S[g, kr[g // 2]]
                S[g, kr[g // 2]] = np.where((old >= 0) & ((V[g] == 0) | (old <= V[g])), old, np.minimum(old, V[g]))
        o, S2 = step(Q, K, V, an, bn, S)
        t_.judge(Q, K, V, an, bn, S, S2, o, any_)
    t_.report("recurrent step")


def test_real_steps():
    """whole recurrent steps with the queries, keys, values and states of real runs, and the norm behind the read"""
    inp = np.load(a.inputs) if a.inputs else None
    if inp is None or "L0.step.S" not in inp:
        return
    mod = q.Qwen3_5RMSNormGated(D, eps=1e-6).to(dev, torch.bfloat16)
    open_ = torch.full((32, D), 128.0, dtype=torch.bfloat16, device=dev)
    t_, worst, big, n = Steps(), 0.0, 0, 0
    c = np.load(a.circuit) if a.circuit else None
    for L in range(11):
        const = (c[f"L{L}.dt"], c[f"L{L}.alog"]) if c else None
        assert const is None or (value(const[0]) == -110).all() and (value(const[1]) == 0).all()
        z = {k: inp[f"L{L}.step.{k}"] for k in "QKVabS"}
        for i in range(len(z["S"])):
            Q, K, V, an, bn = (value(z[k][i]) for k in "QKVab")
            S = z["S"][i].astype(np.float64)
            o, S2 = step(Q, K, V, an, bn, S, const)
            t_.judge(Q, K, V, an, bn, S, S2, o)
            y = bits(mod(tensor(o, dev), open_))
            y1 = np.where((y & 0x7FFF) == 0, 0, y - (7 << 7)).astype(np.uint16)       # divided by the gate 128
            for g in range(32):
                d = norm_error(value(o[g]), np.zeros(D), y1[g])
                worst, big, n = max(worst, d), big + (d > 2.0**-12), n + D
    t_.report("recurrent steps of real runs")
    rec.add("NormRule", "norm inside a head: what these steps read", n, big, worst * 4096)
    print("    inputs of these steps that the rules do not speak about:", dict(t_.other) or "none")


def test_keep_any():
    """b <= -128: nothing is written, whatever key and value are; and rows beside the key's keep their numbers, whatever the value is"""
    n = bad = 0
    used = 0.0
    first = ""
    for t in range(10 if a.quick else 60):
        S = old_numbers(32 * D * D, ("exact", "error")[t % 2]).reshape(32, D, D) * rng.choice([1.0, -1.0], (32, D, D))
        any_ = lambda shape: value((rng.integers(0, 2, shape) << 15 | rng.integers(100, 151, shape) << 7 | rng.integers(0, 128, shape)).astype(np.uint16))      # noqa: E731
        K, V = np.maximum(any_((16, D)), 0) * (rng.random((16, D)) < 0.5), any_((32, D))
        r0 = rng.integers(0, D)
        if t % 2:
            K[:] = 0
            K[:, r0] = 128
        bn = np.full(32, 128.0) if t % 2 else rng.choice([-128.0, -384.0, -(2.0**15)], 32)
        an = np.array([0.0, 110.0, 238.0] * 11)[:32]
        _, S2 = step(np.zeros((16, D)), K, V, an, bn, S)
        keep = np.ones(D, dtype=bool)
        if t % 2:
            keep[r0] = False
        for g in range(32):
            A, B = S[g][keep], S2[g][keep]
            if an[g] == 110:
                err = np.abs(B - A / 2)
                w = err > np.abs(A) / 2.0**21
                used = max(used, np.where(A != 0, err * 2.0**21 / np.where(A == 0, 1, np.abs(A)), 0).max())
            else:
                w = B != (A if an[g] == 0 else 0)
            n += w.size
            bad += int(w.sum())
            if w.any() and not first:
                i = tuple(np.argwhere(w)[0])
                first = f"old {A[i]!r}, decay number {an[g]}, write number {bn[g]}: {B[i]!r}"
    rec.add("StateRule", "keep: closed gate with any key and value; rows beside the key's with any value", n, bad, used, note=first)


def test_write_pairs():
    """every reachable old number against every new number, each in all columns"""
    olds = [0.0, 128.0, 2.0**24] + [128.0 / 2.0**k for k in range(1, 101)] + [2.0**24 / 2.0**k for k in range(1, 101)]
    olds += [v * (1 + e * 2.0**-23) for v in olds[1:60:3] for e in (-8192, -3, -1, 1, 2, 5, 8192)]
    olds = np.array(sorted({float(np.float32(v)) for v in olds}))
    bad = n = 0
    first = ""
    for new in (0.0, 128.0, 2.0**24):
        for an in (0.0, 110.0, 238.0):
            use = olds if new == 0 else olds[olds <= new]
            for i in range(0, len(use), 32 * D):
                part_ = use[i:i + 32 * D]
                old = np.zeros(32 * D)
                old[:len(part_)] = part_
                S, K, V = np.zeros((32, D, D)), np.zeros((16, D)), np.full((32, D), new)
                S[:, 5] = old.reshape(32, D)
                K[:, 5] = 128
                _, S2 = step(np.zeros((16, D)), K, V, np.full(32, an), np.full(32, 128.0), S)
                w = S2[:, 5] != new
                n += len(part_)
                bad += int(w.reshape(-1)[:len(part_)].sum())
                if w.any() and not first:
                    j = tuple(np.argwhere(w)[0])
                    first = f"old {S[j[0], 5, j[1]]!r}, new {new}, decay number {an}: {S2[j[0], 5, j[1]]!r}"
    rec.add("StateRule", f"write: {len(olds)} old numbers against 0, 128, 2^24, with each decay", n, bad, note=first)


def test_decay_factor():
    """the factor itself: exp(-softplus(a - 110)) for a = 0, 110, 238"""
    aa = torch.tensor([0.0, 110.0, 238.0] * 11, dtype=torch.bfloat16, device=dev)[None, None]
    dt = torch.full((33,), -110.0, dtype=torch.bfloat16, device=dev)
    g = -torch.zeros(33, dtype=torch.bfloat16, device=dev).float().exp() * F.softplus(aa.float() + dt)
    y = g.exp()[0, 0].double().cpu().numpy().reshape(-1, 3)
    rec.add("StateRule", "decay factor: exactly 1, near 1/2, exactly 0", y.size, int((y[:, 0] != 1).sum() + (np.abs(y[:, 1] - 0.5) > 2.0**-22).sum() + (y[:, 2] != 0).sum()),
            float(np.abs(y[:, 1] - 0.5).max() * 2.0**22), note=f"values {sorted(set(y[:, 0]))}, {sorted(set(y[:, 1]))}, {sorted(set(y[:, 2]))}")


# ------------------------------------------------------------------------------------------------ choice of the token
VOC = 478656


def draw(scores, temperature, top_k=None, top_p=None):
    """the next token as GenerationMixin._sample chooses it: 32-bit scores, temperature, top-k, top-p, softmax, one draw.  Returns the probabilities and a function that draws."""
    from transformers.generation.logits_process import TemperatureLogitsWarper, TopKLogitsWarper, TopPLogitsWarper
    x = scores.to(copy=True, dtype=torch.float32)
    for w in [TemperatureLogitsWarper(float(temperature))] + ([TopKLogitsWarper(top_k)] if top_k else []) + ([TopPLogitsWarper(top_p)] if top_p else []):
        x = w(None, x)
    pr = F.softmax(x, dim=-1)
    return pr, lambda: torch.multinomial(pr, num_samples=1).squeeze(1)


def patterns(lo, hi, step):
    """32-bit numbers by their bit patterns lo, lo + 1, ... in pieces of at most `step`"""
    for u in range(lo, hi, step):
        yield torch.arange(u, min(hi, u + step), dtype=torch.int64, device=dev).to(torch.int32).view(torch.float32)


def test_token():
    temps = [2.0**-k for k in range(16, -1, -1)] + [0.1, 0.3, 0.6, 0.7, 0.9, 1.1, 1.3, 2.0, 5.0, 7.7, 10.0, 31.0, 59.9, 60.0]
    temps += [float(t) for t in 2.0 ** rng.uniform(-16, np.log2(60), 5 if a.quick else 60)]
    # (S1) to (S3): the arguments (y - max y) / T, with the library's division and the subtraction of the softmax
    n = b1 = b2 = b3 = 0
    used = 0.0
    from transformers.generation.logits_process import TemperatureLogitsWarper
    for i, T in enumerate(temps):
        y = np.round(rng.standard_normal(VOC) * 2.0 ** rng.integers(0, 17), 3) if i % 3 == 0 else value(round_f32((rng.uniform(-1, 1, VOC) * 2.0 ** rng.integers(-3, 21)).astype(np.float32)))
        y = np.clip(y.astype(np.float32), -(2.0**20), 2.0**20)
        if i % 3 == 2:
            y[rng.integers(0, VOC, 3)] = y.max()         # several largest scores
        x = TemperatureLogitsWarper(T)(None, f32(y)[None])
        x = (x - x.max(-1, keepdim=True).values)[0].double().cpu().numpy()
        y = y.astype(np.float64)
        top = y.max()
        bound = (np.abs(y) + abs(top)) / (2.0**20 * T) + 2.0**-140
        e = np.abs(x - (y - top) / T)
        n, b1, b2, b3 = n + VOC, b1 + int((x[y == top] != 0).sum()), b2 + int((x > 0).sum()), b3 + int((e > bound).sum())
        used = max(used, float((e / bound).max()))
    rec.add("sampler S1", "a token with the largest score gets the argument 0", n, b1)
    rec.add("sampler S2", "every argument is at most 0", n, b2)
    rec.add("sampler S3", f"every argument is (y - max y) / T up to the allowed error, {len(temps)} temperatures from 2^-16 to 60", n, b3, used)
    # (S4) to (S7) inside the softmax: one 0 and the other 478,655 numbers of a vector out of all 32-bit numbers below it
    z = torch.zeros(1, device=dev)
    n = b6 = b7 = top = 0
    lo, hi = 0xC3000000, 0xFF800000                      # -128 down to the largest negative number: 1,015,021,568 numbers
    for x in patterns(lo, hi if not a.quick else lo + 64 * VOC, VOC - 1):
        pr = F.softmax(torch.cat([z, x])[None], dim=-1)[0]
        b6 += int((pr[1:] != 0).sum())
        top += int(pr[0] != 1)
        n += len(x)
    rec.add("sampler S6, S7", "softmax: the probability is exactly 0 for every argument at most -128, and the top token gets exactly 1", n, b6 + top)
    n = b5 = 0
    lo, hi = 0x80000000, 0xC3000000                      # 0 down to -128: 1,124,073,472 numbers
    step = 16 if a.quick else 1
    for i, x in enumerate(patterns(lo, hi, VOC - 1)):
        if i % step:
            continue
        pr = F.softmax(torch.cat([z, x])[None], dim=-1)[0]
        b5 += int((~((pr >= 0) & (pr <= pr[0]))).sum())
        n += len(x)
    rec.add("sampler S5", "softmax: no probability is below 0 or above the one of the argument 0, for the arguments from 0 to -128", n, b5)
    n = b4 = b5 = b6 = 0
    b4 = int(torch.exp(z)[0] != 1) + int(torch.exp(-z)[0] != 1)
    for i, x in enumerate(patterns(0x80000000, 0xFF800000, 1 << 24)):
        if i % step:
            continue
        e = torch.exp(x)
        b5 += int((~((e >= 0) & (e <= 1))).sum())
        b6 += int(((x <= -128) & (e != 0)).sum())
        n += len(x)
    rec.add("sampler S4-S6", "torch.exp: 1 at 0; between 0 and 1 for negative numbers; exactly 0 from -128 down", n, b4 + b5 + b6)
    bad = n = 0
    for T in temps[:: 4 if a.quick else 1]:
        x = np.where(rng.random(VOC) < 0.5, rng.uniform(-30, 0, VOC), rng.uniform(-1e6, -128, VOC)).astype(np.float32)
        x[rng.integers(0, VOC)] = 0
        pr = F.softmax(f32(x)[None], dim=-1)[0]
        bad += int(((f32(x) <= -128) & (pr != 0)).sum())
        n += int((x <= -128).sum())
    rec.add("sampler S7", "a 0 stays 0 beside many other entries", n, bad)
    # what follows: scores as the output head gives them (the told token at least 8,192 above all others), and the draw itself
    n = bad = draws = wrong = 0
    N = (200, 20000) if dev == "cuda" else (20, 300)
    for i, T in enumerate(temps):
        y = value(round_f32((rng.uniform(-1, 1, VOC) * 2.0 ** rng.integers(3, 15)).astype(np.float32)))
        t = int(rng.integers(0, VOC))
        y[t] = y.max() + 8192 + 128
        k, pp = ((None, None), (50, None), (None, 0.95), (20, 0.8))[i % 4]
        pr, one = draw(tensor(bf(value(round_f32(y.astype(np.float32)))), dev)[None], T, k, pp)
        bad += int((pr[0] != 0).sum()) != 1 or float(pr[0, t]) != 1
        n += VOC
        for _ in range(N[0] if a.quick or T != 60.0 else N[1]):
            wrong += int(one()[0]) != t
            draws += 1
    rec.add("consequence", "told token 8,192 above all others: probability 1, every other token exactly 0, all temperatures, with and without top-k and top-p", n, bad)
    rec.add("draw", "torch.multinomial: a token with probability 0 is never drawn (one draw looks at 478,656 tokens)", draws, wrong)
    pr = torch.zeros(1, VOC, device=dev)
    some = torch.from_numpy(rng.choice(VOC, 1000, replace=False)).to(dev)
    pr[0, some] = 1e-3
    wrong = 0
    for _ in range(N[0] * 5):
        wrong += int(pr[0, torch.multinomial(pr, num_samples=1)[0, 0]] == 0)
    rec.add("draw", "the same with 1,000 tokens that have a probability", N[0] * 5, wrong)


# ------------------------------------------------------------------------------------------------ products and sums
def exact_round(v):
    """bfloat16 patterns of float64 numbers that hold the exact result"""
    f = v.astype(np.float32)
    # rounding first to 32 bits could spoil a tie; the numbers used here have at most 40 significant bits, so go through the exact remainder
    up = np.abs(f.astype(np.float64)) > np.abs(v)
    u = np.atleast_1d(f).view(np.uint32).copy()
    inexact = f.astype(np.float64) != v
    mid = (u & 0xFFFF) == 0x8000
    u = np.where(inexact & mid & up, u - 1, np.where(inexact & mid & ~up, u + 1, u)).astype(np.uint32)   # step off a tie that rounding made
    return round_f32(u.view(np.float32))


def test_products():
    m = np.arange(128, 256)
    s = value((np.array([0, 1])[:, None] << 15 | 127 << 7 | (m - 128)[None]).astype(np.uint16).reshape(-1))     # +-1.xxxxxxx
    A, B = np.meshgrid(s, s)
    A, B = A.reshape(-1), B.reshape(-1)
    n = bad = bad2 = 0
    for e1 in (-30, -7, 0, 7, 24):
        for e2 in (-30, 0, 9, 24):
            x, y = A * 2.0**e1, B * 2.0**e2
            want = norm0(exact_round(x * y))
            tx, ty = tensor(bf(x), dev), tensor(bf(y), dev)
            bad += int((norm0(bits(tx * ty)) != want).sum())
            bad2 += int((norm0(bits((tx * ty.to(torch.float32)).to(torch.bfloat16))) != want).sum())
            n += len(x)
    rec.add("RowRule", "one product of two 16-bit numbers (gate times up): all pairs of leading bits, 20 pairs of sizes", n, bad)
    rec.add("RowRule", "one product: 16-bit number times an open 32-bit gate, stored in 16 bits (inside a head)", n, bad2)


def test_gate_products():
    """RowRule with one product y * silu(z), y a 16-bit number, silu(z) a 32-bit number of any size: the output gate of a head"""
    silu = ACT2FN["silu"]
    n = bad = 0
    used = 0.0
    for t in range(4 if a.quick else 64):
        y = value((rng.integers(0, 2, 65536) << 15 | rng.integers(90, 165, 65536) << 7 | rng.integers(0, 128, 65536)).astype(np.uint16))
        z = value((rng.integers(0, 2, 65536) << 15 | rng.integers(115, 142, 65536) << 7 | rng.integers(0, 128, 65536)).astype(np.uint16))
        g = silu(tensor(bf(z), dev).to(torch.float32))
        out = bits((tensor(bf(y), dev) * g).to(torch.bfloat16))
        v = y * g.double().cpu().numpy()                 # exact in 64 bits
        lo, hi = edges(out)
        ok = np.abs(v) > 2.0**-120
        d = np.maximum(np.maximum(lo - v, v - hi), 0)[ok] / np.abs(v[ok])
        used, bad, n = max(used, float(d.max() * 2.0**23)), bad + int((d > 2.0**-23).sum()), n + int(ok.sum())
    rec.add("RowRule", "one product: 16-bit number times the 32-bit output gate, any gate", n, bad, used)


def test_sums():
    m = np.arange(128, 256)
    s = value((np.array([0, 1])[:, None] << 15 | 127 << 7 | (m - 128)[None]).astype(np.uint16).reshape(-1))
    A, B = np.meshgrid(s, s)
    A, B = A.reshape(-1), B.reshape(-1)
    n = bad = 0
    for d in range(0, 28):
        for base in (0, -20, 30):
            x, y = A * 2.0**base, B * 2.0 ** (base - d)
            want = norm0(exact_round(x + y))
            tx, ty = tensor(bf(x), dev), tensor(bf(y), dev)
            bad += int((norm0(bits(tx + ty)) != want).sum()) + int((norm0(bits(ty + tx)) != want).sum())
            n += 2 * len(x)
    rec.add("RowRule", "sum of two 16-bit numbers (the stream and its change): all pairs of leading bits, sizes 0 to 27 powers of two apart", n, bad)
    k = np.arange(1, 81)
    x = tensor(bf(2.0**-k.astype(float)), dev) + tensor(bf(np.ones(80)), dev)
    y = tensor(bf(np.full(80, 1.0)), dev) + tensor(bf(-(2.0**-k.astype(float))), dev)
    rec.add("RowRule", "sum of two, counter marks: 2^-k + 1 = 1 for k = 8 to 80, 1 - 2^-k = 1 for k = 9 to 80", 145, int((x[7:] != 1).sum() + (y[8:] != 1).sum()))


def test_control():
    """These must fail: the same judges on arithmetic that breaks the rules."""
    R, Cn = 1024, 3968
    out = {}
    for kind in ("whole numbers", "large terms that cancel", "3 to 12 numbers that nearly cancel"):
        W, x = make_rows(kind, R, Cn)
        Wt, xt = tensor(W, dev).float(), tensor(x, dev).float()
        half = (xt[:Cn // 2] * Wt[:, :Cn // 2]).sum(1).to(torch.bfloat16) + (xt[Cn // 2:] * Wt[:, Cn // 2:]).sum(1).to(torch.bfloat16)   # two partial sums, stored in 16 bits
        m = check_rows(W, x, bits(half))
        out[kind] = (m["bad_exact"], m["bad_bound"])
    print("control: partial sums in 16 bits break the rule in", out, "of 1,024 rows each (exact sums, bound)")
    assert all(sum(v) > 0 for v in out.values()) and out["whole numbers"][0] and out["3 to 12 numbers that nearly cancel"][1]
    v = value(FIN)
    cut = (tensor(FIN, dev).float().view(torch.int32) & -65536).view(torch.float32)      # cutting instead of rounding
    y = f32(np.array([1 + 2.0**-8 + 2.0**-10], dtype=np.float32))
    assert (y.view(torch.int32) & -65536).view(torch.float32).item() != y.to(torch.bfloat16).item() and len(v) == len(cut)
    h = np.zeros(H)
    h[2560:2622], h[3000] = 2.0**40, 1.0
    good = bits(q.Qwen3_5RMSNorm(H).to(dev, torch.bfloat16)(tensor(bf(h), dev)[None, None]))[0, 0]
    assert norm_error(h, np.zeros(H), good) <= 2.0**-12
    good[3000] += 1                                      # one result one place off
    e = norm_error(h, np.zeros(H), good)
    print(f"control: one normed number one place too large needs {e * 4096:.1f} times the allowed error")
    assert e > 2.0**-12


TESTS = [test_control, test_rounding, test_activation, test_products, test_gate_products, test_sums, test_decay_factor, test_write_pairs, test_keep_any, test_state, test_real_steps, test_head_norm, test_norm, test_conv, test_real_rows, test_rows, test_head_rows, test_real_head, test_token, test_more_tokens]
t0 = time.time()
with torch.no_grad():
    for t in TESTS:
        if a.only and not any(t.__name__ == "test_" + k for k in a.only.split(",")) or not a.only and t is test_more_tokens:
            continue                                     # (test_more_tokens runs only when asked for)
        t1 = time.time()
        t()
        print(f"--- {t.__name__}: {time.time() - t1:.1f} s", flush=True)
bad = [r for r in rec.rows if r["failures"]]
print(f"done in {time.time() - t0:.0f} s: {len(rec.rows)} tests, {sum(r['cases'] for r in rec.rows)} cases, tests with failures {len(bad)}")
for r in bad:
    print("FAILED", r["rule"], "|", r["test"], "|", r["failures"], "of", r["cases"], "|", r["note"])
