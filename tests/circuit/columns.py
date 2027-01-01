"""Exact ranges of the multiplier's columns, with operands that reach them.

    python columns.py OUT.json [output of remsearch ...]

A column k of the product of a and b (eight hexadecimal digits each) is e_k = sum of low digits of a_i b_j (i + j = k) + sum of high digits
(i + j = k - 1), plus the corrections of the signed products in columns 8 to 15.  The next stage adds t_k = (e_k mod 16) + (e_(k-1) div 16).
This script finds, by dynamic programming over all pairs (a, b), the largest t_k of a multiplication, and the largest e_k + digit k of a.  OUT.json
holds operand pairs for programs."""
import json
import sys

import numpy as np

V = np.arange(16)
P = V[:, None] * V[None, :]
LO, HI = P % 16, P // 16


def joint(k, sa=0, sb=0):
    """Largest t_k over all (a, b); sa, sb: a, b negative operands of a signed product.  Returns (t, a, b)."""
    order = []                                           # b_k a_0 b_(k-1) a_1 b_(k-2) a_2 ... with the indices that exist
    for i in range(0, k + 1):
        if 0 <= k - i <= 7:
            order.append(("b", k - i))
        if i <= 7:
            order.append(("a", i))
    order = [x for x in order if x[0] == "b" or 0 <= x[1] <= 7]
    # the indices that touch columns k and k - 1
    used = set()
    for i in range(8):
        for j in range(8):
            if i + j in (k, k - 1, k - 2):
                used |= {("a", i), ("b", j)}
    if sa:
        used |= {("a", 7)}
    if sb:
        used |= {("b", 7)}
    order = [x for x in order if x in used]

    def pair(kind, i, val, okind, oi, oval):
        """(contribution to e_k, to e_(k-1)) of a pair of digits"""
        if kind == okind:
            return 0, 0
        s = i + oi
        p = val * oval
        return (p % 16 if s == k else 0) + (p // 16 if s == k - 1 else 0), (p % 16 if s == k - 1 else 0) + (p // 16 if s == k - 2 else 0)

    def single(kind, i, v):
        x = y = 0
        if kind == "a" and i == 7 and sa and v < 8:
            return None
        if kind == "b" and i == 7 and sb and v < 8:
            return None
        for c, col in ((0, k), (1, k - 1)):
            if col >= 8 and i == col - 8:
                t = (15 - v) * (sa if kind == "b" else sb)
                x, y = (x + t, y) if c == 0 else (x, y + t)
        return x, y

    base = (sa + sb if k == 8 else 0, sa + sb if k - 1 == 8 else 0)
    # states: values of the last three digits -> for each e_k mod 16 the set of possible e_(k-1), as a bit mask
    masks = {(): {base[0] % 16: 1 << base[1]}}
    hist = [masks]
    for n, (kind, i) in enumerate(order):
        new = {}
        prev = order[max(0, n - 3):n]
        for key, m in masks.items():
            for v in range(16):
                s = single(kind, i, v)
                if s is None:
                    continue
                dx, dy = s
                for (pk, pi), pv in zip(prev, key):
                    x, y = pair(kind, i, v, pk, pi, pv)
                    dx, dy = dx + x, dy + y
                nk = (*key, v)[-3:]
                t = new.setdefault(nk, {})
                for x, bits in m.items():
                    z = (x + dx) % 16
                    t[z] = t.get(z, 0) | bits << dy
        masks = new
        hist.append(masks)
    best = (-1, None, None, None)
    for key, m in masks.items():
        for x, bits in m.items():
            t = x + (bits.bit_length() - 1) // 16
            if t > best[0]:
                best = (t, key, x, bits.bit_length() - 1)
    # walk back
    t, key, x, y = best
    val = {}
    for n in range(len(order) - 1, -1, -1):
        kind, i = order[n]
        prev = order[max(0, n - 3):n]
        v = key[-1]
        val[kind, i] = v
        found = False
        for pkey, m in hist[n].items():
            if pkey[-(len(key) - 1):] != key[:-1] if len(key) > 1 else False:
                continue
            dx, dy = single(kind, i, v)
            for (pk, pi), pv in zip(prev, pkey):
                a, b = pair(kind, i, v, pk, pi, pv)
                dx, dy = dx + a, dy + b
            px, py = (x - dx) % 16, y - dy
            if py >= 0 and m.get(px, 0) >> py & 1:
                key, x, y, found = pkey, px, py, True
                break
        assert found
    a = sum(val.get(("a", i), 0) << 4 * i for i in range(8))
    b = sum(val.get(("b", i), 0) << 4 * i for i in range(8))
    return t, a, b


def cols(a, b, sa=0, sb=0):
    A, B = [a >> 4 * i & 15 for i in range(8)], [b >> 4 * i & 15 for i in range(8)]
    e = [0] * 17
    for i in range(8):
        for j in range(8):
            e[i + j] += A[i] * B[j] % 16
            e[i + j + 1] += A[i] * B[j] // 16
    for j in range(8):
        e[8 + j] += (15 - B[j]) * sa + (15 - A[j]) * sb
    e[8] += sa + sb
    return e


def digit_and_column(k, w=1):
    """The largest value of w a_k + e_k over all (a, b), with a pair that reaches it (w = 1: the plus form, seen by every instruction but a
    division; w = 0: the column alone)."""
    nodes = []
    for i in range(0, k + 1):
        if 0 <= k - i <= 7:
            nodes.append(("b", k - i))
        if i <= 7:
            nodes.append(("a", i))
    best, back, prev = None, [], None
    for kind, i in nodes:
        un = V.astype(np.int64) * (w if (kind, i) == ("a", k) else 0)
        if prev is None:
            best = un.copy()
            back.append(None)
        else:
            pk, pi = prev
            a, b = (i, pi) if kind == "a" else (pi, i)
            t = np.zeros((16, 16), dtype=np.int64) if pk == kind else LO if a + b == k else HI if a + b == k - 1 else np.zeros((16, 16), dtype=np.int64)
            m = best[:, None] + t
            back.append(m.argmax(0))
            best = m.max(0) + un
        prev = (kind, i)
    v = int(best.argmax())
    val = {}
    for n in range(len(nodes) - 1, -1, -1):
        val[nodes[n]] = v
        v = int(back[n][v]) if n else 0
    return int(best.max()), sum(val.get(("a", i), 0) << 4 * i for i in range(8)), sum(val.get(("b", i), 0) << 4 * i for i in range(8))


def main():
    out, top = {}, {}
    for k in range(1, 8):
        t, a, b = digit_and_column(k)
        print(f"digit of a + column {k}: largest {t}, reached by {a:08x} x {b:08x}: {cols(a, b)[k] + (a >> 4 * k & 15)}", flush=True)
        out[f"p{k}"] = ["mul", a, b, None]
        t, a, b = digit_and_column(k, 0)
        out[f"c{k}"] = ["mul", a, b, None]
        print(f"column {k} alone: largest {t}, reached by {a:08x} x {b:08x}: {cols(a, b)[k]}", flush=True)
    for k in range(1, 16):
        r = [("mulhu" if k >= 8 else "mul", *joint(k))]
        if k >= 8:
            r += [("mulhsu", *joint(k, 1, 0)), ("mulh", *joint(k, 1, 1))]
            # MULH with one negative operand: the other one must be positive, which the free search does not force; checked below
            t, a, b = joint(k, 0, 1)
            r.append(("mulh", t, a & 0x7FFFFFFF, b))
        for op, t, a, b in r:
            sa, sb = (op in ("mulh", "mulhsu") and a >> 31), (op == "mulh" and b >> 31)
            e = cols(a, b, sa, sb)
            got = e[k] % 16 + e[k - 1] // 16
            top[k] = max(top.get(k, 0), t if got == t else got)
            out[f"t{k}.{op}.{t}"] = [op, a, b, None]
            print(f"column {k}: {op} largest digit + carry {t}, reached by {a:08x} x {b:08x}: {got}", flush=True)
    # ---- remainder, plus form: the results of the hill climbing (remsearch.c), one line per column
    for f in sys.argv[2:]:
        for line in open(f):
            w = line.split()
            out[f"r{w[0]}.t{w[2]}"] = ["rem", int(w[4]), int(w[5]), None]
            out[f"r{w[0]}.f{w[10]}"] = [w[11], int(w[12]), int(w[13]), None]
    json.dump(out, open(sys.argv[1], "w"))


if __name__ == "__main__":
    main()
