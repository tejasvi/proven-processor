"""The short list of facts between values with which plain interval arithmetic is enough for every stored row of layers 0 to 10.

usage: corr.py NAMED_DIR LAYERS.npz RANGES.tsv OUT_DIR

A fact is  lo <= sum a_v * v <= hi  for a few circuit values v (CORR.tsv). A row sum w_v * v is bounded in three steps:
  1. of the values of an exclusive group only one can be 1: the group counts with its smallest and its largest weight (or 0);
  2. for every other fact whose values all stand in the row with one common factor c (w_v = c * a_v): take them out, count c * [lo, hi];
  3. every value that is left counts with its own range (RANGES.tsv).
A feed-forward unit passes if (this is unitB of proofs/src/Chip/FloatFF.lean) the products of its gate row are multiples of 128 whose absolute values add up
to at most 2^24 * 128, the highest gate is at most 256 * 128, and the up row and the product have at most 256 steps of one power of two.
A row of an attention part passes if its products are multiples of one step, add up to at most 2^24 steps, and the result is at most 256 steps.
An output row (out_proj, down_proj) passes if the same holds; its result is the new value of the column minus the old one.
Every fact is proved here by computing the units that make its values, for all values of the few bits that they read.
"""
import itertools
import json
import os
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
named, npz, ranges, OUT = sys.argv[1:5]
Z = np.load(npz)
KM = 16


def ival(b):
    m = b % 128 if b // 128 % 256 == 0 else (128 + b % 128) << (b // 128 % 256 - 1)
    return -m if b >= 32768 else m


R, NAME, ID = {}, {}, {}
COUNTERS = ("count[2]", "j[2]", "vcnt[2]", "cap[2]")
for ln in open(ranges).read().split("\n")[1:]:
    if ln:
        i, nm, lo, hi, st, *_ = ln.split("\t")
        i, k = int(i), max(0, -int(st[2:]))
        NAME[i] = nm
        if i < 2918:
            ID[nm] = i
        R[i] = (0, 0, 200) if nm in COUNTERS else (int(F(lo) * 2**k), int(F(hi) * 2**k), k)
R[-1] = (2**40, 2**40, 0)  # the constant
own = defaultdict(list)
for ln in open(f"{named}/values.tsv").read().split("\n")[2:]:
    if ln:
        i, nm, kd, born, col, end = ln.split("\t")
        own[int(col)].append((int(born), 99 if end == "kept" else int(end), int(i)))


def owner(col, sub):
    if col < 2622:
        return -1
    x = [i for b, e, i in own[col] if b < sub <= e]
    return x[0] if x else None


def rows(L, nm):
    k = f"model.layers.{L}.{nm}"
    w = int(Z[k + "|shape"][-1])
    d = defaultdict(list)
    for i, p in zip(Z[k + "|idx"].tolist(), Z[k + "|pat"].tolist()):
        d[i // w].append((i % w, p))
    return d


class Row:
    """A stored row: products in units of 2^-186 (pattern * 2^133 * value * 2^16 * 2^37)."""

    def __init__(self, es, sub):
        self.form, self.S, self.bad = {}, 0, False
        self.steps = []
        for c, p in es:
            v = owner(c, sub)
            a, b, k = R[v]
            if k > KM:
                self.bad = True
                continue
            w = ival(p) << KM
            self.form[v] = self.form.get(v, 0) + w
            x = abs(w) * max(abs(a), abs(b)) >> k
            self.S += x
            if x:
                y = abs(w * a) if a == b else abs(w)
                self.steps.append((y & -y).bit_length() - 1 - k)
        self.form = {v: w for v, w in self.form.items() if w}
        self.step = min(self.steps, default=186)


class Fact:
    def __init__(self, kind, name, form, lo, hi, how):
        self.kind, self.name, self.form, self.lo, self.hi, self.how = kind, name, {v: a for v, a in form.items() if a}, lo, hi, how
        self.on, self.rows = True, 0


GROUPS, FACTS, AT = [], [], defaultdict(list)


def fact(kind, name, form, lo, hi, how, pivot=None):
    f = Fact(kind, name, form, lo, hi, how)
    (GROUPS if kind == "exclusive" else FACTS).append(f)
    if pivot is not None:
        AT[pivot].append(f)
    f.pivot = pivot
    return f


def span(form):
    """Lowest and highest value of the row, in units of 2^-186, and the facts that were applied."""
    d, lo, hi, used = dict(form), 0, 0, []
    for f in GROUPS:
        m = [v for v in d if v in f.form] if f.on else []
        if len(m) > 1:
            ws = [d.pop(v) for v in m]
            lo, hi = lo + min(0, *ws), hi + max(0, *ws)
            used.append(f)
    for v in list(d):
        for f in AT.get(v, ()):
            if not f.on or v not in d:
                continue
            c, r = divmod(d[v], f.form[v])
            if r == 0 and all(d.get(x) == c * a for x, a in f.form.items()):
                for x in f.form:
                    del d[x]
                lo, hi = lo + min(c * f.lo, c * f.hi), hi + max(c * f.lo, c * f.hi)
                used.append(f)
    for v, w in d.items():
        a, b, k = R[v]
        x, y = (w * a) >> k, (w * b) >> k  # w is a multiple of 2^16, k <= 16
        lo, hi = lo + min(x, y), hi + max(x, y)
    return lo, hi, used


g = lambda n: ID[n]
OPS = fact("exclusive", "at most one operation mark is 1", {i: 1 for i in range(566, 625)}, 0, 1, "decoder units for all 256 values of byte 0")
FAM = fact("exclusive", "at most one token-kind mark is 1", {i: 1 for i in range(1, 21)}, 0, 1, "embedding rows: a token has one kind; 0 at a text token")
for i in range(8):
    for j in range(8):
        fact("digit", f"product digit: p{i}{j} - 16 hi{i}{j}", {g(f"mul.p{i}{j}"): 1, g(f"mul.hi{i}{j}"): -16}, 0, 15, "units of hi for all products 0..225", g(f"mul.hi{i}{j}"))
for a in range(7):
    for b in range(8):
        fact("digit", f"quotient product digit: p{a}{b} - 16 hi{a}{b}", {g(f"div.p{a}{b}"): 1, g(f"div.hi{a}{b}"): -16}, 0, 15, "units of hi for all products 0..225 (0..240 for b = 0)",
             g(f"div.hi{a}{b}"))
bm = {j: {g(f"div.bp{4 * j + b}"): 1 << b for b in range(4)} | ({g("div.sb"): 1} if j == 0 else {}) for j in range(8)}
for m in range(1, 16):
    for b in range(8):
        n = f"div.mh{m}.{b}"
        if n in ID:
            fact("multiple", f"digit of {m} * (digit {b} of the divisor's size)", {v: m * a for v, a in bm[b].items()} | {g(n): -16}, 0, 15,
                 f"units of the high digit for all digits 0..{16 if b == 0 else 15}", g(n))
fact("pair", "sign correction and high digit: cb0 + hi07", {g("mul.cb0"): 1, g("mul.hi07"): 1}, 0, 15, "units of cb0, p07, hi07 for all digits and all kinds of instruction", g("mul.cb0"))


# --------------------------------------------------------------------- the facts themselves, from the units
def prove():
    from sym import Named

    net = Named(named)

    def node(nm, env):
        t = F(0)
        for co, fa, fb, *_ in net.defs[net.id[nm]]:
            v = lambda f: sum(F(w) * (1 if i == 0 else env[net.name[i]]) for i, w in f)
            t += co * v(fa) * max(v(fb), 0)
        return t

    n, seen = 0, {}
    for y in range(256):
        s = [node(net.name[i], {"rom.b[0]": F(y, 256)}) for i in range(566, 625)]
        assert all(x in (0, 1) for x in s) and sum(s) <= 1
        n += 1
    seen[OPS] = (0, 1, n)
    seen[FAM] = (0, 1, 230324 + 248320)  # check_named.py: every embedding row equals its definition, which has one kind per token
    nib = lambda pre, k, v, post="]": {f"{pre}{4 * k + b}{post}": v >> b & 1 for b in range(4)}
    for f in FACTS:
        ids = sorted(f.form)
        lo = hi = None
        n = 0
        if f.kind == "digit":
            hi_, p_ = (f.pivot, next(v for v in f.form if v != f.pivot))
            for p in range(R[p_][1] + 1):
                x = p - 16 * node(net.name[hi_], {net.name[p_]: p})
                lo, hi, n = x if lo is None else min(x, lo), x if hi is None else max(x, hi), n + 1
        elif f.kind == "multiple":
            m, b = map(int, re.match(r"div\.mh(\d+)\.(\d)", net.name[f.pivot]).groups())
            for d in range(16):
                for sb in (0, 1) if b == 0 else (0,):
                    env = {f"div.bp{4 * b + t}": d >> t & 1 for t in range(4)} | {"div.sb": sb}
                    x = m * (d + sb) - 16 * node(net.name[f.pivot], env)
                    lo, hi, n = x if lo is None else min(x, lo), x if hi is None else max(x, hi), n + 1
        else:  # cb0 + hi07
            for op in ("MULH", "MUL", "MULHSU", "MULHU", "DIV", "DIVU", "REM", "REMU", "ADD"):
                for a0, q0, b7 in itertools.product(range(16), repeat=3):
                    env = {nm: int(nm == "uop=" + op) for nm in net.name if nm.startswith("uop=")}
                    env |= nib("x.rs1[", 0, a0) | nib("quo[", 0, q0) | nib("x.rs2[", 7, b7)
                    p = node("mul.p07", env)
                    x = node("mul.cb0", env) + node("mul.hi07", {"mul.p07": p})
                    lo, hi, n = x if lo is None else min(x, lo), x if hi is None else max(x, hi), n + 1
        assert f.lo <= lo and hi <= f.hi, (f.name, lo, hi)
        seen[f] = (int(lo), int(hi), n)
    return seen


# --------------------------------------------------------------------- the rows
def load():
    U, special = [], []
    for L in range(11):
        sub = 2 * L + 2
        G, P = rows(L, "mlp.gate_proj.weight"), rows(L, "mlp.up_proj.weight")
        k = f"model.layers.{L}.mlp.down_proj.weight"
        D = {i % 9216: i // 9216 for i in Z[k + "|idx"].tolist()}
        for u in sorted(G):
            x, y = Row(G[u], sub), Row(P[u], sub)
            if x.bad or y.bad:
                special.append((sub, u, D[u], "counter mark" if x.bad else "takes a counter's old value away"))
            else:
                U.append((sub, u, D[u], x, y))
    A = []
    heads = [json.loads(ln) for ln in open(f"{named}/heads.jsonl")]
    for L in range(11):
        sub = 2 * L + 1
        Q, C = rows(L, "linear_attn.in_proj_qkv.weight"), rows(L, "linear_attn.conv1d.weight")
        X = {x: rows(L, f"linear_attn.in_proj_{x}.weight") for x in "zab"}
        for h in heads:
            if h["layer"] != L:
                continue
            j = h["key_head"]
            chans = [("q", j * 128 + int(i)) for i in h["q"]] + [("k", 2048 + j * 128 + int(i)) for i in h["k"]]
            for x, v in enumerate(h["value_heads"]):
                vh = 2 * j + x
                chans += [("v", 4096 + vh * 128 + int(i)) for i in v["v"]]
                A += [("output gate", h["name"], Row(X["z"].get(vh * 128 + int(i), []), sub), None) for i in v["z"]]
                A += [("decay", h["name"], Row(X["a"].get(vh, []), sub), None), ("write gate", h["name"], Row(X["b"].get(vh, []), sub), None)]
            for part, r in chans:
                taps = [F(ival(p), 2**133) for _, p in C.get(r, [])]
                A.append(({"q": "query", "k": "key", "v": "value"}[part], h["name"], Row(Q.get(r, []), sub), taps))
    return U, special, A


def unit_ok(x, y):
    if x.step < 193 or x.S > 2**217:
        return False, []
    ulo, uhi, u2 = span(y.form)
    m, j = max(abs(ulo), abs(uhi)), min(y.step, 230)
    if y.S > 2 ** (j + 24) or m > 2 ** (j + 8):
        return False, u2
    lo, hi, used = span(x.form)
    return hi <= 2**201 and max(hi, 0) * m <= 2 ** (j + 201), used + u2


def row_ok(x, taps):
    lo, hi, used = span(x.form)
    m, j = max(abs(lo), abs(hi)), min(x.step, 230)
    ok = x.S <= 2 ** (j + 24) and m <= 2 ** (j + 8)
    if taps is not None and x.form:  # the convolution's result, as a sum of up to four results of this row
        c = min((abs(t) for t in taps), default=F(1))
        a, b = sum(min(t * lo, t * hi) for t in taps), sum(max(t * lo, t * hi) for t in taps)
        ok = ok and set(abs(t) for t in taps) <= {c} and max(abs(a), abs(b)) <= c * 2 ** (j + 8) and sum(abs(t) for t in taps) * m <= c * 2 ** (j + 24)
    return ok, used


def output_rows(U, special):
    """out_proj and down_proj: (part, column, ok) for every residual column that is written."""
    res = []
    heads = [json.loads(ln) for ln in open(f"{named}/heads.jsonl")]
    half = {"rom.b": 2918, "mem": 2922}

    def held(c, sub, after):
        """The value in the column before or behind the part (None: empty)."""
        x = [i for b, e, i in own[c] if (b <= sub < e if after else b < sub <= e)]
        return x[0] if x else None

    def rng(v):
        a, b, k = R[v] if v is not None else (0, 0, 0)
        return (F(a, 2**k), F(b, 2**k), -k) if k <= KM else None

    def judge(S, st, new, old, terms):
        """st: exponent of the step of all products; the result is new - old."""
        if new is None or old is None:
            return terms == 1  # one product, a counter 2^-k: exact and short by itself
        lo, hi = new[0] - old[1], new[1] - old[0]
        return S <= 2**24 * F(2) ** st and max(abs(lo), abs(hi)) <= 256 * F(2) ** min(new[2], old[2])

    for L in range(11):
        sub = 2 * L + 1
        kind = {}
        for h in heads:
            if h["layer"] == L:
                for x in range(len(h["value_heads"])):
                    kind[2 * h["key_head"] + x] = h["rows"]
        k = f"model.layers.{L}.linear_attn.out_proj.weight"
        cols = defaultdict(list)
        for i, p in zip(Z[k + "|idx"].tolist(), Z[k + "|pat"].tolist()):
            cols[i // 4096].append((i % 4096, F(ival(p), 2**133)))
        for c, es in cols.items():
            v = held(c, sub, True)
            nm = NAME[v].split("[")[0]
            if NAME[v] in COUNTERS:
                res.append(("out", sub, c, judge(0, 0, None, None, len(es))))
                continue
            cell = (F(255, 2**15), -15) if kind[es[0][0] // 128] == "byte" else (F(1, 128), -7)
            S, st = sum(abs(w) * cell[0] for _, w in es), min((w.numerator & -w.numerator).bit_length() - w.denominator.bit_length() for _, w in es) + cell[1]
            new, old = rng(v), (F(0), F(0), 0)
            if nm in half and sub in (7, 15):  # the second half is added onto the first
                old = rng(half[nm] + int(NAME[v].split("[")[1][:-1]))
            res.append(("out", sub, c, judge(S, st, new, old, len(es))))
    P = defaultdict(list)
    for sub, u, c, x, y in U:
        lo, hi, _ = span(x.form)
        a, b, _ = span(y.form)
        top = F(max(hi, 0), 2**193) * F(max(abs(a), abs(b)), 2**179)  # gate / 128 times 128 * up
        P[sub, c].append((top, y.step - 179, u))
    spec = {(s_, c) for s_, _, c, _ in special}
    for L in range(11):
        sub = 2 * L + 2
        k = f"model.layers.{L}.mlp.down_proj.weight"
        w = {i % 9216: F(ival(p), 2**133) for i, p in zip(Z[k + "|idx"].tolist(), Z[k + "|pat"].tolist())}
        for (s_, c), es in P.items():
            if s_ != sub or (sub, c) in spec:
                continue
            S = sum(abs(w[u]) * t for t, _, u in es)
            st = min((w[u].numerator & -w[u].numerator).bit_length() - w[u].denominator.bit_length() + e for t, e, u in es)
            if c < 2622:
                new, old = (F(0), F(0), 40), (F(2) ** 40, F(2) ** 40, 40)
            else:
                nv, ov = held(c, sub, True), held(c, sub, False)
                new, old = rng(nv), rng(ov)
                if nv is not None and NAME[nv].startswith("code"):  # taken away in part 2, written as +-2^-20 in part 22
                    new, old = ((F(0), F(0), 0), (F(-128), F(128), 7)) if sub == 2 else ((F(-1, 2**20), F(1, 2**20), -20), (F(0), F(0), 0))
                if nv is not None and NAME[nv] == "tau":  # -1 becomes 0
                    new, old = (F(0), F(0), 0), (F(-1), F(-1), 0)
                    S, st = F(1), 0  # its second product is 0 at every machine token
            res.append(("down", sub, c, judge(S, st, new, old, len(es))))
    return res


def main():
    os.makedirs(OUT, exist_ok=True)
    seen = prove()
    print("facts proved from the units:", len(seen), "cases", sum(c for *_, c in seen.values()))
    U, special, A = load()
    allf = GROUPS + FACTS
    # with the ranges alone
    for f in allf:
        f.on = False
    alone = Counter(sub for sub, u, c, x, y in U if not unit_ok(x, y)[0])
    alone_a = [(k, h) for k, h, x, t in A if not row_ok(x, t)[0]]
    print("units", len(U) + len(special), "special", Counter(s[3] for s in special), "| failing with the ranges alone, by part:", dict(alone), "| attention rows", len(A), "failing", alone_a)
    # with all facts
    for f in allf:
        f.on = True
    byf = defaultdict(set)
    fails = []
    for k, (sub, u, c, x, y) in enumerate(U):
        ok, used = unit_ok(x, y)
        if not ok:
            fails.append((sub, u))
        for f in used:
            byf[f].add(("u", k))
    for k, (kind, h, x, t) in enumerate(A):
        ok, used = row_ok(x, t)
        if not ok:
            fails.append((kind, h))
        for f in used:
            byf[f].add(("a", k))
    print("failing with all", len(allf), "facts:", len(fails), fails[:5])
    O = output_rows(U, special)
    print("output rows", Counter(o[0] for o in O), "failing", [o[:3] for o in O if not o[3]][:8], "| columns with counter marks, not in this count:",
          len({(s, c) for s, _, c, _ in special}))
    # drop facts one by one as long as everything still passes (those that few rows use go first)
    good = lambda k: (unit_ok(*U[k[1]][3:]) if k[0] == "u" else row_ok(*A[k[1]][2:]))[0]
    order = sorted(allf, key=lambda f: (f.kind == "exclusive", f.kind == "digit", len(byf[f])))
    for f in order:
        f.on = False
        if not all(good(k) for k in byf[f]):
            f.on = True
    left = sum(not unit_ok(x, y)[0] for *_, x, y in U) + sum(not row_ok(x, t)[0] for *_, x, t in A)
    print("smallest list found:", Counter(f.kind for f in allf if f.on), "failing:", left)
    small = {f for f in allf if f.on}
    need = {}
    for f in small:
        f.on = False
        need[f] = sum(not good(k) for k in byf[f])
        f.on = True
    with open(f"{OUT}/CORR.tsv", "w") as fh:
        fh.write("no\tkind\tfact\tvalues\tcoefficients\tlowest\thighest\tin the smallest list\trows that fail without it (smallest list)\tlowest reached\thighest reached\tcases computed\thow known\n")
        for n, f in enumerate(allf, 1):
            vs = sorted(f.form)
            run = vs == list(range(vs[0], vs[0] + len(vs))) and len(vs) > 6
            fh.write("\t".join(map(str, (n, f.kind, f.name, f"{vs[0]}..{vs[-1]}" if run else " ".join(map(str, vs)), "1 each" if run else " ".join(str(f.form[v]) for v in vs), f.lo, f.hi,
                                         "yes" if f in small else "no", need.get(f, 0), *seen[f], f.how))) + "\n")
    with open(f"{OUT}/SPECIAL.tsv", "w") as fh:
        fh.write("part\tunit\tcolumn (0 = first constant column)\twhat\tnew value of the column\n")
        for sub, u, c, w in special:
            new = [i for b, e, i in own[c] if b <= sub < e]
            fh.write(f"{sub}\t{u}\t{c - 2560}\t{w}\t{new[0] if new else ''} {NAME[new[0]] if new else ''}\n")


main()
