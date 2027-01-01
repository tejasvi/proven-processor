"""RANGES.tsv and ROWS.tsv: what every circuit value and every stored row of layers 0 to 10 can be, at every position of every run of
RV32I + M + Zba (with ECALL, EBREAK, FENCE, illegal words, faults, refreshes), and at the text tokens in front of the start.

usage: rows.py NAMED_DIR LAYERS.npz OUT_DIR PROCESSES [OBSERVED.txt ...]

Values: lowest, highest, the largest step 2^-k of which the value is always a multiple, significant bits needed at most.
Rows: for every stored row with non-zero numbers: S = sum of |weight| * largest |input|, step of the products weight * input, lowest and
highest exact result, significant bits of the result at most, and whether S <= 2^24 * step ("exact sum").
The inputs of a linear layer are x * 2^-37 for a circuit value x and 8 for each of the 62 constant columns.
"""
import multiprocessing as mp
import os
import sys
from collections import defaultdict
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import logic  # noqa: E402
import spec as SP  # noqa: E402
from sym import FAMS, Named, set_token  # noqa: E402

sys.setrecursionlimit(20000)
F = Fraction
net = Named(sys.argv[1])
ids, name = net.id, net.name
OUT = sys.argv[3]


def v2(x):
    """Exponent of the largest power of two that divides the non-zero number x."""
    x = F(x)
    n, d = abs(x.numerator), x.denominator
    return (n & -n).bit_length() - 1 - (d.bit_length() - 1)


def sig(m, e):
    """Significant bits needed at most by multiples of 2^e of size at most m."""
    n = int(F(m) / F(2) ** e)
    if n <= 1:
        return n
    return (n - 1).bit_length() if n & (n - 1) == 0 else n.bit_length()


# ------------------------------------------------------------------ numbers inside multiplier, divider, digit file (muldiv.py proves them)
OFF_REM = [16, 47, 77, 107, 137, 167, 197, 227]
OFF_CMP = [16, 47, 77, 107, 137, 167, 197, 227, 225, 193]
num_range, macros = {}, defaultdict(list)  # pivot id -> [(form, lowest, highest)]
nlo = lambda k: sum(1 for i in range(8) if 0 <= k - i < 8)
nib = lambda pre, k: {ids[f"{pre}{4 * k + b}]"]: 1 << b for b in range(4)}


def plus(*fs):
    t = {}
    for f, w in fs:
        for i, c in f.items():
            t[i] = t.get(i, 0) + w * c
    return {i: c for i, c in t.items() if c}


low = {}
for i in range(8):
    for j in range(8):
        num_range[f"mul.p{i}{j}"], num_range[f"mul.hi{i}{j}"] = (0, 225), (0, 14)
        low[i, j] = {ids[f"mul.p{i}{j}"]: 1, ids[f"mul.hi{i}{j}"]: -16}
        macros[ids[f"mul.hi{i}{j}"]].append((low[i, j], 0, 15))
for k in range(16):
    s = plus(*[(low[i, k - i], 1) for i in range(8) if 0 <= k - i < 8], *[({ids[f"mul.hi{i}{k - 1 - i}"]: 1}, 1) for i in range(8) if 0 <= k - 1 - i < 8])
    top = 15 * nlo(k) + (14 * nlo(k - 1) if k else 0)
    if k < 8:
        num_range[f"mul.ca{k}"] = num_range[f"mul.cb{k}"] = (0, 15)
        num_range[f"mul.remp.c{k}"] = (0, (top + 15) // 16)
        num_range[f"mul.remm.c{k}"] = ((OFF_REM[k] - top) // 16, (OFF_REM[k] + 15) // 16)
        for mode, f, lo, hi in (("remp", plus((nib("x.rs1[", k), 1), (s, 1)), 0, top + 15), ("remm", plus((nib("x.rs1[", k), 1), (s, -1)), -top, 15)):
            c = ids[f"mul.{mode}.c{k}"]
            o = OFF_REM[k] if mode == "remm" else 0
            macros[c].append((plus((f, 1), ({c: -16}, 1)), -o, 15 - o))
            macros["sum", mode, k] = [(f, lo, hi)]
    if k >= 8:
        s, top = plus((s, 1), ({ids[f"mul.ca{k - 8}"]: 1, ids[f"mul.cb{k - 8}"]: 1}, 1)), top + 30
    if k == 8:
        s, top = plus((s, 1), ({ids["mul.plus1"]: 1}, 1)), top + 2
    num_range[f"mul.mul.c{k}"] = (0, top // 16)
    c = ids[f"mul.mul.c{k}"]
    macros[c].append((plus((s, 1), ({c: -16}, 1)), 0, 15))
    macros["sum", "mul", k] = [(s, 0, top)]
num_range["mul.plus1"] = (0, 2)
bm = {j: {ids[f"div.bp{4 * j + b}"]: 1 << b for b in range(4)} | ({ids["div.sb"]: 1} if j == 0 else {}) for j in range(8)}
for a in range(7):
    for b in range(8):
        num_range[f"div.p{a}{b}"], num_range[f"div.hi{a}{b}"] = (0, 240 if b == 0 else 225), (0, 15 if b == 0 else 14)
        macros[ids[f"div.hi{a}{b}"]].append(({ids[f"div.p{a}{b}"]: 1, ids[f"div.hi{a}{b}"]: -16}, 0, 15))
for m in range(1, 16):
    for b in range(8):
        n = f"div.mh{m}.{b}"
        if n in ids:
            num_range[n] = (0, m * (16 if b == 0 else 15) // 16)
            macros[ids[n]].append((plus((bm[b], m), ({ids[n]: -16}, 1)), 0, 15))
    for i in range(10):
        e = plus((nib_ := {ids[f"div.ahi{4 * i + x}"]: 1 << x for x in range(4)} if i < 8 else {}, 1), ({ids["div.ca"]: 1} if i == 0 else {}, 1),
                 *[({ids[f"div.p{a}{b}"]: 1, ids[f"div.hi{a}{b}"]: -16}, -1) for a in range(7) for b in range(8) if a + b + 1 == i],
                 *[({ids[f"div.hi{a}{b}"]: 1}, -1) for a in range(7) for b in range(8) if a + b + 2 == i])
        pos = (15 if i < 8 else 0) + (i == 0)
        neg = sum(15 for a in range(7) for b in range(8) if a + b + 1 == i) + sum(15 if b == 0 else 14 for a in range(7) for b in range(8) if a + b + 2 == i)
        neg += (15 if i < 8 else 0) + ((15 if i == 1 else 14) if 1 <= i <= 8 else 0)
        mh = lambda b: {ids[f"div.mh{m}.{b}"]: 1} if f"div.mh{m}.{b}" in ids else {}
        if i < 8:
            e = plus((e, 1), (bm[i], -m), (mh(i), 16))
        if 1 <= i <= 8:
            e = plus((e, 1), (mh(i - 1), -1))
        c = ids[f"div.c{m}.{i}"]
        num_range[name[c]] = ((OFF_CMP[i] - neg) // 16, (OFF_CMP[i] + pos) // 16)
        macros[c].append((plus((e, 1), ({c: -16}, 1)), -OFF_CMP[i], 15 - OFF_CMP[i]))
        macros["sum", "div", m, i] = [(e, -neg, pos)]
num_range["bn.prod"] = (0, 135)
gates = [n for n in name if n.startswith(("mul.g", "mul.prop", "mul.d", "mul.cout", "div.g", "div.pp", "div.u0", "div.u1"))]
NEG = {ids[f"div.neg{m}"]: m for m in range(1, 16)}
QB = []
for bit in range(4):
    dl = {m: (m >> bit & 1) - ((m - 1) >> bit & 1) for m in range(1, 16)}
    QB.append(({ids[f"div.neg{m}"]: -w for m, w in dl.items() if w}, -sum(dl.values()), 1 - sum(dl.values())))  # q bit - sum of the weights
SUMS = {"mul.mul.c": "mul", "mul.remp.c": "remp", "mul.remm.c": "remm"}


def reduce_form(f, node):
    """(rest of the form, lowest, highest) after taking out the sums whose range muldiv.py proves."""
    d = dict(f)
    lo = hi = 0

    def take(g, a, b):
        nonlocal lo, hi, d
        i0 = next(iter(g))
        if i0 not in d:
            return False
        s = F(d[i0], g[i0]) if not isinstance(d[i0], F) else d[i0] / g[i0]
        if any(d.get(i) != s * w for i, w in g.items()):
            return False
        for i in g:
            del d[i]
        lo += min(s * a, s * b)
        hi += max(s * a, s * b)
        return True

    if node:
        for pre, mode in SUMS.items():
            if node.startswith(pre):
                take(*macros["sum", mode, int(node[len(pre):])][0])
        if node.startswith("div.c") and "." in node[5:]:
            m, i = map(int, node[5:].split("."))
            take(*macros["sum", "div", m, i][0])
    for i in [i for i in d if i in macros and name[i].startswith(("mul.mul.c", "mul.remp.c", "mul.remm.c", "div.c"))]:
        for g, a, b in macros[i]:
            if i in d:
                take(g, a, b)
    for i in [i for i in d if i in macros]:
        for g, a, b in macros[i]:
            if i in d:
                take(g, a, b)
    if any(i in NEG for i in d):
        have = {i for i in d if i in NEG}
        for g, a, b in QB:
            if set(g) == have and take(g, a, b):
                break
    return d, lo, hi


# ------------------------------------------------------------------ all forms, each with one node that uses it
forms, node_of = {}, []


def form_no(f, node):
    k = (f, node if node and node.startswith(("mul.", "div.c")) else None)
    if k not in forms:
        forms[k] = len(node_of)
        node_of.append((k[1], *reduce_form(f, k[1])))
    return forms[k]


units = {}
for table in (net.defs, net.adds):
    for o, us in table.items():
        for co, fa, fb, L, u in us:
            units[L, u] = (co, form_no(fa, name[o]), form_no(fb, name[o]), o)
heads = []
for h in net.heads:
    ch = lambda c: {int(i): (form_no(net.form(f), None), [F(t) for t in taps]) for i, (f, taps) in c.items()}
    heads.append(dict(layer=h["layer"], j=h["key_head"], name=h["name"], rows=h["rows"], q=ch(h["q"]), k=ch(h["k"]),
                      vh=[dict(v=ch(v["v"]), a=form_no(net.form(v["a"]), None), beta=None if v["beta"] is None else form_no(net.form(v["beta"]), None),
                               z={int(i): form_no(net.form(f), None) for i, f in v["z"].items()}, out=v["out"]) for v in h["value_heads"]]))
USED = sorted({i for _, d, _, _ in node_of for i in d if i})


# ------------------------------------------------------------------ one instruction at all positions
def number(g, nm, lo, hi):
    ws, k = [], 1
    while sum(ws) + k <= hi - lo:
        ws.append(k)
        k *= 2
    if sum(ws) < hi - lo:
        ws.append(hi - lo - sum(ws))
    return lo, {g.var(f"{nm}<{i}>"): w for i, w in enumerate(ws)}


def span(c, d):
    return c + sum(w for w in d.values() if w < 0), c + sum(w for w in d.values() if w > 0)


def work(op):
    V, W, how = {}, {}, {}

    def note(D, i, lo, hi):
        a = D.get(i)
        D[i] = (lo, hi) if a is None else (min(a[0], lo), max(a[1], hi))

    sc = logic.Scene(net, op)
    g = sc.g
    given = {ids[nm]: number(g, nm, *r) for nm, r in num_range.items()} | {ids[nm]: (0, {g.var(nm): 1}) for nm in gates}
    given |= {ids[f"pc[{2 + i}]"]: (0, {g.var(f"pc{i}"): 1}) for i in range(16)}
    given |= {ids[f"n>{m}"]: (0, {g.var(f"n>{m}"): 1}) for m in range(62)}
    given |= {ids[f"cap>{m}"]: (0, {g.var(f"cap>{m}"): 1}) for m in range(80)}
    given |= {ids[x]: (0, {g.var(x): 1}) for x in ("count[2]", "cap[2]")}
    text_moving = None
    tb = {f"tb{k}.b{i}": g.var(f"tb{k}.{i}") for k in range(16) for i in range(8)}
    pos = [("run", *p[:5]) for p in logic.positions(op, sc)]
    pos += [("text", kind, never) for kind in ("other", "isTCO", "isTCC") for never in (0, 1)]
    skip = ("n>", "cap>", "w.b", "w+1.b", "mul.r", "div.qs", "div.neg", "div.k0")
    defs = [i for i in range(len(name)) if i in net.defs and not (name[i] in num_range or name[i] in gates or name[i].startswith(skip) and "rem" not in name[i])]
    first = True
    shared_forms = {}
    for p in pos:
        if p[0] == "run":
            _, j, v, fam, pay, at_max = p
            s = sc.sources(fam, pay, j, v, at_max)
        else:
            s = sc.sources("NT", [], 0, 0, 0)
            set_token(s, "NT")
            s.set("isNT", 0), s.set("is_text", 1), s.set("mu", 0), s.set("tau", F(1, 1 << 40))
            if p[1] != "other":
                s.set(p[1], 1)
            for nm, x in tb.items():
                s.set_lit(nm, x)
            for b in range(21):
                a1, a2 = g.var(f"code+{b}"), g.var(f"code-{b}")
                s.val[ids[f"code{b}"]] = (0, {a1: 128, a2: -128})
            s.set("j[2]", 0 if p[2] else 1), s.set("vcnt[2]", 0 if p[2] else 1)  # never reset: the marks are all 1; else j = v = 0
            s.val[ids["n>62"]] = (0, {g.var("n>62"): 1})
            s.val[ids["run[2]"]] = (0, {g.var("run"): 1})  # in front of the start the run flag may be 0
        for nm in [f"{x}{b}" for x in ("bn.dig", "bn.car", "bn.d") for b in range(4)] + ["bn.lt", "bn.eq", "bn.isdig"]:
            s.val.pop(ids[nm], None)
        s.val.update(given)
        for i in defs:
            if first or i in sc.moving:
                note(V, i, *span(*s.value(i)))
        for i in USED:
            if net.kind[i] in ("token", "head") and "code" not in name[i]:
                note(V, i, *span(*s.val[i]))
        for i, x in s.val.items():
            if i not in sc.moving and i not in sc.shared:
                sc.shared[i] = x
        for k, (_, d, lo, hi) in enumerate(node_of):
            if not first and k not in shared_forms:
                pass
            mv = shared_forms.get(k)
            if mv is None:
                mv = shared_forms[k] = any(i in sc.moving for i in d)
            if first or mv or p[0] == "text":
                a, b = span(*s.lin(tuple(d.items())))
                note(W, k, a + lo, b + hi)
        for b in range(21):
            note(V, ("final", b), *span(*s.final(f"code{b}")))
        first = False
    return op, V, W


def main():
    ops = [o for o in SP.U if o != "MISA"]
    V, W = {}, {}
    with mp.Pool(int(sys.argv[4])) as pool:
        for op, a, b in pool.imap_unordered(work, ops):
            for D, x in ((V, a), (W, b)):
                for i, (lo, hi) in x.items():
                    o = D.get(i)
                    D[i] = (lo, hi) if o is None else (min(o[0], lo), max(o[1], hi))
            print(op, end=" ", flush=True)
    print()
    write(V, W)


def write(V, W):
    os.makedirs(OUT, exist_ok=True)
    seen = {}
    for f in sys.argv[5:]:
        for ln in open(f):
            i, lo, hi = ln.split()
            i, lo, hi = int(i), float(lo), float(hi)
            a = seen.get(i, (lo, hi))
            seen[i] = (min(a[0], lo), max(a[1], hi))
    # ---------------------------------------------------------------- values
    X = {}  # id -> (lowest, highest, step exponent, bits, how, note)
    for i, nm in enumerate(name):
        k, note = net.kind[i], ""
        lo, hi = V.get(i, (0, 1))
        e, how = 0, "solver"
        if i == 0:
            lo, hi, how = 1, 1, "embedding"
        elif nm.startswith("code"):
            f = V["final", int(nm[4:])]
            lo, hi, e, how, note = -128, 128, 7, "embedding", f"0 from layer 0's feed-forward part on; behind layer 10 {f[0]} .. {f[1]} (step 2^-20)"
        elif nm in ("mu", "tau"):
            lo, hi, how = (0, 1, "embedding") if nm == "mu" else (-1, F(1, 1 << 40), "embedding")
            e = 0 if nm == "mu" else -40
            note = "1 at machine tokens, 0 at text" if nm == "mu" else "-1 at machine tokens until layer 10, then 0; 2^-40 at text"
        elif nm in ("count[2]", "j[2]", "vcnt[2]", "cap[2]"):
            t = {"count[2]": 63, "j[2]": 11, "vcnt[2]": 9, "cap[2]": 80}[nm]
            lo, hi, e, how, note = 0, 1, -t, "head", f"0 or 2^-k, k <= {t}" + ("; needs: the capture counter's rows hold a power of two or nothing" if nm == "cap[2]" else "")
        elif nm.startswith(("rom.b[", "drom.b[")):
            lo, hi, e, how = 0, F(255, 256), -8, "head"
        elif k == "token" and "[" not in nm:
            lo, hi, how = 0, 1, "embedding"
        elif k in ("token", "head"):
            lo, hi, how = 0, 1, "head"
        elif nm in num_range:
            (lo, hi), how = num_range[nm], "table of all values (muldiv.py)"
        elif nm in gates or nm.startswith(("mul.r", "div.qs", "div.neg", "div.k0")) and "rem" not in nm:
            lo, hi, how = 0, 1, "table of all values / solver (muldiv.py)"
        elif nm.startswith(("n>", "cap>", "w.b", "w+1.b")):
            lo, hi, how = 0, 1, "table of all values / solver (tables.py)"
        X[i] = (F(lo), F(hi), e, how, note)
    X |= {2918 + b: (F(0), F(255, 256), -8, "head", f"rom.b[{b}] between the two halves (behind layer 2's heads)") for b in range(4)}
    X |= {2922 + b: (F(0), F(1), 0, "head", f"mem[{b}] between the two halves (behind layer 6's heads)") for b in range(32)}
    wrong = []
    with open(f"{OUT}/RANGES.tsv", "w") as f:
        f.write("id\tname\tlowest\thighest\tstep\tsignificant bits\thow known\tnote\tlowest seen\thighest seen\n")
        for i in sorted(X):
            lo, hi, e, how, note = X[i]
            ob = seen.get(i) if i < len(name) and not name[i].startswith("code") and name[i] != "tau" else None
            if ob and not (lo <= ob[0] and ob[1] <= hi):
                wrong.append((name[i], lo, hi, ob))
            b = sig(max(abs(lo), abs(hi)), e)
            if i < len(name) and name[i] in ("count[2]", "j[2]", "vcnt[2]", "cap[2]", "tau"):
                b = 1
            f.write(f"{i}\t{name[i] if i < len(name) else 'half sum'}\t{lo}\t{hi}\t2^{e}\t{b}\t{how}\t{note}\t" + ("%g\t%g" % ob if ob else "\t") + "\n")
    print("values", len(X), "seen outside:", wrong or "none")
    # ---------------------------------------------------------------- stored rows
    Z = np.load(sys.argv[2])
    ids_col = {}
    for ln in open(f"{sys.argv[1]}/values.tsv").read().split("\n")[2:]:
        if ln:
            i, nm, kd, born, col, end = ln.split("\t")
            ids_col.setdefault(int(col), []).append((int(born), 99 if end == "kept" else int(end), int(i)))

    def owner(col, sub):
        x = [i for b, e, i in ids_col[col] if b < sub <= e]
        assert len(x) == 1
        return x[0]

    def val16(p):
        s, e, m = p >> 15, p >> 7 & 255, p & 127
        v = (1 + F(m, 128)) * F(2) ** (e - 127) if e else F(m, 128) * F(2) ** -126
        return -v if s else v

    cache = {}
    INP = {}

    def inp(col, sub):
        """largest |input| and its step exponent in units of the normed residual"""
        if col < 2560 + 62:
            return F(8), 3
        k = (col, sub)
        if k not in INP:
            i = owner(col, sub)
            lo, hi, e, *_ = X[i]
            m = max(abs(lo), abs(hi))
            if name[i].startswith("code"):
                m, e = (F(128), 7) if sub <= 2 else (F(1, 1 << 20), -20)
            INP[k] = (m / F(2) ** 37, e - 37) if m else (F(0), 0)
        return INP[k]

    out = open(f"{OUT}/ROWS.tsv", "w")
    out.write("tensor\tlayer\trow\twhat\tnumbers\tsum |w| max|x|\tstep of products\tlowest result\thighest result\tstep of result\tsignificant bits\tbits of the positive results\texact sum\n")
    fam = {}

    def row(tensor, L, r, what, nnz, S, e, lo, hi, er=None):
        er = e if er is None else er
        big = max(abs(lo), abs(hi))
        b = sig(big, er) if big else 0
        bp = sig(hi, er) if hi > 0 else 0
        if tensor in ("up", "out", "qkv", "down") and "old:" + what in ONE or what in ONE or what[4:] in ONE:
            b = bp = 1  # a counter: one power of two, not a sum
        ex = live[0] <= 1 or S <= F(2) ** 24 * F(2) ** e  # one product, or a sum that is exact in every order
        k = (tensor, what.split("[")[0].rstrip("0123456789.").split(":")[0] if tensor in ("gate", "up") else tensor)
        c = fam.setdefault(k, [0, 0, 0, 0])
        c[0] += 1
        c[1] += ex
        c[2] += (bp if tensor == "gate" else b) <= 8  # behind a gate row only the positive results matter (the activation is 0 below)
        c[3] = max(c[3], bp if tensor == "gate" else b)
        out.write(f"{tensor}\t{L}\t{r}\t{what}\t{nnz}\t{float(S):.17g}\t2^{e}\t{float(lo):.17g}\t{float(hi):.17g}\t2^{er}\t{b}\t{bp}\t{'yes' if ex else 'NO'}\n")

    def rows_of(L, nm):
        k = f"model.layers.{L}.{nm}"
        idx, pat, sh = Z[k + "|idx"], Z[k + "|pat"], tuple(Z[k + "|shape"])
        d = defaultdict(list)
        for i, p in zip(idx.tolist(), pat.tolist()):
            if p not in cache:
                cache[p] = val16(p)
            d[i // int(sh[-1])].append((i % int(sh[-1]), cache[p]))
        return d

    live = [0]  # number of products of the last row that can be other than 0
    ONE = {"count[2]", "j[2]", "vcnt[2]", "cap[2]"}

    def bound(entries, sub):
        S, e = F(0), None
        live[0] = sum(1 for c, w in entries if inp(c, sub)[0])
        for c, w in entries:
            m, st = inp(c, sub)
            if m:
                S += abs(w) * m
                x = v2(w) + st
                e = x if e is None else min(e, x)
        return S, 0 if e is None else e

    def form_step(k):
        """step exponent of the form's value (with its constant)"""
        node, d, lo, hi = node_of[k]
        f = next(ff for (ff, nn), kk in forms.items() if kk == k) if False else full[k]
        e = None
        for i, w in f:
            st = 0 if i == 0 else X[i][2]
            if i and name[i].startswith("code"):
                st = 7
            if i and not max(abs(X[i][0]), abs(X[i][1])):
                continue
            x = v2(w) + st
            e = x if e is None else min(e, x)
        return 0 if e is None else e

    full = {k: f for (f, _), k in forms.items()}
    FS = {}
    fs = lambda k: FS.setdefault(k, form_step(k)) if k in FS else FS.setdefault(k, form_step(k))
    prod = open(f"{OUT}/PRODUCTS.tsv", "w")
    prod.write("layer\tunit\tnode\tlowest gate\thighest gate\tlowest up\thighest up\tlowest product\thighest product\tstep\tsignificant bits\n")
    pbits = defaultdict(int)
    for L in range(11):
        sub = 2 * L + 2
        G, U = rows_of(L, "mlp.gate_proj.weight"), rows_of(L, "mlp.up_proj.weight")
        D = defaultdict(list)
        k = f"model.layers.{L}.mlp.down_proj.weight"
        for i, p in zip(Z[k + "|idx"].tolist(), Z[k + "|pat"].tolist()):
            D[i // 9216].append((i % 9216, cache.setdefault(p, val16(p))))
        P = {}
        for u in sorted(G):
            if (L, u) in units:
                co, fa, fb, o = units[L, u]
                (alo, ahi), (blo, bhi) = W[fa], W[fb]
                ea, eb, what = fs(fa), fs(fb), name[o]
            else:  # takes a column's old value (or the constant) away: gate 128, up = the value / 128
                e0 = [c for c, _ in U[u]]
                if e0[0] < 2622:
                    alo = ahi = F(2) ** 40
                    ea, what = 40, "constant"
                else:
                    i = owner(e0[0], sub)
                    (alo, ahi, ea), what = X[i][:3], "old:" + name[i]
                blo = bhi, eb = F(1), 0
                blo, bhi = F(1), F(1)
            S, e = bound(G[u], sub)
            row("gate", L, u, what, len(G[u]), S, e, 128 * blo, 128 * bhi, eb + 7)
            S, e = bound(U[u], sub)
            row("up", L, u, what, len(U[u]), S, e, F(alo) / 128, F(ahi) / 128, ea - 7)
            bp = max(bhi, 0)
            cand = [x * y for x in (0, bp) for y in (alo, ahi)]
            plo, phi = min(cand), max(cand)
            m = max(abs(plo), abs(phi))
            b = min(sig(m, ea + eb), sig(bp, eb) + sig(max(abs(alo), abs(ahi)), ea)) if m else 0
            if what == "constant" or what.startswith("old:") and name[owner(U[u][0][0], sub)] in ("count[2]", "j[2]", "vcnt[2]", "cap[2]"):
                b = 1
            P[u] = (plo, phi, ea + eb)
            pbits[b] += 1
            prod.write(f"{L}\t{u}\t{what}\t{float(128 * blo):.17g}\t{float(128 * bhi):.17g}\t{float(F(alo) / 128):.17g}\t{float(F(ahi) / 128):.17g}\t{float(plo):.17g}\t"
                       f"{float(phi):.17g}\t2^{ea + eb}\t{b}\n")
        for c in sorted(D):
            S = sum(abs(w) * max(abs(P[u][0]), abs(P[u][1])) for u, w in D[c])
            e = min([v2(w) + P[u][2] for u, w in D[c] if P[u][0] or P[u][1]], default=0)
            live[0] = sum(1 for u, w in D[c] if P[u][0] or P[u][1])
            if c < 2622:
                lo = hi = -F(2) ** 40
                er, what = 40, "constant taken away"
            else:
                old = [i for b0, e0, i in ids_col[c] if b0 < sub <= e0]
                new = [i for b0, e0, i in ids_col[c] if b0 <= sub < e0]
                rg = lambda i, after: ((F(0), F(0), 0) if name[i].startswith("code") and sub == 2 and after else
                                       (F(-1, 1 << 20), F(1, 1 << 20), -20) if name[i].startswith("code") and after and sub == 22 else
                                       (F(0), F(0), 0) if name[i].startswith("code") and sub > 2 and not after else
                                       (F(0), F(1, 1 << 40), -40) if name[i] == "tau" and after and sub == 22 else X[i][:3])
                a = rg(new[0], True) if new else (F(0), F(0), 0)
                b_ = rg(old[0], False) if old else (F(0), F(0), 0)
                lo, hi = a[0] - b_[1], a[1] - b_[0]
                er = min([x[2] for x in (a, b_) if x[0] or x[1]], default=0)
                what = "+" + (name[new[0]] if new else "-") + " -" + (name[old[0]] if old else "-")
                if new and old and new[0] == old[0]:
                    what = "onto " + name[new[0]]
                    if name[new[0]] == "tau":
                        lo, hi, er = F(0), F(1), 0
            row("down", L, c, what, len(D[c]), S, e, lo, hi, er)
        # ------------------------------------------------------------ heads
        sub = 2 * L + 1
        Q = rows_of(L, "linear_attn.in_proj_qkv.weight")
        ZW, AW, BW = (rows_of(L, f"linear_attn.in_proj_{x}.weight") for x in "zab")
        for h in heads:
            if h["layer"] != L:
                continue
            j = h["j"]

            def channel(base, i, c, what):
                k_, taps = c
                lo, hi = W[k_]
                S, e = bound(Q[base + i], sub) if base + i in Q else (F(0), 0)
                es = fs(k_)
                row("qkv", L, base + i, what, len(Q.get(base + i, [])), S, e, lo, hi, es)
                lo2, hi2 = sum(min(t * lo, t * hi) for t in taps), sum(max(t * lo, t * hi) for t in taps)
                live[0] = sum(t != 0 for t in taps) if lo or hi else 0
                row("conv", L, base + i, what, sum(t != 0 for t in taps), sum(abs(t) for t in taps) * max(abs(lo), abs(hi)), es, lo2, hi2, es)

            for i, c in h["q"].items():
                channel(j * 128, i, c, f"{h['name']}.q[{i}]")
            for i, c in h["k"].items():
                channel(2048 + j * 128, i, c, f"{h['name']}.k[{i}]")
            for x, v in enumerate(h["vh"]):
                vh = 2 * j + x
                for i, c in v["v"].items():
                    channel(4096 + vh * 128, i, c, f"{h['name']}.v{x}[{i}]")
                for i, k_ in v["z"].items():
                    r = vh * 128 + i
                    row("z", L, r, f"{h['name']}.z{x}[{i}]", len(ZW[r]), *bound(ZW[r], sub), *W[k_], fs(k_))
                if vh in AW:
                    row("a", L, vh, f"{h['name']}.a{x}", len(AW[vh]), *bound(AW[vh], sub), *W[v["a"]], fs(v["a"]))
                S, e = bound(BW[vh], sub)
                lo, hi = (F(128), F(128)) if v["beta"] is None else (256 * W[v["beta"]][0] - 128, 256 * W[v["beta"]][1] - 128)
                row("b", L, vh, f"{h['name']}.beta{x}", len(BW[vh]), S, e, lo, hi, 7)
        # output matrix: one row per residual column; a cell is a set bit 2^-14, a byte n 2^-22 or a counter 2^-14-k, times the gate 128
        O = defaultdict(list)
        k = f"model.layers.{L}.linear_attn.out_proj.weight"
        for i, p in zip(Z[k + "|idx"].tolist(), Z[k + "|pat"].tolist()):
            O[i // 4096].append((i % 4096, cache.setdefault(p, val16(p))))
        for c in sorted(O):
            i = next(i for b0, e0, i in ids_col[c] if b0 <= sub <= e0)
            lo, hi, e, *_ = X[i]
            S = sum(abs(w) * hi / 128 for _, w in O[c])
            live[0] = len(O[c])
            row("out", L, c, name[i], len(O[c]), S, e, lo, hi, e)
    out.close()
    prod.close()
    with open(f"{OUT}/ROWS_BY_FAMILY.tsv", "w") as f:
        f.write("tensor\tfamily\trows\texact sum\tresult at most 8 bits (gate: positive results)\tmost bits\n")
        for (t, n), c in sorted(fam.items()):
            f.write(f"{t}\t{n}\t{c[0]}\t{c[1]}\t{c[2]}\t{c[3]}\n")
    with open(f"{OUT}/STATE.tsv", "w") as f:
        f.write("heads\trows that one read opens\tconstant columns 0 and 1\tdata columns\tdata step\tsignificant bits\tread result (after the norm, exact)\n")
        f.write("pc, run, arm, regs.*, quo*, bn*, ram*, tbuf\t1\t2^24 (0 in a row never written)\t0 or 2^7\t2^7\t1\t0 or 2^-14\n")
        f.write("rom*, drom*\t2 (p and p + 64)\t2^24 in each\t0 .. 255\t1\t8\tn * 2^-22, n = 0 .. 255\n")
        f.write("count\t2 (0 and 1)\trow 0: 0; row 1: 2^24 (0 at a reset)\trow 0: 2^(7-k), k = 0 .. 63\t2^-56\t1\t2^-(14+k)\n")
        f.write("j, vcnt\t2 (0 and 1)\tas count\trow 0: 2^(7-k), k = 0 .. 11 (j), 0 .. 9 (vcnt)\t2^-4, 2^-2\t1\t2^-(14+k)\n")
        f.write("cap\t2 (0 and 1)\tas count\trow 0: 0 or 2^(7-k), k = 0 .. 80\t2^-73\t1\t0 or 2^-(14+k)\n")
    tot = [sum(c[i] for c in fam.values()) for i in range(3)]
    print("rows", tot[0], "exact sums", tot[1], "short results", tot[2])
    for (t, n), c in sorted(fam.items()):
        if c[1] < c[0] or c[2] < c[0]:
            print("  not all:", t, n, c)
    print("products by significant bits", dict(sorted(pbits.items())))


if __name__ == "__main__":
    main()
