"""Check that the named circuit IS the published file: every non-zero number of the 11 layers and of the machine columns of the
embedding is used by exactly one place of the named circuit, with exactly the value that the named circuit gives it.

usage: check_named.py FILE.npz NAMED_DIR            (FILE.npz comes from read_file.py; the generator is not used here)

Scale: the constant columns hold 2^40 in every row; with 62 of 3968 columns the root-mean-square norm divides by 2^37, so a value x
reaches the weights as x * 2^-37 and the constant as 2^3. A form "id:coef ..." is therefore written as coef * 2^37 in the value's
column, and as numbers that add up to coef / 8 in the 62 constant columns.
"""
import json
import sys
from collections import defaultdict
from fractions import Fraction

import numpy as np

npz, named = sys.argv[1:3]
Z = np.load(npz)
lay = json.load(open(f"{named}/layout.json"))
H, OFF, M = lay["hidden"], lay["text_columns"], lay["constant_columns"]
SCALE = Fraction(2) ** 37
assert Fraction(M, H) == Fraction(1, 64) and lay["log2_constant"] == 40
HD, NK, NV, KGATE, INTER = 128, 16, 32, 128, 9216
problems = []


def bad(*w):
    problems.append(w)
    if len(problems) < 30:
        print("PROBLEM", *w)


def value_of(pat):
    """Exact value of a bfloat16 pattern."""
    s, e, m = pat >> 15, pat >> 7 & 0xFF, pat & 0x7F
    if e == 255:
        raise SystemExit("infinite or not a number")
    v = Fraction(m, 128) * Fraction(2) ** -126 if e == 0 else (1 + Fraction(m, 128)) * Fraction(2) ** (e - 127)
    return -v if s else v


VAL = {}


def val(p):
    p = int(p)
    if p not in VAL:
        VAL[p] = value_of(p)
    return VAL[p]


class Tensor:
    """Non-zero entries of a tensor by row (or by column), each to be used once."""

    def __init__(self, name, by_col=False):
        idx, pat, shape = Z[name + "|idx"], Z[name + "|pat"], tuple(int(s) for s in Z[name + "|shape"])
        self.name, self.shape, self.n = name, shape, len(idx)
        w = shape[-1] if len(shape) > 1 else 1
        r, c = idx // w, idx % w
        if by_col:
            r, c = c, r
        self.rows = defaultdict(list)
        for i, j, p in zip(r.tolist(), c.tolist(), pat.tolist()):
            self.rows[i].append((j, val(p)))
        self.used = 0

    def take(self, i):
        x = self.rows.pop(i, [])
        self.used += len(x)
        return x

    def done(self):
        if self.rows or self.used != self.n:
            bad(self.name, "numbers left over in rows", list(self.rows)[:5], "used", self.used, "of", self.n)


# ------------------------------------------------------------------ values and their columns
ids = {}
for ln in open(f"{named}/values.tsv").read().split("\n")[1:]:
    if ln:
        i, name, kind, born, col, end = ln.split("\t")
        if i != "0":
            ids[int(i)] = dict(name=name, kind=kind, born=int(born), col=int(col), end=99 if end == "kept" else int(end))
by_col = defaultdict(list)
for i, d in ids.items():
    by_col[d["col"]].append(i)
for col, xs in by_col.items():
    xs.sort(key=lambda i: ids[i]["born"])
    for a, b in zip(xs, xs[1:]):
        if ids[a]["end"] > ids[b]["born"]:
            bad("column", col, "held by two values at once", ids[a], ids[b])
    if not OFF + M < col < H:
        bad("column out of range", col)


def owner(col, sub):
    """The value that sublayer `sub` reads in this column."""
    xs = [i for i in by_col.get(col, []) if ids[i]["born"] < sub <= ids[i]["end"]]
    return xs[0] if len(xs) == 1 else None


def form_of(entries, sub, factor):
    """File row -> {id: coefficient}, the constant under id 0; factor = what the row is multiplied with."""
    f = defaultdict(Fraction)
    for col, w in entries:
        if OFF <= col < OFF + M:
            f[0] += w * 8 / factor
        else:
            i = owner(col, sub)
            if i is None:
                bad("read of a column that no value holds", col, "sublayer", sub)
                continue
            f[i] += w / SCALE / factor
    return {k: v for k, v in f.items() if v}


def parse(s):
    f = {}
    for t in s.split():
        i, w = t.split(":")
        f[int(i)] = Fraction(w)
    return f


units = defaultdict(list)
for ln in open(f"{named}/units.tsv").read().split("\n")[1:]:
    if ln:
        L, u, node, role, out, co, a, b = ln.split("\t")
        units[int(L)].append((int(u), node, role, int(out), Fraction(co), parse(a), parse(b)))
heads = defaultdict(list)
for ln in open(f"{named}/heads.jsonl"):
    h = json.loads(ln)
    heads[h["layer"]].append(h)

total = 0
n_units = n_heads = 0
for L in range(lay["layers"]):
    p = f"model.layers.{L}."
    # ---------------------------------------------------------------- MLP
    sub = 2 * L + 2
    G, U, D = Tensor(p + "mlp.gate_proj.weight"), Tensor(p + "mlp.up_proj.weight"), Tensor(p + "mlp.down_proj.weight", True)
    removed = defaultdict(int)
    for u, node, role, out, co, a, b in units[L]:
        n_units += 1
        fb, fa = form_of(G.take(u), sub, KGATE), form_of(U.take(u), sub, Fraction(1, KGATE))
        if fb != b or fa != a:
            bad("unit", L, u, node, "differs", fb, b, fa, a)
        d = D.take(u)
        want = OFF - out if role == "ballast" else ids[out]["col"]
        if d != [(want, co)]:
            bad("unit", L, u, node, "writes", d, "expected", want, co)
        if role in ("def", "handover"):
            if ids[out]["born"] != sub:
                bad("unit defines a value of another sublayer", L, u, node)
        elif role == "add":
            if not ids[out]["born"] < sub <= ids[out]["end"]:
                bad("unit adds to a value that is not there", L, u, node)
        if role in ("handover", "clear"):
            (o, w), = a.items()
            if w != 1 or co != -1 or b != {0: 1} or ids[o]["col"] != want or ids[o]["end"] != sub:
                bad("bad removal", L, u, node, role, ids[o])
            removed[o] += 1
    for i, d in ids.items():
        if (d["end"] == sub) != (removed.get(i, 0) == 1):
            bad("value", i, d, "removed", removed.get(i, 0), "times in sublayer", sub)
    for t in (G, U, D):
        t.done()
        total += t.n
    # ---------------------------------------------------------------- heads
    sub = 2 * L + 1
    W, C = Tensor(p + "linear_attn.in_proj_qkv.weight"), Tensor(p + "linear_attn.conv1d.weight")
    ZW, AW, BW = (Tensor(p + f"linear_attn.in_proj_{x}.weight") for x in "zab")
    O = Tensor(p + "linear_attn.out_proj.weight", True)

    def channels(base, chans, what):
        for i, (f, taps) in chans.items():
            i = int(i)
            got = form_of(W.take(base + i), sub, 1)
            if got != parse(f):
                bad("head", L, what, i, got, f)
            t = {3 - j: w for j, w in C.take(base + i)}  # conv weight j belongs to lag 3 - j
            if t != {k: Fraction(w) for k, w in enumerate(taps) if Fraction(w)}:
                bad("taps", L, what, i, t, taps)

    for h in heads[L]:
        n_heads += 1
        j = h["key_head"]
        channels(j * HD, h["q"], h["name"] + " q")
        channels(NK * HD + j * HD, h["k"], h["name"] + " k")
        for x, v in enumerate(h["value_heads"]):
            vh = 2 * j + x
            channels(2 * NK * HD + vh * HD, v["v"], h["name"] + f" v{x}")
            got = form_of(AW.take(vh), sub, 1)
            if got != parse(v["a"]):
                bad("a", L, h["name"], x, got, v["a"])
            got = form_of(BW.take(vh), sub, 1)  # g -> write gate sigmoid(g): 128 (always) or 256 beta - 128
            want = {0: Fraction(128)}
            if v["beta"] is not None:
                want = defaultdict(Fraction, {k: 256 * w for k, w in parse(v["beta"]).items()})
                want[0] -= 128
                want = {k: w for k, w in want.items() if w}
            if got != want:
                bad("beta", L, h["name"], x, got, want)
            for i, f in v["z"].items():
                got = form_of(ZW.take(vh * HD + int(i)), sub, 1)
                if got != parse(f):
                    bad("z", L, h["name"], x, i, got, f)
            outs = defaultdict(dict)
            for col, d, w in v["out"]:
                outs[col][ids[d]["col"]] = Fraction(w)
                if v["adds"]:
                    if not ids[d]["born"] < sub <= ids[d]["end"]:
                        bad("head adds to a value that is not there", L, h["name"], d)
                elif ids[d]["born"] != sub:
                    bad("head defines a value of another sublayer", L, h["name"], d)
            for col, ws in outs.items():
                got = dict(O.take(vh * HD + col))
                if got != ws:
                    bad("out", L, h["name"], x, col, got, ws)
    for t in (W, C, ZW, AW, BW, O):
        t.done()
        total += t.n
    # ---------------------------------------------------------------- fixed parameters
    for nm, n, v in (("input_layernorm.weight", H, 0), ("post_attention_layernorm.weight", H, 0), ("linear_attn.A_log", NV, 0),
                     ("linear_attn.dt_bias", NV, -110), ("linear_attn.norm.weight", HD, 1)):
        t = Tensor(p + nm)
        if t.shape != (n,):
            bad(nm, t.shape)
        got = [t.take(i) for i in range(n)]
        if v == 0 and any(got) or v and any(g != [(0, v)] for g in got):
            bad(nm, L, "is not constant", v)
        t.done()
        total += t.n
    print(f"layer {L}: {len(units[L])} units, {len(heads[L])} heads checked, problems so far {len(problems)}", flush=True)
nz = sum(int(Z[k].size) for k in Z.files if k.endswith("|pat") and k.startswith("model."))
print("numbers used", total, "non-zero numbers in the file", nz, "units", n_units, "heads", n_heads)
if total != nz:
    bad("count")

# ------------------------------------------------------------------ embedding: the token features
FAM = [("V", 15), ("F0", 15), ("F1", 15), ("F2", 2), ("J", 16), ("R", 16), ("BYTE", 9), ("FLT", 3), ("HEX", 4), ("QS", 4), ("QD", 7),
       ("BD", 8)]
CTRL = ["NT", "ST0", "ST1", "SS0", "SS1", "HALT", "GO", "SC"]
fam_id, pay = [], []
for i, (n, w) in enumerate(FAM):
    fam_id += [i] * (1 << w)
    pay += list(range(1 << w))
fam_id += [len(FAM) + i for i in range(len(CTRL))]
pay += [0] * len(CTRL)
fam_id, pay = np.array(fam_id), np.array(pay)
NTOK = len(fam_id)
NAMES = [n for n, _ in FAM] + CTRL
FIRST = lay["first_machine_token"]
print("machine tokens", NTOK)
row, col, pat = Z["embed|row"], Z["embed|col"], Z["embed|pat"]
VOC = int(Z["embed|shape"][0])
order = np.argsort(col, kind="stable")
row, col, pat = row[order], col[order], pat[order]
start = np.searchsorted(col, np.arange(H + 1))


def column(c):
    a, b = start[c], start[c + 1]
    x = np.zeros(VOC)
    x[row[a:b]] = np.array([float(val(p)) for p in np.unique(pat[a:b])])[np.unique(pat[a:b], return_inverse=True)[1]] if b > a else 0
    return x


for c in range(OFF, OFF + M):
    x = column(c)
    if not ((x[:FIRST + NTOK] == 2.0**40).all() and (x[FIRST + NTOK:] == 0).all()):
        bad("constant column", c)
tco, tcc = lay["tool_call"]
pr = {q: i for i, q in enumerate(lay["printable"])}
isq = np.full(FIRST, -1)
for q, i in pr.items():
    isq[q] = i
checked, left, bytecols = 0, [], {}
tokcols = {d["col"] for d in ids.values() if d["kind"] == "token"}
for c in range(OFF + M, H):
    if c not in tokcols and start[c + 1] > start[c]:
        bad("embedding column without a token value", c)
import re  # noqa: E402

for i, d in ids.items():
    if d["kind"] != "token":
        continue
    x, n = column(d["col"]), d["name"]
    ch, tx = np.zeros(NTOK), np.zeros(FIRST)
    if m := re.fullmatch(r"is(\w+)", n):
        if m[1] in NAMES:
            ch = (fam_id == NAMES.index(m[1])).astype(float)
        elif m[1] in ("TCO", "TCC"):
            tx[tco if m[1] == "TCO" else tcc] = 1
        elif n == "is_text":
            tx[:] = 1
        else:
            bad("unknown", n)
    elif m := re.fullmatch(r"(\w+)\.b(\d+)", n):
        if m[1] in NAMES:
            ch = ((fam_id == NAMES.index(m[1])) & (pay >> int(m[2]) & 1 == 1)).astype(float)
        elif re.fullmatch(r"tb\d+", m[1]):
            bytecols[int(m[1][2:]), int(m[2])] = x[:FIRST]
            if not np.isin(x[:FIRST], [0, 1]).all():
                bad("text byte bit", n)
            tx = x[:FIRST]
        else:
            bad("unknown", n)
    elif m := re.fullmatch(r"digit==(\d)", n):
        k = int(m[1])
        ch = ((fam_id == NAMES.index("QS")) & (pay == k) | (fam_id == NAMES.index("QD")) & (pay >> 4 == k - 1)).astype(float)
    elif m := re.fullmatch(r"code(\d+)", n):
        b = int(m[1])
        ch = 128.0 * (2 * ((fam_id >> b if b < 5 else pay >> (b - 5)) & 1) - 1)
        q = isq >= 0
        tx[q] = 128.0 * (2 * ((len(NAMES) >> b if b < 5 else isq[q] >> (b - 5)) & 1) - 1)
    elif n == "mu":
        ch[:] = 1
    elif n == "tau":
        ch[:], tx[:] = -1, 2.0**-40
    elif re.fullmatch(r"(rom\.b|x\.rs1|x\.rs2|x\.rd|quo|bn[12]\.r\d|mem|drom\.b|tmem)\[\d+\]", n):
        pass  # starts at 0: heads add onto it
    else:
        bad("unknown token value", n)
    if not (np.array_equal(x[FIRST:FIRST + NTOK], ch) and np.array_equal(x[:FIRST], tx) and not x[FIRST + NTOK:].any()):
        bad("token value", n, "differs from its definition")
    checked += 1
print("token values checked for all", VOC, "rows:", checked)
print("RESULT:", "the named circuit is the file" if not problems else f"{len(problems)} PROBLEMS")
sys.exit(bool(problems))
