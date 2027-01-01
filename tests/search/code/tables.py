"""The state of the machine: every head's reads and writes, for all addresses and all tokens that can occur.

usage: tables.py NAMED_DIR OUT.json

A read is linear in the cells of the state: for each address the program lists every cell that reaches an output, with its exact
coefficient, and compares the list with the one cell per output that the layout prescribes. So the content of the memories is arbitrary.
Rules of a head (the same as in exact.h): entry = max(0, sum of taps * form); one positive key row is overwritten if the write gate is 1
and kept if it is <= 0; the read is the sum of the query rows divided by its constant part and multiplied by max(z, 0) and by the
output weight. In every row the constant columns hold 2^24 and a set bit is 2^7: a cell c of a one-row read reaches the output as
c * 8 / 2^24 * z * weight, of a two-row read as half of that.
"""
import itertools
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spec as SP  # noqa: E402
from aig import Aig  # noqa: E402
from sym import FAMS, WIDTH, Named, Sym  # noqa: E402

net = Named(sys.argv[1])
ids, name = net.id, net.name
HEAD = {h["name"]: h for h in net.heads}
log = []


def step(what, kind, cases, ok=True, **kw):
    log.append(dict(step=what, kind=kind, cases=cases, ok=bool(ok), **kw))
    print(("ok   " if ok else "FAIL ") + f"[{kind}] {what}: {cases}", flush=True)
    return ok


def forms(fs):
    return [[(int(t.split(":")[0]), float(eval(t.split(":")[1]))) for t in f.split()] for f in fs]


class Env:
    """Values of circuit values for many cases at once: a matrix cases x values used."""

    def __init__(self, n, known):
        self.n, self.known = n, known  # id -> array or number

    def __call__(self, f):
        t = np.zeros(self.n)
        for i, w in f:
            if i == 0:
                t += w
            else:
                t += w * self.known[i]
        return t


def bits_env(names, n):
    """All 2^n values of n bits, given as ids."""
    x = np.arange(1 << n)
    return {ids[nm]: (x >> b & 1).astype(np.float64) for b, nm in enumerate(names)}, x


def active(env, chans, lag=0):
    """cases x rows: which entries are positive (keys and queries must be 0 or 128)."""
    rows = list(chans)
    out = np.zeros((env.n, 128), bool)
    for r in rows:
        f, taps = chans[r]
        taps = [float(eval(t)) for t in taps]
        assert [t for k, t in enumerate(taps) if k != lag] == [0.0] * 3 and taps[lag] == 1.0, taps
        v = env(forms([f])[0])
        assert np.isin(v, [128.0]).all() or ((v == 128) | (v <= -128)).all(), (r, np.unique(v))
        out[:, int(r)] = v > 0
    return out


def gates(env, vh):
    """cases x columns: max(z, 0)."""
    out, seen = np.zeros((env.n, 128)), {}
    for c, f in vh["z"].items():
        if f not in seen:
            seen[f] = np.maximum(env(forms([f])[0]), 0.0)
        out[:, int(c)] = seen[f]
    return out


def byte_table(prefix, n_heads, addr_names, zero, outs, what):
    """Two-row byte tables (program memory, read-only data): for every word address the four outputs are the four bytes of that word."""
    nb = len(addr_names)
    known, x = bits_env(addr_names, nb)
    known.update({ids[z]: 0.0 for z in zero})
    env = Env(1 << nb, known)
    total = np.zeros(1 << nb, int)
    ok = True
    per_head = (1 << nb) // n_heads
    for h in range(n_heads):
        H = HEAD[f"{prefix}{h}"]
        q = active(env, H["q"])
        here = x // per_head == h
        ok &= bool((q.sum(1) == np.where(here, 2, 0)).all())
        total += q.any(1)
        p = x >> 4 & 63
        ok &= bool(q[here, p[here]].all() and q[here, p[here] + 64].all())
        for vi, vh in enumerate(H["value_heads"]):
            z = gates(env, vh)
            out = {}
            for c, d, w in vh["out"]:
                out[c] = (d, float(w))
            for c, (d, w) in out.items():
                # column c of rows p and p + 64: the layout keeps bytes of row p in columns 2..33 and of row p + 64 in 34..65
                half, k, b = (c - 2) // 32, (c - 2) // 4 % 8, (c - 2) % 4
                want = here & ((x >> 10 & 1) == vi) & ((x >> 3 & 1) == half) & ((x & 7) == k)
                coef = np.where(here, z[:, c] * w * 4 / 2**24, 0)  # two rows: the constant is there twice
                ok &= bool((coef[want] == 1 / 256).all() and (coef[here & ~want] == 0).all()) and d == ids[outs[b]]
            assert set(out) == set(range(2, 66))
            assert not vh["v"] and not H["k"], "a read-only table has no writes"
            assert vh["a"] == "" and (vh["beta"] is None)
    ok &= bool((total == 1).all())
    step(what, "finite", f"{1 << nb} addresses x {n_heads} x 2 heads x 128 rows", ok)


W = [f"w.b{i}" for i in range(16)]
byte_table("rom", 32, W, [], [f"rom.b[{b}]" for b in range(4)],
           "program memory: word w of 65,536 is read as its 4 bytes / 256, for every w and any content")
EA = [f"add.r{i}" for i in range(32)]
EAB = [f"bn.ea.r{i}" for i in range(15)]
byte_table("drom", 16, EA[2:17], EAB, [f"drom.b[{b}]" for b in range(4)],
           "read-only data: the word at address bits 16..2 is read as its 4 bytes / 256, for every address and any content")

# ---------------------------------------------------------------- RAM
known, x = bits_env(EA[2:15], 13)
known.update({ids[z]: 0.0 for z in EAB})
ok, okw, seen, seenw = True, True, np.zeros(8192, int), np.zeros(8192, int)
STORES = [ids["uop=" + o] for o in SP.STORES]
for h in range(32):
    H = HEAD[f"ram{h}"]
    env = Env(8192, known)
    q = active(env, H["q"])
    here = ((x & 15) | (x >> 12) << 4) == h
    row = x >> 5 & 127
    ok &= bool((q.sum(1) == here).all() and q[here, row[here]].all())
    seen += q.any(1)
    for op in SP.STORES + ["LW", "ADD"]:  # the key is formed at the position before the store token
        env = Env(8192, known | {i: float(name[i] == "uop=" + op) for i in STORES})
        k = active(env, H["k"], lag=1)
        want = here if op in SP.STORES else here & False
        okw &= bool((k.sum(1) == want).all() and k[want, row[want]].all())
        if op == "SW":
            seenw += k.any(1)
    for vi, vh in enumerate(H["value_heads"]):
        z = gates(Env(8192, known), vh)
        for c, d, w in vh["out"]:
            coef = z[:, c] * float(w) * 8 / 2**24
            ok &= bool((coef == np.where((x >> 4 & 1) == vi, 1 / 128, 0)).all()) and d == ids[f"mem[{(c - 2) % 32}]"]
        ok &= sorted(c for c, _, _ in vh["out"]) == list(range(2, 66)) and vh["a"] == ""
        okw &= dict((i, w) for i, w in net.form(vh["beta"])) == {ids[f"isST{vi}"]: 1, ids[f"isSS{vi}"]: 1}
step("RAM read: bit i of the word at address bits 14..2 = column 2+i + column 34+i of its one row, any content", "finite",
     "8,192 addresses x 32 x 2 heads x 128 rows", ok and (seen == 1).all())
step("RAM write: the row of the address at t-1, only behind a store, only in the half that ST0/SS0 or ST1/SS1 names", "finite",
     "8,192 addresses x 5 kinds of instruction x 32 heads", okw and (seenw == 1).all())

# ---------------------------------------------------------------- what tokens write
KINDS = [f for f in FAMS] + ["TEXT", None]  # None: no token before (the start)


def feature(nm, tok):
    """Value of a token value (one bit of payload matters at a time: tok = (family, function bit -> 0/1))."""
    if tok[0] is None:
        return 0
    if nm == "one":
        return 1
    if nm[:2] == "is" and nm != "is_text":
        return int(tok[0] == nm[2:])
    if nm == "is_text":
        return int(tok[0] == "TEXT")
    f, b = nm.split(".b")
    return tok[1](int(b)) if f == tok[0] else 0


def chan_value(ch, toks, other=None):
    """max(0, sum taps * form) for the tokens at t, t-1, t-2, t-3; other = values of non-token ids at t-1."""
    f, taps = ch
    s = 0
    for lag, t in enumerate(taps):
        t = float(eval(t))
        if not t:
            continue
        v = 0
        for i, w in net.form(f):
            if net.kind[i] in ("token", "one"):
                v += w * feature(name[i], toks[lag])
            else:
                assert lag == 1
                v += w * other[name[i]]
        s += t * v
    return max(s, 0)


ok, n = True, 0
b01 = lambda v: (lambda b: v)
pats = [b01(0), b01(1)]  # one payload bit is looked at by each channel: all bits 0 or all bits 1 covers it
for port in ("rs1", "rs2", "rd"):
    H = HEAD[f"regs.{port}"]
    vh, = H["value_heads"]
    where = {}
    for c, d, w in vh["out"]:
        assert name[d].startswith(f"x.{port}[") and float(w) == 128 and vh["a"] == ""
        where.setdefault(int(name[d][len(port) + 3:-1]), []).append(str(c))
        assert dict(net.form(vh["z"][str(c)])) == {0: 128}
    ok &= dict(net.form(vh["beta"])) == {ids[f"is{f}"]: 1 for f in ("F0", "F1", "F2", "J")}
    ok &= sorted(sum(where.values(), []), key=int) == [str(c) for c in range(2, len(vh["out"]) + 2)]
    for i in range(32):
        read = {k for c in where[i] for k, _ in net.form(vh["v"][c][0]) if net.kind[k] not in ("token", "one")}
        for t0, p0 in itertools.product(("F0", "F1", "F2", "J"), pats):
            before = {"F0": [k for k in KINDS if k != "V"], "F1": ["V"], "F2": ["V"], "J": [k for k in KINDS if k != "V"]}[t0]
            for t1, p1 in itertools.product(before, pats):
                for t2, p2 in itertools.product(["V"] if t0 == "F2" else KINDS, pats):
                    for link in ((0, 1) if t0 == "J" else (0,)):
                        toks = [(t0, p0), (t1, p1), (t2, p2), (None, None)]
                        got = [chan_value(vh["v"][c], toks, {name[k]: link for k in read}) for c in where[i]]
                        n += 1
                        want = {"F0": p0(0), "F1": p1(0) if i < 15 else p0(0), "F2": p2(0) if i < 15 else p1(0) if i < 30 else p0(0),
                                "J": link if read else 0}[t0]
                        ok &= sum(got) == 128 * want and all(g in (0, 128) for g in got)
    # which register row: the one-hot of the rd slot at t-1, unless a store or a branch stands there
    for r, (f, taps) in H["k"].items():
        d = dict(net.form(f))
        want = {ids[f"rd={r}"]: 256, 0: -128} | {ids["uop=" + o]: -256 for o in SP.STORES + SP.BRANCH}
        ok &= d == want and taps == ["0", "1", "0", "0"]
    ok &= sorted(map(int, H["k"])) == list(range(1, 32)) == sorted(map(int, H["q"]))
    for r, (f, taps) in H["q"].items():
        ok &= dict(net.form(f)) == {ids[f"{port}={r}"]: 256, 0: -128} and taps == ["1", "0", "0", "0"]
step("registers: F0 | V F1 | V V F2 | J write exactly the value (sign-extended) or the link into row rd of all three copies", "finite", n, ok)
print("   payload bits: channel i reads one payload bit of each token (checked next)")
ok = True
for port in ("rs1", "rs2", "rd"):
    vh, = HEAD[f"regs.{port}"]["value_heads"]
    for c, d, w in vh["out"]:
        i = int(name[d][len(port) + 3:-1])
        f, taps = vh["v"][str(c)]
        for k, _ in net.form(f):
            m = name[k].split(".b")
            if len(m) == 2 and m[0] in WIDTH:
                b = int(m[1])
                lag = [j for j, t in enumerate(taps) if t != "0"]
                want = {"F0": min(i, 14), "F1": min(i - 15, 14), "F2": i - 30,
                        "V": i if i < 15 else i - 15}[m[0]]
                ok &= b == want and (m[0] != "V" or lag == ([0, 1] if (i >= 15 or name[[x for x, _ in net.form(f) if name[x] in ("isF1", "isF2")][0]]
                                                                      == "isF1") else [0, 2]))
            elif len(m) == 2:
                ok &= name[k] == f"link.b{i}"
step("registers: each channel reads the payload bit that belongs to its value bit", "form", 3 * 96, ok)

ok, n = True, 0
for h in range(32):
    for vi, vh in enumerate(HEAD[f"ram{h}"]["value_heads"]):
        ok &= set(map(int, vh["v"])) == set(range(66))
        for c in (0, 1):
            ok &= net.form(vh["v"][str(c)][0]) == ((0, 2**24),)
        for i in range(32):
            fa, ta = vh["v"][str(2 + i)]
            ok &= dict(net.form(fa)) == {ids[f"sd.b{i}"]: 128} and ta == ["0", "1", "0", "0"]
            fb, tb = vh["v"][str(34 + i)]
            lag = 3 - i // 15 if i < 30 else 1
            b = i % 15 if i < 30 else i - 30
            ok &= dict(net.form(fb)) == {ids[f"V.b{b}"]: -128, ids["isSS0"]: 128, ids["isSS1"]: 128, ids["isV"]: 128}
            ok &= [t for t in tb] == [str(int(k == 0) - int(k == lag)) for k in range(4)]
            if h == 0:
                for t0 in ("ST0", "ST1", "SS0", "SS1"):
                    for t1, p in itertools.product(KINDS if t0[:2] == "ST" else ["V"], pats):
                        toks = [(t0, b01(0))] + [(None, None)] * 3
                        toks[lag] = (t1, p)
                        n += 1
                        ok &= chan_value((fb, tb), toks) == (128 * p(0) if t0[:2] == "SS" else 0)
step("RAM data: ST writes the data register (block A) and nothing in block B; V V V SS writes the 15 + 15 + 2 bits of the pieces", "finite",
     n, ok)
g = Aig()
s = Sym(net, g)
c_ = g.vars("C", 32)
isv = g.var("isV")
s.set_lit("isV", isv)
ok = True
for i in range(32):
    s.set_lit(f"x.rd[{i}]", c_[i])
    ok &= g.satisfiable(g.xor(s.lit(f"sd.b{i}"), g.and_(c_[i], isv ^ 1))) is None
step("store data = data register, 0 behind a V token (so an SS token writes nothing into block A)", "solver", 32, ok)

# ---------------------------------------------------------------- program counter, flags, counters
H = HEAD["pc"]
vh, = H["value_heads"]
one = ((0, 128),)
ok = net.form(H["q"]["0"][0]) == net.form(H["k"]["0"][0]) == one and len(H["q"]) == len(H["k"]) == 1
ok &= dict(net.form(vh["beta"])) == {ids["isJ"]: 1, ids["isR"]: 1} and vh["a"] == ""
for i in range(16):
    ok &= dict(net.form(vh["v"][str(2 + i)][0])) == {ids[f"J.b{i}"]: 128, ids[f"R.b{i}"]: 128} and vh["v"][str(2 + i)][1] == ["1", "0", "0", "0"]
ok &= [(c, name[d], w) for c, d, w in vh["out"]] == [(2 + i, f"pc[{2 + i}]", "128") for i in range(16)]
step("anchor: set to the payload of J and R, kept by every other token, always read", "form", 16, ok)
for nm, on, off in (("run", ["isGO"], ["isGO", "isHALT"]), ("arm", ["isTCO"], ["isTCO", "isTCC"])):
    H = HEAD[nm]
    vh, = H["value_heads"]
    ok = net.form(H["q"]["0"][0]) == net.form(H["k"]["0"][0]) == one and dict(net.form(vh["beta"])) == {ids[x]: 1 for x in off}
    ok &= dict(net.form(vh["v"]["2"][0])) == {ids[x]: 128 for x in on} and vh["a"] == ""
    step(f"flag {nm}: 1 from {on[0]} on, 0 from {off[1]} on, kept by every other token", "form", 1, ok)


def counter_rows(H, k, fam, isdigit=False):
    """One token on a counter head whose rows hold k steps: returns (new k or None, the value read)."""
    vh, = H["value_heads"]
    toks = [(fam, b01(0))]
    ev = lambda f: sum(w * feature(name[i], toks[0]) for i, w in net.form(f))
    S = {0: [0.0, 128 * 2.0**-k], 1: [2.0**24, 0.0]}
    a = ev(vh["a"])
    if a == 238:
        S = {0: [0.0, 0.0], 1: [0.0, 0.0]}
    elif a == 110:
        S = {r: [x / 2 for x in v] for r, v in S.items()}
    else:
        assert a == 0
    key = [int(r) for r, (f, t) in H["k"].items() if ev(f) > 0]
    assert len(key) == 1 and vh["beta"] is None
    S[key[0]] = [max(0, ev(vh["v"]["0"][0])), max(0, ev(vh["v"]["2"][0]))]
    assert max(0, ev(vh["v"]["1"][0])) == S[key[0]][0]
    q = [int(r) for r, (f, t) in H["q"].items() if ev(f) > 0]
    ref, dat = sum(S[r][0] for r in q), sum(S[r][1] for r in q)
    out = dat * 8 / ref * max(0, ev(vh["z"]["2"])) * float(vh["out"][0][2]) if ref else 0.0
    if not ref:
        assert dat == 0
    return S, out


FINAL = {"F0", "F1", "F2", "J", "R", "BYTE", "NT", "ST0", "ST1", "SS0", "SS1", "HALT"}
ok, n = True, 0
for nm, reset, keep in (("count", {"J", "R"}, set(FAMS) - FINAL | {"TEXT"}), ("j", FINAL | {"GO"}, {"TEXT"}),
                        ("vcnt", FINAL | {"GO", "QS", "QD"}, {"TEXT"})):
    for fam in FAMS + ["TEXT"]:
        for k in range(0, 100):
            S, out = counter_rows(HEAD[nm], k, fam)
            n += 1
            if fam in reset:
                ok &= S[0] == [0.0, 128.0] and S[1] == [0.0, 0.0] and out == 0.0
            else:
                k2 = k if fam in keep else k + 1
                ok &= S[0] == [0.0, 128 * 2.0**-k2] and S[1] == [2.0**24, 0.0] and out == 2.0**-k2
step("counters: n (instructions since J or R), j (tokens of the record), v (tokens since QS, QD or the record's start) step exactly as named, "
     "for every token and every count below 100", "finite", n, ok)
ok, n = True, 0
for nm, top, src, reset in (("n", 63, "count[2]", {"J", "R"}), ("j", 66, "j[2]", FINAL | {"GO"}), ("v", 3, "vcnt[2]", FINAL | {"GO", "QS", "QD"})):
    for fam in FAMS + ["TEXT"]:
        for k in range(100):
            x_ = 0.0 if fam in reset else 2.0**-k
            for m in range(top):
                t = 0.0
                for co, fa, fb, *_ in net.defs[ids[f"{nm}>{m}"]]:
                    val = lambda f: sum(w * (x_ if name[i] == src else feature(name[i], (fam, b01(0)))) for i, w in f)
                    from fractions import Fraction as Fr
                    val = lambda f: sum(Fr(w) * (Fr(x_) if name[i] == src else feature(name[i], (fam, b01(0)))) for i, w in f)
                    t += float(Fr(co) * val(fa) * max(val(fb), 0))
                ok &= t == (0 if fam in reset else int(k > m))
                n += 1
step("thermometers n>m (m < 63), j>m (m < 66), v>m (m < 3) are exactly 0 or 1 as named, for every token and every count below 100", "finite", n, ok)

# ---------------------------------------------------------------- the PC word and the link
g = Aig()
s = Sym(net, g)
anc, nn = g.vars("anchor", 16), g.vars("n", 6)
for i in range(16):
    s.set_lit(f"pc[{2 + i}]", anc[i])
mem = [ids[f"n>{m}"] for m in range(63)]
for m in range(63):
    s.set_lit(f"n>{m}", g.ult(g.const(m, 6), nn))
s.val["sum", "n"] = s.bits_int(nn)  # the 63 thermometer bits of n add up to n
s.groups["sets"] = [(mem, "n")]
w = g.add(anc, nn + [0] * 10)
w1 = g.add(anc + [0], nn + [0] * 11, 1)[0]
bad = g.any_([g.xor(s.lit(f"w.b{i}"), w[0][i]) for i in range(16)] + [g.xor(s.lit(f"w+1.b{i}"), w1[i]) for i in range(17)])
step("word index w = (anchor + n) mod 2^16 and link word w + 1 = anchor + n + 1 (17 bits), all 65,536 x 64 pairs", "solver", "22 free bits",
     g.satisfiable(bad) is None, obligations=len(s.oblig))
g.dimacs([bad] + [o for _, o in s.oblig], os.path.splitext(sys.argv[2])[0] + ".pc.cnf")

# ---------------------------------------------------------------- decoder of the 4 bytes
ok, n = True, 0


def one_byte(nm, src, v):
    t = 0.0
    for co, fa, fb, *_ in net.defs[ids[nm]]:
        val = lambda f: sum(float(w) * (1 if i == 0 else v / 256 if name[i] == src else float("nan")) for i, w in f)
        t += float(co) * val(fa) * max(val(fb), 0)
    return t


CUSTOM = {"BMAC": 64, "BMSB": 65, "BLD": 66, "BGET": 67, "BPRD": 68, "BSCAN": 69}
for v in range(256):
    for nm, code in (SP.U | CUSTOM).items():
        ok &= one_byte(f"uop={nm}", "rom.b[0]", v) == int(v % 128 == code)
        n += 1
    ok &= one_byte("rom.S0", "rom.b[0]", v) == v >> 7
    for b, pre in ((1, "rd"), (2, "rs1"), (3, "rs2")):
        for r in range(1, 32):
            ok &= one_byte(f"{pre}={r}", f"rom.b[{b}]", v) == int(v >> 3 == r)
        for k in range(8):
            ok &= one_byte(f"rom.b{b}.b{k}", f"rom.b[{b}]", v) == v >> k & 1
        n += 39
step("decoder: 59 instruction flags, 93 register flags and 25 field bits, for all 256 values of each byte", "finite", n, ok)

# ---------------------------------------------------------------- the quotient digits
ok, n = True, 0
cells = {}
for h in range(4):
    H = HEAD[f"quo{h}"]
    ok &= net.form(H["q"]["0"][0]) == one and dict(net.form(H["k"]["0"][0])) == {ids["isQD"]: 256, 0: -128}
    for x_, vh in enumerate(H["value_heads"]):
        d = 2 * h + x_
        beta = dict(net.form(vh["beta"]))
        ok &= beta == {ids["isQD"]: 1, ids[f"j>{d + 1}"]: 1, ids[f"j>{d + 2}"]: -1, 0: -1} and vh["a"] == ""
        for c, out, w in vh["out"]:
            z = net.form(vh["z"][str(c)])
            (zi, zw), = z
            (vi, vw), = net.form(vh["v"][str(c)][0])
            assert zw == 128 and vw == 128 and w == "128"
            cells.setdefault(int(name[out][4:-1]), []).append((d, int(name[vi].split(".b")[1]), int(name[zi][4:])))
for nd in range(9):
    for i in range(32):
        got = [(d, b) for d, b, k in cells.get(i, []) if k == nd]
        want = [(nd - 1 - i // 4, i % 4)] if i // 4 < nd else []
        ok &= got == want
        n += 1
step("quotient rows: with nd digits so far the outputs are the record's digits 0..nd-1, right-aligned, 0 above", "form", n, ok)
ok, n = True, 0
for j in range(67):
    for v in range(4):
        known = {f"j>{m}": int(j > m) for m in range(66)} | {f"v>{m}": int(v > m) for m in range(3)}
        for k in range(1, 9):
            t = 0.0
            for co, fa, fb, *_ in net.defs[ids[f"nd=={k}"]]:
                val = lambda f: sum(float(w) * (1 if i == 0 else known[name[i]]) for i, w in f)
                t += float(co) * val(fa) * max(val(fb), 0)
            ok &= t == int(j - 1 - v == k)
            n += 1
step("number of digits so far nd = j - 1 - v, for all j <= 66, v <= 3", "finite", n, ok)

# ---------------------------------------------------------------- the text buffer
H = HEAD["tbuf"]
known, x = bits_env(EA[2:16], 14)
known.update({ids[z]: 0.0 for z in EAB})
env = Env(1 << 14, known)
q = active(env, H["q"])
addr = x * 4
row = addr >> 4 & 127
inside = (addr >= 0x8000) & (addr < 0x8800) & (row >= 1) & (row <= 80)
ok = bool((q.sum(1) == inside).all() and q[inside, row[inside]].all())
for vi, vh in enumerate(H["value_heads"]):
    z = gates(env, vh)
    for c, d, w in vh["out"]:
        want = ((addr >> 3 & 1) == vi) & ((addr >> 2 & 1) == (c - 2) // 32)
        ok &= bool((z[:, c] * float(w) * 8 / 2**24 == np.where(want, 1 / 128, 0)).all()) and d == ids[f"tmem[{(c - 2) % 32}]"]
    ok &= dict(net.form(vh["beta"])) == {ids["cap.w"]: 1} and dict(net.form(vh["a"])) == {ids["isTCO"]: 238}
step("text buffer: rows 1..80 (0x8010..0x850F) are read bit by bit, every other address below 2^16 reads 0; written only by captured text", "finite",
     "16,384 addresses x 128 rows", ok)
S_ = Sym(net, Aig())
S_.set("is_text", 0), S_.set("isTCO", 0)
S_.set_lit("arm[2]", S_.g.var("arm"))
step("text buffer: a machine token never captures (cap.w = 0)", "solver", 1, S_.value(ids["cap.w"]) == (0, {}))
for p_ in (1, 2):
    for h in range(4):
        for x_, vh in enumerate(HEAD[f"bn{p_}.{h}"]["value_heads"]):
            assert dict(net.form(vh["beta"])) == {ids["isBD"]: 1, ids[f"bn.dd{2 * h + x_}"]: 1, 0: -1}
step("long-number digits: written only at BD tokens, which no instruction of this search produces", "form", 16)
ok = all(x["ok"] for x in log)
json.dump(dict(result="all steps hold" if ok else "FAILED", steps=log), open(sys.argv[2], "w"), indent=1)
print("RESULT:", "all steps hold" if ok else "FAILED")
