"""MUL MULH MULHSU MULHU DIV DIVU REM REMU: the circuit's own cuts, each checked for all values.

usage: muldiv.py NAMED_DIR OUT.json

Kinds of steps
  finite   the units of a value are evaluated for every value of the few nibbles or of the one integer that they read
  form     a linear form read from the file is compared, coefficient by coefficient, with the form that the argument needs
  solver   a statement about all values of some bits, answered by a SAT solver
  (the arithmetic that joins them stands in README.md, section "Multiplication and division")
"""
import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aig import Aig  # noqa: E402
from sym import Named, Sym  # noqa: E402

net = Named(sys.argv[1])
ids, name = net.id, net.name
log = []


def step(what, kind, cases, ok=True, **kw):
    log.append(dict(step=what, kind=kind, cases=cases, ok=bool(ok), **kw))
    print(("ok   " if ok else "FAIL ") + f"[{kind}] {what}: {cases}", flush=True)
    return ok


MULS, DIVS = ("MUL", "MULH", "MULHSU", "MULHU"), ("DIV", "DIVU", "REM", "REMU")
UOPS = [n for n in name if n.startswith("uop=")]


def uop_env(op):
    return {ids[n]: float(n == "uop=" + op) for n in UOPS}


def lin(form, env):
    return sum(float(w) * (env[i] if i else 1.0) for i, w in form)


def node(nm, env):
    """Exact value of a node for arrays of input values (small integers and halves: exact in double)."""
    t = 0.0
    for co, a, b, *_ in net.defs[ids[nm]]:
        t = t + float(co) * lin(a, env) * np.maximum(lin(b, env), 0.0)
    return t


def reads(nm):
    return {i for co, a, b, *_ in net.defs[ids[nm]] for i, _ in a + b if i}


def only_reads(nm, allowed):
    extra = reads(nm) - set(allowed)
    if extra:
        raise SystemExit(f"{nm} reads {[name[i] for i in extra]}")


def nib(prefix, k, post="]"):
    return [ids[f"{prefix}{4 * k + b}{post}"] for b in range(4)]


def put(env, bits, v):
    for b, i in enumerate(bits):
        env[i] = (v >> b & 1).astype(float)


def direction(nm, env=None):
    """All units of the node read one and the same integer S (up to sign): returns S and the function's units (weight, sign, constant).
    Units with a constant a only. With env, the values in env are put in first."""
    S, us = None, []
    for co, a, b, *_ in net.defs[ids[nm]]:
        a0 = sum(w * (1 if i == 0 else env[i]) for i, w in a)
        c = sum(w * (1 if i == 0 else int(env[i])) for i, w in b if i == 0 or (env and i in env))
        d = {i: w for i, w in b if i and not (env and i in env)}
        if not d:
            us.append((co * a0, 0, c))
            continue
        if S is None:
            S = d
        sg = 1 if d == S else -1 if d == {i: -w for i, w in S.items()} else None
        if sg is None:
            raise SystemExit(f"{nm}: units read different sums")
        us.append((co * a0, sg, c))
    k = next(iter(S.values()))
    if min(S.values()) < 0 and max(S.values()) <= 0:  # prefer the sign in which the sum is positive
        S, us = {i: -w for i, w in S.items()}, [(w, -s, c) for w, s, c in us]
    del k
    return S, us


def fun(us, s):
    return sum(w * max(sg * s + c, 0) for w, sg, c in us)


def scale(S, k):
    return {i: k * w for i, w in S.items()}


def addf(*fs):
    t = {}
    for f in fs:
        for i, w in f.items():
            t[i] = t.get(i, 0) + w
    return {i: w for i, w in t.items() if w}


def same(f, g):
    return {i: Fraction(w) for i, w in f.items() if w} == {i: Fraction(w) for i, w in g.items() if w}


A = [ids[f"x.rs1[{i}]"] for i in range(32)]
B = [ids[f"x.rs2[{i}]"] for i in range(32)]
Q = [ids[f"quo[{i}]"] for i in range(32)]
P = {(i, j): ids[f"mul.p{i}{j}"] for i in range(8) for j in range(8)}
HI = {(i, j): ids[f"mul.hi{i}{j}"] for i in range(8) for j in range(8)}
G4 = [np.arange(16)] * 3

# ===================================================================== multiplication
# 1. nibble products, for every kind of instruction
a, q, b = (x.ravel() for x in np.meshgrid(*G4, indexing="ij"))
n = 0
for (i, j), p in P.items():
    only_reads(f"mul.p{i}{j}", nib("x.rs1[", i) + nib("quo[", i) + nib("x.rs2[", j) + [ids["uop=" + o] for o in DIVS])
    for op in ("ADD",) + DIVS:
        env = uop_env(op)
        put(env, nib("x.rs1[", i), a), put(env, nib("quo[", i), q), put(env, nib("x.rs2[", j), b)
        if not np.array_equal(node(f"mul.p{i}{j}", env), (q if op in DIVS else a) * b):
            step(f"product {i}{j}", "finite", n, False)
        n += len(a)
step("p_ij = a_i * b_j (or q_i * b_j for a division), 0 <= p_ij <= 225", "finite", n)
# 2. their two hex digits
n = 0
for (i, j) in P:
    S, us = direction(f"mul.hi{i}{j}")
    ok = same(S, {P[i, j]: 1}) and all(fun(us, s) == s // 16 for s in range(226))
    n += 226
    if not ok:
        step(f"hi {i}{j}", "finite", n, False)
step("hi_ij = p_ij // 16 for 0 <= p_ij <= 225", "finite", n)
# 3. the corrections for signed operands
bits, n = np.array(list(itertools.product((0, 1), repeat=5))), 0
for op in MULS + ("ADD", "REM"):
    for j in range(8):
        for nm, top, nb, on in (("ca", A[31], nib("x.rs2[", j), op in ("MULH", "MULHSU")), ("cb", B[31], nib("x.rs1[", j), op == "MULH")):
            v = f"mul.{nm}{j}"
            only_reads(v, nb + [top] + [ids["uop=MULH"], ids["uop=MULHSU"]])
            for t in (0, 1):
                env = uop_env(op)
                x = np.arange(16)
                put(env, nb, x)
                if top in nb:  # the top bit is one of the nibble's bits
                    keep = (x >> 3) == t
                else:
                    env[top], keep = float(t), np.ones(16, bool)
                want = (15 - x) * t if on else 0 * x
                if not np.array_equal((node(v, env) * np.ones(16))[keep], want[keep]):
                    step(v, "finite", n, False)
                n += 16
    for ta, tb in itertools.product((0, 1), repeat=2):
        env = uop_env(op)
        env[A[31]], env[B[31]] = float(ta), float(tb)
        if node("mul.plus1", env) != ta * (op in ("MULH", "MULHSU")) + tb * (op == "MULH"):
            step("plus1", "finite", n, False)
        n += 1
step("correction digits: a31 * (15 - b_j), b31 * (15 - a_j), plus a31 + b31 (0 when the operand is unsigned)", "finite", n)
# 4. the column sums that the carry units read, their ranges, and the carries
val = lambda pre, k: {i: 1 << b for b, i in enumerate(nib(pre, k))}
low = lambda i, j: {P[i, j]: 1, HI[i, j]: -16}
cols = {}


def carry_step(mode, k, want, lo, hi):
    S, us = direction(f"mul.{mode}.c{k}")
    c0 = 0
    if not same(S, want):
        raise SystemExit(f"column {mode} {k} is not the sum that the argument needs")
    return S, us, lo, hi, c0


n, worst = 0, 0
for k in range(16):
    los, his = [(i, k - i) for i in range(8) if 0 <= k - i < 8], [(i, k - 1 - i) for i in range(8) if 0 <= k - 1 - i < 8]
    s = addf(*[low(*x) for x in los], *[{HI[x]: 1} for x in his])
    top = 15 * len(los) + 14 * len(his)
    if k < 8:
        neg = addf(val("x.rs1[", k), scale(s, -1))
        cols["remp", k] = (addf(val("x.rs1[", k), s), 0, top + 15)
        cols["remm", k] = (neg, -top, 15)
    if k >= 8:
        s = addf(s, {ids[f"mul.ca{k - 8}"]: 1, ids[f"mul.cb{k - 8}"]: 1})
        top += 30
    if k == 8:
        s = addf(s, {ids["mul.plus1"]: 1})
        top += 2
    cols["mul", k] = (s, 0, top)
offs = {}
for (mode, k), (want, lo, hi) in cols.items():
    S, us = direction(f"mul.{mode}.c{k}")
    if same(S, scale(want, -1)):
        S, us = scale(S, -1), [(w, -sg, c) for w, sg, c in us]
    if not same(S, want):
        raise SystemExit(f"column {mode} {k} is not the sum that the argument needs")
    # an offset: the function must be (s + off) // 16 for all s in the range, for one off with s + off >= 0
    cand = [off for off in range(-lo, 256 - hi) if all(fun(us, s) == (s + off) // 16 for s in range(lo, hi + 1))]
    if mode != "remm":
        cand = [o for o in cand if o == 0]
    if not cand:
        step(f"carry {mode} {k}", "finite", hi - lo + 1, False)
    offs[mode, k] = cand
    n += hi - lo + 1
    worst = max(worst, hi)
step(f"carry of every column = floor(column / 16), columns at most {worst}", "finite", n)
# 5. digit + carry, for the three modes: generate, propagate and digit bits
n = 0
fixed_off = {}
for k in range(16):
    for op, sigma, mode in [(o, s, "mul") for o in MULS for s in (0, 1)] + [(o, s, "remp" if s else "remm") for o in ("REM", "REMU")
                                                                             for s in (0, 1)] + [("ADD", 0, None), ("DIV", 1, None)]:
        if mode and mode != "mul" and k >= 8:
            mode_here = None
        else:
            mode_here = mode
        env = uop_env(op)
        env[ids["div.sigma"]] = sigma
        env = {i: int(v) for i, v in env.items()}
        for nm, want in [(f"mul.g{k}", lambda t: t >= 16), (f"mul.prop{k}", lambda t: t == 15)] + [
                (f"mul.d{k}.{b}", lambda t, b=b: t >> b & 1) for b in range(4)]:
            # units by the sum they read
            sums = {}
            for co, fa, fb, *_ in net.defs[ids[nm]]:
                assert fa == ((0, 1),), nm
                c = sum(w * (1 if i == 0 else env[i]) for i, w in fb if i == 0 or i in env)
                d = {i: w for i, w in fb if i and i not in env}
                key = None
                for m in ("mul", "remp", "remm"):
                    if (m, k) not in cols:
                        continue
                    t = addf(cols[m, k][0], {ids[f"mul.{m}.c{k}"]: -16}, {ids[f"mul.{m}.c{k - 1}"]: 1} if k else {})
                    if same(d, t):
                        key = (m, 1)
                    elif same(d, scale(t, -1)):
                        key = (m, -1)
                if key is None:
                    raise SystemExit(f"{nm} reads an unknown sum")
                sums.setdefault(key[0], []).append((co, key[1], c))
            for m, us in sums.items():
                rng = [None]
                if m == "remm":
                    rng = [fixed_off[k]] if k in fixed_off else offs[m, k]
                good = []
                for off in rng:
                    f = [fun([(w, sg, c - sg * (off or 0)) for w, sg, c in us], t) for t in range(31)]  # t = digit + carry, 0..30
                    if f == [int(want(t)) if m == mode_here else 0 for t in range(31)]:
                        good.append(off)
                    n += 31
                if not good:
                    step(f"{nm} for {op}", "finite", n, False)
                    raise SystemExit
                if m == "remm" and m == mode_here:
                    fixed_off[k] = good[0]
            if mode_here and mode_here not in sums:
                raise SystemExit(f"{nm}: mode {mode_here} missing")
step("generate / propagate / digit bits of (digit + carry) in the instruction's mode, all 0 in the other modes", "finite", n)
step(f"offsets of the 8 columns of A - Q B: {[int(fixed_off[k]) for k in range(8)]}, their sum with weights 16^k is 0 mod 2^32", "form", 8,
     sum(int(fixed_off[k]) * 16**k for k in range(8)) % 2**32 == 0)
# 6. the columns with their weights add up to the product
tot = addf(*[scale(cols["mul", k][0], 16**k) for k in range(16)])
want = addf(*[{P[i, j]: 16 ** (i + j)} for i, j in P], *[{ids[f"mul.ca{j}"]: 16 ** (8 + j), ids[f"mul.cb{j}"]: 16 ** (8 + j)} for j in range(8)],
            {ids["mul.plus1"]: 16**8})
step("sum of columns * 16^k = sum p_ij 16^(i+j) + 2^32 * (sum (ca_j + cb_j) 16^j + plus1)", "form", len(tot), same(tot, want))
tot = {i: w % 2**32 for i, w in addf(*[scale(cols["remp", k][0], 16**k) for k in range(8)]).items()}
want = {i: w % 2**32 for i, w in addf(*[val("x.rs1[", k) and scale(val("x.rs1[", k), 16**k) for k in range(8)],
                                     *[{P[i, j]: 16 ** (i + j)} for i, j in P]).items()}
step("remainder columns: A + Q B mod 2^32", "form", len(tot), same({i: w for i, w in tot.items() if w}, {i: w for i, w in want.items() if w}))
tot = {i: w % 2**32 for i, w in addf(*[scale(cols["remm", k][0], 16**k) for k in range(8)]).items()}
want = {i: w % 2**32 for i, w in addf(*[scale(val("x.rs1[", k), 16**k) for k in range(8)],
                                     *[{P[i, j]: -(16 ** (i + j))} for i, j in P]).items()}
step("remainder columns: A - Q B mod 2^32", "form", len(tot), same({i: w for i, w in tot.items() if w}, {i: w for i, w in want.items() if w}))
# 7. the last addition, for all sixteen digit sums 0 .. 30
g = Aig()
s = Sym(net, g)
T = [g.vars(f"t{k}", 5) for k in range(16)]
for k, t in enumerate(T):
    s.assume.append(g.all_(t) ^ 1)  # t <= 30
    s.set_lit(f"mul.g{k}", t[4])
    s.set_lit(f"mul.prop{k}", g.all_(t[:4] + [t[4] ^ 1]))
    for b_ in range(4):
        s.set_lit(f"mul.d{k}.{b_}", t[b_])
r = [s.lit(f"mul.r{i}") for i in range(64)]
want = g.add([x for t in T for x in t[:4]], [0] * 4 + [x for t in T[:15] for x in (t[4], 0, 0, 0)])[0]
bad = g.any_([g.xor(x, y) for x, y in zip(r, want)])
step("the 64 result bits = sum of (digit sums) * 16^k mod 2^64, for all digit sums 0..30; every bit is 0 or 1", "solver", "80 free bits",
     g.satisfiable(bad, *s.assume) is None, obligations=len(s.oblig))
g.dimacs([g.all_([x for x in s.assume] + [g.any_([bad] + [o for _, o in s.oblig])])], os.path.splitext(sys.argv[2])[0] + ".mul_sum.cnf")

# ===================================================================== division
# 8. signs, sizes
g = Aig()
for op in ("DIV", "DIVU", "REM", "REMU", "ADD", "MUL"):
    s = Sym(net, g)
    for i, v in uop_env(op).items():
        s.val[i] = (int(v), {})
    a_, b_, q_ = (g.vars(x, 32) for x in "abq") if op == "DIV" else (a_, b_, q_)
    for i in range(32):
        s.set_lit(f"x.rs1[{i}]", a_[i]), s.set_lit(f"x.rs2[{i}]", b_[i]), s.set_lit(f"quo[{i}]", q_[i])
    sg = op in ("DIV", "REM")
    sa, sb = (a_[31], b_[31]) if sg else (0, 0)
    b0 = g.all_([x ^ 1 for x in b_])
    chk = [g.xor(s.lit("div.sa"), sa), g.xor(s.lit("div.sb"), sb), g.xor(s.lit("div.bz"), b0),
           g.xor(s.lit("div.sigma"), g.and_(g.xor(sa, sb), b0 ^ 1))]
    bp = [s.lit(f"div.bp{i}") for i in range(32)]
    chk += [g.xor(x, g.xor(y, sb)) for x, y in zip(bp, b_)]
    chk += [g.xor(s.lit(f"div.nza{i}"), g.any_(a_[4 * i:])) for i in range(8)]
    chk += [g.xor(s.lit(f"div.nzb{i}"), g.any_(g.xor(y, sb) for y in b_[4 * i:])) for i in range(8)]
    step(f"{op}: signs of a and b, b = 0, sign of the quotient, |b| - 1 or b, sizes of a and |b|", "solver", "64 free bits",
         g.satisfiable(g.any_(chk)) is None, obligations=len(s.oblig))
    # the signed quotient
    sg_ = s.lit("div.sigma")
    neg = g.add([x ^ 1 for x in q_], [0] * 32, 1)[0]
    qs = [s.lit(f"div.qs{i}") for i in range(32)]
    step(f"{op}: signed quotient = Q or -Q mod 2^32", "solver", "96 free bits",
         g.satisfiable(g.any_([g.xor(x, y) for x, y in zip(qs, g.mux(sg_, neg, q_))])) is None)
    # |a| >> 4 s at the position of digit k = 7 - s; nothing when no digit is due
    absa = g.mux(sa, g.add([x ^ 1 for x in a_], [0] * 32, 1)[0], a_)
    ok = True
    for k in list(range(8)) + [None]:
        t = Sym(net, g)
        t.val.update({i: v for i, v in s.val.items() if not name[i].startswith(("div.ahi", "div.ca"))})
        for kk in range(8):
            t.set(f"digit=={kk}", int(kk == k))
        hi = [t.lit(f"div.ahi{i}") for i in range(32)]
        got = g.add(hi + [0], [t.lit("div.ca")] + [0] * 32)[0]
        sh = 4 * (7 - k) if k is not None else 32
        ok = ok and g.satisfiable(g.any_([g.xor(x, y) for x, y in zip(got, absa[sh:] + [0] * (sh + 1))])) is None
    step(f"{op}: the part of |a| that is divided at digit k, for k = 0..7 and none", "solver", "9 x 32 free bits", ok)
# 9. the first digit
n = 0
kv_ids = [ids[f"div.nza{i}"] for i in range(8)] + [ids[f"div.nzb{i}"] for i in range(8)]
for bit in range(4):
    only_reads(f"div.k0.b{bit}", kv_ids + [ids["div.bz"]])
for da in range(9):
    for db in range(9):
        for bz in (0, 1):
            env = {ids[f"div.nza{i}"]: float(i < da) for i in range(8)} | {ids[f"div.nzb{i}"]: float(i < db) for i in range(8)}
            env[ids["div.bz"]] = float(bz)
            got = sum(int(node(f"div.k0.b{bit}", env)) << bit for bit in range(4))
            single = all(node(f"div.k0.b{bit}", env) in (0, 1) for bit in range(4))
            k0 = 0 if bz else min(max(7 - da + db, 0), 8)
            n += 1
            # skipped digits are 0: |a| < 16^da, |b| >= 16^(db-1) (and >= 1), so |a| / |b| < 16^(da - db + 1) <= 16^(8 - k0)
            bound = bz or 16**da <= 16 ** (8 - k0) * (16 ** (db - 1) if db else 1)
            if got != k0 or not single or not bound:
                step("k0", "finite", n, False)
step("k0 = 7 - (hex digits of a) + (hex digits of b, or of |b| - 1), kept in 0..8, 0 for b = 0; the skipped digits are 0", "finite", n)
# 10. products of the digits so far with |b|, their digits, and m |b|
bn = {j: [ids[f"div.bp{4 * j + x}"] for x in range(4)] for j in range(8)}
bm = {j: addf({i: 1 << x for x, i in enumerate(bn[j])}, {ids["div.sb"]: 1} if j == 0 else {}) for j in range(8)}
n = 0
for a1 in range(7):
    for b1 in range(8):
        v = f"div.p{a1}{b1}"
        only_reads(v, [ids[f"quo[{4 * a1 + x}]"] for x in range(4)] + bn[b1] + [ids["div.sb"]])
        x, y, z = (t.ravel() for t in np.meshgrid(np.arange(16), np.arange(16), np.arange(2), indexing="ij"))
        env = {}
        put(env, nib("quo[", a1), x), put(env, bn[b1], y)
        env[ids["div.sb"]] = z.astype(float)
        if not np.array_equal(node(v, env), x * (y + (z if b1 == 0 else 0))):
            step(v, "finite", n, False)
        n += len(x)
        top = 240 if b1 == 0 else 225
        S, us = direction(f"div.hi{a1}{b1}")
        if not (same(S, {ids[v]: 1}) and all(fun(us, s_) == s_ // 16 for s_ in range(top + 1))):
            step(f"div.hi{a1}{b1}", "finite", n, False)
        n += top + 1
step("Q digit * |b| digit and its two hex digits", "finite", n)
n = 0
mh = {}
for m in range(1, 16):
    for b1 in range(8):
        v = f"div.mh{m}.{b1}"
        top = 16 if b1 == 0 else 15
        if v not in ids:  # m |b|_j < 16 always
            assert m * top < 16
            mh[m, b1] = {}
            continue
        mh[m, b1] = {ids[v]: 1}
        S, us = direction(v)
        if not (same(S, bm[b1]) and all(fun(us, s_) == m * s_ // 16 for s_ in range(top + 1))):
            step(v, "finite", n, False)
        n += top + 1
step("high digit of m * (|b| digit), m = 1..15", "finite", n)
# 11. the ten columns of  (|a| >> 4s) - 16 Q |b| - m |b|
n, coff = 0, {}
for i in range(10):
    base = addf({ids[f"div.ahi{4 * i + x}"]: 1 << x for x in range(4)} if i < 8 else {}, {ids["div.ca"]: 1} if i == 0 else {})
    pos, neg = (15 if i < 8 else 0) + (i == 0), 0
    for a1 in range(7):
        for b1 in range(8):
            if a1 + b1 + 1 == i:
                base = addf(base, {ids[f"div.p{a1}{b1}"]: -1, ids[f"div.hi{a1}{b1}"]: 16})
                neg += 15
            if a1 + b1 + 2 == i:
                base = addf(base, {ids[f"div.hi{a1}{b1}"]: -1})
                neg += 15 if b1 == 0 else 14
    for m in range(1, 16):
        e, ng = base, neg
        if i < 8:
            e = addf(e, scale(bm[i], -m), scale(mh[m, i], 16))
            ng += 15
        if 1 <= i <= 8:
            e = addf(e, scale(mh[m, i - 1], -1))
            ng += 15 if i == 1 else 14
        S, us = direction(f"div.c{m}.{i}")
        if same(S, scale(e, -1)):
            S, us = scale(S, -1), [(w, -sg, c) for w, sg, c in us]
        if not same(S, e):
            raise SystemExit(f"div.c{m}.{i} reads another sum")
        cand = {o for o in range(ng, 256 - pos) if all(fun(us, s_) == (s_ + o) // 16 for s_ in range(-ng, pos + 1))}
        coff[i] = coff.get(i, cand) & cand
        coff[i, "e", m] = e
        coff[i, "range"] = (ng, pos)
        n += ng + pos + 1
        if not coff[i]:
            step(f"div.c{m}.{i}", "finite", n, False)
step("carries of the 10 columns of (|a| >> 4s) - 16 Q |b| - m |b| + offset, m = 1..15: floor(column / 16)", "finite", n)
# the generate / propagate units fix the offsets
n = 0
off, smax = {}, {}
for m in range(1, 16):
    for i in range(10):
        ng, pos = coff[i, "range"]
        want_S = addf(coff[i, "e", m], {ids[f"div.c{m}.{i}"]: -16}, {ids[f"div.c{m}.{i - 1}"]: 1} if i else {})
        funs = [(f"div.g{m}.{i}", lambda t: t >= 16), (f"div.pp{m}.{i}", lambda t: t == 15)] if i < 9 else [
            (f"div.u0.{m}", lambda t: t % 16 >= 8), (f"div.u1.{m}", lambda t: (t + 1) % 16 >= 8)]
        for nm, w_ in funs:
            if nm not in ids:
                # no unit at all: the function is 0 on the whole range
                cmax = max((o + coff[i - 1, "range"][1]) // 16 for o in coff[i - 1]) if i else 0
                assert not any(w_(t) for t in range(16 + cmax)), nm
                continue
            S, us = direction(nm)
            if same(S, scale(want_S, -1)):
                S, us = scale(S, -1), [(w, -sg, c) for w, sg, c in us]
            if not same(S, want_S):
                raise SystemExit(f"{nm} reads another sum")
            good = set()
            for o in coff[i]:
                cmax = max((o2 + coff[i - 1, "range"][1]) // 16 for o2 in coff[i - 1]) if i else 0
                if all(fun([(w, sg, c - sg * o) for w, sg, c in us], t) == int(w_(t)) for t in range(16 + cmax)):
                    good.add(o)
                n += 16 + cmax
            if not good:
                step(nm, "finite", n, False)
            coff[i] = good
off = {i: min(coff[i]) for i in range(10)}
smax = {i: 15 + ((off[i - 1] + coff[i - 1, "range"][1]) // 16 if i else 0) for i in range(10)}
step(f"generate / propagate / top bits of the column digits plus carries; offsets {[int(off[i]) for i in range(10)]}", "finite", n,
     all(len(coff[i]) == 1 for i in range(10)))
step("the offsets with weights 16^i are 0 mod 2^40", "form", 10, sum(int(off[i]) * 16**i for i in range(10)) % 2**40 == 0)
ok = True
for m in range(1, 16):
    tot = addf(*[scale(coff[i, "e", m], 16**i) for i in range(10)])
    want = addf({ids[f"div.ahi{x}"]: 1 << x for x in range(32)}, {ids["div.ca"]: 1},
                *[{ids[f"div.p{a1}{b1}"]: -(16 ** (a1 + b1 + 1))} for a1 in range(7) for b1 in range(8)],
                *[scale(bm[j], -m * 16**j) for j in range(8)])
    red = lambda f: {i: int(w) % 2**40 for i, w in f.items() if int(w) % 2**40}
    ok = ok and red(tot) == red(want)
step("columns * 16^i add up to (|a| >> 4s) - 16 Q |b| - m |b| mod 2^40, m = 1..15", "form", 15 * len(want), ok)
# 12. the sign bit
g = Aig()
s = Sym(net, g)
ob, chk = [], []
for m in range(1, 16):
    T = [g.vars(f"s{m}.{i}", 5) for i in range(10)]
    ass = [g.ult(g.const(smax[i], 5), t) ^ 1 for i, t in enumerate(T)]
    s.assume, s.checked = ass, {}
    for i, t in enumerate(T[:9]):
        if f"div.g{m}.{i}" in ids:
            s.set_lit(f"div.g{m}.{i}", t[4])
        s.set_lit(f"div.pp{m}.{i}", g.all_(t[:4] + [t[4] ^ 1]))
    s.set_lit(f"div.u0.{m}", T[9][3])
    s.set_lit(f"div.u1.{m}", g.add(T[9][:4], [0] * 4, 1)[0][3])
    x = g.add([y for t in T for y in t[:4]], [0] * 4 + [y for t in T[:9] for y in (t[4], 0, 0, 0)])[0]
    n0 = len(s.oblig)
    bad = g.xor(s.lit(f"div.neg{m}"), x[39])
    ok = g.satisfiable(bad, *ass) is None
    chk.append(ok)
    ob.append(g.all_(ass + [g.any_([bad] + [o for _, o in s.oblig[n0:]])]))
step("neg_m = bit 39 of the sum, for all digit sums, m = 1..15; every neg_m is 0 or 1", "solver", "15 x 50 free bits", all(chk),
     obligations=len(s.oblig))
g.dimacs(ob, os.path.splitext(sys.argv[2])[0] + ".div_sign.cnf")
# 13. the digit from the signs: q = number of m with neg_m = 0
ok = True
for q0 in range(16):
    for bit in range(4):
        ok = ok and sum((((m >> bit) & 1) - (((m - 1) >> bit) & 1)) * (m <= q0) for m in range(1, 16)) == q0 >> bit & 1
step("bits of q as signed sums of the comparisons (the form used by the output units is checked in logic.py)", "finite", 64, ok)
# 14. the statement about integers that joins them, on the border: |x - y| < 2^39 over the whole range
bmax = 2**32
step("(|a| >> 4s) - 16 Q |b| - m |b| lies in [-15 |b|, 16 |b|) and 16 * 2^32 < 2^39; 15 steps of |b| <= 2^32 are shorter than 2^39", "form", 2,
     16 * bmax < 2**39 and 15 * bmax < 2**39)
ok = all(x["ok"] for x in log)
json.dump(dict(result="all steps hold" if ok else "FAILED", steps=log), open(sys.argv[2], "w"), indent=1)
print("RESULT:", "all steps hold" if ok else "FAILED")
