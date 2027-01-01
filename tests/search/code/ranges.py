"""Lowest and highest value of every circuit value, over every position of every run of RV32I + M + Zba (with ECALL, EBREAK, FENCE, illegal
words, faults and refreshes), for any registers, memories and program.

usage: ranges.py NAMED_DIR OUT.tsv [OBSERVED.txt ...]     (OBSERVED: lowest and highest value seen by run_exact with RANGES=file)

How a range is proved
  token    the embedding rows (check_named.py compares them with the file)
  head     tables.py: a bit of a row, a byte / 256, or a counter 2^-k
  bit      sym.py: the exact sum of the node's units is 0 or 1 for all inputs (solver), or one literal by construction
  number   muldiv.py: the range of the integer sum that the node reads, all its values tabulated
  sum      the exact form's constant plus its negative / positive coefficients
Values inside the multiplier, the divider and the digit file are given to later nodes as free numbers of their full range, so the ranges
hold whatever these parts compute (also for instructions that do not use them).
"""
import os
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import logic  # noqa: E402
import spec as SP  # noqa: E402
from sym import Named, Sym  # noqa: E402

net = Named(sys.argv[1])
ids, name = net.id, net.name
sys.setrecursionlimit(20000)
R, HOW = {}, {}


def note(i, lo, hi, how):
    a = R.get(i)
    R[i] = (lo, hi) if a is None else (min(a[0], lo), max(a[1], hi))
    HOW.setdefault(i, how)


# ---------------------------------------------------------------- the numbers inside multiplier and divider (steps 1-5, 8-12 of muldiv.py)
num_range = {}
nlo = lambda k: sum(1 for i in range(8) if 0 <= k - i < 8)
for i in range(8):
    for j in range(8):
        num_range[f"mul.p{i}{j}"] = (0, 225)
        num_range[f"mul.hi{i}{j}"] = (0, 14)
OFF_REM = [16, 47, 77, 107, 137, 167, 197, 227]
OFF_CMP = [16, 47, 77, 107, 137, 167, 197, 227, 225, 193]
for k in range(16):
    top = 15 * nlo(k) + 14 * nlo(k - 1) if k else 15
    if k < 8:
        num_range[f"mul.ca{k}"] = num_range[f"mul.cb{k}"] = (0, 15)
        num_range[f"mul.remp.c{k}"] = (0, (top + 15) // 16)
        num_range[f"mul.remm.c{k}"] = ((OFF_REM[k] - top) // 16, (OFF_REM[k] + 15) // 16)
    num_range[f"mul.mul.c{k}"] = (0, (top + (30 if k >= 8 else 0) + (2 if k == 8 else 0)) // 16)
num_range["mul.plus1"] = (0, 2)
for a in range(7):
    for b in range(8):
        num_range[f"div.p{a}{b}"] = (0, 240 if b == 0 else 225)
        num_range[f"div.hi{a}{b}"] = (0, 15 if b == 0 else 14)
for m in range(1, 16):
    for b in range(8):
        if f"div.mh{m}.{b}" in ids:
            num_range[f"div.mh{m}.{b}"] = (0, m * (16 if b == 0 else 15) // 16)
    for i in range(10):
        pos = (15 if i < 8 else 0) + (i == 0)
        neg = sum(15 for a in range(7) for b in range(8) if a + b + 1 == i) + sum(15 if b == 0 else 14 for a in range(7) for b in range(8) if a + b + 2 == i)
        neg += (15 if i < 8 else 0) + ((15 if i == 1 else 14) if 1 <= i <= 8 else 0)
        num_range[f"div.c{m}.{i}"] = ((OFF_CMP[i] - neg) // 16, (OFF_CMP[i] + pos) // 16)
num_range["bn.prod"] = (0, 135)  # digit (4 bits, 0..15) times a multiplier of at most 9: 256 x 10 cases below
gates = [n for n in name if n.startswith(("mul.g", "mul.prop", "mul.d", "mul.cout", "div.g", "div.pp", "div.u0", "div.u1"))]
for nm, (lo, hi) in num_range.items():
    note(ids[nm], lo, hi, "number")
for nm in gates:
    note(ids[nm], 0, 1, "number")  # steps 5 and 11 tabulate them for every digit + carry: 0 or 1

# the product of the digit file: all digit values and all multipliers
for d in range(16):
    for m in range(10):
        t = 0
        known = {f"bn.s{b}": d >> b & 1 for b in range(4)} | {f"bn.m{b}": m >> b & 1 for b in range(4)}
        for co, fa, fb, *_ in net.defs[ids["bn.prod"]]:
            v = lambda f: sum(Fraction(w) * (1 if i == 0 else known[name[i]]) for i, w in f)
            t += co * v(fa) * max(v(fb), 0)
        assert t == d * m
# mul.cout: the same carry chain as the last result bits, one more position
from aig import Aig  # noqa: E402

g = Aig()
s = Sym(net, g)
for k in range(16):
    t = g.vars(f"t{k}", 5)
    s.assume.append(g.all_(t) ^ 1)
    s.set_lit(f"mul.g{k}", t[4])
    s.set_lit(f"mul.prop{k}", g.all_(t[:4] + [t[4] ^ 1]))
c, d = s.value(ids["mul.cout"])
assert len(d) == 1 and (c, *d.values()) in ((0, 1), (1, -1)), "mul.cout"

free = {}  # one free number per inner value: bits whose weights add up to exactly the highest value


def number(g, nm, lo, hi):
    ws, k = [], 1
    while sum(ws) + k <= hi - lo:
        ws.append(k)
        k *= 2
    if sum(ws) < hi - lo:
        ws.append(hi - lo - sum(ws))
    d = {}
    for i, w in enumerate(ws):
        d[g.var(f"{nm}<{i}>")] = w
    return lo, d


ops = [o for o in SP.U if o != "MISA"]
sums = {}
later = [i for i in range(len(name)) if i in net.defs]
for op in ops:
    sc = logic.Scene(net, op)
    g = sc.g
    given = {ids[nm]: number(g, nm, *r) for nm, r in num_range.items()}
    given |= {ids[nm]: (0, {g.var(nm): 1}) for nm in gates if ids[nm] not in given}
    first = True
    for j, v, fam, pay, at_max, cases in logic.positions(op, sc):
        s = sc.sources(fam, pay, j, v, at_max)
        # the digit-file results are computed here, not cut
        for nm in ("bn.dig", "bn.car", "bn.d"):
            for b in range(4):
                s.val.pop(ids[f"{nm}{b}"], None)
        for nm in ("bn.lt", "bn.eq", "bn.isdig"):
            s.val.pop(ids[nm], None)
        s.val.update(given)
        # the capture counter shows 0 or 2^-k: its thermometers are bits by tables.py's rule; here 0 (nothing captured)
        s.set("cap[2]", 0)
        for m in range(63):
            if m < 62:
                s.val.setdefault(ids[f"n>{m}"], (0, {g.var(f"n>{m}"): 1}))
        todo = later if first else [i for i in later if i in sc.moving]
        for i in todo:
            nm = name[i]
            if nm in num_range or nm in gates or nm.startswith(("n>", "cap>", "w.b", "w+1.b", "mul.r", "div.qs", "div.neg", "div.k0")):
                continue
            c, d = s.value(i)
            lo, hi = c + sum(w for w in d.values() if w < 0), c + sum(w for w in d.values() if w > 0)
            bit = len(d) <= 1 and {c, c + sum(d.values())} <= {0, 1}
            note(i, lo, hi, "bit" if bit else "sum")
        for i, v_ in s.val.items():
            if i not in sc.moving and i not in sc.shared:
                sc.shared[i] = v_
        for b in range(21):
            c, d = s.final(f"code{b}")
            note(("final", b), c + sum(w for w in d.values() if w < 0), c + sum(w for w in d.values() if w > 0), "sum")
        first = False
    print(op, len(R), flush=True)
for i in range(len(name)):
    nm = name[i]
    if nm.startswith(("n>", "cap>", "w.b", "w+1.b")):
        R[i], HOW[i] = (0, 1), "bit"
    elif nm.startswith(("mul.r", "div.qs", "div.neg", "div.k0")) and "rem" not in nm:
        R[i], HOW[i] = (0, 1), "bit"
    elif net.kind[i] == "one":
        R[i], HOW[i] = (1, 1), "token"
    elif net.kind[i] == "head":
        lo = (0, 1)
        R[i], HOW[i] = lo, "head"
    elif net.kind[i] == "token":
        if nm.startswith("code"):
            R[i], HOW[i] = (-128, 128), "token"
        elif nm == "tau":
            R[i], HOW[i] = (-1, -1), "token"
        elif nm == "mu":
            R[i], HOW[i] = (1, 1), "token"
        elif nm.startswith(("rom.b[", "drom.b[")):
            R[i], HOW[i] = (0, Fraction(255, 256)), "head"
        elif "[" in nm:
            R[i], HOW[i] = (0, 1), "head"
        elif nm in ("is_text", "isTCO", "isTCC", "isBD", "isSC") or nm.startswith(("tb", "BD.b")):
            R[i], HOW[i] = (0, 0), "token"
        else:
            R[i], HOW[i] = (0, 1), "token"
seen = {}
for f in sys.argv[3:]:
    for ln in open(f):
        i, lo, hi = ln.split()
        i, lo, hi = int(i), float(lo), float(hi)
        a = seen.get(i, (lo, hi))
        seen[i] = (min(a[0], lo), max(a[1], hi))
unit = lambda nm: ("1/256" if nm.startswith(("rom.b[", "drom.b[")) else "2^-k" if nm in ("count[2]", "j[2]", "vcnt[2]", "cap[2]") else "1")
rows, wrong, loose = [], [], 0
for i, nm in enumerate(name):
    if i not in R:
        raise SystemExit(f"no range for {nm}")
    lo, hi = R[i]
    ob = seen.get(i)
    if nm.startswith("code"):
        f = R["final", int(nm[4:])]
        rows.append((i, nm, net.kind[i], "-128", "128", "1", "token", f"behind the output units: {f[0]} .. {f[1]}", ob))
        if ob and not (f[0] <= ob[0] and ob[1] <= f[1]):
            wrong.append(nm)
        continue
    note_ = "0 or 2^-k" if unit(nm) == "2^-k" else "1 behind the output units" if nm == "mu" else "0 behind the output units" if nm == "tau" else ""
    if nm == "tau":
        ob = None
    if ob and not (lo <= ob[0] and ob[1] <= hi):
        wrong.append((nm, lo, hi, ob))
    if ob and (lo, hi) != ob:
        loose += 1
    rows.append((i, nm, net.kind[i], str(lo), str(hi), unit(nm), HOW[i], note_, ob))
with open(sys.argv[2], "w") as f:
    f.write("id\tname\tkind\tlowest\thighest\tunit\tproved by\tnote\tlowest seen\thighest seen\n")
    for *a, ob in rows:
        f.write("\t".join(map(str, a)) + ("\t%g\t%g" % ob if ob else "\t\t") + "\n")
from collections import Counter  # noqa: E402

print("values", len(rows), "by", Counter(r[6] for r in rows), "ranges other than 0..1:", sum((r[3], r[4]) not in (("0", "1"),) for r in rows))
print("seen outside the proved range:", wrong if wrong else "none", "; ranges not reached in the runs:", loose)
