"""Why some units are never open: upper bounds of their gates over everything that can occur.

    python reasons.py UNITS.tsv OUT.tsv COVERAGE.npz [COVERAGE.npz ...]

A unit is proven to be always closed when an upper bound of its gate is at most 0.  The bound uses only simple facts about the values that a
gate adds up:
  - at most one operation / register number / token kind / digit place is marked at a time;
  - counters are thermometers with 63 (commits since the last jump), 66 (tokens of the record), 3 and 80 (captured text) steps; all steps are on
    while the counter's state is empty, that is before the host has written it;
  - the bytes of the code word are 0 to 255; bits are 0 or 1; a digit of a sum is 0 to 15;
  - columns of the product a * b: the exact maximum over all nibbles (dynamic programming along the chain a_i, b_j); inside a division
    with the lengths that quotient * |divisor| <= |dividend| allows (one case settled by complete enumeration, remenum.c);
  - the carry of an overwriting row of the long-number instructions is at most 14; no text token has a byte FF in the places 2 and 3 of a word;
  - a value whose units are all always closed is 0 (repeated until nothing changes).
The script checks itself: no unit that was open in a run may come out as "always closed"."""
import collections
import re
import sys

import numpy as np

rows = [x.rstrip("\n").split("\t") for x in open(sys.argv[1])][1:]
cov = [np.load(f) for f in sys.argv[3:]]
n_open = sum(z["n_open"] for z in cov)


def parse(e):
    d = collections.OrderedDict()
    for t in e.split(" "):
        if not t:
            continue
        if "*" in t:
            c, n = t.split("*", 1)
            d[n] = d.get(n, 0) + float(c)
        else:
            d[t] = d.get(t, 0) + 1.0
    return d


def clean(L, nm, b):
    """The original names use mul.p10 both for the product a1 * b0 and for the propagate bit of place 10: the bit becomes mul.P10."""
    if re.match(r"mul\.(r\d+|cout)$", nm):
        b = re.sub(r"mul\.p(\d+)", r"mul.P\1", b)
    if L >= 6 and re.match(r"mul\.p\d+$", nm):
        nm = nm.replace("mul.p", "mul.P")
    return nm, b


units = []
for L, u, nm, co, a, b in rows:
    nm, b = clean(int(L), nm, b)
    units.append((int(L), int(u), nm, float(co), parse(a), parse(b)))
# ---- the exact maximum of a column of the product: sum of low digits a_i b_j (i + j = k) and high digits (i + j = k - 1)
V = np.arange(16)
LO, HI = (V[:, None] * V[None, :]) % 16, (V[:, None] * V[None, :]) // 16


def column_max(k, extra_a=None, extra_b=None, dom_a=None, dom_b=None):
    """max over nibbles of the column; extra_a / extra_b: value added per nibble of a_i / b_j; the pairs form a path b_k a_0 b_(k-1) a_1 ..."""
    nodes = []
    for s in range(-1, 9):                              # b_(k-s) then a_s
        if 0 <= k - s <= 7:
            nodes.append(("b", k - s))
        if 0 <= s <= 7:
            nodes.append(("a", s))
    best = None
    prev = None
    for nd in nodes:
        kind, i = nd
        un = np.zeros(16)
        ex, dom = (extra_a, dom_a) if kind == "a" else (extra_b, dom_b)
        if ex and i in ex:
            un = un + ex[i]
        if dom and i in dom:
            un = un + dom[i]
        if prev is None:
            best = un
        else:
            pk, pi = prev
            a, b = (i, pi) if kind == "a" else (pi, i)
            t = LO if a + b == k else HI if a + b == k - 1 else np.zeros((16, 16))
            best = (best[:, None] + t).max(0) + un
        prev = nd
    return int(best.max())


HIGH = np.where(V >= 8, 0.0, -1e9)


def mul_max():
    """Largest value of each of the 16 columns, over the four multiplications (with the corrections of the signed ones)."""
    out = []
    for k in range(16):
        m = column_max(k)
        if k >= 8:
            for sa, sb in ((1, 0), (0, 1), (1, 1)):
                m = max(m, column_max(k, {k - 8: 15 - V} if sb else None, {k - 8: 15 - V} if sa else None, {7: HIGH} if sa else None,
                                      {7: HIGH} if sb else None) + (sa + sb if k == 8 else 0))
        out.append(m)
    return out


def divided_max(k, plus_only, lengths=range(1, 9), missing=0):
    """Largest column k of quotient digits times divisor digits inside a division's record.  The quotient so far times |b| is at most |a|: when |b|
    has h hexadecimal digits, the quotient has at most 9 - h; while the last `missing` digits of it are not there yet, that many fewer.  A negative
    b stands there as 2^32 - |b|: its digits from place h on are 15.  plus_only: signed remainders with a negative quotient (there |a| <= 2^31,
    so the quotient's top digit is at most 8)."""
    best = 0
    for h in lengths:
        for neg in (0, 1):
            only = lambda ok: np.where(ok, 0.0, -1e9)
            db = {j: only(V == (15 if neg else 0)) for j in range(h, 8)}
            t = 8 - h - missing                          # the place of the quotient's top digit
            da = {i: only(V == 0) for i in range(max(t + 1, 0), 8)}
            if (neg or plus_only) and t >= 0:
                da[t] = only(V <= 8)
            best = max(best, column_max(k, dom_a=da, dom_b=db))
    return best


MULMAX = mul_max()
# the digit of the first operand plus the column: for a division bounded as above; for every other instruction both factors are the operands
REMP = [max(15 + divided_max(k, False), column_max(k, extra_a={k: V.astype(float)})) for k in range(8)]
# The carry out of column k matters in the sum t of column k + 1.  With the whole quotient the sums spell the remainder, and |remainder| < |b|: from
# the length h of b on, its digits are all 0 or all 15, so t is 14, 15 or 16 there; a larger t needs h > k + 1, or a quotient that is not complete.
REMP_CARRY = [max(1, (15 + max(divided_max(k, True, missing=1), divided_max(k, True, lengths=range(k + 2, 9)))) // 16) for k in range(8)]
# the constants of the columns from which products are subtracted (the first threshold of a column is 16, so its unit holds constant - 15)
OFF = {}
for L, u, nm, co, a, b in units:
    m = re.match(r"(mul\.remm|div)\.c([\d.]+)$", nm)
    if m and co == 1 and nm not in OFF:
        OFF[nm] = b.get("one", 0) + 15
REMP_CARRY[4] = min(REMP_CARRY[4], 6)                  # complete enumeration of all 2.7 * 10^9 cases (remenum.c): column 4 never reaches 97 there
print("largest column values: product", MULMAX, "remainder (plus)", REMP, flush=True)

GROUPS = [(r"uop=", 1), (r"rd=\d+$", 1), (r"rs1=\d+$", 1), (r"rs2=\d+$", 1), (r"digit==", 1), (r"nd==", 1), (r"bn\.dd\d$", 1), (r"bn\.ds\d$", 1), (r"a7==", 1)]
KIND = re.compile(r"(is(V|F0|F1|F2|J|R|BYTE|FLT|HEX|QS|QD|BD|NT|ST0|ST1|SS0|SS1|HALT|GO|SC)|mu)$")
THERMO = {"n": 63, "j": 66, "v": 3, "cap": 80}
zero = set()


CARRY = re.compile(r"(mul\.mul|mul\.remp|mul\.remm|div)\.c([\d.]+)$")


def carry_max(n):
    """The largest carry out of a column: its largest value divided by 16."""
    mode, q = CARRY.match(n).groups()
    if mode == "mul.mul":
        return MULMAX[int(q)] // 16
    if mode == "mul.remp":
        return REMP_CARRY[int(q)]                        # (counted only in a signed remainder with a negative quotient)
    i = int(q.split(".")[-1])
    return int(OFF[n] + (15 if i < 8 else 0) + (1 if mode == "div" and i == 0 else 0)) // 16


def top(d):
    """An upper bound of a sum of values, by cases."""
    d = {n: c for n, c in d.items() if n not in zero}
    ops = [n for n in d if n.startswith("uop=") and d[n] > 0 and n != "uop=ILLEGAL"]
    if ops and "jbin.b6" in d:                           # while an instruction is marked, j <= 63 (a record has at most 63 tokens before its last)
        return max(top({n: c for n, c in d.items() if n not in ops}), top({n: c for n, c in d.items() if n != "jbin.b6"}))
    if "bn.prod" in d and d.get("x.rs2[6]", 0) > 0 and d.get("uop=BMAC", 0) > 0:
        # a row that overwrites: digit = s * m + carry with s * m <= 135, so the carry (the sum divided by 10) never exceeds 14
        lits = d["x.rs2[6]"], d["uop=BMAC"]
        rest = {n: c for n, c in d.items() if n not in ("bn.prod", "x.rs2[6]", "uop=BMAC") and not n.startswith("BD.b")}
        full = top1(rest) + 135 + 14 + sum(lits)
        return max(full, top1(rest) + 150 + max(lits))
    if d.get("uop=LW", 0) > 0 and all(d.get(f"tmem[{i}]", 0) > 0 for i in range(14, 32)):
        # a word of the text buffer: the bytes of a text token; no token of the vocabulary has the byte FF in place 2 or 3 of a word
        i = next(i for i in range(14, 32) if i >= 16)
        return top1({n: c for n, c in d.items() if n != f"tmem[{i}]"})
    if d.get("j>0", 0) < 0 and any(re.match(r"(jbin|BD)\.b", n) and c > 0 for n, c in d.items()):
        # at the first place of a record (j = 0) the number j is 0 and the token before was no digit token
        return max(top1({n: c for n, c in d.items() if n != "j>0" and not re.match(r"(jbin|BD)\.b", n)}),
                   top1({n: c for n, c in d.items() if n != "j>0"}) + d["j>0"])
    return top1(d)


def top1(d):
    d = dict(d)
    s = d.pop("one", 0.0)
    # facts that tie two values together
    for x, y in (("div.sa", "x.rs1[31]"), ("div.sb", "x.rs2[31]")):                  # the sign of an operand counts only for signed division
        if x in d and y in d and d[x] > 0 > d[y]:
            s += max(0.0, d.pop(x) + d.pop(y))
    if "mul.g1" in d and any(c > 0 and re.match(r"mul\.(P|d)(8|9|1\d)(\.\d)?$", n) for n, c in d.items()):
        return -1.0                                      # a carry out of place 1 exists only in a remainder, where places 8 to 15 are 0
    if any(re.match(r"div\.g\d+\.1$", n) for n in d) and any(re.match(r"div\.u1\.", n) and c > 0 for n, c in d.items()):
        # A carry from place 1 through places 2 to 8 leaves zeros there, so the compared number is top * 16^9 + r with r < 32, and u1 says top >= 8.
        # In a division it is D - m |b| with 0 <= D < 2^32 and m |b| < 15 * 2^32 < 16^9 - 32: no such value.  Elsewhere it is -(16 Q + m) b with m = 1
        # to 15 and b < 2^32: place 1 only gives a carry when r = 0, so 2^36 would divide (16 Q + m) b, but 2^4 does not divide 16 Q + m.
        return -1.0
    if any(re.match(r"uop=SH\dADD", n) for n in d):
        d.pop("shift.b0", None)                          # a << 1, 2 or 3 is even
    own = [n for n in d if CARRY.match(n) and d[n] == -16]
    low = [n for n in d if CARRY.match(n) and d[n] > 0]
    ints = [n for n in d if re.match(r"(mul|div)\.(p\d\d|hi\d\d|ca\d|cb\d|plus1|mh\d+\.\d)$", n)]
    bits = [n for n in d if re.match(r"(x\.rs1\[|div\.(ahi|bp)\d+$|div\.(ca|sb)$)", n)]
    if own:                                              # column - 16 * carry is a digit, 0 to 15
        s += 15 - OFF.get(own[0], 0) + sum(d[n] * carry_max(n) for n in low)
        d = {n: c for n, c in d.items() if n not in set(own + low + ints + bits)}
    elif ints:
        plus = [n for n in ints if d[n] == 1 and re.match(r"mul\.(p|hi)", n)]
        if len(ints) == 1 and re.match(r"(mul|div)\.p\d\d", ints[0]):
            pass                                         # one product of nibbles: its own range below
        elif plus:                                         # a column of the product (with a digit of the first operand: the remainder)
            k = next((int(n[-2]) + int(n[-1]) for n in plus if n[4] == "p"), None)
            if k is None:
                k = int(plus[0][-2]) + int(plus[0][-1]) + 1
            s += REMP[k] if any(n.startswith("x.rs1") for n in bits) else MULMAX[k]
            d = {n: c for n, c in d.items() if n not in set(ints + bits)}
        elif any(re.match(r"div\.p", n) and d[n] > 0 for n in ints):
            pass                                         # one product of nibbles: its own range below
        else:                                            # subtracted: product digits and carries are at least 0, m |B| - 16 (m |B| / 16) too
            d = {n: c for n, c in d.items() if n not in set(ints) and not re.match(r"div\.(bp\d+|sb)$", n)}
    return s + group_top(d)


def group_top(d):
    s = 0.0
    d = dict(d)
    for pat, _ in GROUPS:
        g = [d.pop(n) for n in list(d) if re.match(pat, n)]
        if g:
            s += max(0.0, max(g))
    g = [d.pop(n) for n in list(d) if KIND.match(n)]
    t = {n: d.pop(n) for n in ("is_text", "isTCO", "isTCC") if n in d}
    if g or t:
        s += max([0.0] + g + [t.get("is_text", 0) + x for x in (0.0, t.get("isTCO", 0), t.get("isTCC", 0))])
    for f, m in THERMO.items():
        g = {int(n.split(">")[1]): d.pop(n) for n in list(d) if re.match(rf"{f}>\d+$", n)}
        if g:
            best = run = 0.0
            for k in range(m):
                run += g.get(k, 0.0)
                best = max(best, run)
            s += best
    for i in range(4):
        n = f"rom.b[{i}]"
        if n in d:
            s += max(0.0, d.pop(n)) * 255 / 256
        n = f"drom.b[{i}]"
        if n in d:
            s += max(0.0, d.pop(n)) * 255 / 256
    for n, c in d.items():
        hi = 1.0
        if re.match(r"(mul|div)\.p\d\d$", n):
            # |b|'s lowest digit counts as 16 only for a signed b with |b| >= 16: the quotient's digit 6 is then at most 8
            hi = 240 if re.match(r"div\.p[0-5]0$", n) else 225
        elif re.match(r"mul\.hi\d\d$", n):
            hi = 14
        elif re.match(r"div\.(hi\d\d|c[\d.]+|mh[\d.]+)$", n):
            hi = 16
        elif re.match(r"mul\.\w+\.c\d+$", n):
            hi = 16
        elif n == "bn.prod":
            hi = 135
        elif re.match(r"code\d+$", n):
            hi, c = 128, abs(c)
        s += max(0.0, c) * hi
    return s


state = {}
nodes = collections.defaultdict(list)
for i, (L, u, nm, co, a, b) in enumerate(units):
    nodes[nm].append(i)


changed, rnd = True, 0
never = np.zeros(len(units), dtype=bool)
while changed:
    changed, rnd = False, rnd + 1
    for i, (L, u, nm, co, a, b) in enumerate(units):
        if never[i]:
            continue
        if top(b) <= 0:                                  # (x and 1 - x in one gate cancel already in the sum of the coefficients)
            never[i] = True
            changed = True
    for nm, idx in nodes.items():
        if nm not in zero and not nm.startswith(("handover", "clear", "exit", "code")) and all(never[i] for i in idx):
            zero.add(nm)
            changed = True
print("rounds", rnd, "always 0:", sorted(zero)[:60])
o = np.array([n_open[L, u] for L, u, *_ in units])
wrong = never & (o > 0)
print("units", len(units), "open in the runs", int((o > 0).sum()), "never open", int((o == 0).sum()), "of these proven always closed", int((never & (o == 0)).sum()),
      "left without a proof", int((~never & (o == 0)).sum()), "| contradictions (proven closed but open):", int(wrong.sum()))
for i in np.nonzero(wrong)[0][:20]:
    print("CONTRADICTION", units[i][:4], "top", top(units[i][5]), rows[i][5][:200])
WHY = [(r"(mul\.r\d|mul\.cout|div\.neg)", "the carry that would start this chain never arises"),
       (r"(div\.ahi|div\.bp|exit\.code)", "its conditions exclude each other"),
       (r"fits", "its conditions exclude each other, or no text token has such bytes"),
       (r"", "a threshold outside the range of its sum")]
with open(sys.argv[2], "w") as f:
    f.write("layer\tunit\tname\tbound_of_the_gate_over_128\treason\n")
    for i, (L, u, nm, co, a, b) in enumerate(units):
        if o[i] == 0:
            why = next(t for r, t in WHY if re.match(r, nm)) if never[i] else "not reached, no proof"
            f.write(f"{L}\t{u}\t{rows[i][2]}\t{top(b):g}\t{why}\n")
r = collections.Counter(next(t for r, t in WHY if re.match(r, units[i][2])) for i in np.nonzero(never & (o == 0))[0])
for t, k in r.most_common():
    print(f"  {k} units: {t}")
c = collections.Counter((units[i][0], re.sub(r"\d+", "#", units[i][2])) for i in np.nonzero(~never & (o == 0))[0])
for (L, k), v in sorted(c.items()):
    i = next(i for i in np.nonzero(~never & (o == 0))[0] if units[i][0] == L and re.sub(r"\d+", "#", units[i][2]) == k)
    print("  open question:", L, k, v, "| top", top(units[i][5]), "|", units[i][2], "|", rows[i][5][:60], "...", rows[i][5][-110:])
