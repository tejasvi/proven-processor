"""The four columns in which a counter's old value y is taken away while a new counter mark is written (parts 2 and 4): is the new value the mark, by the
rules of proofs/src/Chip/Arith.lean alone?      usage: removal_cases.py

Terms of the column's row: a/32, -b/32 (the two units of the mark, a - b = 32 * mark, from mark_gates) and -y. The row rule gives the exact sum if all terms
are multiples of one step and add up to at most 2^24 steps, else a number within (sum of absolute values) / Q of it (Q = 4096 in the rule). Then the
16-bit result d, and the new column rounded(y + d). Rounding is the true one: nearest, ties to even.
"""
from fractions import Fraction as F


def rb(x):
    """bfloat16: nearest, ties to even."""
    if x == 0:
        return F(0)
    s, x = (-1, -x) if x < 0 else (1, x)
    e = 0
    while x >= 2 ** (e + 1):
        e += 1
    while x < F(2) ** e:
        e -= 1
    u = F(2) ** (e - 7)
    q, r = divmod(x, u)
    if r * 2 > u or (r * 2 == u and q % 2):
        q += 1
    return s * q * u


def v2(x):
    return (x.numerator & -x.numerator).bit_length() - x.denominator.bit_length()


def exact(ts):
    ts = [t for t in ts if t]
    return not ts or sum(abs(t) for t in ts) <= 2**24 * F(2) ** min(v2(abs(t)) for t in ts)


def mark_units(m, y, a):
    """The two products of the mark [count > m] with counter value y and up value a (1, or 0 at a reset): rounded gate / 4 / 32."""
    r = []
    for c in (896, 768):
        g = rb(F(c) - 2**m * 1024 * y)
        r.append((g if g >= 128 else F(0)) / 128 * a)
    return r


def judge(m, y_mark, a, y, Q):
    """(new column values that the rule allows, exact sum?, true value of the mark)"""
    p, q = mark_units(m, y_mark, a)
    ts = [p, -q, -y]
    s = sum(ts)
    e = 0 if exact(ts) else sum(abs(t) for t in ts) / Q
    lo, hi = rb(rb(s - e) + y), rb(rb(s + e) + y)
    return lo, hi, exact(ts), p - q


half = lambda k: F(1, 2**k)
CASES = {
    "628: 347 (n > 42) - 302 (2^-n)": [(42, half(n), 1, half(n), f"n = {n}") for n in range(64)] + [(42, F(0), 0, F(0), "behind J, R")],
    "629: 348 (n > 43) - 303 (2^-j)": [(43, half(n), 1, y, f"n = {n}, j = {j}") for n in range(64) for j, y in [(0, F(0))] + [(j, half(j)) for j in range(1, 12)]],
    "630: 349 (n > 44) - 304 (2^-v)": [(44, half(n), 1, y, f"n = {n}, v = {v}") for n in range(64) for v, y in [(0, F(0))] + [(v, half(v)) for v in range(1, 10)]],
    "720: 519 (k > 78) - 440 (2^-k)": [(78, half(k), 1, half(k), f"k = {k}") for k in range(81)] + [(78, F(0), 1, F(0), "never set")],
}
for col, cs in CASES.items():
    for Q in (4096, 8192, 65536):
        bad, ties = [], []
        for m, ym, a, y, what in cs:
            lo, hi, ex, mark = judge(m, ym, a, y, Q)
            if not lo == hi == mark:
                bad.append((what, f"allowed {float(lo):.10g} .. {float(hi):.10g}, mark {mark}, exact sum {ex}"))
            s = mark - y
            if ex and rb(s) != s:
                ties.append(what)
        print(col, "| row rule 1 /", Q, "| cases", len(cs), "| not settled by the rule:", len(bad), bad[:1], bad[-1:] if len(bad) > 1 else "")
    print("    exact sums that are not short (rounding needed):", len(ties), sorted({t.split(", ")[-1] for t in ties}))
print("rounding: 511/512 ->", rb(F(511, 512)), "  513/512 ->", rb(F(513, 512)), "  1023/1024 ->", rb(F(1023, 1024)))
