"""The judge of rowcheck.c in Python, for machines without a C compiler.  64-bit floating point is enough here: a product of two 16-bit numbers is exact in it; a sum that is exact by the
rule has at most 24 bits above its lowest product and is exact, too; for the other rows its error is at most 2^-29 of what the rule allows, and the limits are widened by that much."""
import numpy as np


def value(b):
    return (np.asarray(b, dtype=np.uint16).astype(np.uint32) << 16).view(np.float32).astype(np.float64)


def round_f32(x):
    u = np.ascontiguousarray(np.asarray(x, dtype=np.float32)).view(np.uint32)
    a = u & 0x7FFFFFFF
    q, rest = a >> 16, a & 0xFFFF
    q = q + ((rest > 0x8000) | ((rest == 0x8000) & (q & 1 == 1)))
    return (q | (u >> 16 & 0x8000)).astype(np.uint16)


def round_f64(v):
    """the nearest 16-bit number, ties to even, as its exact value"""
    v = np.asarray(v, dtype=np.float64)
    m, e = np.frexp(np.abs(v))                            # |v| = m 2^e, 1/2 <= m < 1
    e = np.maximum(e, -125)                               # below 2^-126 the last place stays 2^-133
    step = np.ldexp(1.0, e - 8)
    r = np.rint(np.abs(v) / step) * step                  # np.rint: ties to even
    return np.where(v < 0, -r, r)


def lowest_place(b):
    """exponent of the lowest bit that is set in a 16-bit number (any number for 0)"""
    b = np.asarray(b, dtype=np.int64)
    x, f = b >> 7 & 0xFF, b & 0x7F
    m = np.where(x > 0, f | 128, f)
    low = m & -m
    return np.where(m > 0, np.round(np.log2(np.maximum(low, 1))).astype(np.int64), 0) + np.maximum(x, 1) - 134


def judge(t, low, nz, o, r, why, first):
    """t: products (n x terms), low: exponents of their lowest bits, nz: which are not 0, o: results"""
    n = nz.sum(1)
    s, a = t.sum(1), np.abs(t).sum(1)
    e = np.where(nz, low, 1 << 20).min(1, initial=1 << 20)
    exact = (n > 0) & (a <= np.ldexp(1.0, np.where(n > 0, e, 0) + 24))
    zero = n == 0
    g = round_f64(s)
    bad1 = np.where(zero, o != 0, exact & ~(o == g))
    d = n * 2.0**-23 * a * (1 + 2.0**-28)
    lo, hi = round_f64(s - d), round_f64(s + d)
    other = ~zero & ~exact
    bad2 = other & ((o < lo) | (o > hi) | np.isnan(o))
    r["rows"] += len(n)
    r["zero"] += int(zero.sum())
    r["exact"] += int(exact.sum())
    r["inexact"] += int(other.sum())
    r["bad_exact"] += int(bad1.sum())
    r["bad_bound"] += int(bad2.sum())
    r["max_nz"] = max(r["max_nz"], int(n.max(initial=0)))
    w = other & (o != g) & np.isfinite(o)
    if w.any():
        ulp = np.where(o[w] == 0, 2.0**-133, np.ldexp(1.0, np.maximum(np.frexp(np.abs(o[w]))[1], -125) - 8))
        r["worst"] = max(r["worst"], float((np.maximum(np.abs(o[w] - s[w]) - ulp / 2, 0) / d[w]).max()))
    bad = bad1 | bad2
    if bad.any() and r["first_bad"] < 0:
        r["first_bad"] = first + int(np.nonzero(bad)[0][0])
    why.append(np.where(bad1, 1, np.where(bad2, 2, 0)).astype(np.uint8))


def start():
    return {"rows": 0, "exact": 0, "inexact": 0, "zero": 0, "bad_exact": 0, "bad_bound": 0, "tiny": 0, "first_bad": -1, "worst": 0.0, "max_nz": 0}


def check_rows(W, x, out, want_rows=False):
    use = np.nonzero(np.asarray(x) & 0x7FFF)[0]
    W = np.asarray(W)
    xv, xl, o = value(x[use]), lowest_place(x[use]), value(out)
    r, why = start(), []
    for a in range(0, len(W), 1024):
        w = W[a:a + 1024][:, use]
        judge(value(w) * xv, lowest_place(w) + xl, (w & 0x7FFF) != 0, o[a:a + 1024], r, why, a)
    return (r, np.concatenate(why)) if want_rows else r


def check_conv(W, X, out):
    r, why = start(), []
    W, X = np.asarray(W), np.asarray(X)
    judge(value(W) * value(X), lowest_place(W) + lowest_place(X), ((W & 0x7FFF) != 0) & ((X & 0x7FFF) != 0), value(out), r, why, 0)
    return r
