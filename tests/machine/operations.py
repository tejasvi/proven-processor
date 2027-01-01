"""Single operations and functions: each line of Table 1 but the first and the last two.

Every test is a generator; it yields [line of Table 1, what was tried, cases, wrong results, the first wrong one in words or None].  The right answer is worked out in 64 bits, which hold more than twice the digits of a
32-bit number: an addition, product or division of two 32-bit numbers done in 64 bits and then rounded once to 32 bits is the nearest 32-bit number.  Rounding to 16 bits is checked with whole numbers."""
import numpy as np
import torch
import torch.nn.functional as F

ONE, ROUND, ACT, ROOT, EXP, CONST = ("one addition, product or division", "rounding to 16 bits", "SiLU, sigmoid", "inverse root", "softplus, exponential", "two constants")


def near(v):
    """a 64-bit number to the nearest 32-bit number; done on the processor, whose own rounding is tested by the same lines"""
    return v.cpu().to(torch.float32).to(v.device)


def first_of(bad, *numbers):
    """the numbers at the first place where `bad` holds"""
    i = int(torch.nonzero(bad.reshape(-1))[0])
    return [float(x.reshape(-1)[i]) if isinstance(x, torch.Tensor) else float(x) for x in numbers]


def part(step, of):
    return f"every {of}" if step == 1 else f"one in {step} of all {of}s"


def patterns(lo, hi, dev, step=1, piece=1 << 24, offset=0):
    """the 32-bit numbers with the bit patterns lo + offset, lo + offset + step, ... below hi, in pieces"""
    for u in range(lo + offset, hi, step * piece):
        v = torch.arange(u, min(hi, u + step * piece), step, dtype=torch.int64, device=dev)
        yield torch.where(v >= 1 << 31, v - (1 << 32), v).to(torch.int32).view(torch.float32)


def pattern(x):
    return int(np.array([x], dtype=np.float32).view(np.uint32)[0])


def lengths(x, f, dev):
    """f at the number x in tensors of 1 to 64 numbers, close together and with gaps (a library can use other code for the last few): the different results"""
    got = set()
    for n in range(1, 65):
        got |= set(f(torch.full((1, 1, n), x, dtype=torch.float32, device=dev)).double().reshape(-1).tolist())
        got |= set(f(torch.full((1, n, 3), x, dtype=torch.float32, device=dev)[:, :, 1]).double().reshape(-1).tolist())
    return sorted(got)


# ---- one addition, product or division
def pairs(dev, seed, rounds, planted=False):
    """random pairs of 32-bit numbers, sizes up to 2^60 apart; for the middle cases one number is an odd multiple of half of the last place of the other.  planted: a sum that is cut off instead of rounded, to test the judge"""
    N = 1 << 21
    G = torch.Generator(device=dev).manual_seed(seed)
    r = lambda hi: torch.randint(0, hi, (N,), generator=G, device=dev, dtype=torch.int32)  # noqa: E731
    number = lambda: ((r(2) << 31) | ((97 + r(61)) << 23) | r(1 << 23)).view(torch.float32)  # noqa: E731
    half = torch.tensor([2.0**k for k in range(-60, 20)], dtype=torch.float32, device=dev)
    total = {}
    for _ in range(rounds):
        x, y, c = number(), number(), float(np.float32(2.0 ** float(torch.rand(1, generator=G, device=dev)) * 3))
        m = half[(torch.frexp(x)[1] - 25 + 60).long()] * (1 - 2 * r(2)) * (2 * r(64) + 1)
        for what, got, true in (("product x * y", x * y, x.double() * y.double()), ("sum x + y", x + y, x.double() + y.double()), ("difference x - y", x - y, x.double() - y.double()),
                                ("quotient x / y", x / y, x.double() / y.double()), ("sum in the middle between two numbers, x + y", x + m, x.double() + m.double()),
                                ("sum with a plain number, x + y", x + c, x.double() + c), ("product with a plain number, x * y", x * c, x.double() * c)):
            if planted:
                got = (x.double() + m.double()).to(torch.float32)
                got = torch.where(got.double().abs() > (x.double() + m.double()).abs(), torch.nextafter(got, torch.zeros_like(got)), got)
            bad = got != near(true)
            t = total.setdefault(what, [0, 0, None])
            t[0], t[1] = t[0] + N, t[1] + int(bad.sum())
            if t[2] is None and bad.any():
                u, v, w, z = first_of(bad, x, m if "middle" in what else c if "plain" in what else y, got, near(true))
                t[2] = f"{what} with x = {u!r} and y = {v!r} gives {w!r}; the nearest 32-bit number is {z!r}"
    for what, t in total.items():
        yield ONE, what, *t


def planted(dev):
    return sum(x[3] for x in pairs(dev, 1, 1, planted=True) if "middle" in x[1]) > 1000


def written(dev, seed, full):
    """a row of the state is written as (new - old) + old: for the new numbers 128 and 2^24 both steps can round, and the new number must come out"""
    G = torch.Generator(device=dev).manual_seed(seed)
    for V, lo, hi in ((128.0, -16, 7), (2.0**24, -4, 24)):
        n, bad, first = 0, 0, None
        for e in range(lo, hi):
            m = torch.arange(1 << 23, dtype=torch.int32, device=dev) if full else torch.randint(0, 1 << 23, (1 << 19,), generator=G, device=dev, dtype=torch.int32)
            if e == 5 and V == 128.0:
                m[0] = pattern(32 + 3 / 2**18) & 0x7FFFFF                 # here both steps end in the middle between two 32-bit numbers
            x = (m + ((127 + e) << 23)).view(torch.float32)
            r = (V - x) + x
            b = r != V
            n, bad = n + len(x), bad + int(b.sum())
            if first is None and b.any():
                u, w = first_of(b, x, r)
                first = f"(new - old) + old with old = {u!r} and new = {V:g} gives {w!r}"
        yield ONE, f"written rows, (new - old) + old, new = {V:g}", n, bad, first


def units(p):
    """32-bit numbers, given by their bit patterns, in units of 2^-149, the smallest number of the format; worked out from the bits, so that no conversion can replace a small number by 0"""
    q = p & 0x7FFFFFFF
    e, f = q >> 23, (q & 0x7FFFFF).double()
    v = torch.where(e == 0, f, (f + 2.0**23) * torch.pow(2.0, (e.clamp(1) - 1).double()))
    return torch.where(p < 0, -v, v)


def small(dev, seed, rounds):
    """the choice of the token: below 2^-126 the format goes down in steps of 2^-149, and there, too, a score divided by the temperature and the difference of two divided scores must be the nearest number (in the layers such a
    result only has to be as small).  A library that replaces small results by 0 fails here."""
    G = torch.Generator(device=dev).manual_seed(seed)
    N = 1 << 20
    draw = lambda lo, hi: torch.randint(lo, hi, (N,), generator=G, device=dev, dtype=torch.int32)
    a, b = [0, 0, None], [0, 0, None]
    for d in [60.0, 0.6, 1.0] + [float(2.0 ** (-16 + 21.9 * torch.rand(1, generator=G, device=dev))) for _ in range(rounds)]:
        x = (draw(0, 2) << 31) | (draw(0, 30) << 23) | (draw(0, 128) << 16)                                     # scores are 16-bit numbers; these are the small ones, from 2^-133 to 2^-97
        y = units((x.view(torch.float32) / d).view(torch.int32))
        c, X = float(np.float32(d)), units(x)
        low = (X / c).abs() < 2.0**23
        forms = [(y != torch.round(X * f)) & low for f in (1 / c, float(np.float32(1) / np.float32(d)))]        # the quotient, or the product with the rounded inverse
        bad = min(forms, key=lambda w: int(w.sum()))
        a[0], a[1] = a[0] + int(low.sum()), a[1] + int(bad.sum())
        if a[2] is None and bad.any():
            u, w = first_of(bad, X, y)
            a[2] = f"{u:.0f} x 2^-149 divided by {c!r} gives {w:.0f} x 2^-149"
        u = draw(0, 1 << 25)
        v = (u + draw(-3000, 3000)).clamp(0)
        r, D = units((u.view(torch.float32) - v.view(torch.float32)).view(torch.int32)), units(u) - units(v)
        bad = r != D
        b[0], b[1] = b[0] + N, b[1] + int(bad.sum())
        if b[2] is None and bad.any():
            p, q, w = first_of(bad, units(u), units(v), r)
            b[2] = f"{p:.0f} x 2^-149 minus {q:.0f} x 2^-149 gives {w:.0f} x 2^-149"
    yield ONE, "choice of the token, a score divided by the temperature, results below 2^-126", *a
    yield ONE, "choice of the token, the difference of two scores, results below 2^-126", *b


def plain_division(dev, seed, rounds):
    """division of many numbers by one plain number of the program (the temperature, the number of terms of a mean): the nearest number to the quotient, or to the product with the rounded inverse, the same way for all"""
    G = torch.Generator(device=dev).manual_seed(seed)
    n, bad, first = 0, 0, None
    for d in [3968.0, 128.0, 60.0, 0.6] + [float(2.0 ** (-16 + 21.9 * torch.rand(1, generator=G, device=dev))) for _ in range(rounds)]:
        x = ((torch.randint(0, 2, (1 << 20,), generator=G, device=dev, dtype=torch.int32) << 31) | ((97 + torch.randint(0, 50, (1 << 20,), generator=G, device=dev, dtype=torch.int32)) << 23)
             | torch.randint(0, 1 << 23, (1 << 20,), generator=G, device=dev, dtype=torch.int32)).view(torch.float32)
        y, c = x / d, float(np.float32(d))
        inverse = float(np.float32(1) / np.float32(d))
        one, two = y != near(x.double() / c), y != near(x.double() * inverse)
        n += len(x)
        if one.any() and two.any():
            bad += int(min(one.sum(), two.sum()))
            u, w, p, q = first_of(one & two if (one & two).any() else one, x, y, near(x.double() / c), near(x.double() * inverse))
            first = first or f"x / {d!r} with x = {u!r} gives {w!r}; the nearest number is {p!r}, and {q!r} for a product with the rounded inverse"
    yield ONE, "division of many numbers by one plain number", n, bad, first


# ---- rounding to 16 bits
def rounding(dev, seed, full):
    def judge(x):
        u = x.cpu().numpy().view(np.uint32)
        got = x.to(torch.bfloat16).cpu().contiguous().view(torch.int16).numpy().view(np.uint16)
        q, rest = u >> 16, u & 0xFFFF
        want = (q + ((rest > 0x8000) | ((rest == 0x8000) & (q & 1 == 1)))).astype(np.uint16)
        large = (u & 0x7FFFFFFF) >= 0x00800000                            # below 2^-126 Table 1 only asks for a result as small
        b = (got != want) & large
        k = int(np.argmax(b))
        return int(large.sum()), int(b.sum()), None if not b.any() else f"{float(x[k])!r} becomes {float(x[k].to(torch.bfloat16))!r}, not the nearest 16-bit number"
    parts = [("every number with 8 significant bits, the middles between two of them, and the numbers beside both",
              [torch.from_numpy(np.array([(q << 16) + d for d in (0, 1, 2, 0x7FFE, 0x7FFF, 0x8000, 0x8001, 0x8002, 0xFFFE, 0xFFFF)], dtype=np.uint32).reshape(-1).view(np.int32).copy()).to(dev).view(torch.float32)
               for q in [np.array([v for v in range(65536) if v & 0x7F80 != 0x7F80], dtype=np.uint32)]])]
    step = 1 if full else 37
    parts.append((part(step, "32-bit number") + " from 2^-126 up", (x for a, b in ((0x00800000, 0x7F800000), (0x80800000, 0xFF800000)) for x in patterns(a, b, dev, step, 1 << 22, seed % step))))
    for what, xs in parts:
        n, bad, first = 0, 0, None
        for x in xs:
            a, b, f = judge(x)
            n, bad, first = n + a, bad + b, first or f
        yield ROUND, what, n, bad, first


# ---- SiLU and sigmoid: always every 16-bit number
def activation(dev):
    p = np.arange(65536, dtype=np.uint16)
    p = p[(p & 0x7F80) != 0x7F80]
    y = (p.astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    t = torch.from_numpy(p.view(np.int16).copy()).view(torch.bfloat16).to(dev)
    hi, lo = y >= 128, (y <= -128) | (y == 0)
    for what, f, a, b in (("SiLU, result in 16 bits", F.silu, y, lo), ("SiLU, result in 32 bits", lambda u: F.silu(u.to(torch.float32)), y, lo), ("sigmoid", torch.sigmoid, np.ones(len(y)), y <= -128)):
        n, bad, first = 0, 0, None
        for cut in (len(t), 9216, 33, 9, 1):                              # tensors of several lengths
            idx = np.arange(len(t)) if cut > 33 else np.random.default_rng(cut).choice(len(t), 4096 if cut > 1 else 512, replace=False)
            v = np.concatenate([f(c.contiguous()).double().cpu().numpy() for c in t[torch.from_numpy(idx).to(dev)].split(cut)])
            w = (hi[idx] & (v != a[idx])) | (b[idx] & (v != 0))
            n, bad = n + int(hi[idx].sum() + b[idx].sum()), bad + int(w.sum())
            if first is None and w.any():
                k = int(np.argmax(w))
                first = f"{what} of {y[idx][k]:g} is {v[k]!r}"
        yield ACT, what + ", every 16-bit number from 128 up and from -128 down", n, bad, first


# ---- the inverse root
def inverse_root(dev, seed, full):
    step = 1 if full else 11
    n, bad, first, worst = 0, 0, None, 0.0
    for x in patterns(pattern(2.0**-20), 0x7F800000, dev, step, offset=seed % step):
        r = torch.rsqrt(x)
        e = (r.double() ** 2 * x.double() - 1).abs()
        b = ~((r > 0) & (e <= 2.0**-20))
        worst = max(worst, float(e.max()))
        n, bad = n + len(x), bad + int(b.sum())
        if first is None and b.any():
            u, w = first_of(b, x, r)
            first = f"the inverse root of {u!r} is {w!r}; its square times the number is {w * w * u!r}"
    yield ROOT, part(step, "32-bit number") + f" from 2^-20 up (largest error {worst * 2**20:.2f} of the allowed one)", n, bad, first
    got = lengths(16384.0, torch.rsqrt, dev) + lengths(128.0, lambda t: torch.rsqrt((t * t)[..., :1].sum(dim=-1, keepdim=True) + 1e-6), dev)
    yield ROOT, "1/128 at 16,384, also as 128 x 128 + 10^-6", 256, int(set(got) != {1 / 128}), f"the inverse root of 16384 is {got}" if set(got) != {1 / 128} else None


# ---- softplus and the exponential
def exponential(dev, seed, full):
    zero = torch.zeros(1, device=dev)
    for a, ok, want in ((0.0, lambda v: v == 1, "1"), (110.0, lambda v: abs(v - 0.5) <= 2.0**-23, "1/2"), (238.0, lambda v: v == 0, "0")):
        got = lengths(a, lambda t: (-zero.float().exp() * F.softplus(t - 110.0)).exp(), dev)
        bad = not all(ok(v) for v in got)
        yield EXP, f"the decay exp(-softplus(a - 110)) at a = {a:g}: {want}", 128, int(bad), f"the decay at a = {a:g} is {got}" if bad else None
    step = 1 if full else 23
    n, bad, first = 0, 0, None
    for x in patterns(0x80000000, 0xFF800000, dev, step, offset=seed % step):
        e = torch.exp(x)
        b = ~((e >= 0) & (e <= 1)) | ((x <= -128) & (e != 0))
        n, bad = n + len(x), bad + int(b.sum())
        if first is None and b.any():
            u, w = first_of(b, x, e)
            first = f"the exponential of {u!r} is {w!r}"
    yield EXP, part(step, "32-bit number") + " from 0 down: between 0 and 1, and 0 from -128 down", n, bad, first
    # the same inside the softmax of the library, whose exponential can be another one: one score is the greatest, the others lie below it by every size
    V, n, bad, first = 1 << 20, 0, 0, None
    for x in patterns(0x80000000, 0xFF800000, dev, step, V - 1, seed % step):
        s = torch.cat([torch.zeros(1, device=dev), x])
        p = torch.softmax(s[None], dim=-1)[0]
        top = p[0]
        b = ~((p >= 0) & (p <= top)) | ((s <= -128) & (p != 0))
        n, bad = n + len(s), bad + int(b.sum()) + int(not top > 0)
        if first is None and b.any():
            u, w, z = first_of(b, s, p, top)
            first = f"in the softmax a score that lies {-u!r} below the greatest one gets the probability {w!r}, the greatest gets {z!r}"
        if step > 1 and n > 1 << 27:
            break
    yield EXP, "the same inside the softmax", n, bad, first
    s = torch.cat([torch.zeros(1, device=dev), torch.full((478655,), -128.0, device=dev)])
    p = torch.softmax(s[None], dim=-1)[0]
    bad = int((p[1:] != 0).sum()) + int(p[0] != 1)
    yield EXP, "softmax over 478,656 scores, all but one 128 below the greatest: 1 for it, 0 for the others", len(p), bad, f"the greatest score gets {float(p[0])!r}" if bad else None


# ---- the two constants
def constants(dev, seed, full):
    c = float(np.float32(128**0.5))
    i = float(np.float32(1) / np.float32(c))
    step = 1 if full else 61
    n, one, two, first = 0, 0, 0, None
    for x in patterns(0x00800000, 0x7F000000, dev, step, offset=seed % step):
        y = x / 128**0.5
        ok = y.abs() >= 2.0**-126
        b1, b2 = (y != near(x.double() / c)) & ok, (y != near(x.double() * i)) & ok
        n, one, two = n + int(ok.sum()), one + int(b1.sum()), two + int(b2.sum())
        if first is None and (b1 & b2).any():
            u, w = first_of(b1 & b2, x, y)
            first = f"{u!r} / 128 ** 0.5 gives {w!r}"
    root = c if one == 0 else 1 / i
    off = abs(root**2 / 128 - 1) > 2.0**-22
    yield CONST, "the root of 128 by which the code divides, its square right to one part in 2^22 (" + ("a division" if one == 0 else "a product with the rounded inverse") + ")", n, min(one, two) + int(off), first or (f"the root is {root!r}" if off else None)
    got = lengths(0.0, F.softplus, dev) + lengths(128.0, F.softplus, dev)
    bad = not all(2.0**-126 <= v <= 2.0**127 for v in got)
    yield CONST, "softplus of 0 and of 128 inside the range", 256, int(bad), f"softplus gives {got}" if bad else None
