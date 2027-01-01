"""Exact checks of single operations of PyTorch: every result is computed again in 64 bits or with whole numbers.  For one operation on two 32-bit numbers a 64-bit result rounded to 32 bits is the correctly rounded one
(53 >= 2*24+2 bits).  Sums: some order with some roundings is shown (a witness).  Used by lines32.py and all43.py; this copy, for words32.py, knows numbers below 2^-126."""
from fractions import Fraction
import numpy as np
import torch
from torch.utils._python_dispatch import TorchDispatchMode
now = dict(t=-1, L=-1, i=-1)
B, F = torch.bfloat16, torch.float32
stat, funcs, first, tinies = {}, {}, [], []


def two(k):
    """2^k in 64 bits, made from its bits (torch.ldexp is not exact on a card)"""
    return ((k.long() + 1023) << 52).view(torch.float64)


def r16(x):
    """nearest number with 8 significant bits, ties to even; x in 64 bits"""
    b = x.contiguous().view(torch.int64)
    e = ((b >> 52) & 2047) - 1023                                # 2^e <= |x| < 2^(e+1); x = 0 gives e = -1023, and the quotient below stays 0
    e = torch.where(x == 0, torch.zeros_like(e), e).clamp(min=-126)   # below 2^-126 the format has fewer digits: multiples of 2^-133
    return torch.round(x * two(7 - e)) * two(e - 7)              # the quotient is exact; round: ties to even


def note(line, n, bad, **more):
    s = stat.setdefault(line, dict(numbers=0, wrong=0, lo=np.inf, hi=0.0))
    s["numbers"] += n; s["wrong"] += int(bad)
    for k, v in more.items():
        s[k] = s.get(k, 0) + int(v)
    if int(bad) and len(first) < 20:
        first.append((line, now["t"], now["L"], now["i"]))


def size(line, *xs):
    s = stat.setdefault(line, dict(numbers=0, wrong=0, lo=np.inf, hi=0.0))
    for x in xs:
        a = x.abs()
        nz = a[a > 0]
        if nz.numel():
            s["lo"] = min(s["lo"], float(nz.min())); s["hi"] = max(s["hi"], float(a.max()))


def function(name, x, y):
    """the results of a library function must depend on the input alone; the pairs are kept"""
    u, inv = torch.unique(x.reshape(-1), return_inverse=True)
    yy = y.reshape(-1)
    k = torch.zeros(len(u), dtype=yy.dtype, device=yy.device); k[inv] = yy
    bad = int((k[inv] != yy).sum())
    d = funcs.setdefault(name, {})
    for a, b in zip(u.double().tolist(), k.double().tolist()):
        if d.setdefault(a, b) != b:
            bad += 1
    return bad


mats = {}


def matrix(key, W):
    """the stored numbers of a matrix that are not 0, by row"""
    if key not in mats:
        c, ro = W.nonzero(as_tuple=True)
        mats[key] = (c, ro, W[c, ro].double(), W.shape[1])
    return mats[key]


def lsb(t):
    """exponent of the lowest bit that is 1, for products of two 16-bit numbers"""
    b = t.contiguous().view(torch.int64)
    e = ((b >> 52) & 2047) - 1023
    k = (t.abs() * two(15 - e)).long()                           # 16 bits
    low = ((k & -k).double().view(torch.int64) >> 52) - 1023
    return low + e - 15


def rows(line, t, ro, R, out, one16=True):
    """terms t (exact, 64 bits) of the rows ro; out: results in 16 bits"""
    o = out.reshape(-1).double()
    on = t != 0
    t, ro = t[on], ro[on]
    s = torch.zeros(R, dtype=torch.float64, device=t.device).index_add_(0, ro, t)
    a = torch.zeros_like(s).index_add_(0, ro, t.abs())
    low = torch.full((R,), 10 ** 6, device=t.device).scatter_reduce_(0, ro, lsb(t), "amin")
    n = torch.bincount(ro, minlength=R)
    some = n > 0
    step = two(torch.where(some, low, torch.zeros_like(low)))
    ex24, ex53 = a <= 2.0 ** 24 * step, a <= 2.0 ** 53 * step
    bad = ~some & (o != 0)
    bad |= some & ex24 & (o != r16(s))
    wide = some & ~ex24
    w1 = wide & ex53 & (o == r16(s))
    w2 = wide & ex53 & ~w1 & (o == r16(s.float().double()))
    rest = (wide & ~w1 & ~w2).nonzero().flatten().tolist()
    shown = lost = 0
    for i in rest:                                              # with fractions: the exact sum, then the terms from left to right
        ts = [Fraction(x) for x in t[ro == i].tolist()]
        q = sum(ts)
        v = Fraction(float(o[i]))
        ok = near16(q) == v or near16(Fraction(float(np.float32(float(q))))) == v
        if not ok:
            p = np.float32(0)
            for x in ts:
                p = np.float32(np.float64(p) + np.float64(float(x)))
            ok = near16(Fraction(float(p))) == v
        shown += ok; lost += not ok
    note(line, R, int(bad.sum()) + lost, not_exact_in_24_bits=wide.sum(), of_these_exact_sum=w1.sum(), of_these_rounded_once=w2.sum(), by_fractions=shown)
    stat[line]["most_terms"] = max(stat[line].get("most_terms", 0), int(n.max()) if R else 0)
    if t.numel():
        size(line, t)
        stat[line]["sizes_add_up_to"] = max(stat[line].get("sizes_add_up_to", 0.0), float(a.max()))
        stat[line]["smallest_step"] = min(stat[line].get("smallest_step", np.inf), float(step[some].min()))


def near16(q):
    if q == 0:
        return q
    e = 0
    a = abs(q)
    while a >= 256: a /= 2; e += 1
    while a < 128: a *= 2; e -= 1
    f = a.numerator // a.denominator
    d = a - f
    f += d > Fraction(1, 2) or (d == Fraction(1, 2) and f % 2 == 1)
    return (f if q > 0 else -f) * Fraction(2) ** e


f32 = lambda x: float(np.float32(x))


def sum32(line, x, dim, s, scale=None):
    """s (or, with scale = N, the mean m) is got from the 32-bit terms x along dim"""
    d = x.double()
    n = (x != 0).sum(dim)
    S = d.sum(dim)                                               # at most 2 terms that count: exact up to one rounding in 64 bits, else off by some 2^-50
    once = S.float()
    if scale is None:
        ok = s.reshape(S.shape) == once
        alt = torch.zeros_like(ok)
        m = s.reshape(S.shape)
    else:
        m = s.reshape(S.shape)
        ok = m == (once.double() / scale).float()
        inv = f32(1 / scale)
        alt = ~ok & (m == (once.double() * inv).float())
    left = ~ok & ~alt
    more = open_ = 0
    if bool(left.any()):                                         # another witness: the library's own sum, which must come from some order; here: blocks and left to right
        for idx in left.nonzero().tolist():
            v = d.movedim(dim, -1)[tuple(idx)].cpu().numpy().astype(np.float32)
            target = float(m[tuple(idx)])
            cands = []
            for k in (1, 2, 4, 8, 16, 32, 64, 128, 256):         # k lanes, each from its first term to its last; then the lanes from left to right, or as a tree, far ones first or neighbours first
                if len(v) < k:
                    continue
                lanes = np.add.accumulate(v[: len(v) // k * k].reshape(-1, k), axis=0, dtype=np.float32)[-1]
                p = np.float32(0)
                for z in lanes: p = np.float32(p + z)
                cands.append(float(p))
                a_, b_ = lanes, lanes
                while len(a_) > 1:
                    h = len(a_) // 2
                    a_, b_ = (a_[:h] + a_[h:]).astype(np.float32), (b_[::2] + b_[1::2]).astype(np.float32)
                cands += [float(a_[0]), float(b_[0])]
            cands = [c for p in cands for c in ([p] if scale is None else [f32(p / scale), f32(p * f32(1 / scale))])]
            if target in cands:
                more += 1
            else:                                                # none of my orders: is it at least inside the bound that is proven for every order?
                q = sum(Fraction(float(z)) for z in v)
                a = sum(abs(Fraction(float(z))) for z in v)
                k = 1 if scale is None else scale
                u = Fraction(1, 2 ** 23)
                open_ += abs(Fraction(target) * k - q) <= ((1 + u) ** (int((v != 0).sum()) + 2) - 1) * a
    note(line, m.numel(), int(left.sum()) - more - open_, most_terms_sum=0, rounded_once=ok.sum(), with_rounded_inverse=alt.sum(), other_order=more, order_not_found_but_inside_the_bound=open_)
    stat[line]["most_terms"] = max(stat[line].get("most_terms", 0), int(n.max()))
    size(line, x, m)


eps32 = f32(1e-6)
VIEW = {"view", "reshape", "transpose", "unsqueeze", "squeeze", "slice", "select", "split", "split_with_sizes", "expand", "_unsafe_view", "t", "permute", "detach", "alias", "as_strided", "unbind", "chunk", "_reshape_alias", "contiguous", "clone", "stack",
        "lift_fresh"}


def look(line, n, a, out):
    """one operator: its name, its arguments, its result; `line`: the name under which it is counted"""
    L, i = now["L"], now["i"]
    x = a[0]
    if n == "mm":
        c, ro, w, R = matrix((L, i), a[1])
        f = x[0].double()
        tiny = (f != 0) & (f.abs() < 2.0 ** -126)
        if bool(tiny.any()):                                   # some instructions for 16-bit numbers read such a factor as 0: as if the line before had given 0, which the definition allows below 2^-126
            keep = stat.get(line, None), list(first)
            stat[line] = dict(numbers=0, wrong=0, lo=np.inf, hi=0.0)
            rows(line, w * f[c], ro, R, out)
            as_is = stat[line]["wrong"] == 0
            first[:] = keep[1]
            if keep[0] is None:
                stat.pop(line)
            else:
                stat[line] = keep[0]
            if not as_is:
                f = torch.where(tiny, torch.zeros_like(f), f)
            tinies.append((now["t"], L, i, as_is))
        rows(line, w * f[c], ro, R, out)
    elif n == "convolution":
        w = a[1][:, 0].double()                               # 8192 x 4
        t = w * x[0, :, 1:5].double()
        rows(line, t.reshape(-1), torch.arange(t.shape[0], device=t.device).repeat_interleave(4), t.shape[0], out[0, :, 1])
    elif n in ("mul.Tensor", "add.Tensor", "sub.Tensor", "pow.Tensor_Scalar"):
        p = x.double()
        if n.startswith("pow"):
            q = p * p
        else:
            y = a[1]
            y = y.double() if isinstance(y, torch.Tensor) else (torch.full((), f32(y), dtype=torch.float64, device=x.device))
            q = p * y if n[0] == "m" else p + y if n[0] == "a" else p - y
        e = q.float()                                          # one rounding to 32 bits
        if out.dtype == B:
            e1, e2 = r16(e.double()), r16(q)
            bad = (out.double() != e1) & (out.double() != e2)
            note(line, out.numel(), int(bad.sum()), rounding_to_32_changed_it=(e.double() != q).sum())
        else:
            ok = out == e
            tiny = torch.zeros_like(ok)
            if n.startswith("pow") or "squares" in line:
                tiny = ~ok & (q < 2.0 ** -126) & (out >= 0) & (out.double() <= 2.0 ** -126)
            note(line, out.numel(), int((~ok & ~tiny).sum()), rounded=(out.double() != q).sum(), tiny=tiny.sum())
        size(line, out)
    elif n == "div.Tensor":
        r32 = f32(a[1])
        c = f32(1 / r32)
        p = x.double()
        by_div, by_inv = (p / r32).float(), (p * c).float()
        d_ok, i_ok = bool((out == by_div).all()), bool((out == by_inv).all())
        root = Fraction(r32) if d_ok else 1 / Fraction(c)
        far = abs(root ** 2 / 128 - 1)
        note(line, out.numel(), 0 if (d_ok or i_ok) and far <= Fraction(1, 2 ** 22) else out.numel(), calls=1, fits_one_division=d_ok, fits_the_rounded_inverse=i_ok)
        stat[line]["root^2_/_128_off_times_2^24"] = float(far * 2 ** 24)
    elif n == "_to_copy":
        bad = out.double() != r16(x.double())
        note(line, out.numel(), int(bad.sum()), rounded=(out.double() != x.double()).sum())
        size(line, out)
    elif n == "mean.dim":
        sum32(line, x, -1, out, scale=x.shape[-1])
    elif n == "sum.dim_IntList":
        sum32(line, x, a[1][0], out)
    elif n in ("silu", "sigmoid", "exp", "softplus", "rsqrt"):
        name = {"silu": "silu16" if x.dtype == B else "silu"}.get(n, n)
        note(line, x.numel(), function(name, x, out))


def report():
    """one line for each kind, then the functions of the library at the arguments that occurred"""
    tot = bad = 0
    for k, v in stat.items():
        v = dict(v)
        lo, hi = v.pop("lo"), v.pop("hi")
        v.pop("most_terms_sum", None)
        tot += v["numbers"]; bad += v["wrong"]
        ex = "" if hi == 0 else f"  sizes 2^{np.log2(lo):.1f} .. 2^{np.log2(hi):.1f}"
        for q in ("sizes_add_up_to", "smallest_step"):
            if q in v:
                ex += f"  {q.replace('_', ' ')} 2^{np.log2(v.pop(q)):.1f}"
        print(f"{k:36s} {v.pop('numbers'):>14,} numbers, wrong {v.pop('wrong')}; " + ", ".join(f"{a.replace('_', ' ')} {b:,}" if isinstance(b, int) else f"{a.replace('_', ' ')} {b}" for a, b in v.items() if b) + ex)
    for v in stat.values():                                      # `root` is one number for the whole run: all calls fit the division, or all fit the product with the inverse
        if "calls" in v and v["calls"] not in (v.get("fits_one_division", 0), v.get("fits_the_rounded_inverse", 0)):
            bad += 1; first.append(("NO SINGLE root",))
    print("all", f"{tot:,}", "wrong", bad)
    for k, d in funcs.items():
        if k == "rsqrt":
            w = max(abs(Fraction(b) ** 2 * Fraction(a) - 1) for a, b in d.items())
            print("rsqrt at", len(d), "arguments: |r^2 x - 1| at most", float(w * 2 ** 24), "x 2^-24; smallest argument", min(d), "; at 16384:", d.get(16384.0))
        else:
            print(k, "at", len(d), "arguments:", sorted(d.items())[:6], "..." if len(d) > 6 else "", "; between -128 and 128 without 0:", sum(-128 < a < 128 and a != 0 for a in d))
    if tinies:
        print("products with a factor below 2^-126:", len(tinies), "; they fit the factor as it is:", sum(x[3] for x in tinies), "; they fit when it is read as 0:", sum(not x[3] for x in tinies), "; at tokens", sorted({x[0] for x in tinies})[:12], "layers and operators", sorted({x[1:3] for x in tinies}))
    for f_ in first:
        print("FIRST", f_)
