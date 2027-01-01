"""The rules for sums (`RowRule`), for norms (`NormRule`) and for the numbers that stand between them, on a recorded run (rec16.py), with my own reading of the weight file.  A 16-bit result has to be the
rounded value of some number within the allowed distance of the true sum; where the sum is exact in 32 bits (`Exact24`), the rounded value of the true sum itself.  Exact sums are made with whole numbers.
usage: python3 -I rows.py MODEL_DIR REC_DIR [FIRST LAST]"""
import json, os, pickle, struct, sys, time
import numpy as np
model, recd = sys.argv[1:3]
where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])
raw = lambda k: np.array(np.memmap(where[k][0], dtype="<u2", mode="r", offset=where[k][1], shape=tuple(where[k][3])))


def parts(b):
    """16-bit patterns -> whole numbers m (with sign) and exponents e: the number is m * 2^e, m odd or 0"""
    b = np.asarray(b, dtype=np.int64)
    ex, fr = (b >> 7) & 255, b & 127
    assert not (ex == 255).any(), "infinite or undefined number"
    m = np.where(ex == 0, fr, fr + 128)
    e = np.where(ex == 0, 1, ex) - 127 - 7
    for s in (4, 2, 1):
        z = (m != 0) & (m % (1 << s) == 0)
        m, e = np.where(z, m >> s, m), np.where(z, e + s, e)
    z = (m != 0) & (m % 2 == 0)
    m, e = np.where(z, m >> 1, m), np.where(z, e + 1, e)
    return np.where(b >> 15 & 1, -m, m), np.where(m == 0, 0, e)


val = lambda b: (np.asarray(b, dtype=np.uint32) << 16).view(np.float32).astype(np.float64)


def near(lo, hi, v):
    """is there a number between lo and hi whose rounding to 8 significant bits, ties to even, is the 16-bit number v?"""
    a = np.abs(v)
    m, e = np.frexp(a)
    ulp = np.ldexp(1.0, e - 8)
    even = np.ldexp(m, 8) % 2 == 0
    low = np.where(m == 0.5, ulp / 4, ulp / 2)
    A, B = a - low, a + ulp / 2
    L, H = np.where(v < 0, -B, A), np.where(v < 0, -A, B)
    ok = np.where(even, (lo <= H) & (hi >= L), (lo < H) & (hi > L))
    return np.where(v == 0, (lo <= 2.0 ** -134) & (hi >= -2.0 ** -134), ok)


tot = {}


def add(kind, **kw):
    t = tot.setdefault(kind, {})
    for k, v in kw.items():
        t[k] = max(t.get(k, 0.0), float(v)) if k.startswith("worst") else t.get(k, 0) + int(v)


class Mat:
    """rows of a matrix with their numbers that are not 0: ptr, column, m, e"""

    def __init__(self, a, rows=None):
        r, c = np.nonzero(a & 0x7FFF)
        self.rows, inv = np.unique(r, return_inverse=True)
        self.ptr = np.searchsorted(inv, np.arange(len(self.rows) + 1))
        self.c, (self.m, self.e) = c, parts(a[r, c])
        self.n = a.shape[0]
        self.row_of = inv


def rows(kind, M, xb, outb, where_):
    """RowRule for every row: the 16-bit numbers xb of the vector, the 16-bit results outb"""
    xm, xe = parts(xb)
    o = val(outb)
    none = np.ones(M.n, dtype=bool)
    none[M.rows] = False
    add(kind, empty=none.sum(), empty_bad=(o[none] != 0).sum())
    p, e = M.m * xm[M.c], M.e + xe[M.c]
    on = p != 0
    p, e, ro = p[on], e[on], M.row_of[on]
    R = len(M.rows)
    o = o[M.rows]
    big = 10 ** 6
    emin = np.full(R, big)
    np.minimum.at(emin, ro, e)                                # all products are whole multiples of 2^emin, p is odd
    sh = e - emin[ro]
    mx = np.zeros(R, dtype=np.int64)
    np.maximum.at(mx, ro, sh)
    fit = mx <= 24
    q = np.where(fit[ro], p << np.minimum(sh, 24), 0)
    s, a = np.zeros(R, dtype=np.int64), np.zeros(R, dtype=np.int64)
    np.add.at(s, ro, q); np.add.at(a, ro, np.abs(q))
    nz = np.bincount(ro, minlength=R)
    exact = (fit & (a <= 2 ** 24)) | (nz == 0)
    # exact sums: |s| <= 2^24, so it is exact in 64 bits
    se = np.ldexp(s.astype(np.float64), np.where(nz == 0, 0, emin))
    bad = exact & ~near(se, se, o)
    # all others: the true sum up to 2^-50 of the sizes, then the allowed distance
    t = np.ldexp(p.astype(np.float64), e)
    fs, fa = np.zeros(R), np.zeros(R)
    np.add.at(fs, ro, t); np.add.at(fa, ro, np.abs(t))
    d = nz * fa / 2 ** 23
    wide = ~exact
    bad2 = wide & ~near(fs - d, fs + d, o)
    add(kind, rows=R, exact=exact.sum(), exact_bad=bad.sum(), wide=wide.sum(), wide_bad=bad2.sum(), worst_terms=nz.max() if R else 0)
    if bad.any() or bad2.any():
        i = int(np.nonzero(bad | bad2)[0][0])
        first.append((kind, where_, int(M.rows[i]), float(se[i]), float(fs[i]), float(o[i]), int(nz[i])))


def single(kind, t, o, where_):
    """RowRule with one product t (exact in 64 bits), or with two numbers that are added"""
    bad = ~near(t, t, o)
    add(kind, rows=t.size, rounded=(t != o).sum(), exact_bad=bad.sum())
    if bad.any():
        i = int(np.nonzero(bad)[0][0])
        first.append((kind, where_, i, float(t[i]), float(o[i])))


def norm(kind, x, nx, f, where_):
    """NormRule with the factor f (rows of vectors)"""
    N = x.shape[-1] if kind != "norm of the stream" else 3968
    m = (x ** 2).sum(-1) / N + 1e-6
    e = np.abs(f ** 2 * m - 1)
    w = x * f[:, None]
    bad = ~near(w - np.abs(w) / 4096, w + np.abs(w) / 4096, nx)
    add(kind, vectors=len(x), numbers=x.size, factor_bad=(e > 1 / 4096).sum(), bad=bad.sum(), worst_factor_times_4096=e.max() * 4096)
    if bad.any() or (e > 1 / 4096).any():
        first.append((kind, where_, float(e.max() * 4096)))


first = []
t0 = time.time()
P = 2560
lay = []
emb = np.memmap(where["model.embed_tokens.weight"][0], dtype="<u2", mode="r", offset=where["model.embed_tokens.weight"][1], shape=tuple(where["model.embed_tokens.weight"][3]))
for L in range(11):
    q = f"model.layers.{L}."
    for k in ("input_layernorm.weight", "post_attention_layernorm.weight"):
        assert not (raw(q + k) & 0x7FFF).any()
    w = {n: raw(q + f"linear_attn.in_proj_{n}.weight") for n in ("qkv", "z", "a", "b")}
    O = raw(q + "linear_attn.out_proj.weight")
    G, U, D = (raw(q + f"mlp.{n}_proj.weight") for n in ("gate", "up", "down"))
    C = val(raw(q + "linear_attn.conv1d.weight")).reshape(8192, 4)[:, ::-1]      # lag 0 first
    lay.append(dict(**{n: Mat(a) for n, a in w.items()}, O=Mat(O), G=Mat(G), U=Mat(U), D=Mat(D), C=C, Cb=raw(q + "linear_attn.conv1d.weight").reshape(8192, 4)[:, ::-1],
                    live=[v for v in range(32) if (O[:, v * 128:(v + 1) * 128] & 0x7FFF).any()]))
rec = pickle.load(open(recd + "/rec.pkl", "rb"))
lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, len(rec))
mem = {L: [np.zeros(8192, dtype=np.uint16)] * 3 for L in range(11)}
for n, (tok, d) in enumerate(rec):
    if n < hi:
        x = emb[tok].copy()
        for L in range(11):
            r, w = lay[L], (n + 2, L)
            hist = [d[L, "qkv"]] + mem[L]
            mem[L] = hist[:3]
            if n >= lo and (n > 0 or True):
                if n == 0:                                     # the text token in front: its text columns take part in the norm
                    pass
                mach = n > 0
                assert not mach or not (x[:P] & 0x7FFF).any(), ("text columns", w)
                xv = val(x)[None]
                f = np.array([float(np.float32(1) / np.sqrt(np.float32((xv ** 2).sum() / 3968 + 1e-6)))])
                norm("norm of the stream", xv, val(d[L, "nx"])[None], f, w)
                for k in ("qkv", "z", "a", "b"):
                    rows("projection " + k, r[k], d[L, "nx"], d[L, k], w)
                # convolution: four products
                ms, es = zip(*(parts(h) for h in hist))
                cm, ce = parts(r["Cb"])
                t = np.stack([val(h) for h in hist], 1) * r["C"]
                s4 = t.sum(1)                                   # four products of 16 bits: exact in 64 bits unless they lie far apart
                a4 = np.abs(t).sum(1)
                nz4 = (t != 0).sum(1)
                small = np.where(t == 0, np.inf, np.abs(t)).min(1)
                if (L, "cw") in d:                              # the first token of a cache takes another path
                    o = val(d[L, "cw"])
                    exact = (nz4 == 0) | (a4 <= small * 2.0 ** 9)     # enough for Exact24: products have 16 bits
                    d4 = nz4 * a4 / 2 ** 23
                    ok = np.where(exact, near(s4, s4, o), near(s4 - d4, s4 + d4, o))
                    av = val(d[L, "act"])
                    add("convolution", rows=8192, exact=exact.sum(), bad=(~ok).sum(), act_bad=((o >= 128) & (av != o)).sum() + (((o <= -128) | (o == 0)) & (av != 0)).sum(),
                        act_soft=((o > -128) & (o < 128) & (o != 0)).sum())
                    if (~ok).any():
                        i = int(np.nonzero(~ok)[0][0])
                        first.append(("convolution", w, i, float(s4[i]), float(o[i])))
                # the head norm and the gated read
                ov, yv, zv, fv = (val(d[L, k]).reshape(32, 128) for k in ("o", "y", "z", "fo"))
                lv = r["live"]
                if lv:
                    norm("norm of a head", ov[lv], yv[lv], d[L, "f"].astype(np.float64).reshape(32)[lv], w)
                    sz = np.where(zv >= 128, zv, 0.0)
                    assert ((zv[lv] >= 128) | (zv[lv] <= -128) | (zv[lv] == 0)).all(), ("gate number", w)
                    single("read times gate", (yv * sz)[lv].ravel(), fv[lv].ravel(), w)
                rows("output rows", r["O"], d[L, "fo"], d[L, "d"], w)
                xm_ = val(x) + val(d[L, "d"])
                single("sum with the stream (attention)", xm_, val(d[L, "xm"]), w)
                xv = val(d[L, "xm"])[None]
                f = np.array([float(np.float32(1) / np.sqrt(np.float32((xv ** 2).sum() / 3968 + 1e-6)))])
                norm("norm of the stream", xv, val(d[L, "nx2"])[None], f, w)
                rows("gate rows", r["G"], d[L, "nx2"], d[L, "g"], w)
                rows("up rows", r["U"], d[L, "nx2"], d[L, "u"], w)
                gv, sg = val(d[L, "g"]), val(d[L, "sg"])
                soft = (gv > -128) & (gv < 128) & (gv != 0)
                add("activation of the units", numbers=gv.size, soft=soft.sum(), bad=((gv >= 128) & (sg != gv)).sum() + (((gv <= -128) | (gv == 0)) & (sg != 0)).sum())
                single("gate times up", sg * val(d[L, "u"]), val(d[L, "p"]), w)
                rows("down rows", r["D"], d[L, "p"], d[L, "c"], w)
                single("sum with the stream (feed-forward)", val(d[L, "xm"]) + val(d[L, "c"]), val(d[L, "x1"]), w)
            x = d[L, "x1"]
    if n % 40 == 0:
        print("positions", n + 1, f"{time.time() - t0:.0f} s", "first failures", first[:3], flush=True)
print("positions checked", hi - lo, f"{time.time() - t0:.0f} s")
for k, v in tot.items():
    print(f"{k}:", {a: (round(b, 4) if isinstance(b, float) else b) for a, b in v.items()})
print("failures", len(first), first[:5])
# what the convolutions remember of the positions before the start (Before3): two empty ones and the text token
c0 = np.load(recd + "/conv0.npz")
c0 = [c0[k].reshape(8192, 4) for k in c0.files]
emp = sum(int((c[:, :3] & 0x7FFF).any(1).sum()) for c in c0)
same = all((c[:, 3] == rec[0][1][L, "qkv"]).all() for L, c in enumerate(c0))
ex = 0
xs = emb[rec[0][0]].copy()
for L in range(11):
    M = lay[L]["qkv"]
    t = np.ldexp(M.m * parts(xs)[0][M.c].astype(np.float64), M.e + parts(xs)[1][M.c] - 37)
    s = np.zeros(len(M.rows)); np.add.at(s, M.row_of, t)
    ex += int((s != val(c0[L][M.rows, 3])).sum())
    xs = rec[0][1][L, "x1"]
print("before the start: rows with a number at the two empty positions", emp, "; the third column is the projection of the text token", same, "; of its rows not equal to the exact product with x / 2^37:", ex)
