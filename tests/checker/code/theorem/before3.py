"""`Before3` asks that the convolutions hold exact, short numbers for the positions before the start token.  Here: for every text token of the recorded conversations (talk.py), the numbers of all stored
rows of query, key and value of all layers, from the recorded streams: exact sum of the products, is it a number with at most 8 significant bits, and is the sum exact in 32 bits?
usage: python3 -I before3.py MODEL_DIR DIR..."""
import glob, json, os, struct, sys
import numpy as np
where = {}
model = sys.argv[1]
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])


def mm(k):
    p, off, dt, sh = where[k]
    assert dt == "BF16"
    return np.memmap(p, dtype="<u2", mode="r", offset=off, shape=tuple(sh))


val = lambda b: (np.asarray(b, dtype=np.uint32) << 16).view(np.float32).astype(np.float64)
emb = mm("model.embed_tokens.weight")
V = []
for L in range(11):
    a = np.array(mm(f"model.layers.{L}.linear_attn.in_proj_qkv.weight"))
    r = np.nonzero((a & 0x7FFF).any(1))[0]
    V.append((r, val(a[r][:, 2560:]).T))
n = rows = notshort = notexact = soft = n_ex = exact_rows = exact_bad = 0
ids_seen = set()
for d in sys.argv[2:]:
    for f in sorted(glob.glob(d + "/talk*.npz")):
        ids = np.load(f)["ids"]
        res = np.load(f[:-4] + ".resid.npy")
        t = np.nonzero(ids < 248320)[0]
        ids_seen |= set(ids[t].tolist())
        n += len(t)
        for L in range(11):
            x = val(emb[ids[t]][:, 2560:]) if L == 0 else val(res[t, L - 1])
            xn = x * 2.0 ** -37
            s = xn @ V[L][1]
            a = np.abs(xn) @ np.abs(V[L][1])
            m, e = np.frexp(s)
            rows += s.size
            notshort += int(((m * 256) % 1 != 0).sum())
            # exact in 32 bits?  every product as an odd number times a power of two: the finest of them, and the sum of the sizes in its unit
            if n_ex < 400:
                w = V[L][1]
                for k in range(min(len(t), 4)):
                    c, r_ = np.nonzero(w)
                    p = xn[k][c] * w[c, r_]
                    on = p != 0
                    mm_, ee = np.frexp(p[on])
                    q = (np.abs(mm_) * 2 ** 53).astype(np.int64)
                    tz = np.log2((q & -q).astype(np.float64)).astype(int)
                    unit = ee - 53 + tz
                    u = np.full(w.shape[1], 10 ** 6); np.minimum.at(u, r_[on], unit)
                    z = np.zeros(w.shape[1]); np.add.at(z, r_[on], np.abs(p[on]))
                    has = u < 10 ** 6
                    exact_rows += int(has.sum()); exact_bad += int((z[has] > 2.0 ** 24 * np.ldexp(1.0, u[has])).sum())
        n_ex += min(len(t), 4)
print("rows looked at for exactness in 32 bits", exact_rows, "not exact", exact_bad)
print("text positions", n, "different tokens", len(ids_seen), "rows", rows, "; sums with more than 8 significant bits:", notshort)
