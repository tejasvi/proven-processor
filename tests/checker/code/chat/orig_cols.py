"""What stands in the 2,560 original columns of the vocabulary: at the tokens of the processor and at the tokens of the text.   usage: python3 orig_cols.py MODEL11_DIR"""
import json, struct, sys
import numpy as np
p = sys.argv[1] + "/model.safetensors"
with open(p, "rb") as f:
    n = struct.unpack("<Q", f.read(8))[0]
    h = json.loads(f.read(n))
k = next(x for x in h if x.endswith("embed_tokens.weight"))
E = np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h[k]["data_offsets"][0], shape=tuple(h[k]["shape"]))
f = lambda a: (np.asarray(a, dtype=np.uint32) << 16).view(np.float32)
bad = 0
for a in range(248320, E.shape[0], 16384):
    bad += int((f(E[a:a + 16384, :2560]) != 0).sum())
print("rows", E.shape, "; entries not 0 in the original columns of the rows from 248320 on:", bad)
mx, sq, lo, zero = 0.0, 0.0, 9e9, 0
for a in range(0, 248320, 16384):
    x = f(E[a:min(248320, a + 16384), :2560]).astype(np.float64)
    assert np.isfinite(x).all()
    mx = max(mx, float(np.abs(x).max())); s = (x * x).sum(1); sq = max(sq, float(s.max())); lo = min(lo, float(s[s > 0].min())); zero += int((s == 0).sum())
print("text rows: greatest number", mx, "greatest sum of squares of a row", sq, "= 2^%.1f" % np.log2(sq), "smallest sum that is not 0", lo, "; rows that are 0 there", zero)
for L in range(11):                                            # do the matrices of the eleven layers touch the original columns?
    out = []
    for m in h:
        if m.startswith(f"model.layers.{L}.") or f".layers.{L}." in m:
            s = h[m]["shape"]
            if len(s) == 2 and 3968 in s:
                W = np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h[m]["data_offsets"][0], shape=tuple(s))
                r = int((f(W[:, :2560]) != 0).sum()) if s[1] == 3968 else int((f(W[:2560]) != 0).sum())
                out.append((m.split(f"layers.{L}.")[1], r))
            elif len(s) == 1 and s[0] == 3968:
                W = f(np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h[m]["data_offsets"][0], shape=tuple(s)))
                out.append((m.split(f"layers.{L}.")[1], "gain at original columns", sorted({float(v) for v in W[:2560]})[:3]))
    print("layer", L, out)
