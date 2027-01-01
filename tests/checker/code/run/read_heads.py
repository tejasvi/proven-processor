"""Own reading of every tensor of the attention parts of layers 0 to 10 from the raw bytes, against the rows that Lean holds (`hd l`), number by number.
usage: python3 -I read_heads.py MODEL_DIR heads_lean.txt"""
import json, os, struct, sys
from collections import Counter
import numpy as np
model, lean = sys.argv[1:3]
where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])


def load(k):
    p, off, dt, sh = where[k]
    assert dt == "BF16", (k, dt)
    return np.array(np.memmap(p, dtype="<u2", mode="r", offset=off, shape=tuple(sh)))


num = lambda a: (np.asarray(a, dtype=np.uint32) << 16).view(np.float32)
L_rows = {}
for line in open(lean):
    f = line.rstrip("\n").split(" ")
    l, j, tag, i = map(int, f[:4])
    key = (l, j, tag, i)
    assert key not in L_rows, key
    L_rows[key] = (tuple(int(x) for x in f[4].split(",")), tuple(sorted((int(a), int(b)) for a, b in (e.split(":") for e in f[5:] if e))))
F_rows, extra, tot = {}, Counter(), Counter()
plain = {}
for L in range(11):
    l = 2 * L + 1
    q = f"model.layers.{L}.linear_attn."
    names = {k[len(q):] for k in where if k.startswith(q)}
    assert names == {"A_log", "conv1d.weight", "dt_bias", "in_proj_a.weight", "in_proj_b.weight", "in_proj_qkv.weight", "in_proj_z.weight", "norm.weight", "out_proj.weight"}, names
    A, C, B_, a, b, V, Z, N, O = (load(q + k) for k in ("A_log", "conv1d.weight", "dt_bias", "in_proj_a.weight", "in_proj_b.weight", "in_proj_qkv.weight", "in_proj_z.weight", "norm.weight",
                                                       "out_proj.weight"))
    plain[L] = (sorted(set(num(A).tolist())), sorted(set(num(B_).tolist())), sorted(set(num(N).tolist())))
    assert C.shape == (8192, 1, 4)
    tot[l] = sum(int(np.count_nonzero(x)) for x in (C, a, b, V, Z, O))
    text = sum(int(np.count_nonzero(x[:, :2560])) for x in (a, b, V, Z)) + int(np.count_nonzero(O[:2560]))
    assert text == 0
    ent = lambda row: tuple((int(s) - 2560, int(row[s])) for s in np.nonzero(row)[0])
    taps = lambda c: tuple(int(C[c, 0, 3 - t]) for t in range(4))            # the last weight of the convolution is the present position
    for j in range(16):
        for tag, base in ((0, j * 128), (1, 2048 + j * 128), (2, 4096 + 2 * j * 128), (3, 4096 + (2 * j + 1) * 128)):
            for i in range(128):
                e, t = ent(V[base + i]), taps(base + i)
                if e or any(t):
                    F_rows[l, j, tag, i] = (t, e)
        for w in (0, 1):
            for i in range(128):
                e = ent(Z[(2 * j + w) * 128 + i])
                if e:
                    F_rows[l, j, 4 + w, i] = ((0, 0, 0, 0), e)
                o = ent(O[:, (2 * j + w) * 128 + i])
                if o:
                    F_rows[l, j, 10 + w, i] = ((0, 0, 0, 0), o)
            for tag, M in ((6, a), (8, b)):
                e = ent(M[2 * j + w])
                if e:
                    F_rows[l, j, tag + w, 0] = ((0, 0, 0, 0), e)
size = lambda r: sum(1 for t in r[0] if t) + len(r[1])
print("decay parameters: values of A_log, dt_bias and of the head norm's weights in each layer:", {L: v for L, v in plain.items()} if len({str(v) for v in plain.values()}) > 1 else (plain[0], "in all 11 layers"))
# rows without any entry in Lean (kept as empty rows) carry no number
Lz = {k: v for k, v in L_rows.items() if size(v)}
print("rows in Lean", len(L_rows), "of them without a number", len(L_rows) - len(Lz), [k for k in L_rows if k not in Lz][:3])
print("numbers in Lean", sum(size(v) for v in Lz.values()), "in the file", sum(tot.values()), "by part", dict(tot))
same = sum(1 for k, v in Lz.items() if F_rows.get(k) == v)
print("rows of Lean that are the row of the file, entry by entry:", same, "of", len(Lz))
print("different:", [(k, v, F_rows.get(k)) for k, v in Lz.items() if F_rows.get(k) != v][:3])
rest = {k: v for k, v in F_rows.items() if k not in Lz}
print("rows of the file that Lean does not hold:", len(rest), "numbers", sum(size(v) for v in rest.values()), "by (part, kind):", dict(Counter((k[0], k[2]) for k in rest)))
used = {(l, j) for l, j, *_ in Lz}
print("   of them in key heads that Lean holds:", sum(1 for k in rest if (k[0], k[1]) in used), [(k, v) for k, v in rest.items() if (k[0], k[1]) in used][:4])
out = {(l, j) for (l, j, tag, i) in F_rows if tag >= 10}
print("   key heads of the file with an output row:", len(out), "; held by Lean:", len(used), "; heads with left rows that have an output row:", sorted({(k[0], k[1]) for k in rest} & out)[:5])
