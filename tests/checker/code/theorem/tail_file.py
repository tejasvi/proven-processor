"""The facts that `Muted` and `Stored` (Chip/Say.lean) and `vrow` (Chip/Rows.lean) state about the published file, read from the raw bytes.
usage: python3 -I tail_file.py MODEL_DIR LEAN_TABLES"""
import json, os, struct, sys
from collections import Counter
import numpy as np
model, tables = sys.argv[1:3]
where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])
cfg = json.load(open(f"{model}/config.json"))


def mm(k):
    p, off, dt, sh = where[k]
    assert dt == "BF16", (k, dt)
    return np.memmap(p, dtype="<u2", mode="r", offset=off, shape=tuple(sh))


num = lambda a: (np.asarray(a, dtype=np.uint32) << 16).view(np.float32).astype(np.float64)
print("tensors", len(where), "outside of layers:", [k for k in where if not k.startswith("model.layers.")], "; layers", 1 + max(int(k.split(".")[2]) for k in where if k.startswith("model.layers.")))
own = {}
for line in open(tables):
    f = line.split("\t")
    if f[0] == "own" and int(f[1]) == 1:
        own[int(f[2])] = int(f[3])
P = 2560
bad = Counter()
kinds = Counter()
names = Counter()
other = {}
for L in range(11, 43):
    q = f"model.layers.{L}."
    ks = sorted(k[len(q):] for k in where if k.startswith(q))
    names[tuple(ks)] += 1
    full = cfg["layer_types"][L] == "full_attention"
    kinds["full attention" if full else "recurrent"] += 1
    g1 = num(mm(q + "input_layernorm.weight"))
    bad["gain1 at 2776 is not 0"] += g1[P + 216] != 0
    if full:
        Q = mm(q + "self_attn.q_proj.weight")
        assert Q.shape == (8192, 3968), Q.shape
        gate = np.concatenate([np.array(Q[h * 512 + 256:h * 512 + 512, P:]) for h in range(16)])        # 16 heads of 2 x 256: query, gate
        O = where[q + "self_attn.o_proj.weight"][3]
    else:
        gate = np.array(mm(q + "linear_attn.in_proj_z.weight")[:, P:])
        O = where[q + "linear_attn.out_proj.weight"][3]
    assert gate.shape == (4096, 1408) and list(O) == [3968, 4096]
    v = num(gate)
    want = np.zeros(1408)
    want[216] = -16.25
    bad["gate rows"] += int((v != want).sum())
    for m in ("gate_proj", "up_proj"):
        W = mm(q + f"mlp.{m}.weight")
        assert W.shape == (9216, 3968)
        bad[m] += int(np.count_nonzero(np.array(W[:, P:]) & 0x7FFF))
    # not in Muted, but good to know: what else touches the machine columns
    for k in ks:
        w = where[q + k]
        if len(w[3]) == 2 and w[3][1] == 3968 and "in_proj_z" not in k and "gate_proj" not in k and "up_proj" not in k:
            a = np.array(mm(q + k)[:, P:]) & 0x7FFF
            other[k] = other.get(k, 0) + int(np.count_nonzero(a))
        if len(w[3]) == 2 and w[3][0] == 3968:
            a = np.array(mm(q + k)[P:]) & 0x7FFF
            other[k + " (writes)"] = other.get(k + " (writes)", 0) + int(np.count_nonzero(a))
print("original layers", dict(kinds), "tensor lists", len(names))
print("Muted: violations", dict(bad))
print("other numbers in machine columns of the original layers (not used by Muted):", other)
g = num(mm("model.norm.weight"))[P:]
want = np.full(1408, -1.0)
want[194:215] = 2.0 ** 20
want[217] = 2.0 ** 60
print("Stored.gain: violations", int((g != want).sum()), "of 1408")
# rows of the vocabulary
E = mm("model.embed_tokens.weight")
T0, N, V = 248320, 230324, 478656
assert E.shape == (V, 3968)
echo = np.full(T0, -1)
for q in range(T0):
    if q < 94: echo[q] = q + 33
    elif q < 106: echo[q] = q + 67
    elif q < 188: echo[q] = q + 68
    elif q < 221: echo[q] = q - 188
    elif q < 255: echo[q] = q - 94
    elif q == 255: echo[q] = 173
    elif 248066 <= q < 248070: echo[q] = q - 247810
FAMB = [0, 32768, 65536, 98304, 98308, 163844, 229380, 229892, 229900, 229916, 229932, 230060] + [230316 + i for i in range(8)]
SZ = [32768, 32768, 32768, 4, 65536, 65536, 512, 8, 16, 16, 128, 256] + [1] * 8
fam = np.repeat(np.arange(20), SZ)
pay = np.concatenate([np.arange(s) for s in SZ])
bit = lambda a, i: (a >> i) & 1
B = lambda c: np.where(c, 0x3F80, 0).astype(np.uint16)
SG = lambda c: np.where(c, 0x4300, 0xC300).astype(np.uint16)
diff_t = diff_m = 0
txt_ok = True
for a in range(0, V, 8192):
    r = np.arange(a, min(V, a + 8192))
    m = np.array(E[r[0]:r[-1] + 1, P:])
    w = np.zeros_like(m)
    live = r < T0 + N
    w[live, :62] = 0x5380
    t = r < T0
    k = (r >= T0) & live
    f, p = fam[r[k] - T0], pay[r[k] - T0]
    e = echo[r[t]]
    for c in range(62, 1408):
        v = own[c]
        if v == 4095:
            continue
        # text rows
        if 132 <= v < 153:
            code = 20 + 32 * np.maximum(e, 0)
            w[np.nonzero(t)[0], c] = np.where(e >= 0, SG(bit(code, v - 132) == 1), 0)
        elif v == 153: w[t, c] = 0x3F80
        elif v == 155: w[t, c] = 11136
        elif v == 156: w[t, c] = B(r[t] == 248058)
        elif v == 157: w[t, c] = B(r[t] == 248059)
        elif 158 <= v < 286:
            x = m[t, c]
            txt_ok &= bool(np.isin(x, (0, 0x3F80)).all())          # any bits: they define `txt`
            w[t, c] = x
        # machine rows
        if k.any():
            if 1 <= v <= 20: z = B(f == v - 1)
            elif v < 36: z = B((f == 0) & (bit(p, v - 21) == 1))
            elif v < 51: z = B((f == 1) & (bit(p, v - 36) == 1))
            elif v < 66: z = B((f == 2) & (bit(p, v - 51) == 1))
            elif v < 68: z = B((f == 3) & (bit(p, v - 66) == 1))
            elif v < 84: z = B((f == 4) & (bit(p, v - 68) == 1))
            elif v < 100: z = B((f == 5) & (bit(p, v - 84) == 1))
            elif v < 109: z = B((f == 6) & (bit(p, v - 100) == 1))
            elif v < 116: z = B((f == 10) & (bit(p, v - 109) == 1))
            elif v < 124: z = B((f == 11) & (bit(p, v - 116) == 1))
            elif v < 132: z = B(((f == 9) & (p == v - 124)) | ((f == 10) & (p // 16 + 1 == v - 124)))
            elif v < 137: z = SG(bit(f, v - 132) == 1)
            elif v < 153: z = SG(bit(p, v - 137) == 1)
            elif v == 154: z = 0x3F80
            elif v == 155: z = 49024
            else: z = 0
            w[k, c] = z
    d = m != w
    diff_t += int(d[t].sum())
    diff_m += int(d[~t].sum())
print("Stored.row / vrow: patterns that differ in the 248,320 text rows", diff_t, "(byte columns hold bits only:", txt_ok, "), in the machine rows and the 12 behind them", diff_m, "of", V * 1408)
nz = sum(int(np.count_nonzero(np.array(E[a:min(V, a + 8192), :P])[max(0, T0 - a):] & 0x7FFF)) for a in range(T0 - T0 % 8192, V, 8192))
print("numbers other than 0 in the original columns of the rows from 248,320 on:", nz)
print("config: eps", cfg["rms_norm_eps"], "tied", cfg["tie_word_embeddings"], "hidden", cfg["hidden_size"], "heads", cfg["num_attention_heads"], "head size", cfg["head_dim"], "attention bias", cfg["attention_bias"])
