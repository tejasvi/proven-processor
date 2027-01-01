"""Where do non-zero text columns come from?  (1) the embedding rows of the machine tokens, from the raw bytes; (2) the stream of my run, position by position.
usage: python3 text_columns.py MODEL_DIR"""
import json, os, struct, sys
import numpy as np
model = sys.argv[1]
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            h = json.loads(f.read(n)).get("model.embed_tokens.weight")
        if h:
            E = np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h["data_offsets"][0], shape=tuple(h["shape"]))
            break
mach = nonz = 0
top_text = 0.0
for a in range(0, E.shape[0], 8192):
    m = np.array(E[a:a + 8192, :2560])
    r = np.arange(a, a + len(m))
    k = (r >= 248320) & (r < 248320 + 230324)
    mach += int(k.sum())
    nonz += int((m[k] != 0).sum())
    v = (m[~k].astype(np.uint32) << 16).view(np.float32)
    if v.size:
        top_text = max(top_text, float(np.abs(v).max()))
print("machine rows", mach, "non-zero numbers in their text columns", nonz, "; largest absolute text column in the other rows", top_text)
