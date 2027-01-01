#!/usr/bin/env python3
"""check_reads3.py MODEL_DIR   the largest and smallest numbers of dt_bias and A_log in the 24 original recurrent layers: with a gate number near -1,020 the decay rate is 0, the decay 1."""
import sys

import numpy as np

exec(open(sys.argv[0].replace("check_reads3", "check_reads")).read().split("sums = {}")[0])


def floats(name):
    """the numbers of a tensor of 16-bit or 32-bit floats"""
    path = f"{model}/{index[name]}"
    if path not in files:
        tensor([n for n in index if index[n] == index[name] and "proj" in n][0])
    head, base, mm = files[path]
    h = head[name]
    a, b = h["data_offsets"]
    if h["dtype"] == "F32":
        return np.frombuffer(mm, dtype="<f4", count=(b - a) // 4, offset=base + a)
    return (tensor(name).astype("<u4") << 16).view("<f4")


for name in ("dt_bias", "A_log"):
    v = [floats(f"model.layers.{i}.linear_attn.{name}") for i in range(11, 43) if kinds[i] == "linear_attention"]
    print(name, "in", len(v), "layers: from", min(float(x.min()) for x in v), "to", max(float(x.max()) for x in v), "; all finite:", all(np.isfinite(x).all() for x in v))
a = np.float32(-16.25) * np.float32(62.75) + np.float32(19.125)
rate = np.log1p(np.exp(a))
print("softplus(-16.25 * 62.75 + 19.125) in 32 bits:", rate, "; the decay exp(-exp(A_log) * this):", np.exp(-np.exp(np.float32(20)) * rate))
