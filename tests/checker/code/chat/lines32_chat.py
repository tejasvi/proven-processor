"""Does a recorded run of the published layers meet the lines of `LibRuns`, number by number?  Every operator that PyTorch runs in the eleven layers is caught (TorchDispatchMode), must be the one that stands in the line, and
its result is computed again in 64 bits.  For one operation on two 32-bit numbers a 64-bit result rounded to 32 bits is the correctly rounded one (53 >= 2*24+2 bits), so `Ieee32` is checked exactly.
Sums: `Sum32` asks for some order with some roundings; I show one (a witness): the exact sum without rounding, or rounded once to 32 bits, or the terms from left to right.
usage: python3 lines32_chat.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR STREAMS2 cpu|cuda SEED [MAX_TOKENS]       (NOTEXT=1: program without loads from the text buffer; CALL=80: a tool call with 80 tokens of text before the start;
DEFAULT=1: PyTorch's own setting for 16-bit sums;
FAST=AUTHOR_DIR: the layers as the chat program runs them on a card, with `fast.compact` of the author: every matrix cut down to the block that is not 0, heads without an output left out)"""
import os, sys, time
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from torch.utils._python_dispatch import TorchDispatchMode
from real11 import Real, TOK0
import emu, rvhost
from exact32 import VIEW, first, look, note, now, report
model, dev, seed = sys.argv[1], sys.argv[5], int(sys.argv[6])
lim = int(sys.argv[7]) if len(sys.argv) > 7 else 10 ** 9
src = open(sys.argv[4]).read().split("r = Real(")[0]
save = sys.argv
sys.argv = [save[0], model, save[2], save[3], "out_lines", str(seed), "34"]
g = {}
exec(src, g)
sys.argv = save
ram, drom, text, regs, rom, start, n0, want = (g[k] for k in ("ram", "drom", "text", "regs", "rom", "start", "n0", "want"))
r = Real(model, dev)
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = bool(os.environ.get("DEFAULT"))
FAST, kept = os.environ.get("FAST"), None
if FAST:
    sys.path.insert(0, FAST)
    from chipformer.q35 import fast

    class Wrap(torch.nn.Module):
        def __init__(self, inner):
            super().__init__()
            self.model = inner
    used = [(l.linear_attn.out_proj.weight.view(l.linear_attn.out_proj.weight.shape[0], 32, 128) != 0).any(0).any(-1).view(16, 2).any(-1).nonzero().flatten().tolist() for l in r.layers]
    kept = [[2 * h + x for h in (u or [0]) for x in (0, 1)] for u in used]
    print("weights", fast.compact(Wrap(r.lm), qwen=False, n_chip=11), "; key heads kept in each layer", [len(u) for u in used], flush=True)
NORM = [("_to_copy", None), ("pow.Tensor_Scalar", "norm: square"), ("mean.dim", "norm: sum, inv, mean"), ("add.Tensor", "norm: eps, add"), ("rsqrt", "norm: root"), ("mul.Tensor", "norm: scale"), ("_to_copy", None),
        ("add.Tensor", "norm: gain"), ("mul.Tensor", "norm: prod"), ("_to_copy", "norm: out")]
UNIT = lambda q: [("mul.Tensor", q + ": squares"), ("sum.dim_IntList", q + ": sum"), ("add.Tensor", q + ": eps, add"), ("rsqrt", q + ": inverse root"), ("mul.Tensor", q + ": product")]
LINES = NORM + [("mm", "row: query, key, value"), ("mm", "row: output gate"), ("mm", "row: write"), ("mm", "row: decay"), ("add_.Tensor", None), ("cat", None), ("copy_", None), ("convolution", "channel: sum of 4"), ("silu", "silu16 channel"),
                ("sigmoid", "sigm"), ("_to_copy", None), ("exp", "exp"), ("neg", None), ("_to_copy", None), ("add.Tensor", "step: shift"), ("softplus", "softplus"), ("mul.Tensor", "step: rate"), ("_to_copy", None), ("_to_copy", None),
                ("_to_copy", None), ("_to_copy", None)] + UNIT("step: query") + UNIT("step: key") + [
    ("div.Tensor", "step: root"), ("zeros_like", None), ("exp", "exp"), ("mul.Tensor", "step: decay"), ("mul.Tensor", "step: mem, products"), ("sum.dim_IntList", "step: mem, sum"), ("sub.Tensor", "step: diff"), ("mul.Tensor", "step: gate"),
    ("mul.Tensor", "step: write, product"), ("add.Tensor", "step: write, sum"), ("mul.Tensor", "step: read, products"), ("sum.dim_IntList", "step: read, sum"), ("copy_", None), ("_to_copy", "step: read, 16 bits"), ("copy_", None),
    ("_to_copy", None), ("pow.Tensor_Scalar", "head norm: square"), ("mean.dim", "head norm: sum, inv, mean"), ("add.Tensor", "head norm: eps, add"), ("rsqrt", "head norm: root"), ("mul.Tensor", "head norm: scale"),
    ("_to_copy", "head norm: 16 bits"), ("mul.Tensor", "head norm: weight"), ("_to_copy", None), ("silu", "silu gate"), ("mul.Tensor", "gated: product"), ("_to_copy", "gated: 16 bits"), ("mm", "row: out"), ("add.Tensor", "sum with the stream")] + \
    NORM + [("mm", "row: unit gate"), ("silu", "silu16 unit"), ("mm", "row: unit up"), ("mul.Tensor", "unit: product"), ("mm", "row: down"), ("add.Tensor", "sum with the stream")]
assert len(LINES) == 86
class Check(TorchDispatchMode):
    on = False

    def __torch_dispatch__(self, f, types, args=(), kwargs=None):
        out = f(*args, **(kwargs or {}))
        if self.on and now["i"] >= 0:
            n = f.name().replace("aten::", "")
            if n.split(".")[0] not in VIEW:
                i = now["i"]
                if FAST and n in ("constant_pad_nd", "pad"):   # the rows that are 0 are put back
                    x, lo, hi = args[0], args[1][0], args[1][1]
                    note("fast: rows of 0 put back", out.numel(), int((out[..., lo: out.shape[-1] - hi] != x).sum() + (out[..., :lo] != 0).sum() + (out[..., out.shape[-1] - hi:] != 0).sum()))
                    return out
                if FAST and i < 86 and LINES[i][0] == "mm" and n in ("new_zeros", "zeros"):
                    note("fast: a matrix of zeros", out.numel(), int((out != 0).sum())); now["i"] = i + 1
                    return out
                if i < 86:
                    op, line = LINES[i]
                    if op != n:
                        first.append(("OTHER OPERATOR", now["t"], now["L"], i, n, op)); note("order of the operators", 1, 1)
                    else:
                        note("order of the operators", 1, 0)
                        if line:
                            look(line, n, args, out)
                    now["i"] = i + 1
                else:
                    first.append(("MORE OPERATORS", now["t"], now["L"], i, n)); note("order of the operators", 1, 1)
        return out


ck = Check()
for L, l in enumerate(r.layers):
    l.register_forward_pre_hook(lambda m, i, L=L: now.update(L=L, i=0))
    l.register_forward_hook(lambda m, i, o, L=L: (ck.on and note("layers with exactly 86 operators", 1, now["i"] != 86), now.update(i=-1)) and None)
ca = r.cache()
nxt = r.step(torch.tensor([248059]), ca)
img = np.zeros(65536, dtype=np.int64)
for i, w in rom.items():
    img[i] = emu.packed(w, 0x40000 + 4 * i)
st0 = rvhost.initial_states(regs, ram, img, drom, start - n0)
for q in range(1, 81):                                         # the words of the text buffer
    ws = [text.get(4 * q + i, 0) for i in range(4)]
    if any(ws):
        for x in (0, 1):
            st0[9][x, q, :2] = 1 << 24
            for i in range(32):
                st0[9][x, q, 2 + i] = 128 * (ws[2 * x] >> i & 1)
                st0[9][x, q, 34 + i] = 128 * (ws[2 * x + 1] >> i & 1)
r.write(ca, 0, [st0[L] if kept is None else st0[L][kept[L]] for L in range(11)])
call = int(os.environ.get("CALL", "-1"))
if call >= 0:                                                  # a tool call with this many tokens of text stands before the start: the counter of the caught text goes down to 2^-call
    import random
    Q = random.Random(seed)
    for t in [248058] + [Q.randrange(1000, 240000) for _ in range(call)] + [248059]:
        nxt = r.step(torch.tensor([t]), ca)
t0 = time.time()
got = []
n = min(len(want), lim)
with torch.no_grad(), ck:
    for t in range(n):
        now["t"] = t
        got.append(int(nxt) - TOK0)
        ck.on = True
        nxt = r.step(nxt, ca)
        ck.on = False
print("device", dev, torch.cuda.get_device_name(0) if dev == "cuda" else "", "torch", torch.__version__, "default setting" if os.environ.get("DEFAULT") else "", f"tool call with {call} tokens before the start" if call >= 0 else "", "; program", len(rom), "words, tokens", n, "of", len(want), "as my emulator says:", got == want[:n], "; seconds", round(time.time() - t0))
report()
