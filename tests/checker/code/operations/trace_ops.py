"""What does PyTorch really execute for one token?  Every operator below the Python code (TorchDispatchMode), with the formats of its inputs and its result, in the order in which it runs, for one machine layer, one original recurrent
layer, one full attention layer, the last norm, the scores, and the choice of a token at a temperature.   usage: python3 trace_ops.py MODEL_DIR cpu|cuda"""
import os, sys
import torch
from torch.utils._python_dispatch import TorchDispatchMode
from torch.utils._pytree import tree_flatten
from transformers import AutoConfig, DynamicCache, Qwen3_5ForCausalLM
from transformers.generation.logits_process import TemperatureLogitsWarper
path, dev = sys.argv[1:3]
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
cfg = AutoConfig.from_pretrained(path)
full = list(cfg.layer_types)
pick = [0, 11, full.index("full_attention")]                      # a machine layer, an original recurrent one, a full attention one
VIEW = {"view", "reshape", "transpose", "unsqueeze", "squeeze", "slice", "select", "split", "split_with_sizes", "expand", "_unsafe_view", "t", "permute", "detach", "alias", "as_strided", "unbind", "chunk", "_reshape_alias", "contiguous", "clone", "stack"}


class Trace(TorchDispatchMode):
    def __init__(self):
        super().__init__(); self.rows = []; self.on = False; self.by = {}; self.keep = []

    def __torch_dispatch__(self, f, types, args=(), kwargs=None):
        out = f(*args, **(kwargs or {}))
        if self.on:
            n = f.name().replace("aten::", "")
            if n.split(".")[0] not in VIEW:
                d = lambda t: f"{str(t.dtype).replace('torch.', '').replace('bfloat16', 'B').replace('float32', 'F').replace('float64', 'D').replace('int64', 'I')}{list(t.shape)}"
                ins = [d(a) if isinstance(a, torch.Tensor) else repr(a) for a in tree_flatten((args, kwargs or {}))[0] if isinstance(a, torch.Tensor) or isinstance(a, (float, int)) and not isinstance(a, bool)]
                o = [d(a) for a in tree_flatten(out)[0] if isinstance(a, torch.Tensor)]
                src = [self.by.get(a.untyped_storage().data_ptr(), "stored") for a in tree_flatten((args, kwargs or {}))[0] if isinstance(a, torch.Tensor)]
                for a in tree_flatten(out)[0]:                  # which operator made the numbers of this tensor; the tensors are kept, so that no address is used twice
                    if isinstance(a, torch.Tensor): self.by[a.untyped_storage().data_ptr()] = len(self.rows); self.keep.append(a)
                self.rows.append((n, ins, o, src))
        return out


cfg.layer_types = [full[i] for i in pick]
cfg.num_hidden_layers = 3
m = Qwen3_5ForCausalLM(cfg).to(torch.bfloat16)
# the real weights of the three layers, the last norm and the table
import json, struct
import numpy as np
want = {}
for name in sorted(os.listdir(path)):
    if name.endswith(".safetensors"):
        p = os.path.join(path, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    want[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])
sd = m.state_dict()
with torch.no_grad():
    for k in sd:
        src = k
        if k.startswith("model.layers."):
            i = int(k.split(".")[2]); src = k.replace(f"layers.{i}.", f"layers.{pick[i]}.", 1)
        if src == "lm_head.weight":
            continue
        p, o, dt, sh = want[src]
        a = np.memmap(p, dtype="<i2" if dt == "BF16" else "<f4", mode="r", offset=o, shape=tuple(sh))
        t = torch.from_numpy(np.array(a))
        sd[k].copy_(t.view(torch.bfloat16) if dt == "BF16" else t)
m = m.eval().to(dev)
ca = DynamicCache(config=cfg)
GO = 248320
with torch.no_grad():
    for t in (1000, 2000, 248059):
        m(input_ids=torch.tensor([[t]], device=dev), cache=ca, use_cache=True)
    tr = Trace()
    marks = {}
    hs = []
    def mark(name):
        def pre(mod, a, k=None): marks[len(tr.rows)] = marks.get(len(tr.rows), "") + " >> " + name
        return pre
    for i, l in enumerate(m.model.layers):
        kind = ("machine layer" if pick[i] < 11 else "original, " + full[pick[i]])
        for sub, mod in l.named_children():
            hs.append(mod.register_forward_pre_hook(mark(f"{kind} {pick[i]}: {sub}")))
    hs.append(m.model.norm.register_forward_pre_hook(mark("last norm")))
    hs.append(m.lm_head.register_forward_pre_hook(mark("scores")))
    with tr:
        tr.on = True
        out = m(input_ids=torch.tensor([[GO]], device=dev), cache=ca, use_cache=True)
        marks[len(tr.rows)] = " >> the choice at temperature 0.7 as in generate"
        s = out.logits[:, -1].to(copy=True, dtype=torch.float32)
        s = TemperatureLogitsWarper(0.7)(None, s)
        p = torch.nn.functional.softmax(s, dim=-1)
        t = torch.multinomial(p, num_samples=1)
        tr.on = False
for i, (n, a, o, src) in enumerate(tr.rows):
    if i in marks: print(marks[i])
    print(f"{i:4d} {n:38s} {' '.join(a)}  ->  {' '.join(o)}    from {', '.join(map(str, src))}")
print("operators", len(tr.rows), "; any 64-bit number:", sum(any(x.startswith("D") for x in a + o) for _, a, o, _ in tr.rows))
