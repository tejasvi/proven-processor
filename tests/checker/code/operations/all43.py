"""The lines behind the machine (`LibGoes`, `LibScores`, and those of the sampler) on the whole published model: 43 layers, one token at a time, a program of my own behind ordinary text.  Every operator is caught and its result computed
again exactly, as in lines32.py.  Not looked at: what the original layers read from their states or from their keys and values (any numbers, in the definition), only that it is finite.
usage: python3 all43.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR TOKENS SEED          (DEFAULT=1: PyTorch's own setting for 16-bit sums)"""
import os, random, sys, time
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from torch.utils._python_dispatch import TorchDispatchMode
from transformers import AutoTokenizer, DynamicCache, Qwen3_5ForCausalLM
from transformers.generation.logits_process import TemperatureLogitsWarper
import emu, rvhost
from exact32 import VIEW, f32, first, function, look, note, now, report, rows
path, T, R = sys.argv[1], int(sys.argv[4]), random.Random(int(sys.argv[5]))
torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = bool(os.environ.get("DEFAULT"))
TOK0, CLOSE = 248320, 248059
m = Qwen3_5ForCausalLM.from_pretrained(path, dtype=torch.bfloat16).eval().to("cuda")
cfg = m.config
kinds = list(cfg.layer_types)
SKIP = {"sum.dim_IntList", "cos", "sin", "neg", "cat", "copy_", "zeros_like", "arange", "add_.Tensor", "lift_fresh", "embedding", "topk", "multinomial", "convolution"}
part = dict(name=None)


class Check(TorchDispatchMode):
    on = False

    def __torch_dispatch__(self, f, types, args=(), kwargs=None):
        out = f(*args, **(kwargs or {}))
        if self.on and part["name"]:
            n = f.name().replace("aten::", "")
            if n.split(".")[0] in VIEW or n in SKIP or "scaled_dot_product" in n or "softmax" in n:
                return out
            k = part["name"]
            if n == "mm":
                x, W = args
                if x.shape[0] != 1 or W.dim() != 2:
                    return out
                c = x[0].nonzero().flatten()
                line = k + ": rows " + str(W.shape[1])
                if len(c) == 0:
                    note(line, W.shape[1], int((out != 0).sum()), all_inputs_0=1)
                else:
                    w = W[c]
                    i, j = w.nonzero(as_tuple=True)
                    rows(line, w[i, j].double() * x[0][c[i]].double(), j, W.shape[1], out)
            elif n in ("mul.Tensor", "add.Tensor", "sub.Tensor", "pow.Tensor_Scalar", "mean.dim", "_to_copy", "silu", "sigmoid", "rsqrt"):
                if n == "_to_copy" and out.dtype != torch.bfloat16 or not out.is_floating_point():
                    return out
                look(k + ": " + n.split(".")[0], n, args, out)
            if out.is_floating_point() and not bool(torch.isfinite(out).all()):
                note(k + ": numbers that are not finite", int((~torch.isfinite(out)).sum()), int((~torch.isfinite(out)).sum()))
        return out


def name(s):
    return lambda *a: part.update(name=s)


for L, l in enumerate(m.model.layers):
    if L < 11:
        continue
    k = "recurrent" if kinds[L] == "linear_attention" else "full attention"
    l.register_forward_pre_hook(name(k + ", first norm"))
    (l.linear_attn if L in [i for i, q in enumerate(kinds) if q == "linear_attention"] else l.self_attn).register_forward_pre_hook(name(k + ", attention"))
    l.post_attention_layernorm.register_forward_pre_hook(name(k + ", second norm"))
    l.mlp.register_forward_pre_hook(name(k + ", feed-forward"))
    l.register_forward_hook(name(None))
m.model.norm.register_forward_pre_hook(name("last norm"))
m.lm_head.register_forward_pre_hook(name("scores"))
m.lm_head.register_forward_hook(name(None))
a = emu.asm
regs = [0] + [R.getrandbits(32) for _ in range(31)]
regs[1], regs[2] = 0x400, 0x20000
ram = np.array([R.getrandbits(32) for _ in range(8192)], dtype=np.int64)
drom = np.array([R.getrandbits(32) for _ in range(32768)], dtype=np.int64)
prog, w = {}, 200
for _ in range(150):
    c, hi = R.random(), R.randrange(8, 32)
    if c < 0.45:
        prog[w] = a(R.choice([*emu.F3R, *emu.F3M]), hi, R.randrange(32), R.randrange(32))
    elif c < 0.6:
        prog[w] = a(R.choice([*emu.F3I]), hi, R.randrange(32), R.randrange(-2048, 2048))
    elif c < 0.75:
        op = R.choice(["sb", "sh", "sw"]); k = 1 << emu.F3S[op]
        prog[w] = a(op, R.randrange(32), k * (R.randrange(0, 64) // k), 1)
    elif c < 0.9:
        op = R.choice([*emu.F3L]); k = 1 << (emu.F3L[op] & 3)
        prog[w] = a(op, hi, k * (R.randrange(0, 64) // k), R.choice([1, 2]))
    else:
        prog[w] = a(R.choice([*emu.F3B]), R.randrange(32), R.randrange(32), 4)
    w += 1
prog[w] = 0
rom = np.zeros(65536, dtype=np.int64)
for i, v in prog.items():
    rom[i] = emu.packed(v, 0x40000 + 4 * i)
tk = AutoTokenizer.from_pretrained(path)
ca = DynamicCache(config=cfg)
ck = Check()
TEMPS = [2.0 ** -16, 0.01, 0.7, 1.0, 1.9, 32.58, 60.0]


def choice(y, right):
    """the lines of the sampler: division by the temperature, greatest, difference, exponential, sum, share, against what the library gives"""
    part["name"] = None
    y = y.to(copy=True, dtype=torch.float32)
    for th in TEMPS:
        z = TemperatureLogitsWarper(th)(None, y) if th != 1.0 else y
        t32 = f32(th)
        c = f32(1 / t32)
        d = (y.double() / t32).float()
        i = (y.double() * c).float()
        ok_d, ok_i = bool((z == d).all()), bool((z == i).all())
        note("choice: scores / temperature", z.numel(), 0 if ok_d or ok_i else z.numel(), divided=ok_d, rounded_inverse=not ok_d and ok_i)
        g = z.max()
        e = (z.double() - g.double()).float()
        x = e.exp()
        note("choice: exp is 1 at 0, in 0..1 below, 0 from -128", x.numel(), int((x[e == 0] != 1).sum() + ((x < 0) | (x > 1)).sum() + (x[e <= -128] != 0).sum()), at_0=(e == 0).sum(), between=((e < 0) & (e > -128)).sum())
        s = x.double().sum()                                     # the terms are 0 or 1 here, so every order gives this
        p = torch.softmax(z, -1)
        note("choice: softmax line by line = softmax", p.numel(), int((p != (x.double() / s).float()).sum()), sum_is_1=s == 1)
        note("choice: only the right token has a probability", 1, int(not (p[0, right] == 1 and (p != 0).sum() == 1)))
        note("choice: drawn", 20, int((torch.multinomial(p, 20, replacement=True) != right).sum()))


with torch.no_grad():
    for t in tk("Please run this program on your processor and tell me the eight numbers that it writes.")["input_ids"] + [CLOSE]:
        nxt = m(input_ids=torch.tensor([[t]], device="cuda"), cache=ca, use_cache=True).logits[:, -1:].argmax(-1)
    S = rvhost.initial_states(regs, ram, rom, drom, 200)
    for L in range(11):
        ca.layers[L].recurrent_states[0][0].copy_(torch.from_numpy(np.asarray(S[L], dtype=np.float32)).to("cuda"))
    e = emu.Emu(dict(prog), ram.tolist(), drom.tolist(), {}, regs, 0x40000 + 800, 0)
    want = [emu.BASE["GO"]] + e.run(10 ** 6)
    got, t0 = [], time.time()
    with ck:
        for t in range(min(T, len(want) - 1)):
            now["t"] = t
            got.append(int(nxt) - TOK0)
            ck.on = True
            y = m(input_ids=nxt, cache=ca, use_cache=True).logits[:, -1]
            ck.on = False
            part["name"] = None
            nxt = y.argmax(-1, keepdim=True)
            choice(y, want[t + 1] + TOK0)
print("whole model on", torch.cuda.get_device_name(0), "torch", torch.__version__, "default setting" if os.environ.get("DEFAULT") else "", "; tokens", len(got), "as my emulator says:", got == want[:len(got)], "; seconds", round(time.time() - t0))
report()
