"""Every operator at every word of a recorded chat, computed again exactly: the eleven layers of the published file, the prompt read as `RvChat.generate` reads it, the author's loader, then the recorded tokens one by one.  At a word (a token of
the text: of the language model, a closing tag, a printed character, a new line) each of the 86 operators of a layer is caught and its result computed again (exact32_chat.py); the squares in front of each half layer are held against the word's own
2,560 numbers and the 1,408 machine columns; the mean against the same sum without the own numbers; and the stream's original columns behind each layer against the stored row.  At every token the code columns must name the recorded next token.
usage: python3 words32.py MODEL_DIR AUTHOR_DIR INFO_DIR RUN_CODE_DIR CHATS.json FIRMWARE_DIR cpu|cuda compact|library MOST_TOKENS NAME..."""
import json, os, sys, time
from pathlib import Path
from types import SimpleNamespace as N
import torch
from torch.utils._python_dispatch import TorchDispatchMode
model, author, info, run_code, chats, fw, dev, way, most = sys.argv[1:9] + [int(sys.argv[9])]
names = sys.argv[10:]
sys.path.insert(0, author); sys.path.insert(0, run_code)
from real11 import Real
from exact32_chat import VIEW, B, first, look, note, now, report
from chipformer.q35 import fast
from chipformer.q35.ir import Target
from chipformer.rv import bridge as BR, core, elf, hf, ref
from chipformer.rv.chat import RvChat
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lines32_chat.py")).read()
g = {}
exec(src[src.index("NORM = ["):src.index("assert len(LINES) == 86")], g)
LINES = g["LINES"]
V0, CLOSE = 248320, 248059
r = Real(model, dev)
fast.exact_matmuls()


class Wrap(torch.nn.Module):
    def __init__(self, inner):
        super().__init__()
        self.model = inner


if way == "compact":
    print("compact copy:", fast.compact(Wrap(r.lm), qwen=False, n_chip=11), flush=True)
cfg = json.loads((Path(info) / "config.json").read_text()); cfg = cfg.get("text_config", cfg)
T = BR.Text(Path(info) / "tokenizer.json")
c = core.build(Target(cfg["linear_num_key_heads"], cfg["linear_num_value_heads"], cfg["intermediate_size"]), T)
meta = json.loads((Path(info) / "chipformer.json").read_text())
dims = torch.tensor(meta["code_dims"], device=dev)
me = N(T=T, v0=V0)
own = {}                                                       # the word's own numbers, in 16 and in 32 bits
norm_at = [i for i, (op, line) in enumerate(LINES) if line == "norm: square"]
mean_at = [i for i, (op, line) in enumerate(LINES) if line == "norm: sum, inv, mean"]
count = dict(pads=0, zeros=0, views=0)


class Check(TorchDispatchMode):
    on = False

    def __torch_dispatch__(self, f, types, args=(), kwargs=None):
        out = f(*args, **(kwargs or {}))
        if self.on and now["i"] >= 0:
            n = f.name().replace("aten::", "")
            i = now["i"]
            if n.split(".")[0] in VIEW:
                count["views"] += 1
                return out
            if way == "compact" and n in ("constant_pad_nd", "pad"):
                x, lo, hi = args[0], args[1][0], args[1][1]
                count["pads"] += 1
                note("compact: rows of 0 put back", out.numel(), int((out[..., lo: out.shape[-1] - hi] != x).sum() + (out[..., :lo] != 0).sum() + (out[..., out.shape[-1] - hi:] != 0).sum()))
                return out
            if way == "compact" and i < 86 and LINES[i][0] == "mm" and n in ("new_zeros", "zeros"):
                count["zeros"] += 1
                note("compact: a matrix of zeros", out.numel(), int((out != 0).sum())); now["i"] = i + 1
                return out
            if i >= 86 or LINES[i][0] != n:
                first.append(("OTHER OPERATOR", now["t"], now["L"], i, n, LINES[i][0] if i < 86 else "")); note("order of the operators", 1, 1)
                return out
            note("order of the operators", 1, 0)
            if LINES[i][1]:
                look(LINES[i][1], n, args, out)
            if i in norm_at:                                   # what goes into the squares: the word's own numbers, and the machine columns
                x = args[0].reshape(-1)
                note("norm: the own numbers of the word go in as stored", 2560, int((x[:2560] != own["f"]).sum()))
                note("norm: numbers in the norm", x.numel(), int(x.numel() != 3968))
            if i in mean_at:                                   # the same mean without the own numbers
                x = args[0].reshape(-1).double()
                zero = x[2560:].sum().float().double()
                m = out.reshape(-1).double()
                same = bool((m == (zero / 3968).float().double()).any() or (m == (zero * torch.tensor(1 / 3968, dtype=torch.float32, device=x.device).double()).float().double()).any())
                note("norm: mean, the same as without the own numbers", 1, 0, the_same=same, it_is_2_to_the_74=bool((m == 2.0 ** 74).all()))
                own["most"] = max(own.get("most", 0.0), float(x[:2560].sum()))
            now["i"] = i + 1
        return out


ck = Check()
for L, l in enumerate(r.layers):
    l.register_forward_pre_hook(lambda m, i, L=L: now.update(L=L, i=0))

    def behind(m, i, o, L=L):
        seen = now["i"]
        now.update(i=-1)                                       # from here on the operators are mine
        if ck.on:
            note("layers with exactly 86 operators", 1, seen != 86)
            h = o[0] if isinstance(o, tuple) else o
            note("stream: the original columns stay as stored", 2560, int((h[0, 0, :2560] != own["b"]).sum()))
    l.register_forward_hook(behind)
d = json.load(open(chats))
kinds = dict(word=0, closing=0, printed=0, processor=0)
t0 = time.time()
with torch.no_grad():
    for ci, k in enumerate(d["conversations"]):
        name = k.get("name", f"chat_{ci}")
        if names and name not in names:
            continue
        m = ref.Machine.from_program(elf.program(f"{fw}/{k.get('firmware', 'calc-bridge-plain.elf')}"))
        BR.park(m)
        ca = r.cache()
        h = r.emb[torch.tensor(k["prompt"])][None].to(dev)     # the prompt through the eleven layers, all at once
        for layer in r.layers:
            h = layer(h, position_embeddings=None, attention_mask=None, position_ids=None, cache=ca)
        core.snapshot(c, m); hf.inject(c, ca)
        toks = k["tokens"][:most]
        bad = 0
        codes = []
        for p, t in enumerate(toks):
            word = t < V0
            if word:
                row = r.emb[t, :2560].to(dev)
                own.update(b=row, f=row.float())
            elif bool((r.emb[t, :2560] != 0).any()):
                first.append(("OWN NUMBERS AT A TOKEN OF THE PROCESSOR", t))
            now["t"] = p
            kinds["processor" if not word else "closing" if t == CLOSE else "printed" if p and toks[p - 1] >= V0 else "word"] += 1
            if word:
                with ck:
                    ck.on = True
                    r.step(torch.tensor([t]), ca)
                    ck.on = False
            else:
                now.update(i=-1)
                r.step(torch.tensor([t]), ca)
            codes.append(r.last[0][dims])
        for p, k_ in enumerate(torch.stack(codes).cpu()[:-1]):
            q = RvChat.code_token(me, k_)
            bad += (q is not None and q != toks[p + 1]) or (q is None and not (toks[p] < V0 and toks[p + 1] < V0))
        note("code columns: the next token is the recorded one", len(toks) - 1, bad)
        print(name, "tokens", len(toks), "of", len(k["tokens"]), "; words", sum(t < V0 for t in toks), "; other next token", bad, "; seconds", round(time.time() - t0), flush=True)
print("device", dev, torch.cuda.get_device_name(0) if dev == "cuda" else "", "torch", torch.__version__, "; way:", way, "; words of the language model", kinds["word"], "closing tags", kinds["closing"], "printed characters and new lines", kinds["printed"],
      "tokens of the processor, not checked by operator", kinds["processor"], "; greatest sum of the squares of own numbers", own.get("most"), "; views", count["views"], "pads", count["pads"], "products with an empty block", count["zeros"])
report()
