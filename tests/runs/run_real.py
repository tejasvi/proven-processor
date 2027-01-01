"""Run programs on the published model and keep the residual stream.

    python run_real.py MODEL_DIR PROGRAMS.jsonl OUT_DIR [--full] [--torch-default-sum] [--batch B] [--limit N] [--replay DIR] [--device cuda|cpu]
                       [--no-onednn] [--wide] [--float32] [--blocks K] [--tokens N] [--by-head]

The model is the stock Qwen3_5ForCausalLM (bfloat16) of the public transformers library.  Each program starts with a short text prefix
(the closing tag of a tool call, unless the program names other text), then the host writes the machine's states (code, data,
registers, program counter) into the cache, and the model generates its own tokens greedily, one at a time, starting from the start
token of a run.  Kept for every position: the token, the 1,408 machine columns after each of the first 11 layers (bit patterns).

Without --full only the first 11 layers are loaded; the next token is the one whose row of the embedding table (which is also the output
head) has the code that the 21 code columns spell after layer 11; afterwards the kept residuals go through the model's final norm and
its output head over the whole vocabulary, and the winning token must be the same.  With --full every token runs through all 43 layers
and the output head, and the next token is the winner over the whole vocabulary.  --by-head: the next token is the winner of the last norm
and the output head on the stream after layer 11.
"""
import argparse
import hashlib
import json
import os
import platform
import time

import numpy as np
import torch
from transformers import AutoConfig, DynamicCache, Qwen3_5ForCausalLM

import transformers
import rvhost as R
from run_common import CLOSE, states_of

N, H, OFF = 11, 3968, 2560


class Real:
    def __init__(self, path, full=False, default_sum=False, dev="cuda", onednn=True, wide=False, dtype=torch.bfloat16, blocks=0):
        torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = bool(default_sum)
        if not onednn:
            torch.backends.mkldnn.set_flags(False)
        self.cfg = AutoConfig.from_pretrained(path)
        self.full, self.dev = full, dev
        if not full:
            self.cfg.layer_types = self.cfg.layer_types[:N]
            self.cfg.num_hidden_layers = N
        t = time.time()
        self.model = Qwen3_5ForCausalLM.from_pretrained(path, config=self.cfg, dtype=dtype).to(dev).eval()
        self.lm = self.model.model
        self.wide = wide
        if wide:                                          # matrix products in 32 bits, their results rounded to 16 bits
            for m in self.model.modules():
                if isinstance(m, torch.nn.Linear):
                    m.w32 = m.weight.detach().float()
                    m.forward = lambda x, m=m: torch.nn.functional.linear(x.float(), m.w32).to(x.dtype)
        if blocks:                                        # what one processor's library does: the running sum of a row is stored in 16 bits behind every block of columns
            for m in self.model.modules():
                if isinstance(m, torch.nn.Linear):
                    c = m.weight.shape[1]
                    k = -(-(-(-c // -(-c // blocks))) // 4) * 4
                    m.parts = [(a, m.weight.detach()[:, a:a + k].float()) for a in range(0, c, k)]
                    m.forward = lambda x, m=m: self.blockwise(x, m.parts)
        self.load_s = time.time() - t
        assert self.model.lm_head.weight is self.lm.embed_tokens.weight or torch.equal(self.model.lm_head.weight[:9], self.lm.embed_tokens.weight[:9])
        gain = 1 + self.lm.norm.weight.float()
        cols = torch.nonzero(gain[OFF:] != 0).flatten() + OFF
        self.code = cols[gain[cols] == 1 + 2.0**20]       # the 21 code columns
        self.tau = cols[gain[cols] != 1 + 2.0**20]        # one more column that the output head reads
        assert len(self.code) == 21 and len(self.tau) == 1
        rows = self.lm.embed_tokens.weight[:, self.code]
        has = (rows != 0).all(1)
        assert not (rows[~has] != 0).any()
        self.pow = 2 ** torch.arange(21, device=dev)
        key = ((rows > 0).long() * self.pow).sum(1)
        ids = torch.nonzero(has).flatten()
        assert len(torch.unique(key[ids])) == len(ids), "two tokens with one code"
        self.table = torch.full((1 << 21,), -1, dtype=torch.long, device=dev)
        self.table[key[ids]] = ids
        self.n_coded = len(ids)

    @staticmethod
    def blockwise(x, parts):
        s = 0
        for a, w in parts:
            s = (s + torch.nn.functional.linear(x[..., a:a + w.shape[1]].float(), w)).to(torch.bfloat16).float()
        return s.to(x.dtype)

    def settings(self):
        b = torch.backends
        if self.dev == "cpu":
            return {"torch": torch.__version__, "transformers": transformers.__version__, "device": "cpu", "cpu": self.cpu_name(), "arch": platform.machine(),
                    "threads": torch.get_num_threads(), "onednn": bool(b.mkldnn.is_available() and torch._C._get_mkldnn_enabled()), "linear_layers_in_32_bits": self.wide,
                    "python": platform.python_version(), "dtype": str(self.model.dtype), "layers": len(self.lm.layers),
                    "onednn_variables": {k: v for k, v in os.environ.items() if k.startswith(("ONEDNN_", "DNNL_", "ARM_COMPUTE"))}}
        return {"torch": torch.__version__, "cuda": torch.version.cuda, "cudnn": b.cudnn.version(), "transformers": transformers.__version__,
                "gpu": torch.cuda.get_device_name(0), "driver": os.popen("nvidia-smi --query-gpu=driver_version --format=csv,noheader").read().strip(),
                "python": platform.python_version(), "dtype": str(self.model.dtype), "layers": len(self.lm.layers),
                "allow_bf16_reduced_precision_reduction": b.cuda.matmul.allow_bf16_reduced_precision_reduction,
                "allow_tf32": b.cuda.matmul.allow_tf32, "cudnn_enabled": b.cudnn.enabled, "cudnn_benchmark": b.cudnn.benchmark,
                "deterministic": torch.are_deterministic_algorithms_enabled(), "attention": self.cfg._attn_implementation,
                "kernels": {f: getattr(__import__("transformers.models.qwen3_5.modeling_qwen3_5", fromlist=["x"]), f).__module__
                            for f in ("torch_recurrent_gated_delta_rule", "torch_chunk_gated_delta_rule", "causal_conv1d_update")},
                "is_flash_linear_attention_available": self._has("fla"), "is_causal_conv1d_available": self._has("causal_conv1d")}

    @staticmethod
    def cpu_name():
        r = os.popen("lscpu").read().split("\n")
        return " ".join(x.split(":")[1].strip() for x in r if x.startswith(("Vendor ID", "Model name")))

    @staticmethod
    def _has(m):
        import importlib.util
        return importlib.util.find_spec(m) is not None

    def inject(self, cache, batch):
        """batch: one state dictionary per row; written over the recurrent states of the first 11 layers."""
        for L in range(N):
            st = cache.layers[L].recurrent_states[0]
            assert st.dtype == torch.float32 and st.shape == (len(batch), 32, 128, 128), (st.dtype, st.shape)
            for b, S in enumerate(batch):
                st[b].copy_(torch.from_numpy(S[L]).to(self.dev, torch.float32))

    def layers(self, ids, cache, rec):
        """One step of the first 11 layers: ids B x T; rec(l, h) is called with the residual after layer l."""
        h = e = self.lm.embed_tokens(ids)
        for l in range(N):
            h = self.lm.layers[l](h, position_embeddings=None, attention_mask=None, position_ids=None, cache=cache)
            rec(l, h, e)
        return h

    @torch.no_grad()
    def generate(self, progs, max_tokens, check=32, by_head=False):
        """Greedy decoding of len(progs) programs side by side (same prefix length).  Returns per program (ids, residuals)."""
        B = len(progs)
        pre = torch.tensor([p.get("prefix", [CLOSE]) for p in progs], device=self.dev)
        n0 = pre.shape[1]
        cache = DynamicCache(config=self.cfg)
        na = len(progs[0].get("after", []))
        res = torch.zeros((max_tokens + n0 + na, N, B, H - OFF), dtype=torch.bfloat16, device=self.dev)
        ids = torch.full((max_tokens + n0 + na, B), -1, dtype=torch.long, device=self.dev)
        win = torch.full((max_tokens + n0 + na, B), -1, dtype=torch.long, device=self.dev)
        text_ok = torch.ones((), dtype=torch.bool, device=self.dev)
        pos = [0]

        def rec(l, h, e):
            nonlocal text_ok
            T = h.shape[1]
            res[pos[0]:pos[0] + T, l] = h[:, :, OFF:].transpose(0, 1)
            text_ok = text_ok & (h[:, :, :OFF] == e[:, :, :OFF]).all()

        hooks = []
        if self.full:
            emb = {}
            hooks.append(self.lm.embed_tokens.register_forward_hook(lambda m, i, o: emb.__setitem__("e", o)))
            for l in range(N):
                hooks.append(self.lm.layers[l].register_forward_hook(lambda m, i, o, l=l: rec(l, o, emb["e"])))

        def step(x):
            w = None
            if self.full:
                out = self.model(input_ids=x, cache=cache, use_cache=True)
                w = out.logits.argmax(-1)
                win[pos[0]:pos[0] + x.shape[1]] = w.transpose(0, 1)
                h = res[pos[0] + x.shape[1] - 1, N - 1]
            else:
                h = self.layers(x, cache, rec)[:, -1]
                if by_head:                               # the last norm and the output head on the residual after layer 11
                    w = self.model.lm_head(self.lm.norm(h[:, None])).argmax(-1)
                    win[pos[0]] = w[:, -1]
                h = h[:, OFF:]
            ids[pos[0]:pos[0] + x.shape[1]] = x.transpose(0, 1)
            pos[0] += x.shape[1]
            if w is not None:
                return w[:, -1]
            c = h[:, self.code - OFF]
            t = self.table[((c > 0).long() * self.pow).sum(1)]
            return torch.where((c != 0).all(1), t, -1)

        for i in range(n0):
            nxt = step(pre[:, i:i + 1])
        self.inject(cache, [states_of(p) for p in progs])
        self.first = nxt.tolist()                         # the machine's answer to the prefix
        end = torch.zeros(B, dtype=torch.bool, device=self.dev)
        for x in torch.tensor([p.get("after", []) for p in progs], dtype=torch.long, device=self.dev).T:   # text fed after the states are written
            nxt = step(x[:, None])
        for t in range(max_tokens):
            x = torch.where(nxt < 0, torch.full_like(nxt, R.TOK0 + R.N_TOK), nxt)   # past the end: a row of zeros
            end = end | (x == R.TOK0 + R.T("HALT")) | (nxt < 0)
            nxt = step(x[:, None])
            if t % check == check - 1 and bool(end.all()):
                break
        for h in hooks:
            h.remove()
        n = pos[0]
        ids_, win_ = ids[:n].cpu().numpy(), win[:n].cpu().numpy()
        out = []
        for b in range(B):
            stop = np.nonzero(ids_[n0:, b] == R.TOK0 + R.T("HALT"))[0]
            m = n0 + int(stop[0]) + 1 if len(stop) else n
            r = res[:m, :, b].contiguous()
            head = self.head(ids[:m, b], r[:, N - 1]) if not by_head else win_[:m, b]
            out.append({"ids": ids_[:m, b], "resid": r.view(torch.int16).cpu().numpy().view(np.uint16), "head": head,
                        "win": win_[:m, b] if self.full or by_head else None, "halted": bool(len(stop))})
        self.text_ok = bool(text_ok)
        return out

    @torch.no_grad()
    def replay(self, p, tokens):
        """The tokens of an earlier run through the first 11 layers in one call after the prefix: the library's chunked prefill path."""
        n0 = len(p.get("prefix", [CLOSE]))
        ids = torch.from_numpy(np.asarray(tokens)).to(self.dev)
        cache = DynamicCache(config=self.cfg)
        res = torch.zeros((len(ids), N, H - OFF), dtype=torch.bfloat16, device=self.dev)
        ok = []

        def run(a, b):
            def rec(l, h, e):
                res[a:b, l] = h[0, :, OFF:]
                ok.append((h[:, :, :OFF] == e[:, :, :OFF]).all())
            self.layers(ids[None, a:b], cache, rec)
        for i in range(n0):
            run(i, i + 1)
        self.inject(cache, [states_of(p)])
        run(n0, len(ids))
        self.text_ok = all(bool(x) for x in ok)
        return {"ids": np.asarray(tokens), "resid": res.view(torch.int16).cpu().numpy().view(np.uint16), "head": self.head(ids, res[:, N - 1]),
                "win": None, "halted": bool(tokens[-1] == R.TOK0 + R.T("HALT"))}

    @torch.no_grad()
    def head(self, ids, h):
        """The winner of the final norm and the output head on the residual after layer 11 (text columns from the embedding)."""
        w = []
        step = 128 if self.dev == "cuda" else 1
        for a in range(0, len(ids), step):
            x = torch.cat([self.lm.embed_tokens.weight[ids[a:a + step], :OFF], h[a:a + step].to(self.lm.embed_tokens.weight.dtype)], 1)
            w.append(self.model.lm_head(self.lm.norm(x[None]))[0].argmax(-1))
        return torch.cat(w).cpu().numpy()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("model")
    ap.add_argument("programs")
    ap.add_argument("out")
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--torch-default-sum", action="store_true")
    ap.add_argument("--batch", type=int, default=1)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--replay", default=None, help="folder of an earlier run: its tokens go through the layers in one call (chunked prefill)")
    ap.add_argument("--device", default="cuda")
    ap.add_argument("--no-onednn", action="store_true", help="processor only: matrix products without the oneDNN library")
    ap.add_argument("--wide", action="store_true", help="matrix products in 32 bits, results rounded to 16 bits")
    ap.add_argument("--float32", action="store_true", help="the whole model in 32 bits")
    ap.add_argument("--tokens", type=int, default=0, help="at most this many tokens of each program")
    ap.add_argument("--blocks", type=int, default=0, help="imitate a processor that keeps the sum of a row in 16 bits between blocks of at most this many columns")
    ap.add_argument("--by-head", action="store_true", help="with 11 layers: the next token is the winner of the last norm and the output head on the stream after layer 11")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    r = Real(a.model, a.full, a.torch_default_sum, a.device, not a.no_onednn, a.wide, torch.float32 if a.float32 else torch.bfloat16, a.blocks)
    s = r.settings()
    s.update(load_seconds=round(r.load_s, 1), replay=a.replay and os.path.basename(a.replay.rstrip("/")), tokens_with_a_code=r.n_coded, batch=a.batch, programs=os.path.basename(a.programs),
             programs_sha256=hashlib.sha256(open(a.programs, "rb").read()).hexdigest())
    json.dump(s, open(os.path.join(a.out, "settings.json"), "w"), indent=1)
    print(json.dumps(s), flush=True)
    progs = [json.loads(x) for x in open(a.programs)]
    if a.limit:
        progs = progs[:a.limit]
    todo = [p for p in progs if not os.path.exists(os.path.join(a.out, p["name"] + ".npz"))]
    log = open(os.path.join(a.out, "runs.tsv"), "a")
    total = 0
    for i in range(0, len(todo), a.batch):
        ps = todo[i:i + a.batch]
        t = time.time()
        if a.replay:
            out = [r.replay(p, np.load(os.path.join(a.replay, p["name"] + ".npz"))["ids"]) for p in ps]
        else:
            n = max(p["max_tokens"] for p in ps)
            out = r.generate(ps, min(n, a.tokens) if a.tokens else n, by_head=a.by_head)
        dt = time.time() - t
        for p, o in zip(ps, out):
            f = os.path.join(a.out, p["name"])
            np.save(f + ".resid.npy", o["resid"])
            np.savez(f + ".npz", ids=o["ids"], head=o["head"], win=o["win"] if o["win"] is not None else np.zeros(0))
            total += len(o["ids"])
            log.write(f"{p['name']}\t{len(o['ids'])}\t{int(o['halted'])}\t{int(r.text_ok)}\t{dt:.2f}\n")
        log.flush()
        print(f"{ps[0]['name']}: {sum(len(o['ids']) for o in out)} positions in {dt:.1f} s, halted {[o['halted'] for o in out]}, "
              f"text columns unchanged {r.text_ok}, total {total}", flush=True)


if __name__ == "__main__":
    main()
