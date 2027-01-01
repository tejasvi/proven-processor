"""Own light harness: the 11 machine layers of the published file in the public transformers implementation (bfloat16, one token at a time); the embedding
table stays in main memory, and the winner over the whole vocabulary is taken over the 22 machine columns that the final norm lets through (all others count 0)."""
import json, os, struct
import numpy as np
import torch
from transformers import AutoConfig, DynamicCache, Qwen3_5ForCausalLM

TOK0, NMACH = 248320, 230324


class Real:
    def __init__(self, path, dev="cuda", limit_gb=6.3):
        if dev == "cuda":
            torch.cuda.set_per_process_memory_fraction(min(1.0, limit_gb * 2 ** 30 / torch.cuda.get_device_properties(0).total_memory))
        torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False
        cfg = AutoConfig.from_pretrained(path)
        cfg.layer_types = cfg.layer_types[:11]
        cfg.num_hidden_layers = 11
        m = Qwen3_5ForCausalLM.from_pretrained(path, config=cfg, dtype=torch.bfloat16).eval()
        self.cfg, self.dev, self.lm = cfg, dev, m.model
        self.emb = self.lm.embed_tokens.weight.data                        # stays on the CPU
        self.layers = self.lm.layers.to(dev)
        gain = 1 + self.lm.norm.weight.data.float()
        self.cols = torch.nonzero(gain[2560:] != 0).flatten() + 2560        # machine columns that the final norm lets through
        self.gain = gain
        self.norm = self.lm.norm.to(dev)
        self.head = self.emb[:, self.cols].to(dev)
        self.ncols = len(self.cols)

    @torch.no_grad()
    def step(self, ids, cache, watch=None):
        """ids: B token ids; returns the winning next tokens; watch(l, h): the stream behind layer l"""
        h = self.emb[ids.cpu()][:, None].to(self.dev)
        self.text = h[:, 0, :2560].abs().amax(1)
        for l, layer in enumerate(self.layers):
            h = layer(h, position_embeddings=None, attention_mask=None, position_ids=None, cache=cache)
            if watch:
                watch(l, h)
        y = self.norm(h)[:, 0]
        self.last = h[:, 0]
        return (y[:, self.cols] @ self.head.T).argmax(-1)

    def cache(self):
        return DynamicCache(config=self.cfg)

    def states(self, cache, b=0):
        """the recurrent states of one sequence: 11 x 32 x 128 x 128"""
        return np.stack([cache.layers[L].recurrent_states[0][b].float().cpu().numpy() for L in range(11)])

    def write(self, cache, b, S):
        for L in range(11):
            st = cache.layers[L].recurrent_states[0]
            assert st.dtype == torch.float32
            st[b].copy_(torch.from_numpy(np.asarray(S[L], dtype=np.float32)).to(self.dev))
