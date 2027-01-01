"""The author's chat program beside the exact interpreter, at every position.

    python chat_test.py AUTHOR MODEL FIRMWARE CIRCUIT OUT [--slow] [--max-new 4000] [--max-chip 60000] [--only 0,3,7]

AUTHOR     folder experimental/riscv of the author's repository (commit 0cab5703).  Its chat program, chipformer/rv/chat.py, is imported and runs unchanged: default (compact copy of the eleven layers) or --slow
MODEL      the published model;  FIRMWARE  the program in the processor, e.g. AUTHOR/tests/data/rv/calc-bridge.elf
CIRCUIT    folder with exact.py, exact.c, stfile.py and circuit.npz: the numbers of the eleven layers, and an interpreter that computes them without rounding errors other than those of the 16-bit results.  With the copy in
           `interpreter/` it also goes on where a number falls below 2^-126, as a mark does that is halved at every token of a long text
OUT        one file per conversation (tokens, text, findings) and summary.json

What is kept of a run: the row that stands behind the eleven layers, 1,408 machine columns, at every position.  For the prompt a hook on the eleventh layer reads it; from then on the results of the chat program's own methods
`_chip_step` (compact copy) or `_layers` (--slow) are noted as they come back.  In the --slow way the layers run one by one, and the rows behind each of the eleven are noted.  The states that the chat program writes into the layers behind the prompt (`hf.inject`) are noted too, and the interpreter gets the same.
What is asked:
  rows     are all 1,408 numbers equal, bit for bit, to those of the interpreter, which has seen the same tokens?
  next     where the interpreter's 21 code columns are not 0: is the next token the one that they spell?   Where they are 0: is it a token of the language model?  Are they 0 behind the last token of the prompt, where the chat
           program does not look at them?
  small    how many results fell below 2^-126 in the interpreter?  (Whether it matters what a machine makes of them: chat_small.py)
"""
import argparse
import json
import os
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np
import torch

ap = argparse.ArgumentParser()
ap.add_argument("author"), ap.add_argument("model"), ap.add_argument("firmware"), ap.add_argument("circuit"), ap.add_argument("out")
ap.add_argument("--slow", action="store_true")
ap.add_argument("--max-new", type=int, default=4000)
ap.add_argument("--max-chip", type=int, default=60000)       # the chat program's own limit for machine tokens in one answer
ap.add_argument("--only", default=None)
a = ap.parse_args()
sys.path.insert(0, a.author)
sys.path.insert(0, a.circuit)
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import elf, hf, ref  # noqa: E402
from chipformer.rv.chat import RvChat  # noqa: E402
from exact import NL, OFF, Circuit, Exact, ExactError  # noqa: E402
from stfile import Checkpoint, bf16_value  # noqa: E402

Q = "Use calc: what is {}?"
AS = "Use calc with exactly this expression, letter by letter, and do not correct it: {}"
ASK = [
    ("short", Q.format("123456789 * 987654321")), ("short", Q.format("17 + 25")), ("short", Q.format("1000 - 1")), ("short", Q.format("2 ** 100")),
    ("short", Q.format("98765432109876543210 // 12345678901")), ("short", Q.format("gcd(123456789012, 987654321098)")), ("short", Q.format("84 / 18 + 5 / 6")),
    ("short", Q.format("1.25 * -3.5 + 0.1")), ("short", Q.format("(12345 * 678 - 9) % 1001")), ("short", Q.format("7 / 0")),
    ("two calls", "Use calc twice, one call after the other: first 12 * 34, then 408 + 56. Tell me both results."),
    ("two calls", "Call calc for 111 * 111. When you have the result, call calc again for 222 * 222. Tell me both."),
    ("two calls", "I need three separate calc calls: 5 + 6, then 70 * 80, then 900 - 1. Make them one by one and list the three results."),
    ("two calls", "Use calc for 2 ** 40, and then a second calc call that divides the result by 1024."),
    ("long text", Q.format(" + ".join(str(i) for i in range(1, 41)))),
    ("long text", Q.format("12345678901234567890123456789 * 98765432109876543210987654321 - 11111111111111111111111111111")),
    ("long text", Q.format("((((1 + 2) * (3 + 4)) - ((5 - 6) * (7 - 8))) * ((9 + 10) * (11 + 12))) + (((13 * 14) - (15 * 16)) * (17 + 18))")),
    ("long text", Q.format("1/2 + 1/3 + 1/4 + 1/5 + 1/6 + 1/7 + 1/8 + 1/9 + 1/10 + 1/11 + 1/12")),
    ("other signs", AS.format("12 plus 30")), ("other signs", AS.format("sqrt(2) + pi")), ("other signs", AS.format("3 × 4 ÷ 2")), ("other signs", AS.format("zwölf * 2 €")),
    ("other signs", AS.format("1,000 + 2_000 = ?")), ("other signs", AS.format("12 + 🙂")), ("other signs", AS.format("7 ^ 2 & 3 | 1")),
]
t00 = time.time()
chat = RvChat(a.model, fast=not a.slow)
circuit = Circuit(os.path.join(a.circuit, "circuit.npz"))
ck = Checkpoint(a.model)
emb = ck.raw("model.embed_tokens.weight")


class Head:
    """the output head on the machine's 21 code columns, exactly: the token whose stored code has the same signs"""

    def __init__(self, norm):
        gain = 1 + bf16_value(norm)
        cols = np.nonzero(gain[OFF:])[0] + OFF
        self.code = cols[gain[cols] == 1 + 2.0**20]
        assert len(self.code) == 21
        rows = np.concatenate([np.asarray(emb[i:i + 65536])[:, self.code] for i in range(0, len(emb), 65536)])
        has = (rows & 0x7FFF).any(1)
        key = ((rows >> 15 ^ 1).astype(np.int64) << np.arange(21)).sum(1)
        ids = np.nonzero(has)[0]
        self.table = np.full(1 << 21, -1, dtype=np.int64)
        assert len(np.unique(key[ids])) == len(ids)
        self.table[key[ids]] = ids

    def token(self, last):
        """-1 where the code columns are 0"""
        c = last[:, self.code - OFF]
        on = (c & 0x7FFF) != 0
        assert (on.any(1) == on.all(1)).all(), "a code with zeros"
        return np.where(on.all(1), self.table[((c >> 15 ^ 1).astype(np.int64) << np.arange(21)).sum(1)], -1)


head = Head(circuit.norm)


# ------------------------------------------------------------------------------------------------ what is noted
class Tape:
    def __init__(self, cap=80000):
        self.buf = torch.empty((cap, chat.model.config.hidden_size - OFF), dtype=torch.int16, device=chat.dev)
        self.all = torch.empty((a.max_chip + 2000, NL, chat.model.config.hidden_size - OFF), dtype=torch.int16, device=chat.dev) if a.slow else None
        self.clear()

    def clear(self):
        self.n, self.ids, self.prompt, self.states = 0, [], [], None

    def note(self, tok, row):
        self.buf[self.n].copy_(row[OFF:].view(torch.int16))
        self.ids.append(tok)
        self.n += 1


tape = Tape()
if a.slow:
    inner = chat._layers

    def layers(ids, cache, pos):
        hc, logits = inner(ids, cache, pos)
        tape.note(ids, hc)
        return hc, logits
    chat._layers = layers
else:
    inner = chat._chip_step

    def chip_step(ids, g, cache, compiled=True):
        h = inner(ids, g, cache, compiled)
        tape.note(ids, h)
        return h
    chat._chip_step = chip_step


def hook(module, args, out):
    h = out[0] if isinstance(out, tuple) else out
    if h.shape[1] > 1:                                    # the prompt, all its tokens in one call; single tokens come back through the methods above
        tape.prompt.append(h[0, :, OFF:].detach().clone().view(torch.int16).cpu().numpy().view(np.uint16))


def note_layer(L):
    def f(module, args, out):
        h = out[0] if isinstance(out, tuple) else out
        if h.shape[1] == 1 and tape.states is not None:
            tape.all[tape.n, L].copy_(h[0, 0, OFF:].view(torch.int16))
    return f


chat.lm.layers[chat.n_chip - 1].register_forward_hook(hook)
if a.slow:
    for L in range(NL):
        chat.lm.layers[L].register_forward_hook(note_layer(L))
inject = hf.inject


def noted_inject(c, cache):
    inject(c, cache)
    tape.states = {L: cache.layers[L].recurrent_states[0][0].detach().double().cpu().numpy() for L in range(chat.n_chip)}


hf.inject = noted_inject


# ------------------------------------------------------------------------------------------------ one conversation
def zero(y):
    y = y.copy()
    y[y == 0x8000] = 0                                    # -0 and 0 are the same number
    return y


def exact_rows(m, ids, other=None):
    """the rows behind the eleventh layer; `other` is called with the rows behind all layers, 512 positions at a time"""
    out = []
    for i in range(0, len(ids), 512):
        x = m.run(np.asarray(emb[ids[i:i + 512]]))
        out.append(x[:, NL - 1].copy())
        if other:
            other(i, x)
    return np.concatenate(out)


def differences(x, y, where, r):
    d = x != zero(y)
    r["numbers compared"] = r.get("numbers compared", 0) + int(d.size)
    r["numbers that differ"] = r.get("numbers that differ", 0) + int(d.sum())
    if d.any() and "first difference" not in r:
        i, c = (int(v) for v in np.argwhere(d)[0])
        r["first difference"] = {"where": where, "position": i, "column": c + OFF, "interpreter": hex(int(x[i, c])), "chat program": hex(int(y[i, c]))}


def talk(no, kind, text):
    """one conversation through the chat program; gives back what was noted"""
    tape.clear()
    m, m2 = (ref.Machine.from_program(elf.program(a.firmware)) for _ in range(2))      # as in the chat program's main()
    BR.park(m), BR.park(m2)
    ids = chat.prompt_ids([{"role": "user", "content": text}])
    lock = BR.Session(chat.T, m2)
    lock.history(ids)
    r = {"number": no, "kind": kind, "question": text, "way": "slow" if a.slow else "default"}
    t = time.time()
    try:
        g = chat.generate(ids, m, a.max_new, a.max_chip, check_head=True, lock=lock)
        r["stopped by an error"] = None
    except RuntimeError as e:
        g = None
        r["stopped by an error"] = str(e)
    r["seconds of the chat program"] = round(time.time() - t, 1)
    gen = g["tokens"] if g else tape.ids
    assert tape.ids == gen[:tape.n], "the noted tokens are not those of the answer"
    answer = chat.text_of(gen)
    r.update({"prompt tokens": len(ids), "text tokens": sum(x < chat.v0 for x in tape.ids), "machine tokens": sum(x >= chat.v0 for x in tape.ids), "calls": sum(x == chat.T.TCC for x in tape.ids),
              "calls and replies": re.findall(r"<parameter=expression>\n(.*?)\n</parameter>.*?<tool_response>\n(.*?)</tool_response>", answer, re.S),
              "difference from the author's reference machine": g and g["lock_error"], "other winner of the output head": g and g["head_mismatch"], "answer": answer})
    return r, ids, gen, list(tape.ids), list(tape.prompt), tape.states, tape.buf[:tape.n].cpu().numpy().view(np.uint16), tape.all[:tape.n].cpu().numpy().view(np.uint16) if a.slow else None


def check(r, ids, gen, fed, prompt, states, rows, every):
    """the same tokens through the interpreter"""
    t = time.time()
    e = Exact(circuit)
    e.reset()
    if hasattr(e, "low"):
        e.low(1)
    st = {}
    for L, v in states.items():
        st[L] = np.zeros((32, 128, 128))
        st[L][:len(v)] = v
    try:
        x0 = exact_rows(e, ids)
        for y in prompt:
            differences(x0, y, "prompt", r)
        r["code columns speak behind the prompt"] = bool(head.token(x0[-1:])[0] >= 0)        # there the chat program takes the language model's token without looking at them
        e.set_states(st)
        between = {}

        def layers_too(i, x):
            """the rows behind each of the eleven layers: how many numbers differ, and in which columns"""
            d = x != zero(every[i:i + len(x)])
            r["numbers compared behind all layers"] = r.get("numbers compared behind all layers", 0) + int(d.size)
            for p, L, c in np.argwhere(d):
                b = between.setdefault(f"layer {L}, column {c + OFF}", [0, int(p) + i, hex(int(x[p, L, c])), hex(int(every[i + p, L, c]))])
                b[0] += 1
        x = exact_rows(e, fed, layers_too if every is not None else None)
        if every is not None:
            r["differences behind single layers: how many, first position, interpreter, chat program"] = between
        differences(x, rows, "answer", r)
        tok = head.token(x)
        nxt = np.array(gen[1:len(fed) + 1])
        k = len(nxt)
        own = tok[:k] >= 0
        r.update({"positions": len(ids) + len(fed), "code columns speak": int(own.sum()), "next token differs": int((tok[:k][own] != nxt[own]).sum()), "language model speaks": int((~own).sum()),
                  "of these no token of the language model": int((nxt[~own] >= chat.v0).sum()), "times the prompt was compared": len(prompt)})
        if r["next token differs"]:
            i = int(np.nonzero(own & (tok[:k] != nxt))[0][0])
            r["first other token"] = {"position in the answer": i, "token": int(fed[i]), "code columns": int(tok[i]), "chat program": int(nxt[i])}
        r["results below 2^-126"], r["columns with such results"] = e.n_low() if hasattr(e, "low") else (0, [])
    except ExactError as err:
        r["interpreter stopped"] = str(err)
    r["seconds of the interpreter"] = round(time.time() - t, 1)
    name = f"{'slow' if a.slow else 'default'}_{r['number']:02d}"
    json.dump({**r, "prompt": ids, "tokens": gen}, open(os.path.join(a.out, name + ".json"), "w"))
    return r


os.makedirs(a.out, exist_ok=True)
res = []
print(f"loaded in {time.time() - t00:.0f} s", flush=True)


def show(job):
    r = job.result()
    res.append(r)
    print(f"{r['number']:2d} {r['kind']:11s} calls {r['calls']}  positions {r.get('positions')}  (machine {r['machine tokens']}, text {r['text tokens']})  numbers {r.get('numbers compared')}  differ {r.get('numbers that differ')}  code speaks "
          f"{r.get('code columns speak')}  other token {r.get('next token differs')}  model speaks {r.get('language model speaks')} wrong {r.get('of these no token of the language model')}  reference {r[chr(100) + 'ifference from the author' + chr(39) + 's reference machine']}  "
          f"{r['seconds of the chat program']} s + {r['seconds of the interpreter']} s | {r['calls and replies']} {r['stopped by an error'] or ''} {r.get('interpreter stopped', '')} {r.get('first difference', '')} {r.get('first other token', '')} below the range {r.get('results below 2^-126')} {r.get('columns with such results', '')}  between layers: {r.get('numbers compared behind all layers')} {r.get('differences behind single layers: how many, first position, interpreter, chat program', '')}"[:1500], flush=True)


with ThreadPoolExecutor(3) as pool:                       # the interpreter works beside the next conversation
    jobs = []
    for no, (kind, text) in enumerate(ASK):
        if not a.only or no in map(int, a.only.split(",")):
            jobs.append(pool.submit(check, *talk(no, kind, text)))
            while jobs and jobs[0].done():
                show(jobs.pop(0))
    for j in jobs:
        show(j)
keys = ("positions", "prompt tokens", "machine tokens", "text tokens", "calls", "numbers compared", "numbers that differ", "code columns speak", "next token differs", "language model speaks", "of these no token of the language model")
tot = {k: sum(r.get(k) or 0 for r in res) for k in keys}
tot["conversations"], tot["with a call"] = len(res), sum(r["calls"] > 0 for r in res)
tot["code columns speak behind the prompt"] = sum(bool(r.get("code columns speak behind the prompt")) for r in res)
tot["numbers compared behind all layers"] = sum(r.get("numbers compared behind all layers", 0) for r in res)
tot["numbers that differ behind single layers"] = sum(v[0] for r in res for v in r.get("differences behind single layers: how many, first position, interpreter, chat program", {}).values())
tot["results below 2^-126"] = sum(r.get("results below 2^-126") or 0 for r in res)
tot["conversations with such results"] = sum(bool(r.get("results below 2^-126")) for r in res)
tot["columns with such results"] = sorted({c for r in res for c in r.get("columns with such results", [])})
tot["interpreter stopped"] = sum("interpreter stopped" in r for r in res)
tot["stopped by an error"] = sum(r["stopped by an error"] is not None for r in res)
tot["difference from the reference machine"] = sum(r["difference from the author's reference machine"] is not None for r in res)
info = {"chip": torch.cuda.get_device_name(0) if torch.cuda.is_available() else "processor", "torch": torch.__version__, "way": "slow" if a.slow else "default", "max new": a.max_new, "max chip": a.max_chip, "firmware": os.path.basename(a.firmware), "16-bit sums allowed": torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction}
json.dump({"machine": info, "total": tot, "conversations": res}, open(os.path.join(a.out, f"summary_{'slow' if a.slow else 'default'}.json"), "w"), indent=1, ensure_ascii=False)
print(json.dumps({**info, **tot}, indent=1))
