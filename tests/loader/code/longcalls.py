"""Tool calls longer than the text buffer: programs, and the comparison of what the published model did with the exact circuit.

usage: longcalls.py make OUT.jsonl TOKENIZER.json REALRUN_DIR
       longcalls.py free PROGRAMS.jsonl OUT.json MODEL_DIR CIRCUIT_CODE_DIR CIRCUIT.npz REALRUN_DIR          the circuit alone writes the tokens
       longcalls.py compare PROGRAMS.jsonl OUT.json MODEL_DIR CIRCUIT_CODE_DIR CIRCUIT.npz REALRUN_DIR RUN_DIR   the model's run (../../runs/run_real.py --full) against the circuit
       longcalls.py table   COMPARED.json ...                                    the table of LONGCALLS.md
       longcalls.py counter OUT.tsv MODEL_DIR REALRUN_DIR cuda|cpu TOKENS    the counter itself inside the second layer of the published model, token by token

In the circuit the layers count the text tokens of an open tool call as 2^-k.  The exact interpreter (../../circuit) stops at the 127th token, where a product with 2^-k is no 16-bit
number any more; from there on the comparison holds the counter in the interpreter: 2^-125 before a token, 2^-126 behind it.  Nothing but the columns of the counter itself may then differ.
"""
import json
import os
import random
import sys

import numpy as np

HOLD = 125
LENGTHS = [79, 80, 81, 82, 88, 89, 90, 96, 100, 110, 112, 118, 119, 120, 125, 126, 127, 128, 133, 134, 140, 141, 148, 149, 150, 155, 156, 157, 158, 200, 256, 300, 350, 400]
OPEN, CLOSE = 248058, 248059
READ = """
li t0, 0x8010
li t3, 0x8510
li a5, 16777619
li s0, 0x811C9DC5
loop:
lw t1, 0(t0)
xor s0, s0, t1
mul s0, s0, a5
addi t0, t0, STEP
bltu t0, t3, loop
sw s0, 64(zero)
li s1, 28
next:
srl t1, s0, s1
andi t1, t1, 15
li t2, 10
addi t1, t1, 48
li t4, 58
bltu t1, t4, print
addi t1, t1, 39
print:
putc t1
addi s1, s1, -4
bge s1, zero, next
lw s2, 64(zero)
lbu s3, -1(t3)
lhu s4, -16(t3)
exit
"""
ENGLISH = ("The lighthouse keeper wrote down the weather every evening, and every morning the harbour master copied the page. In March the wind came from the north; "
           "the boats stayed in, the nets were mended and somebody painted the old crane. By the end of the month there were 31 pages, 14 of them with rain, 9 with fog, "
           "and one on which nothing was written but a question mark. Nobody could say what had happened that night. ")
CODE = ("def merge(a, b):\n    out, i, j = [], 0, 0\n    while i < len(a) and j < len(b):\n        if a[i] <= b[j]:\n            out.append(a[i]); i += 1\n        else:\n"
        "            out.append(b[j]); j += 1\n    return out + a[i:] + b[j:]\n\nassert merge([1, 4, 9], [2, 3, 10]) == [1, 2, 3, 4, 9, 10]\n")
MIXED = "Größe 42 µm — 東京の天気は晴れ、気温は 21 度。 Привет, мир! 🙂🚀 x² + y² = z², naïve café; \t tab, «quotes» … 你好，世界 "


def make(out, tokenizer, realrun):
    sys.path.insert(0, realrun)
    import gen
    import ordinary
    import rvhost as R
    from tokenizers import Tokenizer

    from loader_rows import token_bytes

    tok, byt = Tokenizer.from_file(tokenizer), token_bytes(tokenizer)
    enc = lambda s: tok.encode(s, add_special_tokens=False).ids
    r = random.Random(20270101)
    prefix = enc("<|im_start|>user\nPlease work this out with the tool.<|im_end|>\n<|im_start|>assistant\n")

    def call(kind, n):
        if kind == "expression":
            head, tail = enc("\n<function=calc>\n<parameter=expression>\n"), enc("\n</parameter>\n</function>\n")
            return head + [enc(r.choice("0123456789"))[0] for _ in range(n - len(head) - len(tail))] + tail
        if kind == "random":
            return [r.randrange(248040) for _ in range(n)]
        s = {"words": '\n{"name": "note", "arguments": {"text": "' + ENGLISH * 9, "code": "\n<function=run>\n<parameter=source>\n" + CODE * 9, "mixed": "\n" + MIXED * 20}[kind]
        k = r.randrange(20)
        ids = enc(s)[k:k + n]
        assert len(ids) == n
        return ids

    class Gen(gen.Gen):
        def text(self, g):
            self.p.update(NOW)
            self.p["regs"][self.ptr[1]] = self.address(2)
            self.p["regs"][self.ptr[2]] = self.address(2)

    gen.text_bytes = lambda: None
    with open(out, "w") as f:
        for i, n in enumerate(LENGTHS):
            for which in (0, 1):
                kind = ("expression", "words", "code", "mixed", "random")[(i + 2 * which) % 5]
                ids = call(kind, n)
                assert OPEN not in ids and CLOSE not in ids
                NOW = {"prefix": prefix, "after": [OPEN] + ids + [CLOSE], "text_rows": {str(min(k + 1, 80)): list(byt.get(t, bytes(16))) for k, t in enumerate(ids)}}
                if which:
                    p = Gen("text", 5000 + i, 260).build()
                else:
                    start = r.randrange(1000, 60000)
                    a = ordinary.Asm(READ.replace("STEP", "4" if n in (81, 127, 400) else "20"), start)
                    p = {"regs": [0] + [r.getrandbits(32) for _ in range(31)], "pc": R.ROM_BASE + 4 * start, "rom": {str(start): [a.words[w] for w in sorted(a.words)]}, "fill": {"ram": r.getrandbits(30), "drom": r.getrandbits(30)},
                         "max_tokens": 6000, **NOW}
                p.update(name=f"call{n:03d}_{'random' if which else 'reader'}", kind="long call", text_kind=kind, call_tokens=n)
                f.write(json.dumps(p) + "\n")


class Held:
    """the exact interpreter, one token at a time, with the counter of caught text held at 2^-HOLD"""

    def __init__(self, circuit, emb):
        from exact import Exact

        self.m, self.emb, self.held, self.k = Exact(circuit), emb, 0, 0
        self.m.reset()

    def step(self, t, hold=True):
        from exact import _ptr
        import ctypes as C

        if hold:
            a, b = self.m.get_state(1)
            v = np.ldexp(float(a[0, 0, 2]), int(b[0, 0, 2]))
            if 0 < v < 128 * 2.0**-HOLD:
                a[0, 0, 2], b[0, 0, 2] = 1, 7 - HOLD
                self.m.lib.ex_state_me(C.c_void_p(self.m.M), 1, _ptr(a, C.c_int32), _ptr(b, C.c_int32))
                self.held += 1
        return self.m.run(np.asarray(self.emb[[t]]))[0]


def setup(model, code, npz, realrun):
    sys.path[:0] = [code, realrun]
    import compare as cmp
    from exact import Circuit
    from stfile import Checkpoint

    ck, circuit = Checkpoint(model), Circuit(npz)
    return circuit, ck.raw("model.embed_tokens.weight"), cmp.Head(ck, circuit.norm), cmp.printable_ids(model)


def expected(p, printable):
    """the tokens of the run by the emulator, which takes the text buffer from the program file; and the emulator"""
    import rvhost as R
    from run_common import emulator

    cpu = emulator(p, printable)
    return [v[1] if isinstance(v, tuple) else R.TOK0 + v for v in cpu.run(p["max_tokens"])], cpu


def free(programs, out, model, code, npz, realrun):
    circuit, emb, head, printable = setup(model, code, npz, realrun)
    import rvhost as R
    from run_common import states_of

    res = []
    for ln in open(programs):
        p = json.loads(ln)
        h = Held(circuit, emb)
        for t in p["prefix"]:
            x = h.step(t)
        h.m.set_states(states_of(p))
        for t in p["after"]:
            x = h.step(t)
        want, cpu = expected(p, printable)
        got, t = [], int(head.token(x[None, -1])[0])
        while len(got) < p["max_tokens"]:
            got.append(t)
            if t == R.TOK0 + R.T("HALT") or t < 0:
                break
            t = int(head.token(h.step(t, False)[None, -1])[0])
        res.append(dict(name=p["name"], call_tokens=p["call_tokens"], text=p["text_kind"], tokens=len(got), steps=cpu.steps, same=got == want, held=h.held, fault=cpu.fault,
                        out=bytes(c & 255 for c in cpu.out).decode("latin-1")))
        print(json.dumps(res[-1]), flush=True)
    json.dump(res, open(out, "w"), indent=0)


def compare(programs, out, model, code, npz, realrun, run):
    """every token of the model's run through the interpreter: which of the 11 x 1,408 numbers differ, at which length of the call"""
    circuit, emb, head, printable = setup(model, code, npz, realrun)
    from stfile import bf16_value
    from run_common import states_of

    res = []
    for ln in open(programs):
        p = json.loads(ln)
        f = os.path.join(run, p["name"])
        if not os.path.exists(f + ".npz"):
            continue
        z = np.load(f + ".npz")
        ids, real = z["ids"], np.load(f + ".resid.npy", mmap_mode="r")
        pre, na = len(p["prefix"]), len(p["after"])
        assert ids[:pre].tolist() == p["prefix"] and ids[pre:pre + na].tolist() == p["after"]
        h = Held(circuit, emb)
        cols, first_held, in_run = {}, None, 0
        for b, t in enumerate(ids):
            if b == pre:
                h.m.set_states(states_of(p))
            before = h.held
            x = h.step(int(t), pre <= b < pre + na)
            k = b - pre if pre < b < pre + na - 1 else None  # the number of the text token in the call
            if h.held > before and first_held is None:
                first_held = k
            y = np.array(real[b])
            y[y == 0x8000] = 0
            for L, c in np.argwhere(x != y):
                e = cols.setdefault(f"layer {L} column {c + 2560}", dict(numbers=0, first_text_token=k, position=b, circuit=float(bf16_value(x[L, c])), model=float(bf16_value(y[L, c]))))
                e["numbers"] += 1
                e["last_text_token"] = k
                in_run += b >= pre + na
        want, cpu = expected(p, printable)
        got = ids[pre + na:].tolist()
        res.append(dict(name=p["name"], call_tokens=p["call_tokens"], text=p["text_kind"], positions=len(ids), numbers=int(real.size), machine_tokens=len(got), steps=cpu.steps,
                        same_tokens=got == want[:len(got)] and len(got) == len(want), winner_of_43_layers_same=bool((z["win"][pre + na - 1:-1] == ids[pre + na:]).all()),
                        held_from=first_held, differ=cols, differ_in_the_run=in_run))
        print(json.dumps(res[-1]), flush=True)
    json.dump(res, open(out, "w"), indent=0)


def table(*files):
    """the compared runs by the length of the call; a program that stands in several files counts once"""
    r = list({(x["name"]): x for f in files for x in json.load(open(f))}.values())
    print("| text tokens in the open call | programs | positions | machine tokens | other than the emulator's | numbers compared | different |\n|---|---|---|---|---|---|---|")
    for a, b in ((79, 80), (81, 119), (120, 126), (127, 156), (157, 400)):
        y = [x for x in r if a <= x["call_tokens"] <= b]
        if y:
            n = sorted({x["call_tokens"] for x in y})
            print(f"| {n[0]} to {n[-1]} ({len(n)} lengths) | {len(y)} | {sum(x['positions'] for x in y):,} | {sum(x['machine_tokens'] for x in y):,} | {sum(not (x['same_tokens'] and x['winner_of_43_layers_same']) for x in y)} programs | "
                  f"{sum(x['numbers'] for x in y):,} | {sum(e['numbers'] for x in y for e in x['differ'].values())} |")
    print("in all:", len(r), "programs,", sum(x["positions"] for x in r), "positions,", sum(x["numbers"] for x in r), "numbers; kinds of text", sorted({x["text"] for x in r}), "; counter held from", sorted({x["held_from"] for x in r if x["held_from"]}))


def counter(out, model, realrun, dev, n):
    """the state's number (32 bits), the number that the head hands to the stream (16 bits; it is used up in the same layer), and how many of the 80 marks "more than m tokens" are on"""
    sys.path.insert(0, realrun)
    import run_real
    import torch
    from transformers import DynamicCache

    with torch.no_grad():
        r = run_real.Real(model, False, False, dev)
        cache = DynamicCache(config=r.cfg)
        seen = {}
        layer = r.lm.layers[1]
        layer.linear_attn.register_forward_hook(lambda m, i, o: seen.__setitem__("head", (o[0] if isinstance(o, tuple) else o)[0, -1].clone()))
        g = random.Random(5)
        ids = [198, OPEN] + [g.randrange(248040) for _ in range(int(n))]
        named = [ln.split("\t") for ln in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "named", "values.tsv"))]
        col = {x[named[0].index("name")]: int(x[named[0].index("column")]) for x in named[1:] if x[named[0].index("name")].startswith("cap>")}
        marks = torch.tensor([col[f"cap>{m}"] for m in range(80)], device=dev)
        with open(out, "w") as f:
            f.write("tokens in the call\tnumber in the state\tthe state's number is\tnumber from the head, column 3280\tit is\tmarks that are on\n")
            kind = lambda v, least: "0" if v == 0 else "subnormal" if v < least else "normal"
            for i, t in enumerate(ids):
                got = []
                r.layers(torch.tensor([[t]], device=dev), cache, lambda l, h, e: got.append(h[0, -1].clone()) if l == 1 else None)
                st = float(cache.layers[1].recurrent_states[0][0, 0, 0, 2])
                hd = float(seen["head"][3280])
                v = got[0][marks]
                assert ((v == 0) | (v == 1)).all()
                if i >= 2:
                    k, on = i - 1, int(v.sum())
                    f.write(f"{k}\t{st!r}\t{kind(st, 2.0**-126)}\t{hd!r}\t{kind(hd, 2.0**-126)}\t{on}\n")
    print("written", out)


if __name__ == "__main__":
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    {"make": make, "free": free, "compare": compare, "table": table, "counter": counter}[sys.argv[1]](*sys.argv[2:])
