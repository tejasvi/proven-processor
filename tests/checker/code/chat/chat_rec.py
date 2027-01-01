"""Conversations with the author's chat program, unchanged: every token is kept.   usage: python3 chat_rec.py AUTHOR_DIR MODEL_DIR ASK.json OUT.json      ASK.json: list of [name, firmware file, question, largest number of text tokens]"""
import json, sys, time
sys.path.insert(0, sys.argv[1])
from chipformer.rv import bridge as BR
from chipformer.rv import elf, ref
from chipformer.rv.chat import RvChat
chat = RvChat(sys.argv[2], fast=True)
out, rows = [], {}
for name, fw, q, most in json.load(open(sys.argv[3])):
    m = ref.Machine.from_program(elf.program(fw))
    BR.park(m)
    ids = chat.prompt_ids([{"role": "user", "content": q}])
    state = dict(anchor=m.anchor, n=m.n, regs=list(m.x), ram=[int(x) for x in m.ram])
    t = time.time()
    try:
        r = chat.generate(ids, m, most)
    except RuntimeError as e:
        print(name, "STOPPED:", e, flush=True); continue
    k = r["tokens"]
    out.append(dict(name=name, firmware=fw.split("/")[-1], question=q, prompt=ids, tokens=k, text=chat.text_of(k), **state))
    for i in set(k):
        if i < 248320:
            rows[i] = chat.T.row_bytes(i).hex()
    calls = [next((j for j in range(i + 1, len(k)) if k[j] == 248059), len(k)) - i - 1 for i, x in enumerate(k) if x == 248058]
    print(name, "|", len(k), "tokens,", r["chip_tokens"], "of the machine, calls of", calls, "tokens,", round(time.time() - t), "s |", out[-1]["text"][-160:].replace("\n", "/"), flush=True)
    json.dump(dict(conversations=out, rows=rows), open(sys.argv[4], "w"))
