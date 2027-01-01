"""Conversations in which a number of the machine falls below 2^-126, once more through the interpreter alone: does it matter what a chip makes of such a number?

    python chat_small.py AUTHOR MODEL FIRMWARE CIRCUIT DIR OUT.json NUMBERS...      e.g. 14 15: DIR/default_14.json and DIR/default_15.json, as chat_test.py wrote them

Four runs over the same tokens: every result below 2^-126 is rounded as the standard IEEE 754 asks, or becomes 0, or 2^-126, or -2^-126 (the largest number of that size, whatever the sign).  Asked: does any of the 1,408 columns behind
the eleventh layer change at any position?  The states at the start are made by the author's loader, as in the chat program."""
import json
import os
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

author, model, firmware, circuit, folder, out = sys.argv[1:7]
sys.path.insert(0, author)
sys.path.insert(0, circuit)
from chipformer.q35.ir import Target  # noqa: E402
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import core, elf, hf, ref  # noqa: E402
from exact import NL, OFF, Circuit, Exact  # noqa: E402
from stfile import Checkpoint  # noqa: E402

cfg = json.load(open(os.path.join(model, "config.json")))
c = core.build(Target(cfg["linear_num_key_heads"], cfg["linear_num_value_heads"], cfg["intermediate_size"]), BR.Text(os.path.join(model, "tokenizer.json")))
m = ref.Machine.from_program(elf.program(firmware))
BR.park(m)
core.snapshot(c, m)
states = {L: np.zeros((32, 128, 128)) for L in range(NL)}
per = c.target.value_heads // c.target.key_heads
for node, (L, j) in hf.head_slots(c).items():
    init = c.nodes[node].init or []
    for x in range(len(c.nodes[node].vheads())):
        for row, vec in (init[x] if x < len(init) else {}).items():
            states[L][j * per + x][row][:len(vec)] = vec
emb = Checkpoint(model).raw("model.embed_tokens.weight")
C = Circuit(os.path.join(circuit, "circuit.npz"))


def run(d, mode):
    e = Exact(C)
    e.reset()
    e.low(mode)
    e.run(np.asarray(emb[d["prompt"]]))
    e.set_states(states)
    n = len(d["tokens"]) - (1 if d["language model speaks"] + d["code columns speak"] == len(d["tokens"]) - 1 else 0)      # the last token is not read by the machine
    x = np.concatenate([e.run(np.asarray(emb[d["tokens"][i:min(n, i + 512)]]))[:, NL - 1].copy() for i in range(0, n, 512)])
    return x, e.n_low()


res = []
for no in map(int, sys.argv[7:]):
    d = json.load(open(os.path.join(folder, f"default_{no:02d}.json")))
    t = time.time()
    with ThreadPoolExecutor(2) as pool:
        r = list(pool.map(lambda mode: run(d, mode), (1, 2, 3, 4)))
    row = {"conversation": no, "positions": len(r[0][0]), "results below 2^-126": [x[1][0] for x in r], "columns with such results": sorted({k for x in r for k in x[1][1]}),
           "numbers that change behind the eleventh layer, with 0, 2^-126, -2^-126": [int((x[0] != r[0][0]).sum()) for x in r[1:]], "seconds": round(time.time() - t)}
    res.append(row)
    print(row, flush=True)
json.dump(res, open(out, "w"), indent=1)
