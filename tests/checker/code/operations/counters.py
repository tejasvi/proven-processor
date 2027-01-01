"""Which counters in the recurrent states halve at ordinary text?  A short program runs to its end on the published layers; then 200 tokens of ordinary text; then a tool call is opened with 200 tokens of text in it.
Row 0, column 2 of four states after every token (the four counters): key heads 1, 2 and 3 of layer 0, key head 0 of layer 1 (first value head each).   usage: python3 counters.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR cpu|cuda"""
import random, sys
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
from emu import asm as A
r = Real(sys.argv[1], sys.argv[4])
ca = r.cache()
R = random.Random(1)
prog = {100 + i: w for i, w in enumerate([A("addi", 5, 0, 15), A("mul", 7, 5, 5), A("lui", 6, 0x12345), A("add", 8, 6, 7), 0])}
rom = np.zeros(65536, dtype=np.int64)
for i, w in prog.items():
    rom[i] = emu.packed(w, 0x40000 + 4 * i)
nxt = r.step(torch.tensor([248059]), ca)
S = rvhost.initial_states([0] * 32, np.zeros(8192, dtype=np.int64), rom, np.zeros(32768, dtype=np.int64), 100)
r.write(ca, 0, [S[L] for L in range(11)])
def look():
    return [float(ca.layers[L].recurrent_states[0][0][v, 0, 2]) for L, v in ((0, 2), (0, 4), (0, 6), (1, 0))]
e = emu.Emu(prog, [0] * 8192, [0] * 32768, {}, [0] * 32, 0x40000 + 400, 0)
want = [emu.BASE["GO"]] + e.run(100)
got = []
while len(got) < len(want):
    got.append(int(nxt) - TOK0)
    nxt = r.step(nxt, ca)
    print("machine token", emu.tname(got[-1]), look())
print("as my emulator says:", got == want)
def feed(what, n, toks):
    last = None
    for k in range(n):
        r.step(torch.tensor([toks()]), ca)
        x = look()
        if k < 4 or k in (9, 19, 49, 79, 99, 126, 132, 133, 134, 149, 155, 156, 157, 158, n - 1):
            print(f"{what}, token {k + 1}:", x)
text = lambda: R.randrange(1000, 240000)
feed("ordinary text", 200, text)
feed("opening tag", 1, lambda: 248058)
feed("text inside an open tool call", 200, text)
feed("closing tag", 1, lambda: 248059)
feed("ordinary text behind it", 3, text)
