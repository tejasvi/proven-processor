"""The 20 border programs of part (c), parsed by my own code, run on the published layers (greedy, one token at a time) and compared with my own emulator.
usage: python3 borders.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR PROGRAM_DIR"""
import glob, os, sys
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
model, progdir = sys.argv[1], sys.argv[4]
ps = []
for f in sorted(glob.glob(progdir + "/*.txt")):
    p = dict(name=os.path.basename(f)[:-4], pc=None, n=0, regs=[0] * 32, rom={}, ram={}, drom={}, text={})
    for line in open(f):
        w = line.split("#")[0].split()
        if not w:
            continue
        if w[0] == "pc":
            p["pc"] = int(w[1], 16)
        elif w[0] == "n":
            p["n"] = int(w[1])
        elif w[0] == "reg":
            p["regs"][int(w[1])] = int(w[2], 16)
        else:
            k, base = dict(code=("rom", 0x40000), ram=("ram", 0), rodata=("drom", 0x20000), text=("text", 0x8000))[w[0]]
            p[k][(int(w[1], 16) - base) // 4] = int(w[2], 16)
    ps.append(p)
R = Real(model)
ca = R.cache()
nxt = R.step(torch.full((len(ps),), 248059), ca)
for b, p in enumerate(ps):
    rom, ram, drom = np.zeros(65536, dtype=np.int64), np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64)
    for w, v in p["rom"].items():
        rom[w] = emu.packed(v, 0x40000 + 4 * w)
    for w, v in p["ram"].items():
        ram[w] = v
    for w, v in p["drom"].items():
        drom[w] = v
    S = rvhost.initial_states(p["regs"], ram, rom, drom, (p["pc"] - 0x40000) // 4 - p["n"])
    S0 = S[0].astype(np.float32)
    S0[2, 0, 2] = 128.0 * 2.0 ** -p["n"]
    S[0] = S0
    for q in range(1, 81):
        ws = [p["text"].get(4 * q + i, 0) for i in range(4)]
        if any(ws):
            for x in (0, 1):
                S[9][x, q, :2] = 1 << 24
                for i in range(32):
                    S[9][x, q, 2 + i] = 128 * (ws[2 * x] >> i & 1)
                    S[9][x, q, 34 + i] = 128 * (ws[2 * x + 1] >> i & 1)
    R.write(ca, b, [S[L] for L in range(11)])
seen = []
for t in range(120):
    seen.append(nxt.cpu().numpy())
    nxt = R.step(nxt, ca)
seen = np.stack(seen) - TOK0
same = 0
for b, p in enumerate(ps):
    s = seen[:, b].tolist()
    s = s[:s.index(emu.BASE["HALT"]) + 1] if emu.BASE["HALT"] in s else s
    e = emu.Emu(p["rom"], [p["ram"].get(i, 0) for i in range(8192)], [p["drom"].get(i, 0) for i in range(32768)], p["text"], p["regs"], p["pc"], p["n"])
    want = [emu.BASE["GO"]] + e.run(120)
    ok = s == want
    same += ok
    print(p["name"], "tokens", len(s), "as my emulator" if ok else "DIFFERENT", "" if ok else [emu.tname(x) for x in s], "" if ok else ("emulator", [emu.tname(x) for x in want], e.end))
print("programs", len(ps), "same", same)
