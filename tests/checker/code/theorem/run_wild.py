"""The wild programs on the published layers, compared with Lean's stepM.   usage: python3 run_wild.py MODEL HARNESS RUN_CODE progs.pkl lean_out.txt BATCH STEPS"""
import pickle, sys, time
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from collections import Counter
from real11 import Real, TOK0
import emu, rvhost
progs = pickle.load(open(sys.argv[4], "rb"))
T, Q = {}, {}
for line in open(sys.argv[5]):
    f = line.split()
    if f[0] == "T":
        T[f[1]] = (f[2], [int(x) for x in f[3:]])
    else:
        v = [int(x) for x in f[2:]]
        Q[f[1]] = (v[0], v[1], v[2:34], np.array(v[34:], dtype=np.int64))
B, steps = int(sys.argv[6]), int(sys.argv[7])
r = Real(sys.argv[1], __import__("os").environ.get("DEV", "cuda"))
HALT = TOK0 + emu.BASE["HALT"]
bad, tot, fam, ends, shown = Counter(), 0, Counter(), Counter(), 0
t0 = time.time()
for a in range(0, len(progs), B):
    ps = progs[a:a + B]
    ca = r.cache()
    nxt = r.step(torch.full((len(ps),), 248059), ca)
    for b, p in enumerate(ps):
        rom, ram, drom = np.tile(np.array(p["rom_t"], dtype=np.int64), 128), np.tile(np.array(p["ram_t"], dtype=np.int64), 128), np.tile(np.array(p["drom_t"], dtype=np.int64), 512)
        S = rvhost.initial_states(p["regs"], ram, rom, drom, p["start"] - p["n0"])
        S0 = S[0].astype(np.float32)
        S0[2, 0, 2] = 128.0 * 2.0 ** -p["n0"]
        S[0] = S0
        r.write(ca, b, [S[L] for L in range(11)])
    want = [T[p["name"]][1] for p in ps]
    alive = [True] * len(ps)
    seen = [[] for _ in ps]
    for t in range(steps):
        x = nxt.clone()
        for b in range(len(ps)):
            if t > len(want[b]):                                    # the end of what Lean gave: feed the newline, the states of registers and memory stay
                x[b] = 198
        nxt = r.step(x, ca)
        for b in range(len(ps)):
            if t < len(want[b]):
                seen[b].append(int(nxt[b]) - TOK0)
        if all(t >= len(w) for w in want):
            break
    for b, p in enumerate(ps):
        why, w = T[p["name"]]
        ends[why] += 1
        k = len(seen[b])
        tot += k
        i = next((i for i in range(k) if seen[b][i] != w[i]), None)
        bad["tokens"] += i is not None
        for y in w[:k]:
            fam[emu.tname(y).split("(")[0]] += 1
        if i is not None and shown < 6:
            shown += 1
            print("DIFFERENT", p["name"], "token", i, "model", [emu.tname(y) if 0 <= y < 230324 else y for y in seen[b][i:i + 4]], "Lean", [emu.tname(y) for y in w[i:i + 4]])
        if i is None:
            st4 = ca.layers[4].recurrent_states[0][b].float().cpu().numpy()
            regs = [0]
            for q in range(1, 32):
                regs.append(sum(int(sum(st4[0, q, c] for c in range(rvhost.REG_COL[i], rvhost.REG_COL[i + 1] if i < 31 else rvhost.REG_COL[i] + 1)) == 128.0) << i for i in range(32)))
            mem = np.zeros(8192, dtype=np.int64)
            for L in (6, 7):
                st = ca.layers[L].recurrent_states[0][b].float().cpu().numpy()
                v = (((st[:, :, 2:34] + st[:, :, 34:66]) == 128.0).astype(np.int64) << np.arange(32)).sum(-1)
                for h in range(32):
                    mem[(L - 6) * 4096 + 32 * np.arange(128) + 16 * (h % 2) + h // 2] = v[h]
            ok = regs == Q[p["name"]][2] and (mem == Q[p["name"]][3]).all()
            bad["final states"] += not ok
            bad["(final states compared)"] += 1
    print(a + len(ps), "programs", round(time.time() - t0), "s", flush=True)
print("wild programs", len(progs), "tokens compared", tot, dict(bad), dict(ends))
print("families", dict(fam))
