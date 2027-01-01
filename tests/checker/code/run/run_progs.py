"""My programs on the published layers (GPU, one token at a time, greedy).
usage: python3 run_progs.py MODEL_DIR HARNESS_DIR PROGS.pkl OUT.pkl BATCH STEPS"""
import pickle, sys, time
sys.path.insert(0, sys.path[0]), sys.path.insert(0, sys.argv[2])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
model, _, progs, out, B, steps = sys.argv[1], *sys.argv[2:5], int(sys.argv[5]), int(sys.argv[6])
progs = pickle.load(open(progs, "rb"))
R = Real(model)
print("columns behind the final norm", R.ncols, "gpu GB", round(torch.cuda.memory_allocated() / 2 ** 30, 2), flush=True)
HALT, CLOSE, NL = TOK0 + emu.BASE["HALT"], 248059, 198
res = []
text_mach, text_other = 0.0, {}
t0 = time.time()
for a in range(0, len(progs), B):
    ps = progs[a:a + B]
    ca = R.cache()
    nxt = R.step(torch.full((len(ps),), CLOSE), ca)
    first = (nxt - TOK0).tolist()
    for b, p in enumerate(ps):
        rom, ram, drom = np.zeros(65536, dtype=np.int64), np.zeros(8192, dtype=np.int64), np.zeros(32768, dtype=np.int64)
        for arr, k in ((rom, "rom"), (ram, "ram"), (drom, "drom")):
            for w, v in p[k].items():
                arr[w] = v
        S = rvhost.initial_states(p["regs"], ram, rom, drom, p["start"] - p["n0"])
        S0 = S[0].astype(np.float32)
        S0[2, 0, 2] = 128.0 * 2.0 ** -p["n0"]
        S[0] = S0
        R.write(ca, b, [S[L] for L in range(11)])
    seen = np.full((steps, len(ps)), -1, dtype=np.int64)
    done = torch.zeros(len(ps), dtype=torch.bool, device="cuda")
    for t in range(steps):
        x = torch.where(done, torch.full_like(nxt, NL), nxt)
        seen[t] = x.cpu().numpy()
        nxt = R.step(x, ca)
        tx = R.text.float().cpu().numpy()
        mach = seen[t] >= TOK0
        if mach.any():
            text_mach = max(text_mach, float(tx[mach].max()))
        for q in np.nonzero(~mach)[0]:
            text_other[int(seen[t, q])] = float(tx[q])
        done |= x == HALT
        if bool(done.all()):
            break
    for b, p in enumerate(ps):
        s = seen[:, b]
        h = np.nonzero(s == HALT)[0]
        s = s[:h[0] + 1] if len(h) else s[s >= 0]
        st4 = ca.layers[4].recurrent_states[0][b].float().cpu().numpy()
        regs = []
        for port in (0, 2, 4):
            v = [0]
            for r in range(1, 32):
                row = st4[port, r]
                w = 0
                for i in range(32):
                    cols = range(rvhost.REG_COL[i], rvhost.REG_COL[i + 1] if i < 31 else rvhost.REG_COL[i] + 1)
                    y = sum(float(row[c]) for c in cols)
                    assert y in (0.0, 128.0), (p["name"], r, i, y)
                    w |= int(y == 128.0) << i
                v.append(w)
            regs.append(v)
        ram = {}
        for L in (6, 7):
            st = ca.layers[L].recurrent_states[0][b].float().cpu().numpy()
            bits = st[:, :, 2:34] + st[:, :, 34:66]
            assert np.isin(bits, (0.0, 128.0)).all(), p["name"]
            w = ((bits == 128.0).astype(np.int64) << np.arange(32)).sum(-1)
            for h2, r in zip(*np.nonzero(w)):
                ram[(L - 6) * 4096 + 32 * int(r) + 16 * (int(h2) % 2) + int(h2) // 2] = int(w[h2, r])
        res.append(dict(name=p["name"], first=first[b], toks=(s[1:] - TOK0).tolist() if len(s) else [], go=int(s[0] - TOK0), halted=bool(len(h)), regs=regs, ram=ram))
    print(a + len(ps), "programs", round(time.time() - t0), "s", flush=True)
    pickle.dump(dict(res=res, text_mach=text_mach, text_other=text_other), open(out, "wb"))
print("largest text column at machine tokens", text_mach, "; at other tokens", text_other)
