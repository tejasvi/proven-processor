"""Environment calls on the published layers: a few random instructions, register a7 set to a chosen number, `ecall`.  Expected (the definition `served` of Chip/Call.lean): for 93 the end mark alone, for
every other number but 1 the fault record with the number 7 and the address of the instruction.  Numbers that agree with 93 or 1 in all but one bit are among them.
usage: python3 exit_test.py MODEL_DIR HARNESS_DIR RUN_CODE_DIR SEED"""
import random, sys
sys.path.insert(0, sys.argv[2]), sys.path.insert(0, sys.argv[3])
import numpy as np
import torch
from real11 import Real, TOK0
import emu, rvhost
from emu import asm as A
R = random.Random(int(sys.argv[4]))
nums = [93, 93, 93, 0, 2, 3, 10, 64, 92, 94, 0xFFFFFFFF, 0x80000000] + [93 ^ 1 << i for i in range(32)] + [1 ^ 1 << i for i in range(32)] + [R.getrandbits(32) for _ in range(20)]
ps = []
for a7 in nums:
    regs = [0] + [R.getrandbits(32) for _ in range(31)]
    start, n0 = R.choice([R.randrange(100, 60000), 65536 - 30, 40]), R.choice([0, 0, 5])
    raw, w = {}, start
    k = R.choice([0, 1, 5, 20, 62 - n0, 63 - n0, 61 - n0]) if start < 60000 else R.randrange(0, 20)
    for _ in range(k):
        raw[w] = A(R.choice([*emu.F3R]), R.randrange(18, 32), R.randrange(32), R.randrange(32)); w += 1
    regs[17] = a7
    regs[10] = R.choice([0, 1, 7, 255, R.getrandbits(32)])
    raw[w] = 0x73
    ps.append(dict(a7=a7, regs=regs, start=start, n0=n0, raw=raw, at=w))
r = Real(sys.argv[1])
all_seen = []
for a in range(0, len(ps), 24):
    part = ps[a:a + 24]
    ca = r.cache()
    nxt = r.step(torch.full((len(part),), 248059), ca)
    for b, p in enumerate(part):
        rom = np.zeros(65536, dtype=np.int64)
        for q, v in p["raw"].items():
            rom[q] = rvhost.rom_word(v, 0x40000 + 4 * q)
        S = rvhost.initial_states(p["regs"], np.zeros(8192, dtype=np.int64), rom, np.zeros(32768, dtype=np.int64), p["start"] - p["n0"])
        S0 = S[0].astype(np.float32)
        S0[2, 0, 2] = 128.0 * 2.0 ** -p["n0"]
        S[0] = S0
        r.write(ca, b, [S[L] for L in range(11)])
    seen = []
    for t in range(260):
        seen.append(nxt.cpu().numpy())
        nxt = r.step(nxt, ca)
    all_seen.append(np.stack(seen) - TOK0)
seen = np.concatenate(all_seen, 1)
ok = halts = faults = refreshed = 0
for b, p in enumerate(ps):
    s = seen[:, b].tolist()
    s = s[:s.index(emu.BASE["HALT"]) + 1] if emu.BASE["HALT"] in s else s
    e = emu.Emu(p["raw"], {}, {}, {}, p["regs"], 0x40000 + 4 * p["start"], p["n0"])
    want = [emu.BASE["GO"]]
    while e.end is None and e.pc != 0x40000 + 4 * p["at"]:
        want += e.record()
    if e.n == 63:
        want += e.record()
        refreshed += 1
    want += [emu.BASE["HALT"]] if p["a7"] == 93 else [emu.tok("FLT", 7)] + [emu.tok("HEX", int(h, 16)) for h in "%08x" % e.pc] + [emu.BASE["HALT"]]
    halts += p["a7"] == 93
    faults += p["a7"] != 93
    good = s == want
    ok += good
    if not good:
        print("a7", hex(p["a7"]), "DIFFERENT", [emu.tname(x) for x in s[-14:]], [emu.tname(x) for x in want[-14:]])
print("programs", len(ps), "as `served` says", ok, "; exit", halts, "other numbers", faults, "; with a refresh in front of the call", refreshed)
