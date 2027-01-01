#!/usr/bin/env python3
"""difftest.py SIM CONFIG LEANRUN OUT.json PROGRAMS LENGTH PROCESSES SEED [control | words | text | text-control]

The Lean text of the official model against the official emulator (the C++ output of the same source, as released), on random programs, in the same configuration.
Every program is run by both until its first exception or LENGTH + 62 steps.  Compared after every step: program counter and x1..x31; at the end: mcause, mepc, mtval of the
exception, and the 32 KB of RAM.
With `control` one random bit of one instruction word that is executed is flipped on the Lean side of every program: the comparison must then find differences.
With `text` the programs read the text buffer, above all at its ends; the loads, stores and jumps there are counted.
With `words` every program tests one instruction word after the start (LENGTH = 4): all classes of rvgen.classes(), PROGRAMS = 0.
"""
import collections
import json
import multiprocessing as mp
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

import rvgen

sim, config, leanrun, out, programs, length, procs, seed = sys.argv[1:9]
programs, length, procs, seed = int(programs), int(length), int(procs), int(seed)
control, words, text = sys.argv[9:] in (["control"], ["text-control"]), sys.argv[9:] == ["words"], sys.argv[9:] in (["text"], ["text-control"])
CLASSES = rvgen.classes() if words else []
programs = len(CLASSES) or programs
CODE = 0x40000
STEP = re.compile(r"^\[(\d+)\] \[M\]: 0x([0-9A-F]+) \(0x([0-9A-F]+)\) (\S+)")
REG = re.compile(r"^x(\d+) <- 0x([0-9A-F]+)")
READ = re.compile(r"^mem\[R,0x([0-9A-F]+)\] -> 0x([0-9A-F]+)")
MEM = re.compile(r"^mem\[W,0x([0-9A-F]+)\] <- 0x([0-9A-F]+)")
CSR = re.compile(r"^CSR (mcause|mepc|mtval) \(0x\w+\) <- 0x([0-9A-F]+)")


def official(path, limit):
    """[(pc before the step, name)], registers after every step, [mcause, mepc, mtval], writes to memory, reads from memory"""
    r = subprocess.run([sim, "--config", config, "--inst-limit", str(limit), "--trace-instr", "--trace-gpr", "--trace-mem", "--trace-csr", "--trace-exception", path],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    x = [0] * 32
    x[11] = 0x1000
    seq, after, trap, writes, reads, cur = [], [], None, [], [], None
    for l in r.stdout.splitlines():
        m = STEP.match(l)
        if m:
            if cur is not None:
                after.append(list(x))
            cur = (int(m[2], 16), m[4])
            seq.append(cur)
            continue
        m = REG.match(l)
        if m:
            x[int(m[1])] = int(m[2], 16)
            continue
        m = MEM.match(l)
        if m:
            writes.append((int(m[1], 16), int(m[2], 16), (len(m[2]) * 4) // 8))
            continue
        m = READ.match(l)
        if m:
            reads.append((int(m[1], 16), (len(m[2]) * 4) // 8))
            continue
        m = CSR.match(l)
        if m:
            trap = trap or {}
            trap[m[1]] = int(m[2], 16)
            continue
        if l.startswith("handling exc#"):
            if trap is None:
                trap = {}
            kind = l.split("#")[1].split(" ")[0]
            trap["name"] = kind
        if trap and all(k in trap for k in ("mcause", "mepc", "mtval")):
            break
    if cur is not None:
        after.append(list(x))
    return seq, after, trap, writes, reads


def batch(job):
    b, n = job
    rng = random.Random(seed * 1000003 + b)
    ram = bytes(rng.getrandbits(8) for _ in range(0x8000))
    txt = bytes(rng.getrandbits(8) for _ in range(0x1000))
    dat = bytes(rng.getrandbits(8) for _ in range(0x20000))
    names, traps, bad, total = collections.Counter(), collections.Counter(), [], 0
    with tempfile.TemporaryDirectory() as d:
        cases, want = b"", []
        for i in range(n):
            w = rvgen.one_word(rng, CODE, CLASSES[b * 100 + i]) if words else rvgen.text_program(rng, CODE, length) if text else rvgen.program(rng, CODE, length)
            code = struct.pack(f"<{len(w)}I", *w)
            p = os.path.join(d, "p.elf")
            open(p, "wb").write(rvgen.elf(CODE, [(0, ram, 6), (0x8000, txt, 4), (0x20000, dat, 4), (CODE, code, 5)]))
            seq, after, trap, writes, reads = official(p, len(w))
            for a, nb in reads:
                if 0x7FF8 <= a < 0x9000:
                    names[f"read of {nb} " + ("below the text buffer" if a < 0x8000 else "in its last 8 bytes" if 0x87F8 <= a < 0x8800 else "in its first 8 bytes" if a < 0x8008 else
                                              "in its middle" if a < 0x8800 else "in the empty half of its page")] += 1
            if trap and 0x8000 <= trap["mtval"] < 0x9008:
                names[f"exception {trap['mcause']} at " + ("the text buffer" if trap["mtval"] < 0x8800 else "the empty half of its page" if trap["mtval"] < 0x9000 else "the 8 bytes behind its page")] += 1
            if words and trap is None and len(seq) == 0:
                raise SystemExit("no trace")
            # a step whose fetch fails has no line of its own
            extra = 1 if trap and trap["mepc"] != seq[-1][0] else 0
            k = len(seq) + extra
            if control:
                q = (rng.choice(seq)[0] - CODE) // 4
                if q < len(w):
                    v = list(w)
                    v[q] ^= 1 << rng.randrange(7, 32)
                    code = struct.pack(f"<{len(v)}I", *v)
            cases += struct.pack("<2I", len(w), k) + code
            want.append((seq, after, trap, writes, extra, w))
        open(os.path.join(d, "image"), "wb").write(ram + txt + dat)
        open(os.path.join(d, "cases"), "wb").write(cases)
        r = subprocess.run([leanrun, os.path.join(d, "image"), os.path.join(d, "cases")], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if r.returncode:
            return names, traps, [("the Lean program stopped", r.stderr.decode()[-300:])], 0
        o, z = r.stdout, 0
        for i, (seq, after, trap, writes, extra, w) in enumerate(want):
            k = len(seq) + extra
            got = [struct.unpack_from("<32I", o, z + 128 * j) for j in range(k)]
            z += 128 * k
            cause, epc, tval = struct.unpack_from("<3I", o, z)
            mem = o[z + 12: z + 12 + 0x8000]
            z += 12 + 0x8000
            total += k
            for pc, nm in seq:
                names[nm.rstrip(",")] += 1
            for j in range(k):
                x = after[min(j, len(after) - 1)]
                nextpc = seq[j + 1][0] if j + 1 < len(seq) else trap["mepc"] if extra and j == len(seq) - 1 else 0 if trap else None
                if list(got[j][1:]) != x[1:] or (nextpc is not None and got[j][0] != nextpc):
                    p0 = seq[min(j, len(seq) - 1)][0]
                    q = (p0 - CODE) // 4
                    bad.append((b, i, j, hex(p0), seq[min(j, len(seq) - 1)][1], hex(w[q]) if 0 <= q < len(w) else "", hex(got[j][0]), str(nextpc)))
                    break
            r2 = bytearray(ram)
            for a, val, nb in writes:
                r2[a: a + nb] = val.to_bytes(nb, "little")
            if bytes(r2) != mem:
                bad.append((b, i, "memory"))
            if trap:
                traps[f"{trap['mcause']} {trap.get('name', '')}"] += 1
                if (cause, epc, tval) != (trap["mcause"], trap["mepc"], trap["mtval"]):
                    bad.append((b, i, "trap", cause, hex(epc), hex(tval), trap))
            else:
                traps["none"] += 1
                if cause or epc:
                    bad.append((b, i, "trap only in Lean", cause, hex(epc)))
        assert z == len(o)
    return names, traps, bad, total


if __name__ == "__main__":
    per = 100
    jobs = [(b, min(per, programs - b * per)) for b in range((programs + per - 1) // per)]
    names, traps, bad, total = collections.Counter(), collections.Counter(), [], 0
    with mp.Pool(procs) as pool:
        for a, t, e, n in pool.imap_unordered(batch, jobs):
            names += a
            traps += t
            bad += e
            total += n
    r = {"control": control, "programs that differ": len({x[:2] for x in bad}), "programs": programs, "steps": total, "differences": len(bad), "first differences": bad[:20],
         "words at the first difference, by opcode and funct3": dict(collections.Counter(f"{int(x[5], 16) & 127:#04x} {int(x[5], 16) >> 12 & 7}" for x in bad if len(x) == 8 and x[5])), "ends": dict(traps.most_common()), "instructions": dict(names.most_common())}
    json.dump(r, open(out, "w"), indent=1)
    print(json.dumps({k: v for k, v in r.items() if k != "instructions"}, indent=1))
    print(len(names), "kinds of instruction:", dict(names.most_common()))
