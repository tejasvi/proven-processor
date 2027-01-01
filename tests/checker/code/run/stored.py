"""The stored runs of part (a) as input for Lean's step function: every record of a base, M or Zba instruction is to be repeated by `M.stepM`; records of other instructions
are replaced by their effect on the state (taken from the harness's emulator).
usage: python3 stored.py HARNESS_DIR RUN_NAME PROGRAMS.jsonl RUN_DIR OUT_PREFIX [first last]"""
import json, os, pickle, sys
import numpy as np
harness, tag, jsonl, rundir, out = sys.argv[1:6]
sys.path.insert(0, sys.path[0]), sys.path.insert(0, harness)
import emu, rvhost
import run_common as RC
BASEOPS = {*emu.F3M, *emu.F3R, *emu.F3I, *emu.F3L, *emu.F3S, *emu.F3B, "slli", "srli", "srai", "lui", "auipc", "jal", "jalr", "fence", "ebreak", "illegal"}
f = open(f"{out}.in", "w")
meta = {}
nprog = 0
for line in open(jsonl):
    p = json.loads(line)
    npz = f"{rundir}/{p['name']}.npz"
    if not os.path.exists(npz):
        continue
    ids = np.load(npz)["ids"].astype(np.int64)
    k0 = len(p.get("prefix", [RC.CLOSE])) + len(p.get("after", []))
    toks = (ids[k0:] - rvhost.TOK0).tolist()
    if not toks or toks[0] != emu.BASE["GO"]:
        continue
    raw = RC.raw_rom(p)
    ram, drom = (x.tolist() for x in RC.memories(p))
    cpu = RC.emulator(p)
    text = {}
    for r, b in (p.get("text_rows") or {}).items():
        w = np.frombuffer(bytes(b).ljust(16, b"\0")[:16], dtype="<u4")
        for i in range(4):
            text[4 * int(r) + i] = int(w[i])
    e = emu.Emu(raw, ram, drom, text, p["regs"], p["pc"], 0)
    name = p["name"]
    patch, skip, used = [], {}, set()
    k, pos, end = 0, 1, None
    while pos < len(toks) and end is None:
        w = (cpu.anchor + cpu.n) % 65536
        if cpu.anchor + cpu.n >= 65536:
            end = "past the end"
            break
        if cpu.n == 63:
            t = cpu.record()
            e.record()
            pos += 1
            k += 1
            continue
        used.add(w)
        op = rvhost.decode(raw.get(w, 0))[0]
        if op in BASEOPS:
            te = e.record() if emu.dec(raw.get(w, 0))[0] is not None else None
            tc = cpu.record()
            if te is None:                                       # an illegal word that my decoder does not list
                te = tc
                e.end = "illegal"
            assert te == tc and (cpu.halted or (e.x == cpu.x and e.pc == 0x40000 + 4 * (cpu.anchor + cpu.n))), (name, k, op)
            pos += len(tc)
        else:
            x = list(cpu.x)
            tc = cpu.record()
            pos += len(tc)
            skip[k] = len(tc)
            while pos < len(toks) and toks[pos] < 0:             # the echo of a printed byte: a text token
                pos += 1
                skip[k] += 1
            if cpu.halted:
                end = "ended by " + op
                patch.append((k, None))
            else:
                ch = [(r, v) for r, v in enumerate(cpu.x) if x[r] != v]
                patch.append((k, ch, cpu.anchor, cpu.n))
                e.x, e.pc, e.n = list(cpu.x), 0x40000 + 4 * (cpu.anchor + cpu.n), cpu.n
        k += 1
        if cpu.halted:
            end = end or "halted"
    if end == "past the end":
        used |= set(raw)
    if patch and patch[-1][1] is None:
        lim = k - 1
        patch.pop()
    else:
        lim = k
    f.write(f"P {name} {(p['pc'] - rvhost.ROM_BASE) >> 2} 0 {len(toks) + 50}\nG {' '.join(str(int(v) & 0xFFFFFFFF) for v in p['regs'])}\n")
    for w in sorted(used):
        f.write(f"C {w} {rvhost.rom_word(raw.get(w, 0), rvhost.ROM_BASE + 4 * w)}\n")
    for c, key in (("M", "ram"), ("D", "drom"), ("Q", "text")):
        for w, v in e.touched[key].items():
            f.write(f"{c} {w} {int(v)}\n")
    for q in patch:
        f.write(f"X {q[0]} {len(q[1])} {' '.join(f'{r} {v}' for r, v in q[1])}{' ' if q[1] else ''}0 {q[2]} {q[3]}\n")
    f.write("E\n")
    meta[name] = dict(toks=toks, skip=skip, records=lim, end=end)
    nprog += 1
pickle.dump(meta, open(f"{out}.pkl", "wb"))
print(tag, "programs", nprog, "tokens", sum(len(m["toks"]) for m in meta.values()), "records of other instructions", sum(len(m["skip"]) for m in meta.values()))
