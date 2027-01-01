"""Can the check fail? Units of the circuit are changed on purpose; every verdict of logic.py is then compared with the exact evaluator.

usage: controls.py NAMED_DIR CIRCUIT.txt RUN_EXACT WORK_DIR SEED COUNT

For each control: one unit that takes part in the chosen instruction gets another constant, another coefficient or loses a literal.
- logic.py finds a difference: its example (registers, instruction, memory word, program counter) is run on the changed circuit by
  run_exact, which must see the difference too;
- logic.py finds none: 400 border-value and random states of the same instruction are run on the changed circuit, which must see none.
"""
import json
import os
import random
import re
import signal
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import logic  # noqa: E402
import spec as SP  # noqa: E402
from programs import program, random_state  # noqa: E402
from sym import Named, num  # noqa: E402

class Slow(Exception):
    pass


def alarm(*_):
    raise Slow


signal.signal(signal.SIGALRM, alarm)
sys.setrecursionlimit(20000)
named, circuit, exe, work, seed, count = sys.argv[1:7]
rnd = random.Random(int(seed))
os.makedirs(work, exist_ok=True)
base = Named(named)
flat = open(circuit).read()
units_at = [m.start() for m in re.finditer(r"^FFN ", flat, re.M)]
lines = flat.split("\n")
first, layer_line = {}, {}
for ln_no, ln in enumerate(lines):
    if ln.startswith("FFN "):
        layer_line[int(ln.split()[1])] = ln_no + 1
ops = [o for o in SP.U if o not in ("MISA", "MUL", "MULH", "MULHSU", "MULHU", "DIV", "DIVU", "REM", "REMU")]
# position of every unit in the flat file: the k-th 'def' or 'add' unit of its layer
place, k = {}, {}
for ln in open(f"{named}/units.tsv").read().split("\n")[1:]:
    if ln:
        L, u, node, role, *_ = ln.split("\t")
        if role in ("def", "add"):
            place[int(L), int(u)] = layer_line[2 * int(L) + 2] + k.get(int(L), 0)
            k[int(L)] = k.get(int(L), 0) + 1
form_line = {}
start = next(i for i, ln in enumerate(lines) if ln.startswith("FORMS "))
stat = dict(controls=0, slow=0, found=0, confirmed=0, none=0, none_confirmed=0, trouble=[])
cone, live, sc_cut = {}, {}, set()
for it in range(int(count)):
    op = rnd.choice(ops)
    if op not in cone:
        ok, rows, sc = logic.run(base, op, work, quiet=True)
        assert ok
        sc_cut |= set(sc.cut) | {f"w.b{b}" for b in range(16)} | {f"w+1.b{b}" for b in range(17)}
        live[op] = [i for i, v in sc.last.val.items() if isinstance(i, int) and i in base.defs and v[1]] + [base.id[f"code{b}"] for b in range(21)]
        cone[op] = [i for i in sc.last.val if isinstance(i, int) and i in base.defs] + [base.id[f"code{b}"] for b in range(21)]
    i = rnd.choice(cone[op] if rnd.random() < .15 else live[op])
    if base.name[i] in sc_cut:  # free in logic.py; the other scripts are responsible for it
        continue
    table = base.defs if i in base.defs else base.adds
    us = table[i]
    ui = rnd.randrange(len(us))
    co, fa, fb, L, u = us[ui]
    kind = rnd.choice(("constant", "coefficient", "literal", "sign"))
    fb2, co2 = fb, co
    if kind == "constant":
        d = rnd.choice((-4, -1, 1, 4))
        fb2 = tuple((a, w + d) if a == 0 else (a, w) for a, w in fb) if any(a == 0 for a, _ in fb) else ((0, d),) + fb
    elif kind == "coefficient":
        co2 = num(co * rnd.choice((2, 0, -1)))
    elif kind == "literal":
        lits = [a for a, _ in fb if a]
        if not lits:
            continue
        x = rnd.choice(lits)
        fb2 = tuple((a, w) for a, w in fb if a != x)
    else:
        lits = [a for a, _ in fb if a]
        if not lits:
            continue
        x = rnd.choice(lits)
        w = dict(fb)[x]
        fb2 = tuple((a, -w if a == x else c + w if a == 0 else c) for a, c in fb)  # x -> 1 - x
    table[i] = us[:ui] + [(co2, fa, tuple(t for t in fb2 if t[1]), L, u)] + us[ui + 1:]
    base.moving = None
    t0 = time.time()
    tag = f"{op} {base.name[i]} layer {L} unit {u} {kind}"
    try:
        signal.alarm(40)
        ok, rows, sc = logic.run(base, op, work, quiet=True)
        signal.alarm(0)
    except (Slow, RecursionError):
        stat["slow"] += 1
        print("slow", tag, flush=True)
        continue
    finally:
        signal.alarm(0)
        table[i] = us
    t1 = time.time()
    # the same change in the flat file: a new form at the end of the form list
    ln = lines[place[L, u]].split()
    new = list(lines)
    nf = int(lines[start].split()[1])
    from fractions import Fraction
    fl = lambda w: repr(float(Fraction(w)))
    new[start] = f"FORMS {nf + 1}"
    fb2 = [t for t in fb2 if t[1]]
    new[start + nf] += "\n" + " ".join([str(len(fb2))] + [f"{a} {fl(w)}" for a, w in fb2])
    new[place[L, u]] = " ".join([ln[0], fl(co2), ln[2], str(nf), ln[4]])
    path = f"{work}/c{seed}.txt"
    open(path, "w").write("\n".join(new))

    def differs(texts):
        """Indices of the programs on which the changed circuit and the reference differ (or the evaluator stops)."""
        open(f"{work}/p{seed}.txt", "w").write("end\n".join(texts))
        r = subprocess.run([exe, path, "progs", f"{work}/p{seed}.txt"], capture_output=True, text=True)
        if r.returncode == 3:  # the evaluator stopped at a value outside its rules: also a difference
            return ["stop"], (r.stdout + r.stderr)[-300:]
        return [int(ln.split()[1]) for ln in r.stdout.split("\n") if ln.startswith("differs")], r.stdout[-300:]

    stat["controls"] += 1
    if not ok:
        stat["found"] += 1
        ex = [r for r in rows if r.get("real")]
        texts = [t for t in (program(op, r["inputs"], r["at_max"]) for r in ex[:6]) if t]
        seen = differs(texts) if texts else ([], "no program")
        if seen[0]:
            stat["confirmed"] += 1
        else:
            stat["trouble"].append(dict(what=tag, verdict="difference", examples=len(ex), inputs=ex[0]["inputs"] if ex else None,
                                        j=ex[0]["j"] if ex else None, out=seen[1], program=texts[:1]))
    else:
        stat["none"] += 1
        texts = [program(op, random_state(op, rnd), 0) for _ in range(400)]
        a, o = differs(texts)
        if a and a[0] == "stop":  # a value elsewhere leaves the evaluator's rules: no statement about this instruction's tokens
            stat["stopped"] = stat.get("stopped", 0) + 1
            stat["none"] -= 1
            continue
        bad = (texts[a[0]], o) if a else None
        if bad:
            stat["trouble"].append(dict(what=tag, verdict="none", program=bad[0], out=bad[1]))
        else:
            stat["none_confirmed"] += 1
    if stat["trouble"] and stat["trouble"][-1]["what"] == tag:
        print(json.dumps(stat["trouble"][-1]), flush=True)
    print("difference" if not ok else "none      ", tag, f"{t1 - t0:.1f} s, replay {time.time() - t1:.1f} s", "TROUBLE" if stat["trouble"] and
          stat["trouble"][-1]["what"] == tag else "", flush=True)
    if it % 10 == 9:
        print(it + 1, {k: v for k, v in stat.items() if k != "trouble"}, len(stat["trouble"]), flush=True)
json.dump(stat, open(f"{work}/controls{seed}.json", "w"), indent=1)
print(json.dumps(stat, indent=1)[:3000])
