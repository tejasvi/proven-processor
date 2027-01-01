"""Planted errors in the newest version (records step by step, fence.i inside, the weaker `Loaded`): one change in a copy of the sources, then the modules that depend on it are compiled again in order until one fails.
usage: see plant_all.sh"""
import os, re, shutil, signal, subprocess, sys, time
name, J = sys.argv[1], int(sys.argv[2])
B, W = os.environ["BASE"], f"w_{name}"


def lit_edit(s, lit, f):
    """replace the number `lit` in the text of a data module by f(number)"""
    m = re.search(rf"def {lit} : ℕ :=\s*((?:0x[0-9a-f]+(?: \* 2 \^ \d+)?(?: \+\s*)?)+)", s)
    x = 0
    for h, e in re.findall(r"0x([0-9a-f]+)(?: \* 2 \^ (\d+))?", m.group(1)):
        x += int(h, 16) << int(e or 0)
    return s[:m.start()] + f"def {lit} : ℕ := 0x{f(x):x}\n" + s[m.end():]


def unit_words(x):
    """word index of the first word of every unit in a literal of feed-forward units"""
    out, i = [], 0
    w = lambda k: x >> 16 * k & 65535
    while x >> 16 * i:
        out.append(i)
        i += 4 + 2 * (w(i + 2) + w(i + 3))
    return out


xor = lambda k, m: (lambda x: x ^ (m << 16 * k))


def weight(s, lit, unit, place, mask):
    """flip bits of one stored pattern: place 'c' = output weight, ('u', i) / ('g', i) = entry i of the up / gate row"""
    def f(x):
        u = unit_words(x)[unit]
        nu = x >> 16 * (u + 2) & 65535
        k = u + 1 if place == "c" else u + 4 + 2 * place[1] + 1 + (2 * nu if place[0] == "g" else 0)
        y = x ^ (mask << 16 * k)
        print("   pattern", hex(x >> 16 * k & 65535), "->", hex(y >> 16 * k & 65535))
        return y
    return lit_edit(s, lit, f)


def head_weight(s, lit, row, entry, mask):
    """flip bits of one pattern in a literal of head rows (112 bits, then pairs)"""
    def f(x):
        i = 0
        for _ in range(row):
            i += 7 + 2 * (x >> 16 * (i + 6) & 65535)
        k = i + 7 + 2 * entry + 1
        y = x ^ (mask << 16 * k)
        print("   row", [x >> 16 * (i + q) & 65535 for q in range(7)], "pattern", hex(x >> 16 * k & 65535), "->", hex(y >> 16 * k & 65535))
        return y
    return lit_edit(s, lit, f)


def rep(a, b):
    def g(s):
        assert s.count(a) >= 1, (a, s.count(a))
        return s.replace(a, b, 1)
    return g


def swap_slots(s):
    def f(x):
        a, b = 2881, 2882
        va, vb = x >> 12 * a & 4095, x >> 12 * b & 4095
        return x ^ ((va ^ vb) << 12 * a) ^ ((va ^ vb) << 12 * b)
    return lit_edit(s, "slotT", f)


first = lambda s, p: re.findall(p, s)[0]
PL = {
    "sum_bound": ("Chip/Arith.lean", rep("nz ts * (ts.map abs).sum / 2 ^ 23", "nz ts * (ts.map abs).sum / 2 ^ 10")),
    "sum_exact": ("Chip/Arith.lean", rep("(Exact24 ts → s = ts.sum)", "(Exact24 ts → |s - ts.sum| ≤ |ts.sum| / 2 ^ 8)")),
    "round_tie": ("Chip/Arith.lean", rep("rb 894 = 896", "rb 894 = 892")),
    "silu_tail": ("Chip/Arith.lean", rep("silu_zero : ∀ y, y ≤ -128 ∨ y = 0 → silu y = 0", "silu_zero : ∀ y, y ≤ -256 ∨ y = 0 → silu y = 0")),
    "norm_factor": ("Chip/Arith.lean", rep("+ 1 / 10 ^ 6) - 1| ≤ 1 / 4096 ∧", "+ 1 / 10 ^ 6) - 1| ≤ 1 / 64 ∧")),
    "last_norm_eps": ("Chip/FloatSay.lean", rep("+ 1 / 10 ^ 6) - 1| ≤ 1 / 4096 ∧", "+ 1) - 1| ≤ 1 / 4096 ∧")),
    "state_write": ("Chip/FloatHead.lean", rep("→ S' r c = V c", "→ |S' r c - V c| ≤ 1")),
    "state_half": ("Chip/FloatHead.lean", rep("|S' r c - S r c / 2| ≤ |S r c| / 2 ^ 21", "|S' r c - S r c / 2| ≤ |S r c| / 2 ^ 6")),
    "read_two": ("Chip/FloatHead.lean", rep("|w - (S r c + S r' c) / 16| ≤ (S r c + S r' c) / 2 ^ 24", "|w - (S r c + S r' c) / 16| ≤ (S r c + S r' c) / 2 ^ 12")),
    "temperature": ("Chip/FloatMain.lean", rep("CanTake Sm 478656 60 sc (ids (n + 1))", "CanTake Sm 478656 70 sc (ids (n + 1))")),
    "before_start": ("Chip/FloatMain.lean", rep("c n l j r = rdot (x n l) r.es ∧ Short (c n l j r)\n\n/-- **A run", "|c n l j r - rdot (x n l) r.es| ≤ 1 / 16 ∧ Short (c n l j r)\n\n/-- **A run")),
    "none3": ("Chip/FloatStart.lean", lambda s: s + "\n-- no change\n"),
}
path, edit = PL[name]
if os.path.exists(W):
    shutil.rmtree(W)
shutil.copytree(B, W, symlinks=True)
os.chdir(W)
old = open(path).read()
new = edit(old)
assert new != old
open(path, "w").write(new)
src = [os.path.join(d, f)[2:-5] for d, _, fs in os.walk(".") for f in fs if f.endswith(".lean") and "build" not in d]
imp = {m: [x.replace(".", "/") for x in re.findall(r"^import (\S+)", open(m + ".lean").read(), re.M)] for m in src}
imp = {m: [x for x in v if x in imp] for m, v in imp.items()}
# only what the main theorem and its existence need
need, st = set(), ["RiscvFloat"]
while st:
    m = st.pop()
    if m not in need:
        need.add(m)
        st += imp[m]
dirty = {path[:-5]}
ch = True
while ch:
    ch = False
    for m in need:
        if m not in dirty and any(x in dirty for x in imp[m]):
            dirty.add(m)
            ch = True
todo = {m for m in dirty if m in need}
for m in todo:
    if os.path.exists(f"build/{m}.olean"):
        os.remove(f"build/{m}.olean")
env = dict(os.environ, LEAN_PATH=os.path.abspath("build") + ":" + os.environ["LEAN_PATH"])
run, done, t0, fail = {}, 0, time.time(), None
n = len(todo)
while (todo or run) and not fail:
    for m in sorted(todo, key=lambda m: -len(open(m + ".lean").read())):
        if len(run) < J and all(x not in todo and x not in run for x in imp[m]):
            todo.discard(m)
            os.makedirs(os.path.dirname("build/" + m) or "build", exist_ok=True)
            run[m] = subprocess.Popen(["nice", "-n", "6", "lean", "-DmaxHeartbeats=400000", "-o", f"build/{m}.olean", m + ".lean"], stdout=open(f"build/{m}.plog", "w"), stderr=subprocess.STDOUT, env=env, start_new_session=True)
    time.sleep(0.3)
    for m, p in list(run.items()):
        if p.poll() is not None:
            del run[m]
            done += 1
            if p.returncode:
                fail = m
                break
for p in run.values():
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
msg = ""
if fail:
    msg = next((l.strip() for l in open(f"build/{fail}.plog") if "error" in l), "")[:230]
print(f"{name}: changed {path}; modules to compile again {n}, compiled {done}; " + (f"FAILS in {fail}: {msg}" if fail else "NOTHING FAILED") + f" ({time.time() - t0:.0f} s)")
os.chdir("..")
shutil.rmtree(W)
