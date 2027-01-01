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
    "ends_number": ("Official.lean", rep("Step32.isCode (pcOf o') = false ∧ c = 6)", "Step32.isCode (pcOf o') = false ∧ c = 5)")),
    "ends_address": ("Official.lean", rep("Link.val o' .mepc = pcOf o ∧ c = causeOf f", "Link.val o' .mepc = pcOf o' ∧ c = causeOf f")),
    "shows_pc": ("Official.lean", rep("pc : pcOf o = codeAddr (s.anchor + s.n)", "pc : pcOf o = codeAddr (s.anchor + s.n + 1)")),
    "records_order": ("Chip/Follow.lean", rep("l (i + 1) = l i ++ m", "l (i + 1) = m ++ l i")),
    "records_refresh": ("Chip/Follow.lean", rep("OneStep E s (⟨M.fR, s.pc⟩ :: r.toks) s'", "OneStep E s r.toks s'")),
    "loaded_reg": ("Chip/Trace.lean", rep("colSum S r i = 128 * B ((reg r).toNat.testBit i = true)", "colSum S r i = 64 * B ((reg r).toNat.testBit i = true)")),
    "loaded_ram": ("Chip/Trace.lean", rep("S r (2 + i) + S r (34 + i) = 128 * B (w.toNat.testBit i = true)", "S r (2 + i) = 128 * B (w.toNat.testBit i = true)")),
    "loaded_clean": ("Chip/Trace.lean", rep("S r 0 = 16777216 ∧ S r 1 = 16777216 ∧ ∀ c, 2 ≤ c → S r c = 0 ∨ S r c = 128", "S r 0 = 16777216 ∧ ∀ c, 2 ≤ c → S r c = 0 ∨ S r c = 128")),
    "fence_word": ("Step32.lean", rep("funct3 w = 0b000 ∨ funct3 w = 0b001 then", "funct3 w = 0b000 ∨ funct3 w = 0b010 then")),
    "calls_long": ("Chip/Between.lean", rep("→ n ≤ a + 80", "→ n ≤ a + 81")),
    "calls_closed": ("Chip/Between.lean", rep("(∀ c, S 1 5 0 n 0 c = 0) ∨ ∀ c, S 1 5 0 n 0 c = bitRow 1 0 c", "(∀ c, S 1 5 0 n 0 c = 0) ∨ ∀ c, S 1 5 0 n 0 c = bitRow 1 1 c")),
    "calls_resume": ("Official.lean", rep("def resume (o : OState) : OState := Link.wr o .PC (pcOf o + 4)", "def resume (o : OState) : OState := Link.wr o .PC (pcOf o)")),
    "calls_open_id": ("Chip/Between.lean", rep("def qClose : ℕ := 248059", "def qClose : ℕ := 248060")),
    "calls_first": ("Riscv.lean", rep("ids (p + 2 + m) = idOf t) ∧\n      (∀ i, i ≤ k → p + 1 + (l i).length ≤ e", "ids (p + 1 + m) = idOf t) ∧\n      (∀ i, i ≤ k → p + 1 + (l i).length ≤ e")),
    "none2": ("Chip/Trace.lean", lambda s: s + "\n-- no change\n"),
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
need, st = set(), ["Riscv"]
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
