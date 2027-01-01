"""Planted errors: one change in a copy of the sources, then the modules that depend on it are compiled again in order until one fails.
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
    "weight_gate": ("Chip/Data/R14_0.lean", lambda s: weight(s, "r14_0_5", 7, ("g", 1), 1)),
    "weight_up": ("Chip/Data/R10_3.lean", lambda s: weight(s, "r10_3_2", 3, ("u", 0), 1)),
    "weight_out": ("Chip/Data/R20_0.lean", lambda s: weight(s, "r20_0_20", 5, "c", 0x8000)),
    "unit_lost": ("Chip/Data/R16_2.lean", rep("(32, r16_2_3)", "(31, r16_2_3)")),
    "weight_head": ("Chip/Data/H9_0.lean", lambda s: head_weight(s, first(s, r"def (\w+) : ℕ :="), 3, 0, 1)),
    "weight_head_out": ("Chip/Data/H13_4.lean", lambda s: head_weight(s, first(s, r"def (\w+) : ℕ :="), 2, 0, 0x80)),
    "table_columns": ("Chip/Data/Tables.lean", swap_slots),
    "net_fade": ("Chip/Table.lean", rep("else if a = 110 then 1 / 2 else 0", "else if a = 110 then 1 / 4 else 0")),
    "net_read": ("Chip/Table.lean", rep("(rows.map (S · c)).sum * 8 /", "(rows.map (S · c)).sum * 4 /")),
    "net_write": ("Chip/Net.lean", rep("then newR x n (kind (2 + w) h) c else fade", "then newR x n (kind (2 + w) h) c + S r c else fade")),
    "net_order": ("Chip/Net.lean", rep("val16 (r.taps.getD 0 0) * rdot (x n) r.es + val16 (r.taps.getD 1 0) * rdot (x (n - 1)) r.es", "val16 (r.taps.getD 1 0) * rdot (x n) r.es + val16 (r.taps.getD 0 0) * rdot (x (n - 1)) r.es")),
    "net_norm": ("Chip/Raw.lean", rep("val16 b * (x s / 2 ^ 37) + rdot x es", "val16 b * (x s / 2 ^ 36) + rdot x es")),
    "net_silu": ("Chip/Raw.lean", rep("val16 r.c * (max (rdot x r.gate) 0 * rdot x r.up)", "val16 r.c * (rdot x r.gate * rdot x r.up)")),
    "machine_sra": ("Chip/Machine.lean", rep("else if op = oSRA then some (a.sshiftRight (b.toNat % 32))", "else if op = oSRA then some (a >>> (b.toNat % 32))")),
    "machine_link": ("Chip/Machine.lean", rep("let link := BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1))", "let link := BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n))")),
    "row_marker": ("Chip/Rows.lean", rep("else if v = 155 then 49024\n", "else if v = 155 then 16256\n")),
    "muted_sign": ("Chip/Say.lean", rep("= if s = 216 then -65 / 4 else 0", "= if s = 216 then 65 / 4 else 0")),
    "host_word": ("Chip/Host.lean", rep("| .inst (.op op rd rs1 rs2) => pack (opNum op) rd.toNat rs1.toNat rs2.toNat 0", "| .inst (.op op rd rs1 rs2) => pack (opNum op) rd.toNat rs2.toNat rs1.toNat 0")),
    "loaded_count": ("Chip/Trace.lean", rep("cnt0 : ∀ c, S 1 1 0 2 0 c = if c = 2 then 128 * (1 / 2) ^ s.n else 0", "cnt0 : ∀ c, S 1 1 0 2 0 c = if c = 2 then 128 * (1 / 2) ^ (s.n + 1) else 0")),
    "none": ("Chip/Table.lean", lambda s: s + "\n-- no change\n"),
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
need, st = set(), ["Chip/Main", "Chip/Exist"] + (["Chip/Follow"] if "Chip/Follow" in imp else [])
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
env = dict(os.environ, LEAN_PATH=os.environ["LEAN_PATH"] + ":" + os.path.abspath("build"))
run, done, t0, fail = {}, 0, time.time(), None
n = len(todo)
while (todo or run) and not fail:
    for m in sorted(todo, key=lambda m: -len(open(m + ".lean").read())):
        if len(run) < J and all(x not in todo and x not in run for x in imp[m]):
            todo.discard(m)
            os.makedirs(os.path.dirname("build/" + m), exist_ok=True)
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
