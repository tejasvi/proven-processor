"""Planted errors in the statement about the chat: one sign, one factor, one argument at a time is changed in the definitions of the chat, of the text that is kept of a call, and of the sum; then everything that depends on the changed file is compiled again.  The proofs must fail,
and the unchanged control must build.   usage: python3 plant5.py SRC BUILD OUT JOBS [TOP...] [--only NAME...]      (LEAN_PATH set by the caller without BUILD; TOP: the files that must still build, default: the closing files of the chat)"""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
src, bld, out, J = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4])
V = [
    ("control", "Chip/FloatFF", "def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ :=", "def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ  :="),
    # the two norms at a word
    ("own_numbers_without_a_bound", "Chip/ChatRun", "∃ o : ℕ → ℕ → ℚ, (∀ l k, |o l k| ≤ 2 ^ 16) ∧ LibAt L (rowCol txt (ids n)) o x c T n\n  /-- `nxt", "∃ o : ℕ → ℕ → ℚ, LibAt L (rowCol txt (ids n)) o x c T n\n  /-- `nxt"),
    ("own_numbers_up_to_2^40", "Chip/FloatFF", "∃ o no : ℕ → ℚ, (∀ k, |o k| ≤ 2 ^ 16) ∧ NormRule A 3968 (mix x o) (mix nx no)", "∃ o no : ℕ → ℚ, (∀ k, |o k| ≤ 2 ^ 40) ∧ NormRule A 3968 (mix x o) (mix nx no)"),
    ("own_numbers_are_0_again", "Chip/FloatFF", "def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ := fun k => if k < 1408 then x k else o (k - 1408)", "def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ := fun k => if k < 1408 then x k else 0 * o (k - 1408)"),
    ("first_norm_over_the_machine_columns_only", "Chip/LibRun", "(nx : Col) (no : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (d : Col) : Prop where\n  /-- [2] `hidden_states = self.input_layernorm(hidden_states)`, over all 3,968 columns; the stored gains of a machine layer are 0.  Behind it the code calls `apply_mask_to_padding_states` [3], which changes nothing for one sequence\n  without padding -/\n  norm : LibNorm L 3968 (mix x o) (mix nx no)", "(nx : Col) (no : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (d : Col) : Prop where\n  /-- [2] `hidden_states = self.input_layernorm(hidden_states)`, over all 3,968 columns; the stored gains of a machine layer are 0.  Behind it the code calls `apply_mask_to_padding_states` [3], which changes nothing for one sequence\n  without padding -/\n  norm : LibNorm L 1408 (mix x o) (mix nx no)"),
    ("second_norm_over_the_machine_columns_only", "Chip/LibRun", "the stored gains of a machine layer are 0 -/\n  norm : LibNorm L 3968 (mix x o) (mix nx no)", "the stored gains of a machine layer are 0 -/\n  norm : LibNorm L 1408 (mix x o) (mix nx no)"),
    ("columns_in_the_wrong_place", "Chip/FloatFF", "def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ := fun k => if k < 1408 then x k else o (k - 1408)", "def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ := fun k => if k < 2560 then o k else x (k - 2560)"),
    ("own_numbers_at_tokens_of_the_machine", "Chip/LibRun", "LibAt L (rowCol txt (ids n)) (fun _ _ => 0) x c T n\n", "LibAt L (rowCol txt (ids n)) (fun _ _ => 2 ^ 20) x c T n\n"),
    ("vocabulary_of_the_wrong_token", "Chip/ChatRun", "LibAt L (rowCol txt (ids n)) (fun _ => own (ids n)) x c T n", "LibAt L (rowCol txt (ids n)) (fun _ => own (ids (n + 1))) x c T n"),
]
EXTRA = {}
text = lambda d, m: open(f"{d}/{m}.lean").read()
mods = [os.path.relpath(os.path.join(d, f), src)[:-5] for d, _, fs in os.walk(src) for f in fs if f.endswith(".lean")]
imp = {m: [x.replace(".", "/") for x in re.findall(r"^import (\S+)", text(src, m), re.M) if os.path.exists(f"{src}/{x.replace('.', '/')}.lean")] for m in mods}
only = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else []
if only:
    sys.argv = sys.argv[:sys.argv.index("--only")]; V = [v for v in V if v[0] in only]
need, todo = set(), sys.argv[5:] or ["ChatServes", "ChatClean", "ChatCalc", "ChatHello", "ChatSum", "ChatTotal", "ChatOnce"]
while todo:
    m = todo.pop()
    if m not in need:
        need.add(m); todo += imp[m]
def after(m):
    """m and everything needed that imports it, in an order in which it can be compiled"""
    hit = {m}
    while True:
        more = {x for x in need if x not in hit and any(y in hit for y in imp[x])}
        if not more: break
        hit |= more
    order = []
    while hit:
        ready = sorted(x for x in hit if not any(y in hit for y in imp[x]))
        order += ready; hit -= set(ready)
    return order
def one(v):
    name, m, a, b = v
    d = f"{out}/{name}"
    shutil.rmtree(d, ignore_errors=True)
    first = m or "Chip/Lib32"
    more = EXTRA.get(name, [])                                 # the places where existence proofs give this field: repaired, so that the error shows where the field is used
    hit = after(first)
    for x in need:                                              # unchanged compiled files by link
        os.makedirs(os.path.dirname(f"{d}/b/{x}"), exist_ok=True); os.makedirs(os.path.dirname(f"{d}/s/{x}"), exist_ok=True)
        if x not in hit: os.symlink(f"{bld}/{x}.olean", f"{d}/b/{x}.olean")
        t = text(src, x)
        if x == m:
            assert t.count(a) == 1, (name, t.count(a))
            t = t.replace(a, b)
        for y, a2, b2 in more:
            if x == y:
                assert t.count(a2) == 1, (name, y, t.count(a2))
                t = t.replace(a2, b2)
        open(f"{d}/s/{x}.lean", "w").write(t)
    env = dict(os.environ, LEAN_PATH=f"{d}/b:" + os.environ["LEAN_PATH"])
    for k, x in enumerate(hit):
        p = subprocess.run(["lean", "-DmaxHeartbeats=400000", "-o", f"{d}/b/{x}.olean", f"{x}.lean"], cwd=f"{d}/s", env=env, capture_output=True, text=True)
        if p.returncode:
            e = [l for l in p.stdout.split("\n") if "error" in l]
            ln = [int(re.search(r":(\d+):\d+: error", l).group(1)) for l in e if re.search(r":(\d+):\d+: error", l)]
            th = []
            tx = open(f"{d}/s/{x}.lean").read().split("\n")
            for n in ln:
                i = n - 1
                while i >= 0 and not re.match(r"(theorem|def|structure|lemma|instance)", tx[i]): i -= 1
                th.append(tx[i].split()[1] if i >= 0 else "?")
            return f"{name:36s} {first:16s} FAILS in {x} after {k} modules; in the proof of {', '.join(sorted(set(th)))}; {e[0][-150:] if e else p.stdout[-150:]}"
    return f"{name:36s} {first:16s} BUILDS, {len(hit)} modules"
with ThreadPoolExecutor(J) as ex:
    for r in ex.map(one, V): print(r, flush=True)
