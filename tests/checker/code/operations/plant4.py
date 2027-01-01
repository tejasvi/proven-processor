"""Planted errors in the statement about a library: one sign, one factor, one argument at a time is changed in the definitions of what a library computes; then everything that depends on the changed file is compiled again.  The proofs must fail,
and the unchanged control must build.   usage: python3 plant4.py SRC BUILD OUT JOBS [TOP...] [--only NAME...]      (LEAN_PATH set by the caller without BUILD; TOP: the files that must still build, default LibRiscv)"""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
src, bld, out, J = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4])
V = [
    ("control", None, None, None),
    ("sum_error_2^-12", "Chip/Lib32", "  exact : Bits24 x → y = x\n  close : |y - x| ≤ |x| / 2 ^ 23", "  exact : Bits24 x → y = x\n  close : |y - x| ≤ |x| / 2 ^ 12"),
    ("sum_not_exact", "Chip/Lib32", "  exact : Bits24 x → y = x\n  close : |y - x| ≤ |x| / 2 ^ 23", "  exact : Bits24 x → y = x ∨ |y - x| ≤ |x| / 2 ^ 23\n  close : |y - x| ≤ |x| / 2 ^ 23"),
    ("addition_without_a_rule", "Chip/Lib32", "x ≠ 0 → y ≠ 0 → op (x + y) z → Sum32 op (a ++ b) z", "x ≠ 0 → y ≠ 0 → (op (x + y) z ∨ |z| ≤ 2 * |x + y|) → Sum32 op (a ++ b) z"),
    ("ties_to_any_side", "Chip/Lib32", "z = y ∨ ∃ m e : ℤ, |m| ≤ 2 ^ 23 ∧ y = m * (2 : ℚ) ^ e", "z = y ∨ ∃ m e : ℤ, |m| ≤ 2 ^ 24 ∧ y = m * (2 : ℚ) ^ e"),
    ("tiny_becomes_up_to_1", "Chip/Lib32", "  inside : InRange x → op x y\n  below : |x| ≤ 1 / 2 ^ 126 → |y| ≤ 1 / 2 ^ 126", "  inside : InRange x → op x y\n  below : |x| ≤ 1 / 2 ^ 126 → |y| ≤ 1"),
    ("range_ends_at_2^20", "Chip/Lib32", "x = 0 ∨ 1 / 2 ^ 126 ≤ |x| ∧ |x| ≤ 2 ^ 127", "x = 0 ∨ 1 / 2 ^ 126 ≤ |x| ∧ |x| ≤ 2 ^ 20"),
    ("16_bits_one_off", "Chip/Lib32", "inside : InRange x → y = round8 x", "inside : InRange x → |y - round8 x| ≤ |x| / 2 ^ 8"),
    ("activation_from_256", "Chip/Lib32", "silu16_id : ∀ y, 128 ≤ y → silu16 y = y", "silu16_id : ∀ y, 256 ≤ y → silu16 y = y"),
    ("half_up_to_2^-10", "Chip/Lib32", "decay_half : |exp (-softplus 0) - 1 / 2| ≤ 1 / 2 ^ 23", "decay_half : |exp (-softplus 0) - 1 / 2| ≤ 1 / 2 ^ 10"),
    ("key_length_only_close", "Chip/Lib32", "rsqrt_one : rsqrt 16384 = 1 / 128", "rsqrt_one : |rsqrt 16384 - 1 / 128| ≤ 1 / 2 ^ 27"),
    ("inverse_root_up_to_2^-9", "Chip/Lib32", "|rsqrt x ^ 2 * x - 1| ≤ 1 / 2 ^ 20", "|rsqrt x ^ 2 * x - 1| ≤ 1 / 2 ^ 9"),
    ("decay_bias_-109", "Chip/LibStep", "Lim Ieee32 (a + -110) h", "Lim Ieee32 (a + -109) h"),
    ("decay_sign", "Chip/LibStep", "Lim Ieee32 (-L.exp 0 * L.softplus h) g", "Lim Ieee32 (L.exp 0 * L.softplus h) g"),
    ("root_as_factor", "Chip/LibStep", "Lim Ieee32 (q i / L.root) (u i)", "Lim Ieee32 (q i * L.root) (u i)"),
    ("decay_of_wrong_number", "Chip/LibStep", "Lim Ieee32 (S r c * L.exp g) (S1 r c)", "Lim Ieee32 (S r c * L.exp h) (S1 r c)"),
    ("key_reads_old_state", "Chip/LibStep", "Sum32 (Lim Op32) (products (fun r => S1 r c) k) (m c)", "Sum32 (Lim Op32) (products (fun r => S r c) k) (m c)"),
    ("difference_turned", "Chip/LibStep", "Lim Ieee32 (V c - m c) (w c)", "Lim Ieee32 (m c - V c) (w c)"),
    ("gate_without_sigmoid", "Chip/LibStep", "Lim Ieee32 (w c * L.sigm b) (δ c)", "Lim Ieee32 (w c * b) (δ c)"),
    ("write_on_old_state", "Chip/LibStep", "Lim Ieee32 (S1 r c + p) (S' r c)", "Lim Ieee32 (S r c + p) (S' r c)"),
    ("write_rounded_like_a_row", "Chip/LibStep", "Lim Ieee32 (S1 r c + p) (S' r c)", "Lim Near32 (S1 r c + p) (S' r c)"),
    ("read_before_the_write", "Chip/LibStep", "LibRow (products (fun r => S' r c) u) (out c)", "LibRow (products (fun r => S1 r c) u) (out c)"),
    ("mean_by_product", "Chip/LibNorm", "def OneOver (d c : ℚ) : Prop := c = 1 / d ∨ Ieee32 (1 / d) c", "def OneOver (d c : ℚ) : Prop := c = d ∨ Ieee32 (1 / d) c"),
    ("epsilon_subtracted", "Chip/LibNorm", "add : Lim Ieee32 (m + e) t", "add : Lim Ieee32 (m - e) t"),
    ("norm_divides", "Chip/LibNorm", "/-- `x * torch.rsqrt(...)` -/\n  scale : Lim Ieee32 (x * f) p", "/-- `x * torch.rsqrt(...)` -/\n  scale : Lim Ieee32 (x / f) p"),
    ("gain_without_1", "Chip/LibNorm", "gain : Lim Ieee32 (1 + g) w", "gain : Lim Ieee32 g w"),
    ("temperature_as_factor", "Chip/LibSampler", "def Over32 (d c : ℚ) : Prop := c = 1 / d ∨ c = round32 (1 / d)", "def Over32 (d c : ℚ) : Prop := c = d ∨ c = round32 (1 / d)"),
    ("softmax_difference_turned", "Chip/LibSampler", "a t = round32 (z t - g)", "a t = round32 (g - z t)"),
    ("output_gate_through_the_sigmoid", "Chip/LibRun", "gated : ∀ i, i < 128 → LibRow [y i * L.silu (z i)] (f i)", "gated : ∀ i, i < 128 → LibRow [y i * L.sigm (z i)] (f i)"),
    ("convolution_turned", "Chip/LibRun", "val16 (r.taps.getD 0 0) * c 0 r, val16 (r.taps.getD 1 0) * c 1 r", "val16 (r.taps.getD 1 0) * c 0 r, val16 (r.taps.getD 0 0) * c 1 r"),
    ("stream_minus_part", "Chip/LibRun", "/-- [21] `hidden_states = residual + hidden_states` -/\n  sum : ∀ s, s < 1408 → LibRow [x s, d s] (y s)", "/-- [21] `hidden_states = residual + hidden_states` -/\n  sum : ∀ s, s < 1408 → LibRow [x s, -d s] (y s)"),
    ("infinite_reads_allowed", "Chip/LibRun", "finite : ∀ i, i < 4096 → |W.m i| < 2 ^ 128", "finite : ∀ i, i < 4096 → |W.m i| < 2 ^ 128 ∨ True"),
    ("value_from_the_key_rows", "Chip/LibRun", "value : ∀ i, i < 128 → AtRow (kind (2 + w) h) i (LibChan L c) (V i)", "value : ∀ i, i < 128 → AtRow (kind (1 + w) h) i (LibChan L c) (V i)"),
    ("unit_without_activation", "Chip/LibRun", "/-- [18, 19] `self.act_fn(...) * ...`; the activation is the SiLU, of a 16-bit tensor with a 16-bit result -/\n  prod : LibRow [L.silu16 g * u] p", "/-- [18, 19] `self.act_fn(...) * ...`; the activation is the SiLU, of a 16-bit tensor with a 16-bit result -/\n  prod : LibRow [g * u] p"),
    ("text_region_of_half_a_page", "Link/State", "{ base := 0x8000#64, size := 0x1000#64,", "{ base := 0x8000#64, size := 0x800#64,"),
    ("text_region_writable", "Link/State", "{ base := 0x8000#64, size := 0x1000#64, attributes := attrs .IOMemory false true false,", "{ base := 0x8000#64, size := 0x1000#64, attributes := attrs .IOMemory false true true,"),
    ("empty_half_page_allowed", "Official", "¬WordAt o (pcOf o).toNat 0x10500073 ∧ ¬GapLoad (plainOf o)", "¬WordAt o (pcOf o).toNat 0x10500073 ∧ (¬GapLoad (plainOf o) ∨ True)"),
    ("text_to_0x8FFF_in_the_plain_model", "Step32", "def isText (a : Word) : Bool := 0x8000 ≤ a.toNat && a.toNat < 0x8800", "def isText (a : Word) : Bool := 0x8000 ≤ a.toNat && a.toNat < 0x9000"),
]
EXTRA = {
    "sum_not_exact": [("Chip/Lib32", "  ⟨h.exact, h.close.trans (by have := abs_nonneg x; rw", "  ⟨fun b => Or.inl (h.exact b), h.close.trans (by have := abs_nonneg x; rw")],
    "key_length_only_close": [("Chip/LibNorm", "rsqrt_one := r3 _ rfl", "rsqrt_one := by rw [r3 _ rfl]; norm_num")],
    "infinite_reads_allowed": [("Chip/LibSeq", "⟨h1, fun i _ => hz i, hm, fun i _ => hp i,", "⟨h1, fun i _ => hz i, fun i hi => Or.inl (hm i hi), fun i _ => hp i,")],
}
text = lambda d, m: open(f"{d}/{m}.lean").read()
mods = [os.path.relpath(os.path.join(d, f), src)[:-5] for d, _, fs in os.walk(src) for f in fs if f.endswith(".lean")]
imp = {m: [x.replace(".", "/") for x in re.findall(r"^import (\S+)", text(src, m), re.M) if os.path.exists(f"{src}/{x.replace('.', '/')}.lean")] for m in mods}
only = sys.argv[sys.argv.index("--only") + 1:] if "--only" in sys.argv else []
if only:
    sys.argv = sys.argv[:sys.argv.index("--only")]; V = [v for v in V if v[0] in only]
need, todo = set(), sys.argv[5:] or ["LibRiscv"]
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
