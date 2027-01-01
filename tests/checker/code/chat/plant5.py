"""Planted errors in the statement about the chat: one sign, one factor, one argument at a time is changed in the definitions of the chat, of the text that is kept of a call, and of the sum; then everything that depends on the changed file is compiled again.  The proofs must fail,
and the unchanged control must build.   usage: python3 plant5.py SRC BUILD OUT JOBS [TOP...] [--only NAME...]      (LEAN_PATH set by the caller without BUILD; TOP: the files that must still build, default: the closing files of the chat)"""
import os, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
src, bld, out, J = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), os.path.abspath(sys.argv[3]), int(sys.argv[4])
V = [
    ("control", None, None, None),
    # the chat program (ChatRun)
    ("blank_is_printed_as_another", "Chip/ChatRun", "if p < 33 then p + 188 else", "if p < 33 then p + 187 else"),
    ("marks_shifted", "Chip/ChatRun", "else p + 247810", "else p + 247811"),
    ("sign_of_0_is_1", "Chip/ChatRun", "if 0 < y (c + i) then 2 ^ i else 0", "if 0 ≤ y (c + i) then 2 ^ i else 0"),
    ("machine_may_fall_silent", "Chip/ChatRun", "  | none => i < 248320 ∧ j < 248320", "  | none => j < 248320"),
    ("first_token_any", "Chip/ChatRun", "  first : ids 3 < 248320", "  first : ids 3 < 478644"),
    ("first_token_not_run", "Chip/ChatRun", "layers : ∀ n, 3 ≤ n → n ≤ N → LibAt", "layers : ∀ n, 4 ≤ n → n ≤ N → LibAt"),
    ("text_without_a_following_code", "Chip/ChatRun", "  next : ∀ n, 3 ≤ n → n < N → ChatNext (x n 23) (ids n) (ids (n + 1))", "  next : ∀ n, 3 ≤ n → n < N → 248320 ≤ ids n → ChatNext (x n 23) (ids n) (ids (n + 1))"),
    # what is kept of a call (ChatText)
    ("last_row_79", "Chip/ChatText", "  else if c.on = true then ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r⟩\n  else c\n", "  else if c.on = true then ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 79 then txt q % 2 ^ 128 else c.row r⟩\n  else c\n"),
    ("tokens_past_80_are_dropped", "Chip/ChatText", "  else if c.on = true then ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r⟩\n  else c\n", "  else if c.on = true then ⟨true, c.count + 1, fun r => if r = c.count + 1 then txt q % 2 ^ 128 else c.row r⟩\n  else c\n"),
    ("eight_bytes_of_a_token", "Chip/ChatText", "  else if c.on = true then ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 80 then txt q % 2 ^ 128 else c.row r⟩\n  else c\n", "  else if c.on = true then ⟨true, c.count + 1, fun r => if r = min (c.count + 1) 80 then txt q % 2 ^ 64 else c.row r⟩\n  else c\n"),
    ("opening_keeps_the_old_text", "Chip/ChatText", "if q = qOpen then ⟨true, 0, fun _ => 0⟩", "if q = qOpen then ⟨true, 0, c.row⟩"),
    ("closing_leaves_the_call_open", "Chip/ChatText", "else if q = qClose then ⟨false, c.count, c.row⟩", "else if q = qClose then ⟨c.on, c.count, c.row⟩"),
    ("words_of_a_row_turned", "Chip/ChatText", "BitVec.ofNat 32 (c.row (i / 4) / 2 ^ (32 * (i % 4)))", "BitVec.ofNat 32 (c.row (i / 4) / 2 ^ (32 * (3 - i % 4)))"),
    # the beginning
    ("run_flag_open_at_the_beginning", "Chip/ChatDialog", "  off : (∀ i, S 1 4 0 n 0 i = 0) ∨ ∀ i, S 1 4 0 n 0 i = bitRow 1 0 i", "  off : ((∀ i, S 1 4 0 n 0 i = 0) ∨ ∀ i, S 1 4 0 n 0 i = bitRow 1 0 i) ∨ True"),
    ("last_part_not_asked", "Chip/ChatBegin", "Waits E s0 c0 S0 2 ∧ ∀ l, l < 22 →", "Waits E s0 c0 S0 2 ∧ ∀ l, l < 19 →"),
    # the chat with the official model (ChatRiscv)
    ("other_call_prints", "ChatRiscv", "WordAt o (pcOf o).toNat 0x00000073#32 ∧ Link.xval o 17 = 1", "WordAt o (pcOf o).toNat 0x00000073#32 ∧ Link.xval o 17 = 2"),
    ("text_not_given_to_the_program", "ChatRiscv", "(.run (putText (c.add txt qClose).text o) (c.add txt qClose) 0)", "(.run o (c.add txt qClose) 0)"),
    ("text_without_its_last_token", "ChatRiscv", "(.run (putText (c.add txt qClose).text o) (c.add txt qClose) 0)", "(.run (putText (c.add txt qOpen).text o) (c.add txt qClose) 0)"),
    ("character_of_8_bits", "ChatRiscv", "OfficialChat txt o0 c0 (v ++ [charTok ((Link.xval o 10).toNat % 512)]) (.run o' c 0)", "OfficialChat txt o0 c0 (v ++ [charTok ((Link.xval o 10).toNat % 256)]) (.run o' c 0)"),
    ("character_of_register_a1", "ChatRiscv", "OfficialChat txt o0 c0 (v ++ [charTok ((Link.xval o 10).toNat % 512)]) (.run o' c 0)", "OfficialChat txt o0 c0 (v ++ [charTok ((Link.xval o 11).toNat % 512)]) (.run o' c 0)"),
    ("run_stays_at_the_printing_call", "ChatRiscv", "(.run o' c 0)\n  /-- the run ends", "(.run o c 0)\n  /-- the run ends"),
    ("new_line_is_another_sign", "ChatRiscv", "OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model (resume o) c)", "OfficialChat txt o0 c0 (v ++ [charTok 13]) (.model (resume o) c)"),
    ("no_new_line", "ChatRiscv", "OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model (resume o) c)", "OfficialChat txt o0 c0 v (.model (resume o) c)"),
    ("next_run_repeats_the_last_instruction", "ChatRiscv", "OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model (resume o) c)", "OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model o c)"),
    ("next_run_from_the_trap", "ChatRiscv", "OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model (resume o) c)", "OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model t c)"),
    ("run_may_leave_the_code", "ChatRiscv", "(e : OfficialStep o o') (inside : Step32.isCode (pcOf o') = true) : OfficialChat txt o0 c0 v (.run o' c (k + 1))", "(e : OfficialStep o o') (inside : Step32.isCode (pcOf o') = false) : OfficialChat txt o0 c0 v (.run o' c (k + 1))"),
    ("pace_without_the_open_instruction", "ChatRiscv", "≤ 13 * (k + 1) + 1\n", "≤ 13 * k + 1\n"),
    ("pace_of_12", "ChatRiscv", "≤ 13 * (k + 1) + 1\n", "≤ 12 * (k + 1) + 1\n"),
    ("machine_writes_in_the_models_turn", "ChatRiscv", "  | .model _ _ => ids N < 248320", "  | .model _ _ => 248320 ≤ ids N"),
    ("own_instructions_allowed", "ChatRiscv", "→ ¬Own w ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32\n\n/-- **What is asked of a run**", "→ (¬Own w ∨ True) ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32\n\n/-- **What is asked of a run**"),
    ("wfi_allowed", "ChatRiscv", "→ ¬Own w ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32\n\n/-- **What is asked of a run**", "→ ¬Own w ∧ w ≠ 0x30200073#32 ∧ (w ≠ 0x10500073#32 ∨ True)\n\n/-- **What is asked of a run**"),
    ("empty_half_page_allowed", "ChatRiscv", "def Keeps (o : OState) : Prop := ¬GapLoad (plainOf o) ∧ pcOf o ≠ 0x7FFFC#32", "def Keeps (o : OState) : Prop := (¬GapLoad (plainOf o) ∨ True) ∧ pcOf o ≠ 0x7FFFC#32"),
    ("last_word_allowed", "ChatRiscv", "def Keeps (o : OState) : Prop := ¬GapLoad (plainOf o) ∧ pcOf o ≠ 0x7FFFC#32", "def Keeps (o : OState) : Prop := ¬GapLoad (plainOf o) ∧ (pcOf o ≠ 0x7FFFC#32 ∨ True)"),
    # no fault
    ("four_fault_tokens", "ChatClean", "def FaultTok (q : ℕ) : Prop := ∃ c, c < 8 ∧", "def FaultTok (q : ℕ) : Prop := ∃ c, c < 4 ∧"),
    ("last_word_any", "ChatClean", "def LastEmpty (o : OState) : Prop := ∀ w, WordAt o 0x7FFFC w → Step32.decode w = .illegal", "def LastEmpty (o : OState) : Prop := ∀ w, WordAt o 0x7FFFC w → (Step32.decode w = .illegal ∨ True)"),
    ("memory_behind_the_calculator_any", "ChatCalc", "def HoldsCalculator (o : OState) : Prop := ∀ i, i < 65536 →", "def HoldsCalculator (o : OState) : Prop := ∀ i, i < 2734 →"),
    # the program that adds
    ("expression_behind_the_first_sign", "Adder/Spec", "if 60 ∈ behind 2 t then some ((behind 2 t).takeWhile (· ≠ 60)) else none", "if 60 ∈ behind 1 t then some ((behind 1 t).takeWhile (· ≠ 60)) else none"),
    ("digits_turned", "Adder/Spec", "def value (ds : List ℕ) : ℕ := Nat.ofDigits 10 ds.reverse", "def value (ds : List ℕ) : ℕ := Nat.ofDigits 10 ds"),
    ("tab_is_a_blank", "Adder/Spec", "def Blank (c : ℕ) : Prop := c = 32 ∨ c = 10", "def Blank (c : ℕ) : Prop := c = 32 ∨ c = 9"),
    ("minus_for_plus", "Adder/Spec", "t = a.text ++ as.flatMap (fun b => 43 :: b.text) ∧ v =", "t = a.text ++ as.flatMap (fun b => 45 :: b.text) ∧ v ="),
    ("empty_number_allowed", "Adder/Spec", "  some : a.digits ≠ []", "  some : a.digits ≠ [] ∨ True"),
    ("result_turned", "Adder/Spec", "else (Nat.digits 10 v).reverse.map (48 + ·)", "else (Nat.digits 10 v).map (48 + ·)"),
    ("frame_without_a_line", "Adder/Spec", "s ++ [10, 257, 10, 258, 10, 10, 259, 10]", "s ++ [10, 257, 10, 258, 10, 259, 10]"),
    ("one_word_of_the_program", "Adder/Program", "  0x00a00513, --   3         li a0, 10", "  0x00b00513, --   3         li a0, 10"),
    ("eight_bytes_in_the_sum", "ChatSum", "def tokenChars (txt : ℕ → ℕ) (q : ℕ) : List ℕ := ((List.range 16)", "def tokenChars (txt : ℕ → ℕ) (q : ℕ) : List ℕ := ((List.range 8)"),
    ("reply_without_new_line", "ChatSum", "(Adder.answer t).map charTok ++ [charTok 10]\n", "(Adder.answer t).map charTok ++ []\n"),
    ("sum_for_calls_of_81", "ChatSum", "(free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 80) :\n    replyTo (qs.flatMap (tokenChars txt)) <+: rest ∨ (rest <+: replyTo (qs.flatMap (tokenChars txt)) ∧ trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 780014) := by\n  obtain ⟨R0, w⟩", "(free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (short : qs.length ≤ 81) :\n    replyTo (qs.flatMap (tokenChars txt)) <+: rest ∨ (rest <+: replyTo (qs.flatMap (tokenChars txt)) ∧ trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 780014) := by\n  obtain ⟨R0, w⟩"),
    ("waits_at_the_first_word", "ChatSum", "{o0 : OState} (start : Shows E s0 o0) (waits : pcOf o0 = codeAddr 2) (code : HoldsCode Adder.program o0)\n    {v qs rest", "{o0 : OState} (start : Shows E s0 o0) (waits : pcOf o0 = codeAddr 0) (code : HoldsCode Adder.program o0)\n    {v qs rest"),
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
