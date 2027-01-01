/-
ChatHello: the smallest program for the chat.  Eight instructions print "hi" and end, and the next tool call finds the program at its first instruction again.  For it every condition of the closing theorems holds, whatever the language
model writes, and the theorems say what the user reads: behind every closed tool call "hi" and a new line.
-/
import ChatServes

namespace Chip

open M (Word Tok)
open Link (OState)

/-! ### the program -/

/-- **The program**: eight instruction words, at the beginning of the code memory -/
def hiProgram : List Word := [
  0x00100893, -- 0   li a7, 1        # the call that prints
  0x06800513, -- 1   li a0, 'h'
  0x00000073, -- 2   ecall
  0x06900513, -- 3   li a0, 'i'
  0x00000073, -- 4   ecall
  0x05D00893, -- 5   li a7, 93       # the call that ends the run
  0x00000073, -- 6   ecall
  0xFE5FF06F] -- 7   j 0             # the next run begins here

/-- the start: all registers and all memories are 0, but for the program -/
def hiState : Step32.State :=
  ⟨fun _ => 0, 0x40000, fun a => if 262144 ≤ a.toNat ∧ a.toNat < 262176 then BitVec.ofNat 8 ((hiProgram.getD ((a.toNat - 262144) / 4) 0).toNat / 256 ^ ((a.toNat - 262144) % 4)) else 0⟩

/-- the official state `o` stands at instruction `i` of the program, which is still in the code memory -/
structure HiAt (o : OState) (i : ℕ) : Prop where
  rel : Link.Rel (plainOf o) o
  pc : pcOf o = codeAddr i
  code : ∀ k, k < 65536 → WordAt o (262144 + 4 * k) (hiProgram.getD k 0)

theorem HiAt.step {o : OState} {i : ℕ} (H : HiAt o i) (hi : i < 65536) : Step32.step (plainOf o) = Step32.stepWord (hiProgram.getD i 0) (plainOf o) := by
  have p : (plainOf o).pc = codeAddr i := H.pc
  have w : (plainOf o).load32 (codeAddr i) = hiProgram.getD i 0 := (wordAt_load H.rel.mem (fun j hj => mem_code hi hj) (by omega)).mp (H.code i hi)
  unfold Step32.step
  rw [p, ite_eq_right (by rw [codeAddr_nat hi.le]; omega), ite_eq_right (by rw [codeAddr_code hi]; simp), w]

/-- the word at the program counter -/
theorem HiAt.call {o : OState} {i : ℕ} (H : HiAt o i) (hi : i < 65536) : WordAt o (pcOf o).toNat 0x00000073#32 ↔ hiProgram.getD i 0 = 0x00000073#32 := by
  rw [H.pc, codeAddr_nat hi.le]
  have w := H.code i hi
  rw [wordAt_load H.rel.mem (fun j hj => mem_code hi hj) (by omega)] at w ⊢
  rw [w]

/-- the official state that an instruction without a store leads to -/
theorem HiAt.goes {o o' : OState} {i k : ℕ} (H : HiAt o i) {σ' : Step32.State} (r : Link.Rel σ' o') (pc : σ'.pc = codeAddr k) (mem : σ'.mem = (plainOf o).mem) : HiAt o' k := by
  refine ⟨(rel_first r r).1, r.pc.trans pc, fun n hn => ?_⟩
  rw [wordAt_load r.mem (fun j hj => mem_code hn hj) (by omega)]
  have w := (wordAt_load H.rel.mem (fun j hj => mem_code hn hj) (by omega)).mp (H.code n hn)
  rw [← w]; simp only [Step32.State.load32, mem]

/-- an instruction that puts a constant into a register -/
theorem hi_li {w : Word} {rd : Step32.Reg} {n : BitVec 12} (hd : Step32.decode w = .inst (.opImm .add rd 0 n)) (σ : Step32.State) : Step32.stepWord w σ = .next (σ.setX rd (n.signExtend 32)).advance := by
  unfold Step32.stepWord; rw [hd]
  show Step32.Outcome.next (σ.setX rd (Step32.State.x σ 0 + n.signExtend 32)).advance = _
  rw [show Step32.State.x σ 0 = 0#32 from rfl, BitVec.zero_add]

theorem setX_mem (σ : Step32.State) (rd : Step32.Reg) (v : Word) : (σ.setX rd v).mem = σ.mem ∧ (σ.setX rd v).pc = σ.pc := by unfold Step32.State.setX; split_ifs <;> exact ⟨rfl, rfl⟩

/-! ### what the user reads -/

/-- what stands in the text for a word of the language model: the word; and behind the one that closes a tool call "hi" and a new line -/
def hiAnswer (q : ℕ) : List ℕ := if q = qClose then [qClose, charTok 104, charTok 105, charTok 10] else [q]

/-- at each place of the program: what was printed in this run, and what the registers a7 and a0 hold -/
def hiPlace (o : OState) : ℕ → List ℕ → Prop
  | 0, p => p = []
  | 1, p => p = [] ∧ Link.xval o 17 = 1
  | 2, p => p = [] ∧ Link.xval o 17 = 1 ∧ Link.xval o 10 = 104
  | 3, p => p = [charTok 104] ∧ Link.xval o 17 = 1
  | 4, p => p = [charTok 104] ∧ Link.xval o 17 = 1 ∧ Link.xval o 10 = 105
  | 5, p => p = [charTok 104, charTok 105]
  | 6, p => p = [charTok 104, charTok 105] ∧ Link.xval o 17 = 93
  | 7, p => p = []
  | _, _ => False

/-- what holds at every turn of a chat with this program; `u`: the words of the language model so far -/
def HiSide (v : List ℕ) : Side → Prop
  | .model o _ => (HiAt o 0 ∨ HiAt o 7) ∧ ∃ u : List ℕ, v = u.flatMap hiAnswer
  | .run o _ _ => ∃ i, i < 8 ∧ HiAt o i ∧ ∃ (u p : List ℕ), v = u.flatMap hiAnswer ++ [qClose] ++ p ∧ hiPlace o i p

theorem SameCode.still {o o' : OState} (h : SameCode o o') {k : ℕ} (hk : k < 65536) {w : Word} (a : WordAt o (262144 + 4 * k) w) : WordAt o' (262144 + 4 * k) w := fun j hj => by
  have t : (BitVec.ofNat 32 (262144 + 4 * k + j)).toNat = 262144 + 4 * k + j := by rw [BitVec.toNat_ofNat]; omega
  have := h (BitVec.ofNat 32 (262144 + 4 * k + j)) (by unfold Step32.isCode; rw [t]; simp; omega)
  rw [t] at this; rw [this]; exact a j hj

theorem HiAt.putText {o : OState} {i : ℕ} (H : HiAt o i) (text : ℕ → Word) : HiAt (Chip.putText text o) i :=
  ⟨(rel_first (rel_putText H.rel text) (rel_putText H.rel text)).1, (pc_putText text o).trans H.pc, fun k hk => (SameCode.putText text o).still hk (H.code k hk)⟩

theorem HiAt.advance {o o' : OState} {i : ℕ} (H : HiAt o i) (r : Link.Rel (plainOf o).advance o') : HiAt o' (i + 1) :=
  H.goes r (by show pcOf o + 4 = _; rw [H.pc, codeAddr_succ]) rfl

theorem answers_word {u : List ℕ} {q : ℕ} (h : q ≠ qClose) : (u ++ [q]).flatMap hiAnswer = u.flatMap hiAnswer ++ [q] := by simp [List.flatMap_append, hiAnswer, h]
theorem answers_close (u : List ℕ) : (u ++ [qClose]).flatMap hiAnswer = u.flatMap hiAnswer ++ [qClose] ++ [charTok 104, charTok 105] ++ [charTok 10] := by simp [List.flatMap_append, hiAnswer]

/-- **Every chat with this program**: behind every closed tool call the user reads "hi" and a new line. -/
theorem hi_side {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} (start : HiAt o0 0) {v : List ℕ} {side : Side} (h : OfficialChat txt o0 c0 v side) : HiSide v side := by
  have set_same : ∀ (σ : Step32.State) (rd : Step32.Reg) (v : Word), rd ≠ 0 → (σ.setX rd v).advance.x rd = v := fun σ rd v h => by
    unfold Step32.State.setX; rw [ite_eq_right h]; unfold Step32.State.advance Step32.State.x; rw [ite_eq_right h]; exact ite_eq_left rfl
  have set_other : ∀ (σ : Step32.State) (rd q : Step32.Reg) (v : Word), q ≠ rd → (σ.setX rd v).advance.x q = σ.x q := fun σ rd q v h => by
    unfold Step32.State.setX; split_ifs with h0
    · rfl
    · unfold Step32.State.advance Step32.State.x; split_ifs with h1
      · rfl
      · exact ite_eq_right h
  -- an instruction that loads a constant
  have li : ∀ {o o' : OState} {i : ℕ} {rd : Step32.Reg} {n : BitVec 12}, HiAt o i → i < 65536 → Step32.decode (hiProgram.getD i 0) = .inst (.opImm .add rd 0 n) → rd ≠ 0 → OfficialStep o o' →
      HiAt o' (i + 1) ∧ Link.xval o' rd = n.signExtend 32 ∧ ∀ q, q ≠ rd → Link.xval o' q = Link.xval o q := by
    intro o o' i rd n H hi hd h0 e
    have st := (H.step hi).trans (hi_li hd (plainOf o))
    have k := step_agrees H.rel (by rw [st]; intro x; cases x) e
    rw [st] at k
    have k : Link.Rel ((plainOf o).setX rd (n.signExtend 32)).advance o' := k
    refine ⟨H.goes k ?_ (setX_mem _ _ _).1, by rw [k.x]; exact set_same _ _ _ h0, fun q hq => by rw [k.x, set_other _ _ _ _ hq, ← H.rel.x]⟩
    show ((plainOf o).setX rd _).pc + 4 = _
    rw [(setX_mem _ _ _).2]; show pcOf o + 4 = _; rw [H.pc, codeAddr_succ]
  -- an environment call leaves the code memory
  have leaves : ∀ {o t : OState} {i : ℕ}, HiAt o i → i < 65536 → hiProgram.getD i 0 = 0x00000073#32 → OfficialStep o t → Link.Faulted .ecall (plainOf o) t := by
    intro o t i H hi hw e
    have st : Step32.step (plainOf o) = .fault .ecall := by
      rw [H.step hi, hw]; unfold Step32.stepWord; rw [show Step32.decode 0x00000073#32 = .inst .ecall from by decide]; rfl
    have k := step_agrees H.rel (by rw [st]; intro x; cases x) e
    rw [st] at k; exact k
  have no : ∀ {t : OState} {σ : Step32.State} {f : Step32.Fault} {P : Prop}, Link.Faulted f σ t → Step32.isCode (pcOf t) = true → P := fun f h => by
    have := f.out; rw [show Step32.isCode (Link.val _ .PC) = true from h] at this; simp at this
  -- the last instruction jumps to the first
  have jump : ∀ {o o' : OState}, HiAt o 7 → OfficialStep o o' → HiAt o' 0 := by
    intro o o' H e
    have st : Step32.step (plainOf o) = .next { (plainOf o).setX 0 ((plainOf o).pc + 4) with pc := codeAddr 0 } := by
      rw [H.step (by norm_num)]
      unfold Step32.stepWord
      rw [show Step32.decode (hiProgram.getD 7 0) = .inst (.jal 0 (-28)) from by decide]
      show Step32.jump _ ((plainOf o).pc + _) = _
      rw [show (plainOf o).pc = codeAddr 7 from H.pc, show codeAddr 7 + BitVec.signExtend 32 (-28 : BitVec 21) = codeAddr 0 from by decide]
      unfold Step32.jump; exact ite_eq_left (by decide)
    have k := step_agrees H.rel (by rw [st]; intro x; cases x) e
    rw [st] at k
    exact H.goes (σ' := { (plainOf o).setX 0 ((plainOf o).pc + 4) with pc := codeAddr 0 }) k rfl (setX_mem _ _ _).1
  have inn : ∀ {o : OState} {i : ℕ}, HiAt o i → i < 65536 → Step32.isCode (pcOf o) = true := fun H hi => by rw [H.pc]; exact codeAddr_code hi
  induction h with
  | begin => exact ⟨Or.inl start, [], rfl⟩
  | word _ _ other ih =>
    obtain ⟨H, u, rfl⟩ := ih
    exact ⟨H, u ++ [_], (answers_word other).symm⟩
  | close _ ih =>
    obtain ⟨H, u, rfl⟩ := ih
    rcases H with H | H
    · exact ⟨0, by norm_num, H.putText _, u, [], by rw [List.append_nil], rfl⟩
    · exact ⟨7, by norm_num, H.putText _, u, [], by rw [List.append_nil], rfl⟩
  | @step v o o' c _ _ e ins ih =>
    obtain ⟨i, hi, H, u, p, rfl, P⟩ := ih
    interval_cases i
    · obtain ⟨K, a, _⟩ := li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 17 0 1) by decide) (by decide) e
      exact ⟨1, by norm_num, K, u, p, rfl, P, a⟩
    · obtain ⟨K, a, b⟩ := li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 10 0 104) by decide) (by decide) e
      exact ⟨2, by norm_num, K, u, p, rfl, P.1, (b 17 (by decide)).trans P.2, a⟩
    · exact no (leaves H (by norm_num) rfl e) ins
    · obtain ⟨K, a, b⟩ := li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 10 0 105) by decide) (by decide) e
      exact ⟨4, by norm_num, K, u, p, rfl, P.1, (b 17 (by decide)).trans P.2, a⟩
    · exact no (leaves H (by norm_num) rfl e) ins
    · obtain ⟨K, a, _⟩ := li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 17 0 93) by decide) (by decide) e
      exact ⟨6, by norm_num, K, u, p, rfl, P, a⟩
    · exact no (leaves H (by norm_num) rfl e) ins
    · exact ⟨0, by norm_num, jump H e, u, p, rfl, P⟩
  | @print v o t o' c _ _ call e back _ ih =>
    obtain ⟨i, hi, H, u, p, rfl, P⟩ := ih
    have w := (H.call (by omega)).mp call.1
    have go : ∀ {i : ℕ}, HiAt o i → i < 65536 → hiProgram.getD i 0 = 0x00000073#32 → HiAt o' (i + 1) ∧ ∀ q, Link.xval o' q = Link.xval o q := fun H hi hw => by
      have k := rel_returned (leaves H hi hw e) back
      exact ⟨H.advance k, fun q => by rw [k.x, H.rel.x]; rfl⟩
    interval_cases i
    · exact absurd w (by decide)
    · exact absurd w (by decide)
    · obtain ⟨K, x⟩ := go H (by norm_num) rfl
      obtain ⟨rfl, a7, a0⟩ := P
      exact ⟨3, by norm_num, K, u, [charTok 104], by rw [a0]; simp, rfl, (x 17).trans a7⟩
    · exact absurd w (by decide)
    · obtain ⟨K, x⟩ := go H (by norm_num) rfl
      obtain ⟨rfl, a7, a0⟩ := P
      exact ⟨5, by norm_num, K, u, [charTok 104, charTok 105], by rw [a0]; simp, rfl⟩
    · exact absurd w (by decide)
    · have := call.2; rw [P.2] at this; exact absurd this (by decide)
    · exact absurd w (by decide)
  | @stop v o t c _ _ other e out ih =>
    obtain ⟨i, hi, H, u, p, rfl, P⟩ := ih
    have inside : ∀ {i : ℕ}, HiAt t i → i < 65536 → False := fun K hi => by rw [inn K hi] at out; simp at out
    interval_cases i
    · exact (inside (li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 17 0 1) by decide) (by decide) e).1 (by norm_num)).elim
    · exact (inside (li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 10 0 104) by decide) (by decide) e).1 (by norm_num)).elim
    · exact absurd ⟨(H.call (by norm_num)).mpr rfl, P.2.1⟩ other
    · exact (inside (li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 10 0 105) by decide) (by decide) e).1 (by norm_num)).elim
    · exact absurd ⟨(H.call (by norm_num)).mpr rfl, P.2.1⟩ other
    · exact (inside (li H (by norm_num) (show _ = Step32.Decoded.inst (.opImm .add 17 0 93) by decide) (by decide) e).1 (by norm_num)).elim
    · obtain ⟨rfl, _⟩ := P
      exact ⟨Or.inr (H.advance (rel_resume H.rel)), u ++ [qClose], (answers_close u).symm⟩
    · exact (inside (jump H e) (by norm_num)).elim

/-! ### all conditions hold -/

theorem hi_word {o : OState} (H : ∀ k, k < 65536 → WordAt o (262144 + 4 * k) (hiProgram.getD k 0)) (rel : Link.Rel (plainOf o) o) {k : ℕ} (hk : k < 65536) {w : Word} (a : WordAt o (262144 + 4 * k) w) : w = hiProgram.getD k 0 := by
  have b := H k hk
  rw [wordAt_load rel.mem (fun j hj => mem_code hk hj) (by omega)] at a b
  rw [← a, ← b]

/-- no word of the code memory is left out -/
theorem hi_plain {o : OState} (H : HiAt o 0) : PlainCode o := fun k hk w a => by
  rw [hi_word H.code H.rel hk a]
  by_cases h : k < 8
  · interval_cases k <;> decide
  · rw [show hiProgram.getD k 0 = 0 from List.getD_eq_default _ _ (by show 8 ≤ k; omega)]; decide

/-- no run loads at all, or comes to the last word, and the two characters have a token -/
theorem hi_keeps {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} (start : HiAt o0 0) {v : List ℕ} {o : OState} {c : Caught} {k : ℕ} (h : OfficialChat txt o0 c0 v (.run o c k)) : Keeps o ∧ Printable o := by
  obtain ⟨i, hi, H, u, p, _, P⟩ := hi_side start h
  refine ⟨⟨?_, fun e => ?_⟩, fun call => ?_⟩
  · rintro ⟨w, un, rd, a, imm, hd, _⟩
    have e : (plainOf o).load32 (plainOf o).pc = hiProgram.getD i 0 := by
      rw [show (plainOf o).pc = codeAddr i from H.pc]
      exact (wordAt_load H.rel.mem (fun j hj => mem_code (by omega) hj) (by omega)).mp (H.code i (by omega))
    rw [e] at hd
    have dec : ∀ i, i < 8 → (match Step32.decode (hiProgram.getD i 0) with | .inst (.load ..) => false | _ => true) = true := by decide
    have := dec i hi
    rw [hd] at this; simp at this
  · rw [H.pc] at e
    have := congrArg BitVec.toNat e
    rw [codeAddr_nat (by omega)] at this
    rw [show (0x7FFFC#32).toNat = 524284 from rfl] at this; omega
  · have w := (H.call (by omega)).mp call.1
    interval_cases i
    · exact absurd w (by decide)
    · exact absurd w (by decide)
    · rw [P.2.2]; decide
    · exact absurd w (by decide)
    · rw [P.2.2]; decide
    · exact absurd w (by decide)
    · have := call.2; rw [P.2] at this; exact absurd this (by decide)
    · exact absurd w (by decide)

theorem hi_loaded {o0 : OState} (r : Link.Rel hiState o0) : HiAt o0 0 := by
  refine ⟨(rel_first r r).1, r.pc, fun k hk => ?_⟩
  rw [wordAt_load r.mem (fun j hj => mem_code hk hj) (by omega)]
  have t : ∀ j, j < 4 → (BitVec.ofNat 32 (262144 + 4 * k) + BitVec.ofNat 32 j).toNat = 262144 + 4 * k + j := fun j hj => by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have m : ∀ j, j < 4 → (hiState.mem (BitVec.ofNat 32 (262144 + 4 * k) + BitVec.ofNat 32 j)).toNat = (hiProgram.getD k 0).toNat / 256 ^ j % 256 := fun j hj => by
    show (if 262144 ≤ _ ∧ _ then _ else _ : BitVec 8).toNat = _
    rw [t j hj]
    by_cases h : k < 8
    · rw [ite_eq_left (by omega), show (262144 + 4 * k + j - 262144) / 4 = k by omega, show (262144 + 4 * k + j - 262144) % 4 = j by omega, BitVec.toNat_ofNat]
    · rw [ite_eq_right (by omega), show hiProgram.getD k 0 = 0 from List.getD_eq_default _ _ (by show 8 ≤ k; omega)]; simp
  apply BitVec.eq_of_toNat_eq
  have m0 := m 0 (by norm_num)
  have m1 : (hiState.mem (BitVec.ofNat 32 (262144 + 4 * k) + 1)).toNat = _ := m 1 (by norm_num)
  have m2 : (hiState.mem (BitVec.ofNat 32 (262144 + 4 * k) + 2)).toNat = _ := m 2 (by norm_num)
  have m3 : (hiState.mem (BitVec.ofNat 32 (262144 + 4 * k) + 3)).toNat = _ := m 3 (by norm_num)
  rw [show BitVec.ofNat 32 (262144 + 4 * k) + BitVec.ofNat 32 0 = BitVec.ofNat 32 (262144 + 4 * k) by simp] at m0
  rw [load32_nat, m0, m1, m2, m3]
  have := (hiProgram.getD k 0).isLt
  norm_num; omega

/-- **Hello.**  The program of eight instructions in the chat program, as a library computes it.  For every library, every vocabulary (`own`: its numbers in the original columns) and everything that the language model wants to say (`say`) there is a run of the chat program with this program in the
states; no condition is left but that the first word does not close a tool call.  And what the user reads are the words of the language model, with "hi" and a new line behind each one that
closes a tool call. -/
theorem hi_chat (L : Lib) (txt say : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (hsay : ∀ n, say n < 248320) (say3 : say 3 ≠ qClose) :
    ∃ (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States), ChatStarts E s0 Caught.nothing F ∧ ids 3 = say 3 ∧ WithVocabulary L txt own ids x c F ∧ ∀ N, 3 ≤ N →
      ChatRuns L txt N ids x c F ∧ (∀ n, 3 ≤ n → n < N → Quiet (x n 23) → ids (n + 1) = say (n + 1)) ∧ ∃ u : List ℕ, visible ids N <+: u.flatMap hiAnswer := by
  obtain ⟨o0, e, E, s0, ids, x, c, F, sh, inn, St, first, V, K⟩ := chat_run_exists L txt say own small hsay say3 hiState (by decide) Link.blank_full Link.blank_out
  obtain ⟨o1, e1, b⟩ := Link.boot_good Link.blank_full Link.blank_out
  have : o0 = o1 := by rw [e] at e1; injection e1
  subst this
  have H := hi_loaded (Link.load_rel hiState b.good)
  refine ⟨E, s0, ids, x, c, F, St, first, V, fun N h3 => ?_⟩
  obtain ⟨R, words⟩ := K (hi_plain H) N fun v o c k h _ => hi_keeps H h
  refine ⟨R, words, ?_⟩
  obtain ⟨side, O, _⟩ := chat_serves_riscv R (by rw [first]; exact say3) St rfl h3 sh inn (hi_plain H) fun v o c k h _ => (hi_keeps H h).1
  have S := hi_side H O
  cases side with
  | model o c => obtain ⟨_, u, e⟩ := S; exact ⟨u, by rw [e]⟩
  | run o c k =>
    obtain ⟨i, hi, _, u, p, e, P⟩ := S
    refine ⟨u ++ [qClose], ?_⟩
    rw [e, answers_close, List.append_assoc _ [charTok 104, charTok 105]]
    refine (List.prefix_append_right_inj _).mpr ?_
    have sub : p = [] ∨ p = [charTok 104] ∨ p = [charTok 104, charTok 105] := by
      interval_cases i
      · exact Or.inl P
      · exact Or.inl P.1
      · exact Or.inl P.1
      · exact Or.inr (Or.inl P.1)
      · exact Or.inr (Or.inl P.1)
      · exact Or.inr (Or.inr P)
      · exact Or.inr (Or.inr P.1)
      · exact Or.inl P
    rcases sub with rfl | rfl | rfl
    · exact List.nil_prefix
    · exact ⟨[charTok 105, charTok 10], rfl⟩
    · exact ⟨[charTok 10], rfl⟩

end Chip

#print axioms Chip.hi_side
#print axioms Chip.hi_chat
