/-
ChatClean: the chat program against the official RISC-V model once more, and now nothing is asked of what a program does.  The general theorem (`chat_serves_riscv`) asks that no run loads from the empty 2 KB behind the text buffer, and that
none comes to the last word of the code memory.  At both the machine reports a fault, if the last word holds no instruction.  So it is enough to look at the list of tokens: as long as no
fault stands in it, the text is right.
-/
import ChatServes

namespace Chip

open M (Word Tok)
open Link (OState)

/-- **The eight tokens that report a fault.**  The record of a fault begins with one of them; its number `c`, from 0 to 7, is the cause.  (Every family of the machine's tokens has its own range of numbers; this one has eight.)
A fault stands in the list of tokens, not in the text that the user sees: the chat program shows only the tokens of the text, and the run ends with a new line, as at a normal end. -/
def FaultTok (q : ℕ) : Prop := ∃ c, c < 8 ∧ q = idOf ⟨M.fFLT, c⟩

/-- the last word of the code memory holds no instruction -/
def LastEmpty (o : OState) : Prop := ∀ w, WordAt o 0x7FFFC w → Step32.decode w = .illegal

theorem gap_none {e : Word} (h : Step32.isGap e = true) : (Step32.isRam e || Step32.isRodata e || Step32.isText e) = false := by
  unfold Step32.isGap at h; unfold Step32.isRam Step32.isRodata Step32.isText
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

section
variable {E : M.Env} {s : M.State} {o0 o : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536) (code : PlainCode o0) (last : LastEmpty o0) (same : SameCode o0 o)
include h hc code last same

/-- an instruction that is none of the two kinds is covered by the theorems -/
theorem Shows.covered (h1 : ¬GapLoad (plainOf o)) (h2 : Step32.decode ((plainOf o).load32 (plainOf o).pc) ≠ .illegal) : Covered o := by
  refine code.covered same h hc ⟨h1, fun e => h2 ?_⟩
  have pc : (pcOf o).toNat = 262144 + 4 * (s.anchor + s.n) := by rw [h.pc, codeAddr_nat hc.le]
  obtain ⟨w, a, _⟩ := h.code _ hc
  have b : (plainOf o).load32 (plainOf o).pc = w := (h.word hc).mp (by rw [pc]; exact a)
  rw [b]
  refine last w ?_
  have a0 := same.word hc a
  rwa [show 262144 + 4 * (s.anchor + s.n) = 0x7FFFC by rw [← pc, e]; rfl] at a0

omit last in
/-- at both kinds the machine stops with a fault -/
theorem Shows.faulted (h63 : s.n ≠ 63) (H : GapLoad (plainOf o) ∨ Step32.decode ((plainOf o).load32 (plainOf o).pc) = .illegal) : ∃ c, c < 8 ∧ M.stepM E s = some (M.stop s c) := by
  obtain ⟨_, Q⟩ := h.mid
  rcases H with ⟨w, u, rd, a, imm, hd, g⟩ | hd
  · obtain ⟨_, mis, _, acc⟩ := Q.load h63 hc hd rfl
    cases al : Step32.aligned w ((plainOf o).x a + imm.signExtend 32) with
    | false => exact ⟨2, by norm_num, mis al⟩
    | true => exact ⟨4, by norm_num, acc al (gap_none g)⟩
  · have hs : Step32.step (plainOf o) = .fault .illegal := by rw [Q.step_eq hc]; unfold Step32.stepWord; rw [hd]
    obtain ⟨w, a, _⟩ := h.code _ hc
    have b : (plainOf o).load32 (plainOf o).pc = w := (h.word hc).mp (by rw [h.pc, codeAddr_nat hc.le]; exact a)
    exact ⟨_, by decide, (Q.faults hc h63 hs (by simp) (by rw [b]; exact (code _ hc w (same.word hc a)).1)).2⟩

/-- so an instruction where the machine reports no fault is covered -/
theorem Shows.covered_going (h63 : s.n ≠ 63) (H : ∀ c, c < 8 → M.stepM E s ≠ some (M.stop s c)) : Covered o :=
  h.covered hc code last same (fun g => by obtain ⟨c, lt, e⟩ := h.faulted hc code same h63 (Or.inl g); exact H c lt e) fun d => by
    obtain ⟨c, lt, e⟩ := h.faulted hc code same h63 (Or.inr d); exact H c lt e

/-- and the instruction that prints is covered -/
theorem Shows.covered_print {q : ℕ} (p : Prints E s q) : Covered o := by
  obtain ⟨_, Q⟩ := h.mid
  obtain ⟨w, a, _⟩ := h.code _ hc
  have b : (plainOf o).load32 (plainOf o).pc = w := (h.word hc).mp (by rw [h.pc, codeAddr_nat hc.le]; exact a)
  have d := Q.ecall_op hc (by rw [b]; exact (code _ hc w (same.word hc a)).1) p.op
  refine h.covered hc code last same ?_ (by rw [d]; simp)
  rintro ⟨_, _, _, _, _, hd, _⟩
  rw [d] at hd; simp at hd

end

/-- **Every chat in which the machine reports no fault is a chat with the official model.**  As `Dialog.official`; in the place of a condition on the runs it asks that no token of the text stands behind a fault token. -/
theorem Dialog.faultless {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} (D : Dialog txt E s0 c0 w t) {τ : ℕ → Word} {o0 : OState} (start : Shows { E with text := τ } s0 o0)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0)
    (clean : ∀ i j p q : ℕ, i < j → w[i]? = some p → w[j]? = some q → FaultTok p → 248320 ≤ q) :
    ∃ side, OfficialChat txt o0 c0 (w.filter isWord) side ∧ SamePlace E w t side ∧ Step32.isCode (pcOf side.state) = true ∧ SameCode o0 side.state := by
  refine D.follows start ha hn inside (fun w' s c o k r s' _ _ sh hc sc h63 hr hnx => sh.covered_going hc code last sc h63 fun c lt e => ?_) (fun w' s c o k q _ _ sh hc sc pr => sh.covered_print hc code last sc pr)
    fun w' s c o k r h _ sh hc sc h63 hr _ => sh.covered_going hc code last sc h63 fun c lt e => ?_
  · rw [hr] at e; simp only [Option.some.injEq] at e; subst e; simp [M.stop] at hnx
  · -- a word of the text, the new line, stands behind this record; so the record reports no fault
    rw [hr] at e; simp only [Option.some.injEq] at e; subst e
    obtain ⟨z, rfl⟩ := h
    have a : (w' ++ (M.stop s c).toks.map idOf ++ [charTok 10] ++ z)[w'.length]? = some (idOf ⟨M.fFLT, c⟩) := by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have b : (w' ++ (M.stop s c).toks.map idOf ++ [charTok 10] ++ z)[w'.length + ((M.stop s c).toks.map idOf).length]? = some (charTok 10) := by
      rw [← List.length_append, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have := clean _ _ _ _ (by simp [M.stop, M.faultRec]) a b ⟨c, lt, rfl⟩
    have ten := (echo_charTok (p := 10) (by norm_num)).2.1
    omega

section
variable {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States}

/-- **The chat program serves as the official RISC-V model does, as long as no fault stands among the tokens.**

*Given* as in `chat_serves_riscv`: a run of the chat program as a library computes it, with tokens `ids` at the positions 3 to `N`, whose states at the beginning hold a program, memories and registers, and the official state `o0` with the same
program, memories and registers.

*What is asked:* the first token that the language model writes does not close a tool call; no word of the code memory is one that is left out (`PlainCode`), and its last word is no
instruction; and no fault stands among the tokens as far as position `N` (`FaultTok`).  Nothing is asked of what the program does.

A run that ends with a fault, as RISC-V asks for it, is covered by `chat_serves_riscv`.  Here the condition stands for two places that the theorems leave out: a load from the empty 2 KB behind the text buffer, where the machine reports a
fault and the official model reads; and the last word of the code memory.

*Then* the text that the chat program shows, as far as position `N`, is the text of a chat with the official RISC-V model (`OfficialChat`), and every token is accounted for (`KeepsPace`). -/
theorem chat_serves_faultless (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught} (loaded : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N)
    {o0 : OState} (start : Shows E s0 o0) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0) (faultless : ∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n)) :
    ∃ side, OfficialChat txt o0 c0 (visible ids N) side ∧ side.KeepsPace ids N := by
  have b : s0.anchor < 65536 ∧ s0.n ≤ 63 := by obtain ⟨_, W, _⟩ := loaded; exact ⟨W.anchor, W.count⟩
  obtain ⟨w, t, D, len, same, rest⟩ := run.dialog (step_exact L.arith txt) open3 loaded shut h3 (.of_words fun i hi => Or.inr (code.stored start i hi))
  obtain ⟨side, O, B, _⟩ := D.faultless (τ := E.text) start b.1 b.2 inside code last fun i j p q l hi hj f => by
    by_cases hN : i + 3 ≤ N
    · rw [same i hN] at hi; simp only [Option.some.injEq] at hi
      exact absurd f (hi ▸ faultless (i + 3) (by omega) hN)
    · exact rest j q (by omega) hj
  exact ⟨side, by rw [← visible_of same rest]; exact O, B.keeps D h3 len same rest⟩

end

end Chip

#print axioms Chip.chat_serves_faultless
