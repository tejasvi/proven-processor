/-
ChatCalcCall: one tool call through the calculator, from its first token to the last character of the answer.  The language model writes the call `17 + 25`; the calculator, started as the loader of the chat program starts it, goes through its
2,606 instructions, which Lean's kernel computes one by one (`Calc.call_run`); and the user reads 42.  This holds in every chat whose first tool call is this one (`calculator_call_serves`).  And there are such chats
(`calculator_call_exists`); all conditions of `calculator_serves_riscv` hold for them.
-/
import ChatTotal
import ChatOnce
import ChatCalc
import Calc.Sound
import Calc.Call

namespace Chip

open M (Word Tok)
open Link (OState)
open Calc (Rep Fixed fin by8 by32 rg)
open Sha (adr adr_toNat adr1 adr2 adr3)

/-! ### the start, and the text of the call -/

/-- what is fixed: the program, its read-only data, and the text buffer `t` -/
def calcFixed (t : ℕ) : Fixed := ⟨Calc.pack Calc.program, Calc.rodata, t⟩

/-- **The state in which the calculator waits for its first call**, as the loader leaves it -/
def calcStart : Step32.State :=
  ⟨fun r => rg Calc.waitRegs r, BitVec.ofNat 32 Calc.waitPc, fun a =>
    if a.toNat < 0x8000 then by8 Calc.waitRam a.toNat else if 0x20000 ≤ a.toNat ∧ a.toNat < 0x40000 then by8 Calc.rodata (a.toNat - 0x20000) else if 0x40000 ≤ a.toNat ∧ a.toNat < 0x80000 then by8 (Calc.pack Calc.program) (a.toNat - 0x40000) else 0⟩

/-- the host writes the text buffer: the numbers of the new state -/
theorem rep_textIn (T : ℕ → Word) (t : ℕ) (h : ∀ i, i < 512 → T i = by32 t (4 * i)) : Rep (calcFixed t) (textIn T calcStart) Calc.waitPc Calc.waitRegs Calc.waitRam := by
  have out : ∀ a : ℕ, a < 2 ^ 32 → (a < 32768 ∨ 34816 ≤ a) → (textIn T calcStart).mem (adr a) = calcStart.mem (adr a) := fun a h1 h2 => by
    show (if 32768 ≤ (adr a).toNat ∧ (adr a).toNat < 34816 then _ else _) = _
    rw [adr_toNat h1, ite_eq_right (by omega)]
  refine ⟨rfl, fun r => ?_, fun a ha => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_⟩
  · show calcStart.x r = _
    unfold Step32.State.x
    by_cases h0 : r = 0
    · rw [ite_eq_left h0, h0]; decide +kernel
    · rw [ite_eq_right h0]; rfl
  · rw [out a (by omega) (by omega)]; show (if (adr a).toNat < 0x8000 then _ else _) = _
    rw [adr_toNat (by omega), ite_eq_left ha]
  · show (if 32768 ≤ (adr a).toNat ∧ (adr a).toNat < 34816 then _ else _) = _
    rw [adr_toNat (by omega), ite_eq_left ⟨h1, h2⟩, h _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    unfold by32 by8 calcFixed
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.toNat_ofNat, show (256 : ℕ) ^ ((a - 32768) % 4) = 2 ^ (8 * ((a - 32768) % 4)) by rw [pow_mul]; norm_num, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, show 8 * (4 * ((a - 32768) / 4)) + (8 * ((a - 32768) % 4) + i) = 8 * (a - 0x8000) + i by omega]
    simp [show 8 * ((a - 32768) % 4) + i < 32 by omega]
  · rw [out a (by omega) (by omega)]; show (if (adr a).toNat < 0x8000 then _ else if _ then _ else _) = _
    rw [adr_toNat (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]; rfl
  · rw [out a (by omega) (by omega)]; show (if (adr a).toNat < 0x8000 then _ else if _ then _ else if _ then _ else _) = _
    rw [adr_toNat (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]; rfl

/-- the machine sees the new text too -/
theorem same_textIn {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (T : ℕ → Word) : Same { E with text := T } s (textIn T σ) := by
  have out : ∀ a : ℕ, a + 4 ≤ 2 ^ 32 → (a + 4 ≤ 32768 ∨ 34816 ≤ a) → (textIn T σ).load32 (adr a) = σ.load32 (adr a) := fun a h1 h2 => by
    have b : ∀ c : ℕ, c < 2 ^ 32 → (c < 32768 ∨ 34816 ≤ c) → (textIn T σ).mem (adr c) = σ.mem (adr c) := fun c h1 h2 => by
      show (if 32768 ≤ (adr c).toNat ∧ (adr c).toNat < 34816 then _ else _) = _
      rw [adr_toNat h1, ite_eq_right (by omega)]
    unfold Step32.State.load32
    rw [adr1, adr2, adr3, b _ (by omega) (by omega), b _ (by omega) (by omega), b _ (by omega) (by omega), b _ (by omega) (by omega)]
  refine ⟨R.reg, R.pc, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← R.ram i hi]; exact out _ (by omega) (by omega)
  · rw [← R.drom i hi]; exact out _ (by omega) (by omega)
  · have b : ∀ j, j < 4 → (textIn T σ).mem (adr (32768 + 4 * i + j)) = (T i).extractLsb' (8 * j) 8 := fun j hj => by
      show (if 32768 ≤ (adr _).toNat ∧ (adr _).toNat < 34816 then _ else _) = _
      rw [adr_toNat (by omega), ite_eq_left (by omega), show (32768 + 4 * i + j - 32768) / 4 = i by omega, show (32768 + 4 * i + j - 32768) % 4 = j by omega]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, show (256 : ℕ) ^ j = 2 ^ (8 * j) by rw [pow_mul]; norm_num]
    have b0 := b 0 (by norm_num)
    rw [Nat.add_zero] at b0
    show (textIn T σ).load32 (adr (32768 + 4 * i)) = T i
    unfold Step32.State.load32
    rw [adr1, adr2, adr3, b 3 (by norm_num), b 2 (by norm_num), b 1 (by norm_num), b0]
    exact Sha.word_bytes (T i)
  · have e : (textIn T σ).load32 (codeAddr i) = σ.load32 (codeAddr i) := out (262144 + 4 * i) (by omega) (by omega)
    rw [e]; exact R.rom i hi

/-- going on behind a call that was served -/
theorem same_next {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) : Same E s.next σ.advance :=
  ⟨R.reg, by show σ.pc + 4 = codeAddr (s.anchor + (s.n + 1)); rw [R.pc, codeAddr_succ]; rfl, R.ram, R.drom, R.text, R.rom⟩

/-- the rows of the text buffer, as the kernel has them -/
theorem rows_get : ∀ (l : List ℕ), (∀ r ∈ l, r < 2 ^ 128) → ∀ i : ℕ, by32 (l.foldr (fun r n => r + 2 ^ 128 * n) 0) (4 * i) = BitVec.ofNat 32 (l.getD (i / 4) 0 / 2 ^ (32 * (i % 4))) := by
  intro l
  induction l with
  | nil => intro _ i; simp [by32]
  | cons r l ih =>
    intro h i
    have hr := h r (by simp)
    show by32 (r + 2 ^ 128 * l.foldr (fun r n => r + 2 ^ 128 * n) 0) (4 * i) = _
    obtain ⟨m, hm⟩ : ∃ m, m = l.foldr (fun r n => r + 2 ^ 128 * n) 0 := ⟨_, rfl⟩
    rw [← hm]
    by_cases h4 : i < 4
    · rw [show i / 4 = 0 by omega, show i % 4 = i by omega, List.getD_cons_zero]
      unfold by32
      rw [Nat.shiftRight_eq_div_pow, show 8 * (4 * i) = 32 * i by ring]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have e : r + 2 ^ 128 * m = r + 2 ^ (32 * i) * (2 ^ 32 * (2 ^ (96 - 32 * i) * m)) := by
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show 32 * i + 32 + (96 - 32 * i) = 128 by omega]
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
      rw [show (j + 4) / 4 = j / 4 + 1 by omega, show (j + 4) % 4 = j % 4 by omega, List.getD_cons_succ, ← ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) j, ← hm]
      unfold by32
      rw [show 8 * (4 * (j + 4)) = 128 + 8 * (4 * j) by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (_ + _) 128, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hr, Nat.zero_add]

/-- row 0 of the buffer stays empty -/
theorem row_zero (txt : ℕ → ℕ) (c0 : Caught) (u qs : List ℕ) : (caughtAfter txt c0 (u ++ [qOpen] ++ qs)).row 0 = 0 := by
  induction qs using List.reverseRecOn with
  | nil => rw [List.append_nil, caughtAfter_snoc]; unfold Caught.add; rw [ite_eq_left rfl]
  | append_singleton qs q ih =>
    rw [← List.append_assoc, caughtAfter_snoc]
    unfold Caught.add
    split_ifs
    · rfl
    · exact ih
    · show (if 0 = min (_ + 1) 80 then _ else _) = _
      rw [ite_eq_right (by omega)]; exact ih
    · exact ih

/-- **The text of the call in the buffer**: if the tokens `qs` have the characters of `Calc.callRows`, the buffer is the one that the kernel used, whatever the text `v` before the call was -/
theorem call_text_any (txt : ℕ → ℕ) (v qs : List ℕ) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (call : qs.map (fun q => txt q % 2 ^ 128) = Calc.callRows) (i : ℕ) :
    ((caughtAfter txt Caught.nothing (v ++ [qOpen] ++ qs)).add txt qClose).text i = by32 Calc.callText (4 * i) := by
  have len : qs.length = 28 := by have := congrArg List.length call; rw [List.length_map] at this; rw [this]; rfl
  obtain ⟨_, _, d⟩ := caught_call txt Caught.nothing v qs free (by omega)
  have z := row_zero txt Caught.nothing v qs
  have row : ((caughtAfter txt Caught.nothing (v ++ [qOpen] ++ qs)).add txt qClose).row = (caughtAfter txt Caught.nothing (v ++ [qOpen] ++ qs)).row := by
    unfold Caught.add; rw [ite_eq_right (by decide), ite_eq_left rfl]
  unfold Caught.text
  rw [row]
  unfold Calc.callText
  rw [rows_get _ (by decide +kernel)]
  congr 2
  cases h : i / 4 with
  | zero => rw [z]; rfl
  | succ r =>
    rw [d, List.getD_cons_succ, ← call]
    by_cases lt : r < qs.length
    · rw [ite_eq_left lt, List.getD_eq_getElem _ _ lt, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact lt), List.getElem_map]
    · rw [ite_eq_right lt, List.getD_eq_default _ _ (by rw [List.length_map]; omega)]

theorem call_text (txt : ℕ → ℕ) (qs : List ℕ) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (call : qs.map (fun q => txt q % 2 ^ 128) = Calc.callRows) (i : ℕ) :
    ((caughtAfter txt Caught.nothing ([qOpen] ++ qs)).add txt qClose).text i = by32 Calc.callText (4 * i) :=
  call_text_any txt [] qs free call i

/-! ### the chat, turn by turn -/

/-- the run of the call is going: the machine is in the state `s`, the characters `p` were printed, and `K` instructions were executed -/
def Calling (E : M.Env) (s : M.State) (c : Caught) (p : List ℕ) (K : ℕ) : Prop :=
  ∃ (σ : Step32.State) (pc g m n : ℕ) (l : List ℕ), Same (c.env E) s σ ∧ (s.anchor < 65536 ∧ s.n ≤ 63) ∧ Rep (calcFixed Calc.callText) σ pc g m ∧ fin (calcFixed Calc.callText) n pc g m = some l ∧ p ++ l = Calc.callAnswer ∧ K + n ≤ 2606

/-- what holds at every turn: the call is not closed yet; or the calculator works on it; or the whole answer stands behind it -/
def CallTurn (txt : ℕ → ℕ) (qs : List ℕ) (E : M.Env) (s0 : M.State) (w : List ℕ) : Turn → Prop
  | .model s c => (qClose ∉ w ∧ s = s0 ∧ c = caughtAfter txt Caught.nothing w) ∨ ([qOpen] ++ qs ++ [qClose] ++ Calc.callAnswer.map charTok ++ [charTok 10] <+: w.filter isWord)
  | .start s c => Calling E s c [] 0 ∧ w.filter isWord = [qOpen] ++ qs ++ [qClose] ∧ sinceCall w = 0
  | .machine s c => ∃ p K, Calling E s c p K ∧ w.filter isWord = [qOpen] ++ qs ++ [qClose] ++ p.map charTok ∧ sinceCall w ≤ 13 * K + 1 + (if s.n = 0 then 1 else 0)
  | .char s c q => ∃ s1 p K, s = s1.next ∧ Calling E s1 c p K ∧ Prints (c.env E) s1 q ∧ w.filter isWord = [qOpen] ++ qs ++ [qClose] ++ p.map charTok ∧ sinceCall w ≤ 13 * K + 3
  | .line _ _ => w.filter isWord = [qOpen] ++ qs ++ [qClose] ++ Calc.callAnswer.map charTok ∧ sinceCall w ≤ 33900

/-- the word index is inside of the code memory -/
theorem same_within {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (ha : s.anchor < 65536) (hn : s.n ≤ 63) (h : Step32.isCode σ.pc = true) : s.anchor + s.n < 65536 := by
  rw [R.pc] at h
  unfold Step32.isCode codeAddr at h
  rw [BitVec.toNat_ofNat] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

section
variable {txt : ℕ → ℕ} {qs : List ℕ} (words : ∀ q ∈ qs, q < 248320 ∧ q ≠ qOpen ∧ q ≠ qClose) (call : qs.map (fun q => txt q % 2 ^ 128) = Calc.callRows) {E : M.Env} {s0 : M.State} (start : Same E s0 calcStart) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
include words call start ha hn

/-- **The chat with this call, turn by turn.**  `ids`: what stands at the places of `w`; up to the closing token it is the call, and behind it no token opens or closes another one. -/
theorem call_turns {w : List ℕ} {t : Turn} (D : Dialog txt E s0 Caught.nothing w t) (H : ∀ i q, w[i]? = some q → (i < qs.length + 2 → q = sayOnce qs (i + 3)) ∧ (qs.length + 2 ≤ i → q ≠ qOpen ∧ q ≠ qClose)) :
    CallTurn txt qs E s0 w t ∧ ∀ q ∈ w, ¬FaultTok q := by
  have left : ∀ {w l : List ℕ} {i q : ℕ}, w[i]? = some q → (w ++ l)[i]? = some q := fun {w l i q} h => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  have snoc : ∀ {w l : List ℕ}, (∀ q ∈ w, ¬FaultTok q) → (∀ q ∈ l, ¬FaultTok q) → ∀ q ∈ w ++ l, ¬FaultTok q := fun h1 h2 q hq => (List.mem_append.mp hq).elim (h1 q) (h2 q)
  have single : ∀ {q : ℕ}, ¬FaultTok q → ∀ p ∈ [q], ¬FaultTok p := fun h p hp => by rw [List.mem_singleton.mp hp]; exact h
  have toks : ∀ {E : M.Env} {s : M.State} {r : M.Step}, M.stepM E s = some r → (∀ t ∈ r.toks, t.fam ≠ M.fFLT) → ∀ q ∈ r.toks.map idOf, ¬FaultTok q := fun hr h q hq => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact not_fault_tok (M.stepM_known hr t ht) (h t ht)
  have mark : ∀ n : ℕ, (if n = 0 then 1 else 0) ≤ 1 := fun n => by split_ifs <;> omega
  have facts := sayOnce_facts words
  have last : sayOnce qs (qs.length + 1 + 3) = qClose := by unfold sayOnce; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have front : ([qOpen] ++ qs).filter isWord = [qOpen] ++ qs := List.filter_eq_self.mpr fun q hq => by
    rcases List.mem_append.mp hq with h | h
    · rw [List.mem_singleton.mp h]; decide
    · exact Nat.blt_eq.mpr (words q h).1
  induction D with
  | begin => exact ⟨Or.inl ⟨by simp, rfl, rfl⟩, by simp⟩
  | @word w s c q _ text other ih =>
    obtain ⟨T, nf⟩ := ih fun i p h => H i p (left h)
    refine ⟨?_, snoc nf (single (not_fault_word text))⟩
    rcases T with ⟨a, b, d⟩ | h
    · exact Or.inl ⟨fun h => (List.mem_append.mp h).elim a fun h => other (List.mem_singleton.mp h).symm, b, by rw [d, caughtAfter_snoc]⟩
    · refine Or.inr (h.trans ?_); rw [List.filter_append]; exact List.prefix_append _ _
  | @close w s c _ ih =>
    obtain ⟨T, nf⟩ := ih fun i p h => H i p (left h)
    refine ⟨?_, snoc nf (single (not_fault_word (by decide)))⟩
    have at' : (w ++ [qClose])[w.length]? = some qClose := by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    have place : w.length = qs.length + 1 := by
      obtain ⟨h1, h2⟩ := H _ _ at'
      by_cases lt : w.length < qs.length + 2
      · by_contra ne
        exact (facts (w.length + 3)).2.2 (by omega) (h1 lt).symm
      · exact absurd rfl (h2 (by omega)).2
    have no : qClose ∉ w := fun h => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      have lt := (List.getElem?_eq_some_iff.mp hi).1
      exact (facts (i + 3)).2.2 (by omega) ((H i _ (left hi)).1 (by omega)).symm
    rcases T with ⟨_, rfl, rfl⟩ | h
    · have e : w = [qOpen] ++ qs := by
        apply List.ext_getElem?
        intro i
        by_cases lt : i < w.length
        · obtain ⟨q, hq⟩ : ∃ q, w[i]? = some q := ⟨_, List.getElem?_eq_getElem lt⟩
          rw [hq, (H i q (left hq)).1 (by omega)]
          unfold sayOnce
          by_cases i0 : i = 0
          · subst i0; rfl
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [ite_eq_right (by omega), ite_eq_left (by omega), show [qOpen] ++ qs = qOpen :: qs from rfl, List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega), show j + 1 + 3 - 4 = j by omega, List.getD_eq_getElem _ _ (by omega)]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      subst e
      refine ⟨⟨_, _, _, _, 2606, Calc.callAnswer, same_textIn start _, ⟨ha, hn⟩, rep_textIn _ Calc.callText fun i _ => call_text txt qs (fun q hq => (words q hq).2) call i, ?_, rfl, by omega⟩, ?_, since_close _⟩
      · have := Calc.call_run
        rw [Calc.force_eq, Calc.force_eq, Calc.force_eq] at this
        exact this
      · rw [List.filter_append, front]; rfl
    · exfalso
      have : qClose ∈ w.filter isWord := h.subset (by simp)
      exact no (List.mem_filter.mp this).1
  | @start w s c _ ih =>
    obtain ⟨⟨G, f, z⟩, nf⟩ := ih fun i p h => H i p (left h)
    refine ⟨⟨[], 0, G, ?_, ?_⟩, snoc nf (single (not_fault_tok (by decide) (by decide)))⟩
    · rw [List.filter_append, f, show [idOf ⟨M.fGO, 0⟩].filter isWord = [] from words_machine [⟨M.fGO, 0⟩]]; rfl
    · rw [show [idOf ⟨M.fGO, 0⟩] = [(⟨M.fGO, 0⟩ : Tok)].map idOf from rfl, since_toks, z]; simp
  | @step w s s' c r _ hr hnx ih =>
    obtain ⟨⟨p, K, ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf, out, le⟩, f, z⟩, nf⟩ := ih fun i p h => H i p (left h)
    have m0 := mark s.n
    obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf
    have hc := same_within R b1 b2 ic
    have noF : ∀ t ∈ r.toks, t.fam ≠ M.fFLT := by
      rcases step_reports hr with ⟨c, _, rfl⟩ | h
      · simp [M.stop] at hnx
      · exact h
    have tx : (w ++ r.toks.map idOf).filter isWord = [qOpen] ++ qs ++ [qClose] ++ p.map charTok := by rw [List.filter_append, words_machine, List.append_nil, f]
    by_cases h63 : s.n = 63
    · have e0 := step_full (E := c.env E) h63
      rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0
      simp only [Option.some.injEq] at hnx; subst hnx
      refine ⟨⟨p, K, ⟨σ, pc, g, m, k + 1, l, R.refresh hc, ⟨Nat.mod_lt _ (by norm_num), Nat.zero_le _⟩, P, hf, out, le⟩, tx, ?_⟩, snoc nf (toks hr noF)⟩
      rw [since_toks, ite_eq_left (show (s.jump s.pc).n = 0 from rfl)]
      rw [ite_eq_right (by omega)] at z
      simp only [List.length_singleton]; omega
    · rcases cases with ⟨σ', pc', g', m', st, P', hf'⟩ | ⟨st, x17, _⟩ | ⟨st, x17, _⟩
      · obtain ⟨_, _, ic', _⟩ := Calc.fin_sound P' hf'
        obtain ⟨_, r1, s1, h1, h2, R'⟩ := R.goes hc h63 st ic'
        rw [hr] at h1; simp only [Option.some.injEq] at h1; subst h1
        rw [hnx] at h2; simp only [Option.some.injEq] at h2; subst h2
        have l12 := stepM_len hr
        refine ⟨⟨p, K + 1, ⟨σ', pc', g', m', k, l, R', stepM_bounds hr hnx b1 b2, P', hf', out, by omega⟩, tx, ?_⟩, snoc nf (toks hr noF)⟩
        rw [since_toks]; omega
      · have hd := fault_ecall ((R.step_eq hc).symm.trans st)
        rw [R.print_open hc h63 hd x17] at hr; simp at hr
      · obtain ⟨_, e⟩ := R.calls hc h63 st (by rw [x17]; decide)
        rw [hr] at e; simp only [Option.some.injEq] at e; rw [e] at hnx; simp at hnx
  | @print w s c q _ hp ih =>
    obtain ⟨⟨p, K, G, f, z⟩, nf⟩ := ih fun i p h => H i p (left h)
    have m0 := mark s.n
    refine ⟨⟨s, p, K, rfl, G, hp, ?_, ?_⟩, snoc nf (single (not_fault_tok ⟨show M.fBYTE < 20 by decide, hp.lt⟩ (show M.fBYTE ≠ M.fFLT by decide)))⟩
    · rw [List.filter_append, f, show [idOf ⟨M.fBYTE, q⟩].filter isWord = [] from words_machine [⟨M.fBYTE, q⟩], List.append_nil]
    · rw [show [idOf ⟨M.fBYTE, q⟩] = [(⟨M.fBYTE, q⟩ : Tok)].map idOf from rfl, since_toks]
      simp only [List.length_singleton]; omega
  | @char w s c q _ hq ih =>
    obtain ⟨⟨s1, p, K, rfl, ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf, out, le⟩, pr, f, z⟩, nf⟩ := ih fun i p h => H i p (left h)
    have ch := echo_charTok hq
    obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf
    have hc := same_within R b1 b2 ic
    have n63 := pr.due
    have call' : ∀ {i : Step32.Inst}, Step32.decode (σ.load32 σ.pc) = .inst i → i = .ecall := fun {i} hd => by
      have := R.ecall_op hc (inst_not_own hd) pr.op
      rw [hd] at this; simpa using this
    rcases cases with ⟨σ', _, _, _, st, _, _⟩ | ⟨st, x17, _, l', rfl, P', hf'⟩ | ⟨st, x17, _⟩
    · exfalso
      rw [R.step_eq hc] at st
      unfold Step32.stepWord at st
      cases hd : Step32.decode (σ.load32 σ.pc) with
      | illegal => rw [hd] at st; simp at st
      | outside => rw [hd] at st; simp at st
      | inst i => rw [hd] at st; rw [call' hd] at st; simp [Step32.exec] at st
    · have hd := fault_ecall ((R.step_eq hc).symm.trans st)
      have G := R.at_ecall hc hd
      have a0 : q = (σ.x 10).toNat % 512 := by have := pr.char; rw [G.rs2] at this; rw [this, R.reg 10]; rfl
      subst a0
      refine ⟨⟨p ++ [(σ.x 10).toNat % 512], K + 1, ⟨σ.advance, pc + 4, g, m, k, l', same_next R, ⟨b1, by show s1.n + 1 ≤ 63; omega⟩, P', hf', by rw [← out]; simp, by omega⟩, ?_, ?_⟩, snoc nf (single (not_fault_word ch.2.1))⟩
      · rw [List.filter_append, f, words_one ch.2.1, List.map_append, List.map_singleton, ← List.append_assoc]
      · rw [since_word ch.2.1 ch.2.2.2]; omega
    · exfalso
      have hd := fault_ecall ((R.step_eq hc).symm.trans st)
      have G := R.at_ecall hc hd
      have a7 := pr.call
      rw [G.rs1] at a7
      have : σ.x 17 = 1 := (R.reg 17).trans a7
      rw [x17] at this; exact absurd this (by decide)
  | @stop w s c r _ hr hnx ih =>
    obtain ⟨⟨p, K, ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf, out, le⟩, f, z⟩, nf⟩ := ih fun i p h => H i p (left h)
    have m0 := mark s.n
    obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf
    have hc := same_within R b1 b2 ic
    have h63 : s.n ≠ 63 := fun h => by
      have e0 := step_full (E := c.env E) h
      rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0; simp at hnx
    rcases cases with ⟨σ', _, _, _, st, P', hf'⟩ | ⟨st, x17, _⟩ | ⟨st, x17, rfl⟩
    · exfalso
      obtain ⟨_, _, ic', _⟩ := Calc.fin_sound P' hf'
      obtain ⟨_, r1, s1, h1, h2, _⟩ := R.goes hc h63 st ic'
      rw [hr] at h1; simp only [Option.some.injEq] at h1; subst h1
      rw [hnx] at h2; simp at h2
    · exfalso
      have hd := fault_ecall ((R.step_eq hc).symm.trans st)
      rw [R.print_open hc h63 hd x17] at hr; simp at hr
    · obtain ⟨_, e⟩ := R.calls hc h63 st (by rw [x17]; decide)
      rw [List.append_nil] at out
      have l12 := stepM_len hr
      refine ⟨⟨?_, by rw [since_toks]; omega⟩, snoc nf (toks hr ?_)⟩
      · rw [List.filter_append, words_machine, List.append_nil, f, out]
      · rw [hr] at e; simp only [Option.some.injEq] at e
        rw [e, x17]
        intro t ht
        have ht : t ∈ served 93 σ.pc := ht
        unfold served at ht; rw [ite_eq_left rfl, List.mem_singleton] at ht
        rw [ht]; decide
  | @line w s c _ ih =>
    obtain ⟨⟨f, _⟩, nf⟩ := ih fun i p h => H i p (left h)
    have ten := (echo_charTok (p := 10) (by norm_num)).2.1
    refine ⟨Or.inr ?_, snoc nf (single (not_fault_word ten))⟩
    rw [List.filter_append, f, words_one ten]

end

/-- two texts that close a tool call at their end, and nowhere before, are the same if one is the beginning of the other -/
theorem same_close {u w : List ℕ} (hu : qClose ∉ u) (hw : qClose ∉ w) (h : w ++ [qClose] <+: u ++ [qClose] ∨ u ++ [qClose] <+: w ++ [qClose]) : w = u := by
  rcases h with h | h <;> rcases List.prefix_concat_iff.mp h with e | p
  · exact List.append_cancel_right e
  · exact absurd (p.subset (by simp)) hu
  · exact (List.append_cancel_right e).symm
  · exact absurd (p.subset (by simp)) hw

/-- **What holds at every turn until the first call is answered**: the call is not closed yet, and the calculator waits as at the beginning; or the calculator works on the call, and the user reads the beginning of the answer.
`front`: the text as far as the token that closes the call. -/
def FirstCall (txt : ℕ → ℕ) (front : List ℕ) (E : M.Env) (s0 : M.State) (w : List ℕ) : Turn → Prop
  | .model s c => qClose ∉ w ∧ w.filter isWord = w ∧ s = s0 ∧ c = caughtAfter txt Caught.nothing w
  | .start s c => Calling E s c [] 0 ∧ w.filter isWord = front ∧ sinceCall w = 0
  | .machine s c => ∃ p K, Calling E s c p K ∧ w.filter isWord = front ++ p.map charTok ∧ sinceCall w ≤ 13 * K + 1 + (if s.n = 0 then 1 else 0)
  | .char s c q => ∃ s1 p K, s = s1.next ∧ Calling E s1 c p K ∧ Prints (c.env E) s1 q ∧ w.filter isWord = front ++ p.map charTok ∧ sinceCall w ≤ 13 * K + 3
  | .line _ _ => w.filter isWord = front ++ Calc.callAnswer.map charTok ∧ sinceCall w ≤ 33900

section
variable {txt : ℕ → ℕ} {v qs : List ℕ} (first : qClose ∉ v) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose) (call : qs.map (fun q => txt q % 2 ^ 128) = Calc.callRows) {E : M.Env} {s0 : M.State} (start : Same E s0 calcStart) (ha : s0.anchor < 65536)
  (hn : s0.n ≤ 63)
include first free call start ha hn

/-- **The first call of a chat, turn by turn**, whatever the language model writes before it and behind it: `FirstCall` holds, or the whole answer stands in the text. -/
theorem first_call {w : List ℕ} {t : Turn} (D : Dialog txt E s0 Caught.nothing w t) (H : w.filter isWord <+: v ++ [qOpen] ++ qs ++ [qClose] ∨ v ++ [qOpen] ++ qs ++ [qClose] <+: w.filter isWord) :
    FirstCall txt (v ++ [qOpen] ++ qs ++ [qClose]) E s0 w t ∨ v ++ [qOpen] ++ qs ++ [qClose] ++ (Calc.callAnswer.map charTok ++ [charTok 10]) <+: w.filter isWord := by
  obtain ⟨front, hf⟩ : ∃ front, front = v ++ [qOpen] ++ qs ++ [qClose] := ⟨_, rfl⟩
  rw [← hf] at H ⊢
  have before : ∀ {w l : List ℕ}, ((w ++ l).filter isWord <+: front ∨ front <+: (w ++ l).filter isWord) → (w.filter isWord <+: front ∨ front <+: w.filter isWord) := fun {w l} h => by
    rw [List.filter_append] at h
    rcases h with h | h
    · exact Or.inl ((List.prefix_append _ _).trans h)
    · exact (List.prefix_or_prefix_of_prefix (List.prefix_append _ _) h)
  have later : ∀ {w l a : List ℕ}, a <+: w.filter isWord → a <+: (w ++ l).filter isWord := fun h => by
    rw [List.filter_append]; exact h.trans (List.prefix_append _ _)
  have mark : ∀ n : ℕ, (if n = 0 then 1 else 0) ≤ 1 := fun n => by split_ifs <;> omega
  induction D with
  | begin => exact Or.inl ⟨by simp, rfl, rfl, rfl⟩
  | @word w s c q _ text other ih =>
    rcases ih (before H) with ⟨a, b, d, e⟩ | h
    · refine Or.inl ⟨fun h => (List.mem_append.mp h).elim a fun h => other (List.mem_singleton.mp h).symm, ?_, d, by rw [e, caughtAfter_snoc]⟩
      rw [List.filter_append, b, words_one text]
    · exact Or.inr (later h)
  | @close w s c _ ih =>
    rcases ih (before H) with ⟨no, b, rfl, rfl⟩ | h
    · have hq : ([qClose] : List ℕ).filter isWord = [qClose] := by decide
      have nv : qClose ∉ v ++ [qOpen] ++ qs := fun h => by
        rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · exact first h
          · exact absurd (List.mem_singleton.mp h) (by decide)
        · exact (free _ h).2 rfl
      have e : w = v ++ [qOpen] ++ qs := same_close nv no (by rw [List.filter_append, b, hq, hf] at H; exact H)
      subst e
      refine Or.inl ⟨⟨_, _, _, _, 2606, Calc.callAnswer, same_textIn start _, ⟨ha, hn⟩, rep_textIn _ Calc.callText fun i _ => call_text_any txt v qs free call i, ?_, rfl, by omega⟩, by rw [List.filter_append, b, hq, hf], since_close _⟩
      have := Calc.call_run
      rw [Calc.force_eq, Calc.force_eq, Calc.force_eq] at this
      exact this
    · exact Or.inr (later h)
  | @start w s c _ ih =>
    rcases ih (before H) with ⟨G, f, z⟩ | h
    · refine Or.inl ⟨[], 0, G, ?_, ?_⟩
      · rw [List.filter_append, f, show [idOf ⟨M.fGO, 0⟩].filter isWord = [] from words_machine [⟨M.fGO, 0⟩]]; rfl
      · rw [show [idOf ⟨M.fGO, 0⟩] = [(⟨M.fGO, 0⟩ : Tok)].map idOf from rfl, since_toks, z]; simp
    · exact Or.inr (later h)
  | @step w s s' c r _ hr hnx ih =>
    rcases ih (before H) with ⟨p, K, ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf', out, le⟩, f, z⟩ | h
    swap; · exact Or.inr (later h)
    have m0 := mark s.n
    obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf'
    have hc := same_within R b1 b2 ic
    have tx : (w ++ r.toks.map idOf).filter isWord = front ++ p.map charTok := by rw [List.filter_append, words_machine, List.append_nil, f]
    by_cases h63 : s.n = 63
    · have e0 := step_full (E := c.env E) h63
      rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0
      simp only [Option.some.injEq] at hnx; subst hnx
      refine Or.inl ⟨p, K, ⟨σ, pc, g, m, k + 1, l, R.refresh hc, ⟨Nat.mod_lt _ (by norm_num), Nat.zero_le _⟩, P, hf', out, le⟩, tx, ?_⟩
      rw [since_toks, ite_eq_left (show (s.jump s.pc).n = 0 from rfl)]
      rw [ite_eq_right (by omega)] at z
      simp only [List.length_singleton]; omega
    · rcases cases with ⟨σ', pc', g', m', st, P', hf''⟩ | ⟨st, x17, _⟩ | ⟨st, x17, _⟩
      · obtain ⟨_, _, ic', _⟩ := Calc.fin_sound P' hf''
        obtain ⟨_, r1, s1, h1, h2, R'⟩ := R.goes hc h63 st ic'
        rw [hr] at h1; simp only [Option.some.injEq] at h1; subst h1
        rw [hnx] at h2; simp only [Option.some.injEq] at h2; subst h2
        have l12 := stepM_len hr
        refine Or.inl ⟨p, K + 1, ⟨σ', pc', g', m', k, l, R', stepM_bounds hr hnx b1 b2, P', hf'', out, by omega⟩, tx, ?_⟩
        rw [since_toks]; omega
      · have hd := fault_ecall ((R.step_eq hc).symm.trans st)
        rw [R.print_open hc h63 hd x17] at hr; simp at hr
      · obtain ⟨_, e⟩ := R.calls hc h63 st (by rw [x17]; decide)
        rw [hr] at e; simp only [Option.some.injEq] at e; rw [e] at hnx; simp at hnx
  | @print w s c q _ hp ih =>
    rcases ih (before H) with ⟨p, K, G, f, z⟩ | h
    · have m0 := mark s.n
      refine Or.inl ⟨s, p, K, rfl, G, hp, ?_, ?_⟩
      · rw [List.filter_append, f, show [idOf ⟨M.fBYTE, q⟩].filter isWord = [] from words_machine [⟨M.fBYTE, q⟩], List.append_nil]
      · rw [show [idOf ⟨M.fBYTE, q⟩] = [(⟨M.fBYTE, q⟩ : Tok)].map idOf from rfl, since_toks]
        simp only [List.length_singleton]; omega
    · exact Or.inr (later h)
  | @char w s c q _ hq ih =>
    rcases ih (before H) with ⟨s1, p, K, rfl, ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf', out, le⟩, pr, f, z⟩ | h
    swap; · exact Or.inr (later h)
    have ch := echo_charTok hq
    obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf'
    have hc := same_within R b1 b2 ic
    have n63 := pr.due
    have call' : ∀ {i : Step32.Inst}, Step32.decode (σ.load32 σ.pc) = .inst i → i = .ecall := fun {i} hd => by
      have := R.ecall_op hc (inst_not_own hd) pr.op
      rw [hd] at this; simpa using this
    rcases cases with ⟨σ', _, _, _, st, _, _⟩ | ⟨st, x17, _, l', rfl, P', hf''⟩ | ⟨st, x17, _⟩
    · exfalso
      rw [R.step_eq hc] at st
      unfold Step32.stepWord at st
      cases hd : Step32.decode (σ.load32 σ.pc) with
      | illegal => rw [hd] at st; simp at st
      | outside => rw [hd] at st; simp at st
      | inst i => rw [hd] at st; rw [call' hd] at st; simp [Step32.exec] at st
    · have hd := fault_ecall ((R.step_eq hc).symm.trans st)
      have G := R.at_ecall hc hd
      have a0 : q = (σ.x 10).toNat % 512 := by have := pr.char; rw [G.rs2] at this; rw [this, R.reg 10]; rfl
      subst a0
      refine Or.inl ⟨p ++ [(σ.x 10).toNat % 512], K + 1, ⟨σ.advance, pc + 4, g, m, k, l', same_next R, ⟨b1, by show s1.n + 1 ≤ 63; omega⟩, P', hf'', by rw [← out]; simp, by omega⟩, ?_, ?_⟩
      · rw [List.filter_append, f, words_one ch.2.1, List.map_append, List.map_singleton, ← List.append_assoc]
      · rw [since_word ch.2.1 ch.2.2.2]; omega
    · exfalso
      have hd := fault_ecall ((R.step_eq hc).symm.trans st)
      have G := R.at_ecall hc hd
      have a7 := pr.call
      rw [G.rs1] at a7
      have : σ.x 17 = 1 := (R.reg 17).trans a7
      rw [x17] at this; exact absurd this (by decide)
  | @stop w s c r _ hr hnx ih =>
    rcases ih (before H) with ⟨p, K, ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf', out, le⟩, f, z⟩ | h
    swap; · exact Or.inr (later h)
    have m0 := mark s.n
    obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf'
    have hc := same_within R b1 b2 ic
    have h63 : s.n ≠ 63 := fun h => by
      have e0 := step_full (E := c.env E) h
      rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0; simp at hnx
    rcases cases with ⟨σ', _, _, _, st, P', hf''⟩ | ⟨st, x17, _⟩ | ⟨st, x17, rfl⟩
    · exfalso
      obtain ⟨_, _, ic', _⟩ := Calc.fin_sound P' hf''
      obtain ⟨_, r1, s1, h1, h2, _⟩ := R.goes hc h63 st ic'
      rw [hr] at h1; simp only [Option.some.injEq] at h1; subst h1
      rw [hnx] at h2; simp at h2
    · exfalso
      have hd := fault_ecall ((R.step_eq hc).symm.trans st)
      rw [R.print_open hc h63 hd x17] at hr; simp at hr
    · rw [List.append_nil] at out
      have l12 := stepM_len hr
      refine Or.inl ⟨?_, by rw [since_toks]; omega⟩
      rw [List.filter_append, words_machine, List.append_nil, f, out]
  | @line w s c _ ih =>
    rcases ih (before H) with ⟨f, _⟩ | h
    · have ten := (echo_charTok (p := 10) (by norm_num)).2.1
      refine Or.inr ?_
      rw [List.filter_append, f, words_one ten, List.append_assoc]
    · exact Or.inr (later h)

end

/-- what the calculator prints in this call has a token -/
theorem calling_small {E : M.Env} {s : M.State} {c : Caught} {p : List ℕ} {K q : ℕ} (G : Calling E s c p K) (pr : Prints (c.env E) s q) : q < 260 := by
  obtain ⟨σ, pc, g, m, n, l, R, ⟨b1, b2⟩, P, hf, _, _⟩ := G
  obtain ⟨k, rfl, ic, cases⟩ := Calc.fin_sound P hf
  have hc := same_within R b1 b2 ic
  rcases cases with ⟨σ', _, _, _, st, _, _⟩ | ⟨st, _, small, _⟩ | ⟨st, x17, _⟩
  · exfalso
    rw [R.step_eq hc] at st
    unfold Step32.stepWord at st
    cases hd : Step32.decode (σ.load32 σ.pc) with
    | illegal => rw [hd] at st; simp at st
    | outside => rw [hd] at st; simp at st
    | inst i =>
      have := R.ecall_op hc (inst_not_own hd) pr.op
      rw [this] at st; simp [Step32.exec] at st
  · have G := R.at_ecall hc (fault_ecall ((R.step_eq hc).symm.trans st))
    have a0 : q = (σ.x 10).toNat % 512 := by have := pr.char; rw [G.rs2] at this; rw [this, R.reg 10]; rfl
    rw [a0]; exact small
  · exfalso
    have G := R.at_ecall hc (fault_ecall ((R.step_eq hc).symm.trans st))
    have a7 := pr.call
    rw [G.rs1] at a7
    have : σ.x 17 = 1 := (R.reg 17).trans a7
    rw [x17] at this; exact absurd this (by decide)

/-- the calculator stands in the code memory of the start -/
theorem calcStart_code {i : ℕ} (hi : i < 65536) : calcStart.load32 (BitVec.ofNat 32 (262144 + 4 * i)) = Calc.program.getD i 0 := by
  have b : ∀ j, j < 4 → calcStart.mem (adr (262144 + 4 * i + j)) = by8 (Calc.pack Calc.program) (4 * i + j) := fun j hj => by
    show (if (adr _).toNat < 0x8000 then _ else if _ then _ else if _ then _ else _) = _
    rw [adr_toNat (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 262144 + 4 * i + j - 0x40000 = 4 * i + j by omega]
  have b0 := b 0 (by norm_num)
  rw [Nat.add_zero, Nat.add_zero] at b0
  show calcStart.load32 (adr (262144 + 4 * i)) = _
  unfold Step32.State.load32
  rw [adr1, adr2, adr3, b0, b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), Calc.by32_bytes, ← Calc.pack_get]
  unfold by32; rw [show 8 * (4 * i) = 32 * i by ring]

/-- a beginning of the text that the user reads is the whole text at some position -/
theorem visible_at (ids : ℕ → ℕ) {y : List ℕ} {M : ℕ} (h : y <+: visible ids M) : ∃ N, N ≤ M ∧ visible ids N = y := by
  obtain ⟨N, hN, e⟩ := takes_value (fun n => (visible ids n).length) (fun n => by
      show (visible ids (n + 1)).length ≤ (visible ids n).length + 1
      by_cases h2 : n < 2
      · unfold visible; rw [show n + 1 - 2 = 0 by omega]; simp
      · unfold visible
        rw [show n + 1 - 2 = n - 2 + 1 by omega, List.range_succ, List.map_append, List.filter_append, List.length_append]
        have := List.length_filter_le isWord ((List.map (fun i => ids (i + 3)) [n - 2]))
        simp only [List.map_cons, List.map_nil, List.length_singleton] at this ⊢; omega) y.length (by unfold visible; simp) M h.length_le
  exact ⟨N, hN, (List.prefix_of_prefix_length_le (visible_upto ids hN) h (le_of_eq e)).eq_of_length e⟩

/-- the state of the official model that holds the calculator as the loader leaves it: it exists, and no word of its code memory is left out -/
theorem calcStart_official : ∃ o : OState, Link.Rel calcStart o ∧ PlainCode o ∧ HoldsCalculator o := by
  have good : goodTarget calcStart.pc = true := by decide +kernel
  obtain ⟨o0, e, h⟩ := shows_start calcStart good Link.blank_full Link.blank_out
  obtain ⟨o1, e1, b⟩ := Link.boot_good Link.blank_full Link.blank_out
  have : o0 = o1 := by rw [e] at e1; injection e1
  subst this
  have R0 : Link.Rel calcStart (Link.load calcStart o0) := Link.load_rel _ b.good
  have H : HoldsCalculator (Link.load calcStart o0) := fun i hi => by rw [wordAt_load R0.mem (fun j hj => mem_code hi hj) (by omega)]; exact calcStart_code hi
  exact ⟨_, R0, H.plain h.mid.1, H⟩

/-- **17 + 25 = 42, in every chat.**  Let the chat program run with the calculator as its loader leaves it (`calcStart`: registers, memories and the place where the calculator waits).  The language model may write what it likes; only its first
token does not close a tool call.  If the first tool call of its answer is the call `17 + 25` (the characters of its tokens `qs` are those of `Calc.callRows`), then behind this call the user reads 42 in the frame of the answer and a new line,
whatever comes before and behind.  Or the calculator is still at work: then the text has the beginning of this answer, and since the call was closed the processor has written at most 33,900 tokens. -/
theorem calculator_call_serves {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} (loaded : ChatStarts E s0 Caught.nothing F)
    (h3 : 3 ≤ N) (start : Same E s0 calcStart) {v qs rest : List ℕ} (text : visible ids N = v ++ [qOpen] ++ qs ++ [qClose] ++ rest) (first : qClose ∉ v) (free : ∀ q ∈ qs, q ≠ qOpen ∧ q ≠ qClose)
    (call : qs.map (fun q => txt q % 2 ^ 128) = Calc.callRows) :
    Calc.callAnswer.map charTok ++ [charTok 10] <+: rest ∨
      (rest <+: Calc.callAnswer.map charTok ++ [charTok 10] ∧ sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 33900) := by
  obtain ⟨o0, R0, plain, _⟩ := calcStart_official
  have b : s0.anchor < 65536 ∧ s0.n ≤ 63 := by obtain ⟨_, W, _⟩ := loaded; exact ⟨W.anchor, W.count⟩
  obtain ⟨w, t, D, len, same, behind⟩ := run.dialog (step_exact L.arith txt) open3 loaded rfl h3 (.of_words fun i hi => Or.inr (plain.stored (Shows.of R0 start) i hi))
  have vis : w.filter isWord = v ++ [qOpen] ++ qs ++ [qClose] ++ rest := (visible_of same behind).trans text
  have count : sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ sinceCall w := by
    obtain ⟨e1, m⟩ := front_rest same behind
    have := since_machine _ ((List.range (N - 2)).map fun i => ids (i + 3)) m
    rw [← e1] at this; omega
  have mark : ∀ n : ℕ, (if n = 0 then 1 else 0) ≤ 1 := fun n => by split_ifs <;> omega
  have some_of : ∀ {s c p K}, Calling E s c p K → p <+: Calc.callAnswer ∧ K ≤ 2606 := fun {s c p K} G => by
    obtain ⟨_, _, _, _, n, l, _, _, _, _, out, le⟩ := G
    exact ⟨⟨l, out⟩, by omega⟩
  have whole : ∀ {p : List ℕ}, p <+: Calc.callAnswer → p.map charTok <+: Calc.callAnswer.map charTok ++ [charTok 10] := fun h => (h.map charTok).trans (List.prefix_append _ _)
  rcases first_call first free call start b.1 b.2 D (Or.inr (by rw [vis]; exact List.prefix_append _ _)) with T | h
  · right
    cases t with
    | model s c =>
      obtain ⟨no, e, _⟩ := T
      exact absurd (by rw [← e, vis]; simp) no
    | start s c =>
      obtain ⟨_, f, z⟩ := T
      rw [vis] at f
      have : rest = [] := List.append_right_eq_self.mp f
      subst this; exact ⟨List.nil_prefix, by omega⟩
    | machine s c =>
      obtain ⟨p, K, G, f, z⟩ := T
      have m0 := mark s.n
      obtain ⟨g1, g2⟩ := some_of G
      rw [vis] at f
      rw [List.append_cancel_left f]; exact ⟨whole g1, by omega⟩
    | char s c q =>
      obtain ⟨_, p, K, _, G, _, f, z⟩ := T
      obtain ⟨g1, g2⟩ := some_of G
      rw [vis] at f
      rw [List.append_cancel_left f]; exact ⟨whole g1, by omega⟩
    | line s c =>
      obtain ⟨f, z⟩ := T
      rw [vis] at f
      rw [List.append_cancel_left f]; exact ⟨List.prefix_append _ _, by omega⟩
  · left
    rw [vis] at h
    exact (List.prefix_append_right_inj _).mp h

/-- **A real call through the calculator.**  For every library and every vocabulary (`own`: its numbers in the original columns): let `qs` be the 28 tokens of the call `17 + 25`, as the language model writes it; `txt q`, the characters of the
token `q`, are those of `Calc.callRows`.  Then there is a run of the chat program, with the calculator in its states, as the loader leaves it (`calcStart`), in which the language model writes this call, and the user reads behind it 42, in
the frame of the answer, and a new line.  All conditions of `calculator_serves_riscv` and of `calculator_call_serves` hold for this run: above all, no fault stands among its tokens. -/
theorem calculator_call_exists (L : Lib) (txt : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (qs : List ℕ) (words : ∀ q ∈ qs, q < 248320 ∧ q ≠ qOpen ∧ q ≠ qClose) (call : qs.map (fun q => txt q % 2 ^ 128) = Calc.callRows) :
    ∃ (o0 : OState) (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States) (N : ℕ), ChatRuns L txt N ids x c F ∧ WithVocabulary L txt own ids x c F ∧ ids 3 ≠ qClose ∧ ChatStarts E s0 Caught.nothing F ∧ 3 ≤ N ∧ Shows E s0 o0 ∧
      Same E s0 calcStart ∧ Step32.isCode (pcOf o0) = true ∧ HoldsCalculator o0 ∧ (∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n)) ∧ visible ids N = [qOpen] ++ qs ++ [qClose] ++ Calc.callAnswer.map charTok ++ [charTok 10] := by
  have good : goodTarget calcStart.pc = true := by decide +kernel
  have facts := sayOnce_facts words
  have k28 : qs.length = 28 := by have := congrArg List.length call; rw [List.length_map] at this; rw [this]; rfl
  obtain ⟨o0, e, h⟩ := shows_start calcStart good Link.blank_full Link.blank_out
  obtain ⟨o1, e1, b⟩ := Link.boot_good Link.blank_full Link.blank_out
  have : o0 = o1 := by rw [e] at e1; injection e1
  subst this
  have R0 : Link.Rel calcStart (Link.load calcStart o0) := Link.load_rel _ b.good
  have H : HoldsCalculator (Link.load calcStart o0) := fun i hi => by rw [wordAt_load R0.mem (fun j hj => mem_code hi hj) (by omega)]; exact calcStart_code hi
  have pl : PlainCode (Link.load calcStart o0) := H.plain h.mid.1
  obtain ⟨S0, a, n⟩ := same_host good
  obtain ⟨ids, x, c, F, V, next, first, old⟩ := chatSeq_exists L txt (sayOnce qs) own (fun n => (facts n).1) (fun _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 0) (loadS (Caught.nothing.env (hostEnv calcStart)) (hostState calcStart))
    fun n _ l j w r c _ _ => loadS_finite _ _ l j w n r c
  have St : ChatStarts (hostEnv calcStart) (hostState calcStart) Caught.nothing F := (chatLoaded_exists (hostEnv calcStart) (hostState calcStart)).starts a n fun l j w r i _ _ => by rw [(old 2 (by norm_num)).2.2.2 l j w]
  have inn : Step32.isCode (pcOf (Link.load calcStart o0)) = true := by
    have : pcOf (Link.load calcStart o0) = calcStart.pc := R0.pc
    rw [this]; decide +kernel
  have code : ∀ N, CodeCovered txt (hostEnv calcStart) (hostState calcStart) Caught.nothing N ids := fun N => .of_words fun i hi => Or.inr (pl.stored h i hi)
  have open3 : ids 3 ≠ qClose := by rw [first]; exact (facts 3).2.2 (by omega)
  -- the run, position by position
  have run : ∀ N, 3 ≤ N → ChatRuns L txt N ids x c F ∧ ∀ m, 3 ≤ m → m ≤ N → (m ≤ 4 + qs.length → ids m = sayOnce qs m) ∧ (4 + qs.length < m → ids m ≠ qOpen ∧ ids m ≠ qClose) := by
    intro N h3
    induction N, h3 using Nat.le_induction with
    | base =>
      refine ⟨⟨by rw [first]; exact (facts 3).1, fun n h _ => V.layers small n h, fun n _ h => absurd h (by omega)⟩, fun m h1 h2 => ?_⟩
      obtain rfl : m = 3 := by omega
      exact ⟨fun _ => first, fun h => absurd h (by omega)⟩
    | succ N h3 ih =>
      obtain ⟨R, T⟩ := ih
      have chars : ∀ w s c q, Dialog txt (hostEnv calcStart) (hostState calcStart) Caught.nothing w (.char s c q) → w.length + 2 ≤ N → (∀ i, i < w.length → w[i]? = some (ids (i + 3))) → q < 260 := fun w s c q D len same => by
        obtain ⟨⟨s1, p, K, _, G, pr, _⟩, _⟩ := call_turns words call S0 a n D fun i q hq => by
          have lt := (List.getElem?_eq_some_iff.mp hq).1
          have e := same i lt
          rw [hq] at e; simp only [Option.some.injEq] at e; subst e
          exact ⟨fun h => (T (i + 3) (by omega) (by omega)).1 (by omega), fun h => (T (i + 3) (by omega) (by omega)).2 (by omega)⟩
        exact calling_small G pr
      obtain ⟨nx, wd⟩ := next N h3 (R.goes_on (step_exact L.arith txt) open3 St rfl h3 (code N) chars)
      refine ⟨⟨R.first, fun n h _ => V.layers small n h, fun n h1 h2 => ?_⟩, fun m h1 h2 => ?_⟩
      · by_cases hn : n < N
        · exact R.next n h1 hn
        · obtain rfl : n = N := by omega
          exact nx
      · by_cases hm : m ≤ N
        · exact T m h1 hm
        obtain rfl : m = N + 1 := by omega
        refine ⟨fun le => ?_, fun lt => ?_⟩
        · refine wd (R.quiet open3 St rfl h3 (code N) (fun a b h1 h2 h3' h4 _ => ?_) fun m h1 h2 => ?_)
          · by_cases a3 : a = 3
            · omega
            · rw [(T a (by omega) (by omega)).1 (by omega)] at h4; exact absurd h4 ((facts a).2.1 a3)
          · rw [(T m h1 h2).1 (by omega)]; exact (facts m).2.2 (by omega)
        · rcases nx.named with q | h
          · rw [wd q]; exact ⟨(facts _).2.1 (by omega), (facts _).2.2 (by omega)⟩
          · exact h
  -- far enough behind the call
  obtain ⟨M, hM⟩ : ∃ M, M = 34100 := ⟨_, rfl⟩
  obtain ⟨R, T⟩ := run M (by omega)
  obtain ⟨w, t, D, len, same, behind⟩ := R.dialog (step_exact L.arith txt) open3 St rfl (by omega) (code M)
  have tokens : ∀ i q, w[i]? = some q → (i < qs.length + 2 → q = sayOnce qs (i + 3)) ∧ (qs.length + 2 ≤ i → q ≠ qOpen ∧ q ≠ qClose) := fun i q hq => by
    by_cases hi : i + 3 ≤ M
    · have e := same i hi
      rw [hq] at e; simp only [Option.some.injEq] at e; subst e
      exact ⟨fun h => (T (i + 3) (by omega) hi).1 (by omega), fun h => (T (i + 3) (by omega) hi).2 (by omega)⟩
    · have := behind i q (by omega) hq
      exact ⟨fun h => absurd h (by omega), fun _ => by unfold qOpen qClose; omega⟩
  obtain ⟨C, nf⟩ := call_turns words call S0 a n D tokens
  have front : w.take (qs.length + 2) = [qOpen] ++ qs ++ [qClose] := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take]
    by_cases h : i < qs.length + 2
    · rw [ite_eq_left h, same i (by omega), (T (i + 3) (by omega) (by omega)).1 (by omega)]
      unfold sayOnce
      by_cases i0 : i = 0
      · subst i0; rfl
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [ite_eq_right (by omega), show [qOpen] ++ qs ++ [qClose] = qOpen :: (qs ++ [qClose]) by simp, List.getElem?_cons_succ]
      by_cases jk : j < qs.length
      · rw [ite_eq_left (by omega), List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), show j + 1 + 3 - 4 = j by omega, List.getD_eq_getElem _ _ (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), List.getElem?_append_right (by omega), show j - qs.length = 0 by omega]; rfl
    · rw [ite_eq_right h, List.getElem?_eq_none (by simp; omega)]
  obtain ⟨tail, ht⟩ : ∃ tail, tail = w.drop (qs.length + 2) := ⟨_, rfl⟩
  have whole : w = ([qOpen] ++ qs) ++ qClose :: tail := by
    have := (List.take_append_drop (qs.length + 2) w).symm
    rw [front, ← ht] at this; rw [this]; simp
  have clean : ∀ q ∈ tail, q ≠ qClose := fun q hq => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    rw [ht, List.getElem?_drop] at hi
    exact ((tokens _ q hi).2 (by omega)).2
  have size : w.length = qs.length + 2 + (tail.filter isWord).length + sinceCall w := by
    have l3 := List.length_eq_countP_add_countP isWord (l := tail)
    rw [List.countP_eq_length_filter] at l3
    have l4 : tail.countP (fun q => decide ¬isWord q = true) = tail.countP fun q => !isWord q := List.countP_congr fun q _ => by simp
    have s1 : sinceCall w = tail.countP fun q => !isWord q := by conv_lhs => rw [whole, count_tail _ _ clean]
    have s2 : w.length = qs.length + 2 + tail.length := by conv_lhs => rw [whole]
                                                           simp; omega
    omega
  have seen : w.filter isWord = [qOpen] ++ qs ++ [qClose] ++ tail.filter isWord := by
    have f : ([qOpen] ++ qs).filter isWord = [qOpen] ++ qs := List.filter_eq_self.mpr fun q hq => by
      rcases List.mem_append.mp hq with h | h
      · rw [List.mem_singleton.mp h]; decide
      · exact Nat.blt_eq.mpr (words q h).1
    conv_lhs => rw [whole, List.filter_append, f, List.filter_cons_of_pos (by decide)]
    simp
  have big : ∀ p : List ℕ, p.length ≤ 13 → w.filter isWord = [qOpen] ++ qs ++ [qClose] ++ p.map charTok → sinceCall w ≤ 33900 → False := fun p hp h1 h2 => by
    rw [seen] at h1
    have := congrArg List.length (List.append_cancel_left h1)
    rw [List.length_map] at this
    omega
  have part : ∀ {s c p K}, Calling (hostEnv calcStart) s c p K → p.length ≤ 13 ∧ K ≤ 2606 := fun {s c p K} G => by
    obtain ⟨_, _, _, _, n, l, _, _, _, _, out, le⟩ := G
    have := congrArg List.length out
    rw [List.length_append, show Calc.callAnswer.length = 13 from rfl] at this
    omega
  have full : [qOpen] ++ qs ++ [qClose] ++ Calc.callAnswer.map charTok ++ [charTok 10] <+: visible ids M := by
    rw [← visible_of same behind]
    cases t with
    | model s c =>
      rcases C with ⟨no, _⟩ | h
      · exact absurd (by rw [whole]; simp) no
      · exact h
    | start s c => obtain ⟨_, h1, h2⟩ := C; exact (big [] (by norm_num) (by rw [h1]; simp) (by omega)).elim
    | machine s c =>
      obtain ⟨p, K, G, h1, h2⟩ := C
      obtain ⟨g1, g2⟩ := part G
      exact (big p g1 h1 (by split_ifs at h2 <;> omega)).elim
    | char s c q =>
      obtain ⟨_, p, K, _, G, _, h1, h2⟩ := C
      obtain ⟨g1, g2⟩ := part G
      exact (big p g1 h1 (by omega)).elim
    | line s c => obtain ⟨h1, h2⟩ := C; exact (big Calc.callAnswer (by decide) h1 h2).elim
  obtain ⟨N, hN, eN⟩ := visible_at ids full
  have N3 : 3 ≤ N := by
    by_contra lt
    have : visible ids N = [] := by unfold visible; rw [show N - 2 = 0 by omega]; rfl
    rw [this] at eN; simp at eN
  refine ⟨_, _, _, ids, x, c, F, N, (run N N3).1, V, open3, St, N3, h, S0, inn, H, fun n h1 h2 => ?_, eN⟩
  have := same (n - 3) (by omega)
  rw [show n - 3 + 3 = n by omega] at this
  exact nf _ (List.mem_of_getElem? this)

/-- **The call exists**: what `calculator_call_exists` asks of the tokens holds for the numbers that they have in the vocabulary of the published model (`Calc.callTokens`).  Each has a number of its own for its characters, so there is a table
`txt` that gives them; the one of the published file does. -/
theorem calculator_call_tokens : (∀ q ∈ Calc.callTokens, q < 248320 ∧ q ≠ qOpen ∧ q ≠ qClose) ∧ ∃ txt : ℕ → ℕ, (Calc.callTokens.map fun q => txt q % 2 ^ 128) = Calc.callRows :=
  ⟨by decide, fun q => (((Calc.callTokens.zip Calc.callRows).find? fun p => p.1 == q).map Prod.snd).getD 0, by decide +kernel⟩

end Chip

#print axioms Chip.calculator_call_serves
#print axioms Chip.calculator_call_exists
#print axioms Chip.calculator_call_tokens
