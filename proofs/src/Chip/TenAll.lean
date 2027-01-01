/-
Chip.TenAll: the ten instructions one by one, and a proof that the hypotheses can be met: for every operation and every pair of operands there
is a run that starts with them.
-/
import Chip.Ten

open scoped BigOperators

namespace Chip

/-- the 32 result columns of the stream `y` hold the bits of `w` -/
def ShowsTen (y : Col) (w : BitVec 32) : Prop := ∀ i, i < 32 → y (T0.slot (valId i)) = B (w.getLsbD i = true)

variable {x : ℕ → Col} {a b : BitVec 32}

theorem add_right (R : Run T0 ff x 10 21) (S : Start (x 10) uADD a b) (M : Reads x) : ShowsTen (x 21) (a + b) :=
  ten_instructions R S M (by decide)
theorem sub_right (R : Run T0 ff x 10 21) (S : Start (x 10) uSUB a b) (M : Reads x) : ShowsTen (x 21) (a - b) :=
  ten_instructions R S M (by decide)
theorem and_right (R : Run T0 ff x 10 21) (S : Start (x 10) uAND a b) (M : Reads x) : ShowsTen (x 21) (a &&& b) :=
  ten_instructions R S M (by decide)
theorem or_right (R : Run T0 ff x 10 21) (S : Start (x 10) uOR a b) (M : Reads x) : ShowsTen (x 21) (a ||| b) :=
  ten_instructions R S M (by decide)
theorem xor_right (R : Run T0 ff x 10 21) (S : Start (x 10) uXOR a b) (M : Reads x) : ShowsTen (x 21) (a ^^^ b) :=
  ten_instructions R S M (by decide)
theorem sll_right (R : Run T0 ff x 10 21) (S : Start (x 10) uSLL a b) (M : Reads x) : ShowsTen (x 21) (a <<< (b.toNat % 32)) :=
  ten_instructions R S M (by decide)
theorem srl_right (R : Run T0 ff x 10 21) (S : Start (x 10) uSRL a b) (M : Reads x) : ShowsTen (x 21) (a >>> (b.toNat % 32)) :=
  ten_instructions R S M (by decide)
theorem sra_right (R : Run T0 ff x 10 21) (S : Start (x 10) uSRA a b) (M : Reads x) : ShowsTen (x 21) (a.sshiftRight (b.toNat % 32)) :=
  ten_instructions R S M (by decide)
theorem slt_right (R : Run T0 ff x 10 21) (S : Start (x 10) uSLT a b) (M : Reads x) : ShowsTen (x 21) (if a.slt b then 1 else 0) :=
  ten_instructions R S M (by decide)
theorem sltu_right (R : Run T0 ff x 10 21) (S : Start (x 10) uSLTU a b) (M : Reads x) : ShowsTen (x 21) (if a.ult b then 1 else 0) :=
  ten_instructions R S M (by decide)

/-! ### the hypotheses can be met -/

/-- a stream that holds the operands and one mark, and zeros elsewhere -/
def start (u : ℕ) (a b : BitVec 32) : Col := fun s =>
  if s < 62 then 2 ^ 40 else
    let v := T0.own 10 s
    if 761 ≤ v ∧ v < 793 then B (a.getLsbD (v - 761) = true)
    else if 793 ≤ v ∧ v < 825 then B (b.getLsbD (v - 793) = true)
    else if 566 ≤ v ∧ v < 625 then B (v - 566 = u) else 0

/-- the run from this stream in which every memory read gives 0 -/
def follow (u : ℕ) (a b : BitVec 32) : ℕ → Col
  | 0 => start u a b
  | n + 1 => fun s =>
    if n % 2 = 0 then follow u a b n s + rawMlp (ff (10 + n)) (follow u a b n) s
    else if s < 62 ∨ T0.own (10 + n + 1) s = T0.own (10 + n) s then follow u a b n s else 0

theorem early_place : allFrom (fun v => !early v || (Nat.beq (T0.own 10 (T0.slot v)) v && Nat.ble 62 (T0.slot v))) 0 900 = true := by decide +kernel
theorem ramNew_eq : allFrom (fun v => !Nat.beq (T0.own 16 (T0.slot v)) (T0.own 15 (T0.slot v)) && Nat.ble 62 (T0.slot v)) 2689 32 = true := by decide +kernel
theorem data_new : allFrom (fun v => !Nat.beq (T0.own 18 (T0.slot v)) (T0.own 17 (T0.slot v)) && Nat.ble 62 (T0.slot v)) 2721 4 = true := by decide +kernel
theorem text_new : allFrom (fun v => !Nat.beq (T0.own 20 (T0.slot v)) (T0.own 19 (T0.slot v)) && Nat.ble 62 (T0.slot v)) 2757 32 = true := by decide +kernel

theorem new_zero (u : ℕ) (a b : BitVec 32) (n v : ℕ) (hn : n % 2 = 1)
    (h : (!Nat.beq (T0.own (10 + n + 1) (T0.slot v)) (T0.own (10 + n) (T0.slot v)) && Nat.ble 62 (T0.slot v)) = true) :
    follow u a b (n + 1) (T0.slot v) = 0 := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h
  have hne : T0.own (10 + n + 1) (T0.slot v) ≠ T0.own (10 + n) (T0.slot v) := by
    intro he; have := h.1; rw [he] at this; simp at this
  unfold follow
  have hno : ¬(T0.slot v < 62 ∨ T0.own (10 + n + 1) (T0.slot v) = T0.own (10 + n) (T0.slot v)) := by
    rintro (h' | h')
    · omega
    · exact hne h'
  rw [ite_eq_right (by omega), ite_eq_right hno]

/-- for every operation and all operands there is a run that satisfies all hypotheses of the theorem -/
theorem run_exists (u : ℕ) (a b : BitVec 32) : ∃ x : ℕ → Col, Run T0 ff x 10 21 ∧ Start (x 10) u a b ∧ Reads x := by
  refine ⟨fun l => follow u a b (l - 10), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro s hs; show start u a b s = _; unfold start; rw [ite_eq_left hs]
  · intro s hs h
    show start u a b s = 0
    unfold start
    rw [ite_eq_right (by omega)]
    simp only [h]
    norm_num
  · intro l h1 h2 h3 s
    show follow u a b (l + 1 - 10) s = _
    rw [show l + 1 - 10 = (l - 10) + 1 by omega]
    conv_lhs => unfold follow
    rw [ite_eq_left (by omega), show 10 + (l - 10) = l by omega]
  · intro l h1 h2 h3 s hs
    show follow u a b (l + 1 - 10) s = _
    rw [show l + 1 - 10 = (l - 10) + 1 by omega]
    conv_lhs => unfold follow
    rw [ite_eq_right (by omega), show 10 + (l - 10) = l by omega, ite_eq_left hs]
  all_goals try
    (have place : ∀ v, early v = true → T0.own 10 (T0.slot v) = v ∧ 62 ≤ T0.slot v := by
      intro v hv
      have := allFrom_sound early_place v (by omega) (by have := (early_lt v hv).1; omega)
      rw [hv] at this
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at this
      exact ⟨Nat.eq_of_beq_eq_true this.1, this.2⟩)
  · intro i hi
    obtain ⟨p, q⟩ := place (761 + i) (by simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega)
    show start u a b _ = _
    unfold start
    simp only [p]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show 761 + i - 761 = i by omega]
  · intro i hi
    obtain ⟨p, q⟩ := place (793 + i) (by simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega)
    show start u a b _ = _
    unfold start
    simp only [p]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 793 + i - 793 = i by omega]
  · intro v hv
    obtain ⟨p, q⟩ := place (566 + v) (by simp only [early, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega)
    show start u a b _ = _
    unfold start
    simp only [p]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 566 + v - 566 = v by omega]
  · intro v hv
    obtain ⟨p, q⟩ := place v hv
    show start u a b _ = 0 ∨ start u a b _ = 1
    unfold start
    simp only [p]
    rw [ite_eq_right (by omega)]
    split_ifs
    · unfold B; split_ifs <;> simp
    · unfold B; split_ifs <;> simp
    · unfold B; split_ifs <;> simp
    · simp
  · intro i hi
    left; exact new_zero u a b 5 _ (by norm_num) (allFrom_sound ramNew_eq (2689 + i) (by omega) (by omega))
  · intro k hk
    refine ⟨0, by norm_num, ?_⟩
    rw [show ((0 : ℕ) : ℚ) / 256 = 0 by norm_num]
    exact new_zero u a b 7 _ (by norm_num) (allFrom_sound data_new (2721 + k) (by omega) (by omega))
  · intro i hi
    left; exact new_zero u a b 9 _ (by norm_num) (allFrom_sound text_new (2757 + i) (by omega) (by omega))

end Chip
