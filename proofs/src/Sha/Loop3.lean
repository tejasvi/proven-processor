/-
Sha.Loop3: the third loop of the program: the 64 rounds.
-/
import Sha.Loop2

namespace Sha

open Step32 (Reg Inst State)

/-! ### the third loop: 64 rounds -/

/-- the registers a0 to a7 -/
def vars (ρ : Reg → Word) : Eight := ⟨ρ 10, ρ 11, ρ 12, ρ 13, ρ 14, ρ 15, ρ 16, ρ 17⟩

theorem sx_zero (x : Word) : x + sx 0 = x := by
  have : sx 0 = 0 := by decide
  rw [this]; exact BitVec.add_zero x
theorem not_as_xor (x : Word) : x ^^^ sx 0xfff = ~~~x := by
  have : sx 0xfff = BitVec.allOnes 32 := by decide
  rw [this]; exact BitVec.xor_allOnes

set_option maxRecDepth 10000 in
/-- what the 48 instructions of a round do to the working variables -/
theorem round_eff (m : Word → Byte) (ρ : Reg → Word) : vars (effs m body3 ρ) = round (word m (ρ 8 + ρ 5)) (word m (ρ 5)) (vars ρ) := by
  have h1 : effs m body3 ρ 7 = ρ 17 + S1 (ρ 14) + ((ρ 14 &&& ρ 15) ^^^ ((ρ 14 ^^^ sx 0xfff) &&& ρ 16)) + word m (ρ 8 + ρ 5 + sx 0) + word m (ρ 5 + sx 0) := rfl
  have h2 : effs m body3 ρ 28 = S0 (ρ 10) + Maj (ρ 10) (ρ 11) (ρ 12) := rfl
  have h : vars (effs m body3 ρ) =
      ⟨effs m body3 ρ 7 + effs m body3 ρ 28, ρ 10 + sx 0, ρ 11 + sx 0, ρ 12 + sx 0, ρ 13 + effs m body3 ρ 7, ρ 14 + sx 0, ρ 15 + sx 0, ρ 16 + sx 0⟩ := rfl
  rw [h, h1, h2]; simp only [sx_zero, not_as_xor]; rfl

/-- Before round `t`: the working variables are those of the standard. -/
structure Inv3 (M : ℕ → Word) (t : ℕ) (s : State) : Prop where
  pc : s.pc = at' (if t < 64 then 54 else 103)
  fixed : Fixed s.mem
  r5 : s.reg 5 = adr (4 * t)
  r6 : s.reg 6 = adr 256
  r8 : s.reg 8 = adr 0x20000
  sched : ∀ j, j < 64 → word s.mem (adr (4 * j)) = W M j
  vars : vars s.reg = rounds M start t

set_option maxRecDepth 10000 in
theorem run3 {m : Word → Byte} (hc : Code m) (ρ : Reg → Word) (c : cans m body3 ρ) : Step32.run 48 ⟨ρ, at' 54, m⟩ = some ⟨effs m body3 ρ, at' 102, m⟩ :=
  run_seg hc body3 54 ρ (by decide +kernel) c
set_option maxRecDepth 10000 in
theorem same3 (m : Word → Byte) (ρ : Reg → Word) : effs m body3 ρ 5 = ρ 5 + sx 4 ∧ effs m body3 ρ 6 = ρ 6 ∧ effs m body3 ρ 8 = ρ 8 := ⟨rfl, rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem cans3 (m : Word → Byte) (ρ : Reg → Word) (l1 : can (.load .word false 28 28 0) (effs m (body3.take 18) ρ)) (l2 : can (.load .word false 28 5 0) ρ) : cans m body3 ρ :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, l1, trivial, l2, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial⟩
set_option maxRecDepth 10000 in
/-- the address from which the constant is loaded -/
theorem addr3 (m : Word → Byte) (ρ : Reg → Word) : effs m (body3.take 18) ρ 28 = ρ 8 + ρ 5 := rfl

theorem finish3 {M : ℕ → Word} {t : ℕ} {ρ : Reg → Word} {m : Word → Byte} (ht : t < 64) (F : Fixed m) (e5 : ρ 5 = adr (4 * t + 4)) (e6 : ρ 6 = adr 256) (e8 : ρ 8 = adr 0x20000)
    (sched : ∀ j, j < 64 → word m (adr (4 * j)) = W M j) (v : vars ρ = rounds M start (t + 1)) : ∃ u, Step32.run 1 ⟨ρ, at' 102, m⟩ = some u ∧ Inv3 M (t + 1) u := by
  have b2 := step_at F.code (i := 102) (ins := .branch .ne 5 6 0x1f40) (by decide +kernel) ρ
  rw [exec_bne (ρ := ρ) (n := 4 * t + 4) (E := 256) (q := 54) e5 e6 (by omega) (by norm_num) (by decide) (by norm_num)] at b2
  refine ⟨_, run_one b2, ?_, F, ?_, e6, e8, sched, v⟩
  · show at' _ = at' _
    by_cases h : t + 1 < 64
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  · show ρ 5 = _; rw [e5, Nat.mul_succ]

theorem once3 {M : ℕ → Word} (t : ℕ) (s : State) (ht : t < 64) (I : Inv3 M t s) : ∃ u, Step32.run 49 s = some u ∧ Inv3 M (t + 1) u := by
  obtain ⟨ρ, pc, m⟩ := s
  obtain ⟨hpc, F, h5, h6, h8, sched, hv⟩ := I
  rw [ite_eq_left ht] at hpc
  simp only at hpc F h5 h6 h8 sched hv
  subst hpc
  have a1 : ρ 8 + ρ 5 = adr (0x20000 + 4 * t) := by rw [h8, h5, adr_add]
  have l1 : can (.load .word false 28 28 0) (effs m (body3.take 18) ρ) := by
    show (effs m (body3.take 18) ρ 28 + sx 0).toNat % 4 = 0 ∧ ((effs m (body3.take 18) ρ 28 + sx 0).toNat < 0x8000 ∨
      0x20000 ≤ (effs m (body3.take 18) ρ 28 + sx 0).toNat ∧ (effs m (body3.take 18) ρ 28 + sx 0).toNat < 0x40000)
    rw [addr3, sx_zero, a1]; exact load_ok (by omega) (Or.inr (by omega))
  have l2 : can (.load .word false 28 5 0) ρ := by
    show (ρ 5 + sx 0).toNat % 4 = 0 ∧ ((ρ 5 + sx 0).toNat < 0x8000 ∨ 0x20000 ≤ (ρ 5 + sx 0).toNat ∧ (ρ 5 + sx 0).toNat < 0x40000)
    rw [sx_zero, h5]; exact load_ok (by omega) (Or.inl (by omega))
  have b1 := run3 F.code ρ (cans3 m ρ l1 l2)
  have k1 : word m (adr (0x20000 + 4 * t)) = K.getD t 0 := by
    have kl : K.length = 64 := by decide
    refine F.table t _ ?_
    unfold constants
    rw [List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have v : vars (effs m body3 ρ) = rounds M start (t + 1) := by
    rw [round_eff, a1, h5, k1, sched t ht, hv]; rfl
  obtain ⟨e5, e6, e8⟩ := same3 m ρ
  obtain ⟨u, a, b⟩ := finish3 ht F (e5.trans (by rw [h5, show sx 4 = adr 4 by decide, adr_add])) (e6.trans h6) (e8.trans h8) sched v
  exact ⟨u, by rw [show (49 : ℕ) = 48 + 1 from rfl, run_then b1, a], b⟩

end Sha
