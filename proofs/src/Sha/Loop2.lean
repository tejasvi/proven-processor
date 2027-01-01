/-
Sha.Loop2: the second loop of the program: the message schedule.
-/
import Sha.Loop1

namespace Sha

open Step32 (Reg Inst State)

/-! ### the second loop: the message schedule -/

theorem load_ok {n : ℕ} (h4 : n % 4 = 0) (hn : n < 0x8000 ∨ 0x20000 ≤ n ∧ n < 0x40000) :
    (adr n).toNat % 4 = 0 ∧ ((adr n).toNat < 0x8000 ∨ 0x20000 ≤ (adr n).toNat ∧ (adr n).toNat < 0x40000) := by
  rw [adr_toNat (by omega)]; exact ⟨h4, hn⟩

theorem W_next (M : ℕ → Word) {t : ℕ} (h : 16 ≤ t) : W M t = s1 (W M (t - 2)) + W M (t - 7) + s0 (W M (t - 15)) + W M (t - 16) := by
  conv_lhs => rw [W]
  exact ite_eq_right (by omega)
theorem W_first (M : ℕ → Word) {t : ℕ} (h : t < 16) : W M t = M t := by
  conv_lhs => rw [W]
  exact ite_eq_left h

/-- Before word `t` of the schedule is made: the words before it stand in the memory. -/
structure Inv2 (M : ℕ → Word) (t : ℕ) (s : State) : Prop where
  pc : s.pc = at' (if t < 64 then 17 else 45)
  fixed : Fixed s.mem
  r5 : s.reg 5 = adr (4 * t)
  r6 : s.reg 6 = adr 256
  r8 : s.reg 8 = adr 0x20000
  old : ∀ j, j < t → word s.mem (adr (4 * j)) = W M j

set_option maxRecDepth 10000 in
theorem run2 {m : Word → Byte} (hc : Code m) (ρ : Reg → Word) (c : cans m body2 ρ) : Step32.run 25 ⟨ρ, at' 17, m⟩ = some ⟨effs m body2 ρ, at' 42, m⟩ :=
  run_seg hc body2 17 ρ (by decide +kernel) c
set_option maxRecDepth 10000 in
theorem value2 (m : Word → Byte) (ρ : Reg → Word) :
    effs m body2 ρ 28 = s1 (word m (ρ 5 + sx 0xff8)) + word m (ρ 5 + sx 0xfe4) + s0 (word m (ρ 5 + sx 0xfc4)) + word m (ρ 5 + sx 0xfc0) := rfl
theorem same2 (m : Word → Byte) (ρ : Reg → Word) : effs m body2 ρ 5 = ρ 5 ∧ effs m body2 ρ 6 = ρ 6 ∧ effs m body2 ρ 8 = ρ 8 := ⟨rfl, rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem cans2 (m : Word → Byte) (ρ : Reg → Word) (c : ∀ o, o = 0xff8 ∨ o = 0xfe4 ∨ o = 0xfc4 ∨ o = 0xfc0 → can (.load .word false 7 5 o) ρ) : cans m body2 ρ :=
  ⟨c _ (Or.inl rfl), trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, c _ (Or.inr (Or.inl rfl)), trivial, c _ (Or.inr (Or.inr (Or.inl rfl))), trivial, trivial, trivial,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, c _ (Or.inr (Or.inr (Or.inr rfl))), trivial, trivial⟩

theorem finish2 {M : ℕ → Word} {t : ℕ} {ρ : Reg → Word} {m : Word → Byte} (ht : t < 64) (F : Fixed m) (e5 : ρ 5 = adr (4 * t)) (e6 : ρ 6 = adr 256) (e8 : ρ 8 = adr 0x20000)
    (v : ρ 28 = W M t) (old : ∀ j, j < t → word m (adr (4 * j)) = W M j) : ∃ u, Step32.run 3 ⟨ρ, at' 42, m⟩ = some u ∧ Inv2 M (t + 1) u := by
  have b2 := end_store (ρ := ρ) F (p := 42) (q := 17) (src := 28) (off := 0x1f94) (by decide +kernel) e5 e6 (by decide) (by omega) (by omega) (by norm_num) (by decide) (by norm_num)
  refine ⟨_, b2, ?_, F.sto (n := 4 * t) (by omega) _, ?_, e6, e8, fun j hj => ?_⟩
  · show at' _ = at' _
    by_cases h : t + 1 < 64
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  · show adr _ = adr _; rw [Nat.mul_succ]
  · show word (sto m (adr (4 * t)) (ρ 28)) _ = _
    by_cases h : j = t
    · rw [h, word_same _ (by omega), v]
    · rw [word_far _ (by omega) (by omega) (by omega)]; exact old j (by omega)

theorem once2 {M : ℕ → Word} (t : ℕ) (s : State) (h16 : 16 ≤ t) (ht : t < 64) (I : Inv2 M t s) : ∃ u, Step32.run 28 s = some u ∧ Inv2 M (t + 1) u := by
  obtain ⟨ρ, pc, m⟩ := s
  obtain ⟨hpc, F, h5, h6, h8, old⟩ := I
  rw [ite_eq_left ht] at hpc
  simp only at hpc F h5 h6 h8 old
  subst hpc
  have back : ∀ (o : BitVec 12) (k : ℕ), 0 < k → k ≤ 16 → sx o = adr (2 ^ 32 - 4 * k) → ρ 5 + sx o = adr (4 * (t - k)) := fun o k h0 hk e => by
    rw [h5, e, adr_sub (by omega) (by omega)]; congr 1; omega
  have p2 := back 0xff8 2 (by omega) (by omega) (by decide)
  have p7 := back 0xfe4 7 (by omega) (by omega) (by decide)
  have p15 := back 0xfc4 15 (by omega) (by omega) (by decide)
  have p16 := back 0xfc0 16 (by omega) (by omega) (by decide)
  have l : ∀ (o : BitVec 12) (k : ℕ), 0 < k → ρ 5 + sx o = adr (4 * (t - k)) → can (.load .word false 7 5 o) ρ := fun o k h0 e => by
    show (ρ 5 + sx o).toNat % 4 = 0 ∧ ((ρ 5 + sx o).toNat < 0x8000 ∨ 0x20000 ≤ (ρ 5 + sx o).toNat ∧ (ρ 5 + sx o).toNat < 0x40000)
    rw [e]; exact load_ok (by omega) (Or.inl (by omega))
  have b1 := run2 F.code ρ (cans2 m ρ fun o ho => by
    rcases ho with rfl | rfl | rfl | rfl
    exacts [l _ 2 (by omega) p2, l _ 7 (by omega) p7, l _ 15 (by omega) p15, l _ 16 (by omega) p16])
  have v : effs m body2 ρ 28 = W M t := by
    rw [value2, p2, p7, p15, p16, old _ (by omega), old _ (by omega), old _ (by omega), old _ (by omega), ← W_next M h16]
  obtain ⟨e5, e6, e8⟩ := same2 m ρ
  obtain ⟨u, a, b⟩ := finish2 ht F (e5.trans h5) (e6.trans h6) (e8.trans h8) v old
  exact ⟨u, by rw [show (28 : ℕ) = 25 + 3 from rfl, run_then b1, a], b⟩

end Sha
