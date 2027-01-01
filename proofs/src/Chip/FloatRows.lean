/-
Chip.FloatRows: the rows of the attention parts in the machine's arithmetic.  A finite check on a stored row, with the ranges of the columns, says that its sum is exact in 32 bits and that the
result has at most 8 significant bits; then the machine gives the exact value.
-/
import Chip.FloatRun
import Chip.FloatNorm
import Chip.FloatChk

open scoped BigOperators

namespace Chip

section
variable {A : Arith} {rg : ℕ → Rng} {x nx : Col} (hn : ∀ s, s < 1408 → nx s = x s / 2 ^ 37) (hx : ∀ s, s < 1408 → s ≠ 217 → Ranged (x s) (rg s))
include hn

/-- the products of a row add up to the exact value of the row -/
theorem terms_sum (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, e.1 < 1408) : (termsOf nx es).sum = rdot x es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨s, b⟩ := e
    have hc : termsOf nx ((s, b) :: es) = val16 b * nx s :: termsOf nx es := rfl
    rw [hc, List.sum_cons, ih fun e he => h e (List.mem_cons_of_mem _ he), hn s (h _ List.mem_cons_self)]; rfl

include hx

theorem rowE_sound {j : ℕ} {es : List (ℕ × ℕ)} (h : rowE rg j es = true) (j1 : 60 ≤ j) (j2 : j ≤ 288) :
    Exact24 (termsOf nx es) ∧ (termsOf nx es).sum = rdot x es ∧ ∃ z : ℤ, rdot x es = (2 ^ j * z : ℤ) / 2 ^ 186 ∧ (rowB rg (2 ^ j) es).2.1 ≤ 2 ^ j * z ∧ 2 ^ j * z ≤ (rowB rg (2 ^ j) es).2.2.1 := by
  unfold rowE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have col : ∀ e ∈ es, e.1 < 1408 := fun e he => (readsE_ok (List.all_eq_true.mp h3 e he)).1
  have hin : ∀ e ∈ es, ∀ y : ℚ, nx e.1 = y / 2 ^ 37 → (rg e.1).k ≤ KM → In y (rg e.1) := by
    intro e he y hy hk
    have : y = x e.1 := by
      have := hn e.1 (col e he); rw [hy] at this
      have p : (2 : ℚ) ^ 37 ≠ 0 := by norm_num
      field_simp at this; exact this
    rw [this]; exact (hx e.1 (col e he) (readsE_ok (List.all_eq_true.mp h3 e he)).2).1 hk
  obtain ⟨b1, ⟨z, b2, b3, b4⟩, b5⟩ := rowB_sound es hin h1
  have ts := terms_sum hn es col
  exact ⟨exact_of_steps (j := j) b1 b5 h2 j1 j2, ts, z, by rw [← ts, b2], b3, b4⟩

/-- a row that passes the check: the machine gives its exact value, a number with at most 8 significant bits -/
theorem rowK_sound {j : ℕ} {es : List (ℕ × ℕ)} (h : rowK rg j es = true) {v : ℚ} (hv : RowRule A (termsOf nx es) v) : v = rdot x es ∧ Short (rdot x es) := by
  unfold rowK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, j1⟩, j2⟩ := h
  have j1 := Nat.le_of_ble_eq_true j1
  have j2 := Nat.le_of_ble_eq_true j2
  obtain ⟨e, ts, z, b2, b3, b4⟩ := rowE_sound hn hx h1 (by omega) (by omega)
  have pj : (0 : ℤ) < 2 ^ j := by positivity
  have z1 : |z| ≤ 256 := by
    have : |(2 : ℤ) ^ j * z| ≤ 2 ^ (j + 8) := (abs_le_max_abs_abs b3 b4).trans h2
    rw [abs_mul, abs_of_pos pj, pow_add] at this
    exact le_of_mul_le_mul_left (by simpa using this) pj
  have sh : Short (rdot x es) := by
    refine ⟨z, (j : ℤ) - 186, z1, by omega, by omega, ?_⟩
    have e2 : (2 : ℚ) ^ ((j : ℤ) - 186) = 2 ^ j / 2 ^ 186 := by rw [zpow_sub₀ (by norm_num)]; norm_cast
    rw [b2, e2]; push_cast; ring
  exact ⟨by rw [← ts]; exact hv.short e (by rw [ts]; exact sh), sh⟩

end

end Chip
