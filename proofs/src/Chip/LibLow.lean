/-
Chip.LibLow: operations on small numbers that are not negative, or hardly so.  Below the range of the format a library may return any number that is as small, with any sign; so of such a result only a bound is known (`Low`).
-/
import Chip.LibOp

open scoped BigOperators

namespace Chip

theorem Ieee32.between {a b : ℚ} (h : Ieee32 a b) (h0 : 0 ≤ a) : a * (1 - 1 / 2 ^ 24) ≤ b ∧ b ≤ a * (1 + 1 / 2 ^ 24) := by
  obtain ⟨h1, h2⟩ := abs_le.mp h.close
  rw [abs_of_nonneg h0, div_eq_mul_one_div] at h1 h2
  constructor <;> linarith

/-- one operation on a number that is small and not negative, or hardly so -/
theorem Lim.low {β x y : ℚ} (h : Lim Ieee32 x y) (h0 : -(1 / 2 ^ 126) ≤ x) (h1 : x * (1 + 1 / 2 ^ 24) ≤ β) (h2 : x ≤ 2 ^ 126) : Low β y ∧ (1 / 2 ^ 126 < y → Bits24 y) := by
  by_cases hx : |x| ≤ 1 / 2 ^ 126
  · obtain ⟨a, b⟩ := abs_le.mp (h.below hx)
    exact ⟨⟨a, b.trans (le_max_right _ _)⟩, fun h => absurd b (not_le.mpr h)⟩
  · have hx := not_le.mp hx
    have x0 : 1 / 2 ^ 126 < x := by
      rcases le_total 0 x with h | h
      · rwa [abs_of_nonneg h] at hx
      · rw [abs_of_nonpos h] at hx; linarith
    have x1 : 0 < x := lt_trans (by positivity) x0
    have i := h.inside (Or.inr ⟨hx.le, by rw [abs_of_pos x1]; exact h2.trans (by norm_num)⟩)
    obtain ⟨a, b⟩ := i.between x1.le
    refine ⟨⟨?_, (b.trans h1).trans (le_max_left _ _)⟩, fun _ => i.bits⟩
    have : 0 ≤ x * (1 - 1 / 2 ^ 24) := mul_nonneg x1.le (by norm_num)
    have p : (0 : ℚ) < 1 / 2 ^ 126 := by positivity
    linarith

/-- an operation that changes nothing, for instance a product with 1 -/
theorem Lim.low_same {β x y : ℚ} (h : Lim Ieee32 x y) (h0 : Low β x) (hb : 1 / 2 ^ 126 < x → Bits24 x) (h2 : β ≤ 2 ^ 126) : Low β y := by
  by_cases hx : |x| ≤ 1 / 2 ^ 126
  · obtain ⟨a, b⟩ := abs_le.mp (h.below hx)
    exact ⟨a, b.trans (le_max_right _ _)⟩
  · have hx := not_le.mp hx
    have x0 : 1 / 2 ^ 126 < x := by
      rcases le_total 0 x with h | h
      · rwa [abs_of_nonneg h] at hx
      · rw [abs_of_nonpos h] at hx; linarith [h0.1]
    have x1 : 0 < x := lt_trans (by positivity) x0
    rw [h.exact (Or.inr ⟨hx.le, by rw [abs_of_pos x1]; exact (h0.2.trans (max_le h2 (by norm_num))).trans (by norm_num)⟩) (hb x0)]
    exact h0

/-- rounding to 16 bits -/
theorem Round16.low {β q y : ℚ} (h : Round16 q y) (h0 : Low β q) (h2 : β ≤ 2 ^ 126) : ∃ w, y = round8 w ∧ Low β w := by
  by_cases hx : |q| ≤ 1 / 2 ^ 126
  · obtain ⟨a, z, e, hz, hy⟩ := h.below hx
    obtain ⟨a, b⟩ := abs_le.mp a
    exact ⟨y, by rw [hy, round8_exact (by simpa using hz)], a, b.trans (le_max_right _ _)⟩
  · have hx := not_le.mp hx
    have x0 : 1 / 2 ^ 126 < q := by
      rcases le_total 0 q with h | h
      · rwa [abs_of_nonneg h] at hx
      · rw [abs_of_nonpos h] at hx; linarith [h0.1]
    have x1 : 0 < q := lt_trans (by positivity) x0
    exact ⟨q, h.inside (Or.inr ⟨hx.le, by rw [abs_of_pos x1]; exact (h0.2.trans (max_le h2 (by norm_num))).trans (by norm_num)⟩), h0⟩

/-- a sum in which at most one term is not 0: this term, or what one operation makes of it -/
theorem Sum32.single {ts : List ℚ} {s : ℚ} (h : Sum32 (Lim Op32) ts s) : nz ts ≤ 1 → s = ts.sum ∨ Lim Op32 ts.sum s := by
  have none : ∀ {a : List ℚ} {x : ℚ}, nz a = 0 → (x = a.sum ∨ Lim Op32 a.sum x) → x = 0 ∧ a.sum = 0 := fun {a x} n h => by
    have z := (sizes_zero (nz_zero n)).1
    rw [z] at h
    exact ⟨h.elim id fun h => h.zero op32_rounds, z⟩
  induction h with
  | none => intro _; left; simp
  | one t => intro _; left; simp
  | prod o => intro _; right; simpa using o
  | @add a b x y _ _ iha ihb =>
    intro n
    rw [nz_split] at n
    rw [List.sum_append]
    rcases (by omega : nz a = 0 ∨ nz b = 0) with z | z
    · obtain ⟨h1, h2⟩ := none z (iha (by omega))
      rw [h1, h2, zero_add, zero_add]; exact ihb (by omega)
    · obtain ⟨h1, h2⟩ := none z (ihb (by omega))
      rw [h1, h2, add_zero, add_zero]; exact iha (by omega)
  | @radd a b x y z _ _ x0 y0 _ iha ihb =>
    intro n
    rw [nz_split] at n
    rcases (by omega : nz a = 0 ∨ nz b = 0) with z | z
    · exact absurd (none z (iha (by omega))).1 x0
    · exact absurd (none z (ihb (by omega))).1 y0
  | order p _ ih => intro n; rw [← p.sum_eq]; exact ih (by rwa [nz_perm p])

/-- the sum when this term is small -/
theorem Sum32.low {β : ℚ} {ts : List ℚ} {s : ℚ} (h : Sum32 (Lim Op32) ts s) (hn : nz ts ≤ 1) (h0 : -(1 / 2 ^ 126) ≤ ts.sum) (h1 : ts.sum * (1 + 1 / 2 ^ 23) ≤ β) (h2 : ts.sum ≤ 2 ^ 126) : Low β s := by
  have hs := h.single hn
  generalize ts.sum = x at *
  by_cases hx : |x| ≤ 1 / 2 ^ 126
  · have : |s| ≤ 1 / 2 ^ 126 := by
      rcases hs with e | o
      · rwa [e]
      · exact o.below hx
    obtain ⟨a, b⟩ := abs_le.mp this
    exact ⟨a, b.trans (le_max_right _ _)⟩
  · have hx := not_le.mp hx
    have x0 : 1 / 2 ^ 126 < x := by
      rcases le_total 0 x with h | h
      · rwa [abs_of_nonneg h] at hx
      · rw [abs_of_nonpos h] at hx; linarith
    have x1 : 0 < x := lt_trans (by positivity) x0
    have c : |s - x| ≤ x / 2 ^ 23 := by
      rcases hs with e | o
      · rw [e, sub_self, abs_zero]; positivity
      · have := (o.inside (Or.inr ⟨hx.le, by rw [abs_of_pos x1]; exact h2.trans (by norm_num)⟩)).close
        rwa [abs_of_pos x1] at this
    obtain ⟨a, b⟩ := abs_le.mp c
    refine ⟨?_, le_trans ?_ (le_max_left _ _)⟩
    · have p : (0 : ℚ) < 1 / 2 ^ 126 := by positivity
      have : x / 2 ^ 23 ≤ x := div_le_self x1.le (by norm_num)
      linarith
    · refine le_trans ?_ h1
      rw [mul_add, mul_one, mul_one_div]; linarith

end Chip
