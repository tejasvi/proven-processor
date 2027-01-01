/-
Chip.Clean: what every single entry of the attention states is.  The sums of columns decide what is read in exact arithmetic; the machine rounds every column by itself, so it also matters that
every entry is 0, 128 or the constant.
-/
import Chip.HeadsQuo
import Chip.HeadsReg
import Chip.HeadsRam
import Chip.HeadsText

open scoped BigOperators

namespace Chip

theorem clean_bitRow {S : St} (h : ∀ r, r < 128 → (∀ c, S r c = 0) ∨ ∃ n a, ∀ c, S r c = bitRow n a c) : Clean S := by
  intro r hr
  rcases h r hr with h | ⟨n, a, h⟩
  · exact Or.inl h
  · right
    refine ⟨by rw [h, bitRow_const (by norm_num)], by rw [h, bitRow_const (by norm_num)], fun c hc => ?_⟩
    rw [h]
    by_cases h2 : c < 2 + n
    · rw [bitRow_bit (by omega) h2]
      by_cases hb : a.testBit (c - 2) = true
      · right; rw [B_true hb]; norm_num
      · left; rw [B_false hb]; norm_num
    · left; exact bitRow_out (by omega) h2

theorem clean_regRow {S : St} {reg : ℕ → M.Word} (h : ∀ r, r < 128 → (∀ c, S r c = 0) ∨ ∃ w : M.Word, ∀ c, S r c = regRow w c) : Clean S := by
  intro r hr
  rcases h r hr with h | ⟨w, h⟩
  · exact Or.inl h
  · right
    refine ⟨by rw [h]; simp [regRow, rowOf], by rw [h]; simp [regRow, rowOf], fun c hc => ?_⟩
    rw [h]
    unfold regRow rowOf
    rw [ite_eq_right (by omega)]
    beta_reduce
    split
    · left; rfl
    · rename_i p _
      split_ifs
      · by_cases hb : w.toNat.testBit p.1 = true
        · right; rw [B_true hb]; norm_num
        · left; rw [B_false hb]; norm_num
      · left; rfl

/-- The written row: its two constants, and channels that are whole multiples of 128, at most 128. -/
theorem clean_step {σ : Vals} {n : ℕ} {ks : List Ch} {v : VH} {S : St} (hS : Clean S) (ha : ev (σ n) v.a = 0) {m : ℕ} {ch : ℕ → Ch} (hv : v.v = refCh (cst 1) ++ tab m ch)
    (hc : ∀ i, i < m → (ch i).i = 2 + i) (h0 : σ n 0 = 1) (hb : 0 < ev (σ n) v.b → ∀ i, i < m → ∃ z : ℤ, chv σ n (ch i) = 128 * z ∧ z ≤ 1) : Clean (stepSt σ n ks v S) := by
  intro r hr
  by_cases h : r ∈ rowsOn σ n ks ∧ 0 < ev (σ n) v.b
  · right
    have e : ∀ c, stepSt σ n ks v S r c = newRow σ n v.v c := fun c => by unfold stepSt; rw [ite_eq_left h]
    simp only [e, hv]
    refine ⟨?_, ?_, fun c h2 => ?_⟩
    · rw [newRow_ref (cst 1) ch hc, ite_eq_left (by norm_num), ev_smul, ev_cst _ h0]; norm_num
    · rw [newRow_ref (cst 1) ch hc, ite_eq_left (by norm_num), ev_smul, ev_cst _ h0]; norm_num
    · rw [newRow_ref (cst 1) ch hc, ite_eq_right (by omega)]
      by_cases hm : c < 2 + m
      · rw [ite_eq_left hm]
        obtain ⟨z, h3, h4⟩ := hb h.2 (c - 2) (by omega)
        rw [h3]
        rcases (by omega : z = 1 ∨ z ≤ 0) with rfl | hz
        · right; norm_num
        · left
          have : (z : ℚ) ≤ 0 := by exact_mod_cast hz
          exact max_eq_right (by linarith)
      · rw [ite_eq_right hm]; left; rfl
  · have e : ∀ c, stepSt σ n ks v S r c = S r c := fun c => by unfold stepSt; rw [ite_eq_right h, ha, fade_zero, one_mul]
    simp only [e]; exact hS r hr

end Chip
