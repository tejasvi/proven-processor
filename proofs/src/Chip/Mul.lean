/-
Chip.Mul: the multiplier, up to its column sums, for all values.

The product of two 32-bit numbers is made from the 64 products of their digits (base 16).  Each product is at most 225 and is split into two
digits; column `k` adds the digits that belong to `16 ^ k`, and every column stays below 256.
The first factor is the first operand, or the quotient register when the operation belongs to the division group.
-/
import Chip.Sem

open scoped BigOperators

namespace Chip

/-- digit `i` (base 16) of a number -/
def dg (a i : ℕ) : ℕ := a / 16 ^ i % 16

theorem dg_lt (a i : ℕ) : dg a i < 16 := Nat.mod_lt _ (by norm_num)

/-- the product of digit `i` of `x` and digit `j` of `b` -/
def pr (x b i j : ℕ) : ℕ := dg x i * dg b j

theorem pr_le (x b i j : ℕ) : pr x b i j ≤ 225 := by
  have := dg_lt x i; have := dg_lt b j
  unfold pr
  calc dg x i * dg b j ≤ 15 * 15 := Nat.mul_le_mul (by omega) (by omega)
    _ = 225 := by norm_num

/-- `∑ v, v * [y = v]` over `1 … 15` is `y` -/
theorem sum_pick15 (y : ℕ) (hy : y < 16) : ∑ t ∈ Finset.range 15, (((1 + t : ℕ) : ℚ) * B (y = 1 + t)) = y := by
  interval_cases y <;> simp [Finset.sum_range_succ, B] <;> norm_num

/-- counting the thresholds that a number reaches gives the number -/
theorem sum_count (n m : ℕ) (hm : m ≤ n) : ∑ t ∈ Finset.range n, B (1 + t ≤ m) = (m : ℚ) := by
  induction n, hm using Nat.le_induction with
  | base => rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ)) fun i hi => B_true (by have := Finset.mem_range.mp hi; omega)]; simp
  | succ n hn ih => rw [Finset.sum_range_succ, ih, B_false (by omega)]; ring

/-- the inputs of the multiplier: the two operands, the quotient register, and whether the operation belongs to the division group -/
structure MulIn (σ : Val) (a b q : ℕ) (dv : Prop) [Decidable dv] : Prop where
  one : σ 0 = 1
  a : Bits σ A 32 a
  b : Bits σ Bf 32 b
  q : Bits σ quo 32 q
  d : ev σ divc = B dv

variable {σ : Val} {a b q : ℕ} {dv : Prop} [Decidable dv]

theorem MulIn.evP (h : MulIn σ a b q dv) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    evS σ (mulP i j) = 2 * ((pr (if dv then q else a) b i j : ℕ) : ℚ) := by
  unfold mulP
  rw [evS_catFrom]
  have hb : ev σ (nib Bf j) = ((dg b j : ℕ) : ℚ) := ev_nib h.b j (by omega)
  have la : ∀ v, ∀ f ∈ litsOf (four A (4 * i)) v, Lit (ev σ f) := fun v => lit_litsOf σ h.one _ (by
    intro f hf; obtain ⟨t, ht, rfl⟩ := (mem_row _ _).mp hf; exact h.a.bool (by omega)) v
  have lq : ∀ v, ∀ f ∈ litsOf (four quo (4 * i)) v, Lit (ev σ f) := fun v => lit_litsOf σ h.one _ (by
    intro f hf; obtain ⟨t, ht, rfl⟩ := (mem_row _ _).mp hf; exact h.q.bool (by omega)) v
  have term : ∀ t ∈ Finset.range 15, evS σ (tAnd (litsOf (four A (4 * i)) (1 + t) ++ [neg divc]) ((1 + t : ℕ) : ℤ) (nib Bf j) ++
      tAnd (litsOf (four quo (4 * i)) (1 + t) ++ [divc]) ((1 + t : ℕ) : ℤ) (nib Bf j)) =
      2 * ((dg b j : ℚ) * (((1 + t : ℕ) : ℚ) * B (dg (if dv then q else a) i = 1 + t))) := by
    intro t ht
    have ht' : 1 + t < 2 ^ 4 := by have := Finset.mem_range.mp ht; norm_num; omega
    have ea : All σ (litsOf (four A (4 * i)) (1 + t)) ↔ dg a i = 1 + t := by
      have := all_litsOf σ h.one A a 4 (4 * i) (1 + t) ht' fun s hs => h.a _ (by omega)
      rw [four, this, dg, show (2 : ℕ) ^ (4 * i) = 16 ^ i by rw [pow_mul]; norm_num]; norm_num
    have eq : All σ (litsOf (four quo (4 * i)) (1 + t)) ↔ dg q i = 1 + t := by
      have := all_litsOf σ h.one quo q 4 (4 * i) (1 + t) ht' fun s hs => h.q _ (by omega)
      rw [four, this, dg, show (2 : ℕ) ^ (4 * i) = 16 ^ i by rw [pow_mul]; norm_num]; norm_num
    rw [evS_append, evS_tAnd σ h.one, evS_tAnd σ h.one, hb]
    · by_cases hd : dv
      · have e1 : ev σ divc = 1 := by rw [h.d, B_true hd]
        rw [B_false (p := All σ (litsOf (four A (4 * i)) (1 + t) ++ [neg divc]))
          (not_all_of σ (f := neg divc) (by simp) (by rw [ev_neg σ h.one, e1]; norm_num))]
        have : All σ (litsOf (four quo (4 * i)) (1 + t) ++ [divc]) ↔ dg (if dv then q else a) i = 1 + t := by
          rw [all_append, eq, all_cons, e1, ite_eq_left hd]; simp [all_nil]
        rw [B_congr this]; push_cast; ring
      · have e1 : ev σ divc = 0 := by rw [h.d, B_false hd]
        rw [B_false (p := All σ (litsOf (four quo (4 * i)) (1 + t) ++ [divc]))
          (not_all_of σ (f := divc) (by simp) (by rw [e1]; norm_num))]
        have : All σ (litsOf (four A (4 * i)) (1 + t) ++ [neg divc]) ↔ dg (if dv then q else a) i = 1 + t := by
          rw [all_append, ea, all_cons, ev_neg σ h.one, e1, ite_eq_right hd]; simp [all_nil]
        rw [B_congr this]; push_cast; ring
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact lq _ f hf
      · rw [List.mem_singleton.mp hf, h.d]; exact Lit.b _
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact la _ f hf
      · rw [List.mem_singleton.mp hf, ev_neg σ h.one, h.d]; exact Lit.compl
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum, ← Finset.mul_sum, sum_pick15 _ (dg_lt _ _), pr]
  push_cast; ring

/-- the 64 products of digits -/
theorem MulIn.mp (h : MulIn σ a b q dv) (E : Eqns σ nodes10) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    σ (mpId i j) = ((pr (if dv then q else a) b i j : ℕ) : ℚ) := by
  have hm : (⟨mpId i j, mulP i j, 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10
    simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))))
    rw [mem_cat]; exact ⟨8 * i + j, by omega, by
      rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]; simp⟩
  have := E _ hm
  unfold Eqn at this
  rw [show σ (mpId i j) = _ from this, h.evP i j hi hj]; norm_num

/-- the high digits of the 64 products -/
theorem MulIn.mhi (h : MulIn σ a b q dv) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    σ (mhiId i j) = ((pr (if dv then q else a) b i j / 16 : ℕ) : ℚ) := by
  have hm : (⟨mhiId i j, catFrom (fun t => tGe (dim (mpId i j)) (16 * t : ℕ) 0 225) 1 14, 0⟩ : Node) ∈ nodes12 := by
    unfold nodes12
    simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))))
    rw [mem_cat]; exact ⟨8 * i + j, by omega, by
      rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]; simp⟩
  have := F _ hm
  unfold Eqn at this
  set p := pr (if dv then q else a) b i j with hp
  have hle : p ≤ 225 := pr_le _ _ _ _
  rw [show σ (mhiId i j) = _ from this, evS_catFrom]
  have term : ∀ t ∈ Finset.range 14, evS σ (tGe (dim (mpId i j)) ((16 * (1 + t) : ℕ) : ℤ) 0 225) = 2 * B (1 + t ≤ p / 16) := by
    intro t _
    rw [evS_tGe σ h.one _ _ 0 225 1 [] (by simp) (p : ℤ) (by rw [ev_dim, h.mp E i j hi hj]; push_cast; rfl) (by omega) (by exact_mod_cast hle) (by omega)]
    simp only [Int.cast_one, one_mul]
    congr 1; apply B_congr
    constructor
    · rintro ⟨x, _⟩; omega
    · intro x; exact ⟨by omega, all_nil σ⟩
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum]
  have hq : p / 16 ≤ 14 := by omega
  rw [sum_count 14 (p / 16) hq]; norm_num

/-! ### columns -/

/-- the sum of the digits of the products that belong to `16 ^ k` -/
def colN (x b k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range 8, if i ≤ k ∧ k - i < 8 then pr x b i (k - i) % 16 else 0) +
  ∑ i ∈ Finset.range 8, if i + 1 ≤ k ∧ k - 1 - i < 8 then pr x b i (k - 1 - i) / 16 else 0

theorem cond_nil (c : Bool) (f : Form) : ev σ (bif c then f else []) = if c = true then ev σ f else 0 := by cases c <;> simp

theorem MulIn.ev_colS (h : MulIn σ a b q dv) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (k : ℕ) :
    ev σ (colS k) = ((colN (if dv then q else a) b k : ℕ) : ℚ) := by
  unfold colS colN
  rw [ev_append, ev_cat, ev_cat]
  push_cast
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [cond_nil]
    by_cases hc : i ≤ k ∧ k - i < 8
    · rw [ite_eq_left (by simpa [Nat.ble_eq, Nat.blt_eq] using hc), ite_eq_left hc]
      unfold loF
      rw [ev_append, ev_smul, ev_dim, ev_dim, h.mp E i _ hi' hc.2, h.mhi E F i _ hi' hc.2]
      have := Nat.div_add_mod (pr (if dv then q else a) b i (k - i)) 16
      have e : ((pr (if dv then q else a) b i (k - i) : ℕ) : ℚ) =
          16 * ((pr (if dv then q else a) b i (k - i) / 16 : ℕ) : ℚ) + ((pr (if dv then q else a) b i (k - i) % 16 : ℕ) : ℚ) := by
        exact_mod_cast this.symm
      rw [e]; push_cast; ring
    · rw [ite_eq_right (by simpa [Nat.ble_eq, Nat.blt_eq] using hc), ite_eq_right hc]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [cond_nil]
    by_cases hc : i + 1 ≤ k ∧ k - 1 - i < 8
    · rw [ite_eq_left (by simpa [Nat.ble_eq, Nat.blt_eq] using hc), ite_eq_left hc, ev_dim, h.mhi E F i _ hi' hc.2]
    · rw [ite_eq_right (by simpa [Nat.ble_eq, Nat.blt_eq] using hc), ite_eq_right hc]

theorem lo_le (x b i j : ℕ) : pr x b i j % 16 ≤ 15 := by have := Nat.mod_lt (pr x b i j) (show 0 < 16 by norm_num); omega
theorem hi_le (x b i j : ℕ) : pr x b i j / 16 ≤ 14 := by have := pr_le x b i j; omega

/-- a low column is at most `colMax k` -/
theorem colN_low (x b k : ℕ) (hk : k < 8) : colN x b k ≤ colMax k := by
  have l := lo_le x b
  have h := hi_le x b
  unfold colN colMax
  interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num <;>
    linarith [l 0 0, l 0 1, l 0 2, l 0 3, l 0 4, l 0 5, l 0 6, l 0 7, l 1 0, l 1 1, l 1 2, l 1 3, l 1 4, l 1 5, l 1 6, l 2 0, l 2 1, l 2 2, l 2 3,
      l 2 4, l 2 5, l 3 0, l 3 1, l 3 2, l 3 3, l 3 4, l 4 0, l 4 1, l 4 2, l 4 3, l 5 0, l 5 1, l 5 2, l 6 0, l 6 1, l 7 0,
      h 0 0, h 0 1, h 0 2, h 0 3, h 0 4, h 0 5, h 0 6, h 1 0, h 1 1, h 1 2, h 1 3, h 1 4, h 1 5, h 2 0, h 2 1, h 2 2, h 2 3, h 2 4,
      h 3 0, h 3 1, h 3 2, h 3 3, h 4 0, h 4 1, h 4 2, h 5 0, h 5 1, h 6 0]

/-- a high column is at most 217 -/
theorem colN_high (x b k : ℕ) (hk : 8 ≤ k) (hk' : k < 16) : colN x b k ≤ 217 := by
  have l := lo_le x b
  have h := hi_le x b
  unfold colN
  have t1 : ∑ i ∈ Finset.range 8, (if i ≤ k ∧ k - i < 8 then pr x b i (k - i) % 16 else 0) ≤ 15 * (15 - k) := by
    interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num <;>
      linarith [l 1 7, l 2 6, l 3 5, l 4 4, l 5 3, l 6 2, l 7 1, l 2 7, l 3 6, l 4 5, l 5 4, l 6 3, l 7 2, l 3 7, l 4 6, l 5 5, l 6 4, l 7 3,
        l 4 7, l 5 6, l 6 5, l 7 4, l 5 7, l 6 6, l 7 5, l 6 7, l 7 6, l 7 7]
  have t2 : ∑ i ∈ Finset.range 8, (if i + 1 ≤ k ∧ k - 1 - i < 8 then pr x b i (k - 1 - i) / 16 else 0) ≤ 14 * (16 - k) := by
    interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero] <;> norm_num <;>
      linarith [h 0 7, h 1 6, h 2 5, h 3 4, h 4 3, h 5 2, h 6 1, h 7 0, h 1 7, h 2 6, h 3 5, h 4 4, h 5 3, h 6 2, h 7 1, h 2 7, h 3 6, h 4 5, h 5 4,
        h 6 3, h 7 2, h 3 7, h 4 6, h 5 5, h 6 4, h 7 3, h 4 7, h 5 6, h 6 5, h 7 4, h 5 7, h 6 6, h 7 5, h 6 7, h 7 6, h 7 7]
  omega

end Chip
