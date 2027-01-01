/-
Chip.DivStep: the fifteen comparisons of one step of the division, for all values.

A step asks for `m = 1 … 15` whether `m * |b|` still fits into `D = (|a| without its lowest digits) - 16 * Q * |b|`, where `Q` stands for the digits so far.
The circuit adds up ten columns of `D - m * |b|` with offsets that keep each column positive and together are a multiple of `16 ^ 10`; bit 39 of the sum
is the sign.  This file proves what that bit is for every content of the registers, and that it is the sign whenever `D` is not negative.
-/
import Chip.DivParts

open scoped BigOperators

namespace Chip

/-! ### the columns -/

/-- what the digits so far, times |b|, take from column `k` -/
def prodN (u b q k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range 7, if i + 1 ≤ k ∧ k - 1 - i < 8 then dg q i * bd u b (k - 1 - i) % 16 else 0) +
  ∑ i ∈ Finset.range 7, if i + 2 ≤ k ∧ k - 2 - i < 8 then dg q i * bd u b (k - 2 - i) / 16 else 0

/-- what `m` times |b| takes from column `k` -/
def multN (u b m k : ℕ) : ℕ :=
  (if k < 8 then m * bd u b k % 16 else 0) + if 1 ≤ k ∧ k ≤ 8 then m * bd u b (k - 1) / 16 else 0

/-- the digit of the first operand and the offset -/
def posN (u a t k : ℕ) : ℕ := (if k < 8 then dg (topInv u a t) k else 0) + (if k = 0 then topOne u a t else 0) + cOff k

/-- column `k` of the comparison with `m * |b|` -/
def cmpN (u a b q t m k : ℕ) : ℕ := posN u a t k - (prodN u b q k + multN u b m k)

theorem bd_high (q u b i j : ℕ) : dg q i * bd u b j / 16 ≤ if j = 0 then 15 else 14 := by
  have := DivIn.dp_le q u b i j
  split_ifs at this ⊢ <;> omega

theorem mult_high {m : ℕ} (hm : m ≤ 15) (u b j : ℕ) : m * bd u b j / 16 ≤ if j = 0 then 15 else 14 := by
  have h := bd_le u b j
  split_ifs at h ⊢ with hj
  · have : m * bd u b j ≤ 15 * 16 := Nat.mul_le_mul hm h
    omega
  · have : m * bd u b j ≤ 15 * 15 := Nat.mul_le_mul hm h
    omega

/-- the largest values of the negative parts of the ten columns, and their offsets -/
theorem col_table : ∀ k, k < 10 →
    (∑ i ∈ Finset.range 7, if i + 1 ≤ k ∧ k - 1 - i < 8 then 15 else 0) +
      (∑ i ∈ Finset.range 7, if i + 2 ≤ k ∧ k - 2 - i < 8 then (if k - 2 - i = 0 then 15 else 14) else 0) +
      ((if k < 8 then 15 else 0) + if 1 ≤ k ∧ k ≤ 8 then (if k - 1 = 0 then 15 else 14) else 0) + cLo k ≤ cOff k ∧
    (if k < 8 then 15 else 0) + (if k = 0 then 1 else 0) + cOff k ≤ cHi k := by decide

/-- a column is never negative: its negative parts are smaller than its offset -/
theorem neg_le {m : ℕ} (hm : m ≤ 15) (u b q : ℕ) {k : ℕ} (hk : k < 10) : prodN u b q k + multN u b m k + cLo k ≤ cOff k := by
  refine le_trans ?_ (col_table k hk).1
  have h1 : (∑ i ∈ Finset.range 7, if i + 1 ≤ k ∧ k - 1 - i < 8 then dg q i * bd u b (k - 1 - i) % 16 else 0) ≤
      ∑ i ∈ Finset.range 7, if i + 1 ≤ k ∧ k - 1 - i < 8 then 15 else 0 := Finset.sum_le_sum fun i _ => by
    split_ifs
    · have := Nat.mod_lt (dg q i * bd u b (k - 1 - i)) (show 0 < 16 by norm_num); omega
    · exact le_rfl
  have h2 : (∑ i ∈ Finset.range 7, if i + 2 ≤ k ∧ k - 2 - i < 8 then dg q i * bd u b (k - 2 - i) / 16 else 0) ≤
      ∑ i ∈ Finset.range 7, if i + 2 ≤ k ∧ k - 2 - i < 8 then (if k - 2 - i = 0 then 15 else 14) else 0 := Finset.sum_le_sum fun i _ => by
    by_cases hc : i + 2 ≤ k ∧ k - 2 - i < 8
    · rw [ite_eq_left hc, ite_eq_left hc]; exact bd_high q u b i _
    · rw [ite_eq_right hc, ite_eq_right hc]
  have h3 : (if k < 8 then m * bd u b k % 16 else 0) ≤ if k < 8 then 15 else 0 := by
    split_ifs
    · have := Nat.mod_lt (m * bd u b k) (show 0 < 16 by norm_num); omega
    · exact le_rfl
  have h4 : (if 1 ≤ k ∧ k ≤ 8 then m * bd u b (k - 1) / 16 else 0) ≤ if 1 ≤ k ∧ k ≤ 8 then (if k - 1 = 0 then 15 else 14) else 0 := by
    by_cases hc : 1 ≤ k ∧ k ≤ 8
    · rw [ite_eq_left hc, ite_eq_left hc]; exact mult_high hm u b _
    · rw [ite_eq_right hc, ite_eq_right hc]
  unfold prodN multN; omega

theorem posN_le (u a t : ℕ) {k : ℕ} (hk : k < 10) : posN u a t k ≤ cHi k := by
  refine le_trans ?_ (col_table k hk).2
  have h1 := dg_lt (topInv u a t) k
  have h2 : topOne u a t ≤ 1 := by unfold topOne; split_ifs <;> omega
  unfold posN; split_ifs <;> omega

/-- every column lies in the range for which its gates are made -/
theorem cmpN_range {m : ℕ} (hm : m ≤ 15) (u a b q t : ℕ) {k : ℕ} (hk : k < 10) :
    cLo k ≤ cmpN u a b q t m k ∧ cmpN u a b q t m k ≤ cHi k ∧ cmpN u a b q t m k + (prodN u b q k + multN u b m k) = posN u a t k := by
  have h1 := neg_le hm u b q hk
  have h2 := posN_le u a t hk
  have h3 : cOff k ≤ posN u a t k := by unfold posN; omega
  unfold cmpN; omega

/-! ### the sum of the columns -/

/-- places that hold 0 can be left out -/
theorem num_ext {s : ℕ → ℕ} {m n : ℕ} (h : m ≤ n) (hz : ∀ k, m ≤ k → k < n → s k = 0) : num s n = num s m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [num_succ, ih fun k h1 h2 => hz k h1 (by omega), hz n hn (by omega)]; simp

theorem num_cOff : num cOff 10 = 13 * 2 ^ 40 := by simp [num, cOff, Finset.sum_range_succ]

theorem num_posN (u t : ℕ) {a : ℕ} (ha : a < 2 ^ 32) : num (posN u a t) 10 = topA u a t + 13 * 2 ^ 40 := by
  have e : num (posN u a t) 10 = num (fun k => if k < 8 then dg (topInv u a t) k else 0) 10 + num (fun k => if k = 0 then topOne u a t else 0) 10 +
      num cOff 10 := by rw [← num_add, ← num_add]; rfl
  have e1 : num (fun k => if k < 8 then dg (topInv u a t) k else 0) 10 = topInv u a t := by
    rw [num_ext (m := 8) (by norm_num) fun k h1 _ => ite_eq_right (by omega), num_congr fun k hk => ite_eq_left hk, num_dg (topInv_lt u t ha)]
  have e2 : num (fun k => if k = 0 then topOne u a t else 0) 10 = topOne u a t := by
    rw [num_ext (m := 1) (by norm_num) fun k h1 _ => ite_eq_right (by omega), num_succ, num_zero]; simp
  rw [e, e1, e2, num_cOff, topA_eq u t ha]

/-- the products of the digits so far: `16 * Q * |b|` -/
theorem num_prodN (u q : ℕ) {b : ℕ} (hb : b < 2 ^ 32) : num (prodN u b q) 16 = 16 * (q % 16 ^ 7 * mag (isNeg u b) b) := by
  have key := num_products (dg q) (bd u b) (p := 7) (q := 8) (c := 1) (n := 16) (by norm_num)
  have e7 : num (dg q) 7 = q % 16 ^ 7 := num_hex q 7
  rw [pow_one, num_bd u hb, e7] at key
  rw [← key]
  apply num_congr
  intro k _
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [show k - (1 + i) = k - 1 - i by omega]; exact if_congr (by omega) rfl rfl
  · rw [show k - (1 + i + 1) = k - 2 - i by omega]; exact if_congr (by omega) rfl rfl

/-- the multiple of |b| -/
theorem num_multN (u m : ℕ) {b : ℕ} (hb : b < 2 ^ 32) : num (multN u b m) 16 = m * mag (isNeg u b) b := by
  have key := num_products (fun _ => m) (bd u b) (p := 1) (q := 8) (c := 0) (n := 16) (by norm_num)
  have e1 : num (fun _ => m) 1 = m := by simp [num]
  rw [pow_zero, Nat.one_mul, num_bd u hb, e1] at key
  rw [← key]
  apply num_congr
  intro k _
  simp only [Finset.sum_range_one, Nat.zero_add, Nat.zero_le, true_and, Nat.sub_zero]
  unfold multN
  refine congrArg₂ (· + ·) rfl (if_congr (by omega) rfl rfl)

/-- the ten columns add up to `D - m * |b|`, modulo `2 ^ 40` -/
theorem num_cmpN {m : ℕ} (hm : m ≤ 15) (u q t : ℕ) {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (num (cmpN u a b q t m) 10 + 16 * (q % 16 ^ 7 * mag (isNeg u b) b) + m * mag (isNeg u b) b) % 2 ^ 40 = topA u a t % 2 ^ 40 := by
  have h1 : num (cmpN u a b q t m) 10 + (num (prodN u b q) 10 + num (multN u b m) 10) = topA u a t + 13 * 2 ^ 40 := by
    rw [← num_posN u t ha, ← num_add, ← num_add]
    exact num_congr fun k hk => (cmpN_range hm u a b q t hk).2.2
  have h2 := num_mod (s := prodN u b q) (m := 10) (n := 16) (by norm_num)
  have h3 := num_mod (s := multN u b m) (m := 10) (n := 16) (by norm_num)
  rw [num_prodN u q hb] at h2
  rw [num_multN u m hb] at h3
  generalize 16 * (q % 16 ^ 7 * mag (isNeg u b) b) = X at *
  generalize m * mag (isNeg u b) b = Y at *
  norm_num at h1 h2 h3 ⊢
  omega

namespace DivIn
variable {σ : Val} {u a b q t : ℕ}

/-! ### the values of the columns and their carries -/

theorem ev_base (h : DivIn σ u a b q t) {k : ℕ} (hk : k < 10) : ev σ (baseF k) + cOff k = ((posN u a t k : ℕ) : ℚ) - ((prodN u b q k : ℕ) : ℚ) := by
  unfold baseF posN prodN
  rw [ev_append, ev_append, ev_cat]
  have e1 : ev σ (bif Nat.blt k 8 then nib (d1 ahiId) k else []) = ((if k < 8 then dg (topInv u a t) k else 0 : ℕ) : ℚ) := by
    by_cases h8 : k < 8
    · rw [bltT h8, Bool.cond_true, ite_eq_left h8]; exact ev_hex h.ahi k (by omega)
    · rw [bltF h8, Bool.cond_false, ite_eq_right h8]; simp
  have e2 : ev σ (bif Nat.beq k 0 then dim caId else []) = ((if k = 0 then topOne u a t else 0 : ℕ) : ℚ) := by
    by_cases h0 : k = 0
    · rw [beqT h0, Bool.cond_true, ite_eq_left h0, ev_dim, h.ca]
    · rw [beqF h0, Bool.cond_false, ite_eq_right h0]; simp
  have e3 : ∀ i ∈ Finset.range 7, ev σ ((bif (Nat.ble (i + 1) k && Nat.blt (k - 1 - i) 8) then smul (-1) (dloF i (k - 1 - i)) else []) ++
      (bif (Nat.ble (i + 2) k && Nat.blt (k - 2 - i) 8) then smul (-1) (dim (dhiId i (k - 2 - i))) else [])) =
      -((if i + 1 ≤ k ∧ k - 1 - i < 8 then dg q i * bd u b (k - 1 - i) % 16 else 0 : ℕ) : ℚ) -
        ((if i + 2 ≤ k ∧ k - 2 - i < 8 then dg q i * bd u b (k - 2 - i) / 16 else 0 : ℕ) : ℚ) := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    have c1 : (Nat.ble (i + 1) k && Nat.blt (k - 1 - i) 8) = true ↔ i + 1 ≤ k ∧ k - 1 - i < 8 := by simp [Nat.ble_eq, Nat.blt_eq]
    have c2 : (Nat.ble (i + 2) k && Nat.blt (k - 2 - i) 8) = true ↔ i + 2 ≤ k ∧ k - 2 - i < 8 := by simp [Nat.ble_eq, Nat.blt_eq]
    rw [ev_append, cond_nil, cond_nil, if_congr c1 rfl rfl, if_congr c2 rfl rfl]
    by_cases g1 : i + 1 ≤ k ∧ k - 1 - i < 8 <;> by_cases g2 : i + 2 ≤ k ∧ k - 2 - i < 8
    · rw [ite_eq_left g1, ite_eq_left g2, ite_eq_left g1, ite_eq_left g2, ev_smul, ev_smul, h.dlo hi g1.2, ev_dim, h.dhi hi g2.2]; push_cast; ring
    · rw [ite_eq_left g1, ite_eq_right g2, ite_eq_left g1, ite_eq_right g2, ev_smul, h.dlo hi g1.2]; push_cast; ring
    · rw [ite_eq_right g1, ite_eq_left g2, ite_eq_right g1, ite_eq_left g2, ev_smul, ev_dim, h.dhi hi g2.2]; push_cast; ring
    · rw [ite_eq_right g1, ite_eq_right g2, ite_eq_right g1, ite_eq_right g2]; simp
  rw [e1, e2, Finset.sum_congr rfl e3, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  push_cast; ring

/-- a column of the comparison is the number `cmpN` -/
theorem ev_cmp (h : DivIn σ u a b q t) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hk : k < 10) :
    ev σ (cmpF m k) = ((cmpN u a b q t m k : ℕ) : ℚ) := by
  have hr := (cmpN_range h2 u a b q t hk).2.2
  have hb := h.ev_base hk
  unfold cmpF
  rw [ev_append, ev_append, ev_append, ev_cst σ h.one]
  have e1 : ev σ (bif Nat.blt k 8 then smul (-1) (lomF m k) else []) = -((if k < 8 then m * bd u b k % 16 else 0 : ℕ) : ℚ) := by
    by_cases h8 : k < 8
    · rw [bltT h8, Bool.cond_true, ite_eq_left h8, ev_smul, h.lom h1 h2 h8]; push_cast; ring
    · rw [bltF h8, Bool.cond_false, ite_eq_right h8]; simp
  have e2 : ev σ (bif (Nat.ble 1 k && Nat.ble k 8) then smul (-1) (himF m (k - 1)) else []) =
      -((if 1 ≤ k ∧ k ≤ 8 then m * bd u b (k - 1) / 16 else 0 : ℕ) : ℚ) := by
    by_cases hc : 1 ≤ k ∧ k ≤ 8
    · rw [bleT hc.1, bleT hc.2, Bool.and_true, Bool.cond_true, ite_eq_left hc, ev_smul, h.him h1 h2 (by omega)]; push_cast; ring
    · have : (Nat.ble 1 k && Nat.ble k 8) = false := by
        by_cases h3 : 1 ≤ k
        · rw [bleF (fun x => hc ⟨h3, x⟩), Bool.and_false]
        · rw [bleF h3, Bool.false_and]
      rw [this, Bool.cond_false, ite_eq_right hc]; simp
  have e3 : ((cmpN u a b q t m k : ℕ) : ℚ) + (((prodN u b q k : ℕ) : ℚ) + ((multN u b m k : ℕ) : ℚ)) = ((posN u a t k : ℕ) : ℚ) := by
    exact_mod_cast hr
  have e4 : ((multN u b m k : ℕ) : ℚ) = ((if k < 8 then m * bd u b k % 16 else 0 : ℕ) : ℚ) + ((if 1 ≤ k ∧ k ≤ 8 then m * bd u b (k - 1) / 16 else 0 : ℕ) : ℚ) := by
    unfold multN; push_cast; rfl
  rw [e1, e2, Int.cast_natCast]
  linarith

/-- the carry of a column -/
theorem cc (h : DivIn σ u a b q t) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hk : k < 10) : σ (ccId m k) = ((cmpN u a b q t m k / 16 : ℕ) : ℚ) := by
  have hr := cmpN_range h2 u a b q t hk
  have hn : Eqn σ ⟨ccId m k, split (cmpF m k) (cLo k) (cHi k), 0⟩ := by
    by_cases h0 : k = 0
    · subst h0
      have hx : (⟨ccId m 0, split (cmpF m 0) (cLo 0) (cHi 0), 0⟩ : Node) ∈
          catFrom (fun m => [⟨ccId m 0, split (cmpF m 0) (cLo 0) (cHi 0), 0⟩]) 1 15 :=
        (mem_catFrom _ _).mpr ⟨m - 1, by omega, by rw [show 1 + (m - 1) = m by omega]; exact List.mem_singleton.mpr rfl⟩
      exact h.e14 _ (by simp only [nodes14, List.mem_append, hx, true_or, or_true])
    · have hx : (⟨ccId m k, split (cmpF m k) (cLo k) (cHi k), 0⟩ : Node) ∈
          catFrom (fun m => catFrom (fun i => [⟨ccId m i, split (cmpF m i) (cLo i) (cHi i), 0⟩]) 1 9 ++ [⟨cpId m 0, tEq (cDig m 0) 15 0 15, 0⟩]) 1 15 := by
        refine (mem_catFrom _ _).mpr ⟨m - 1, by omega, List.mem_append.mpr (Or.inl ?_)⟩
        rw [show 1 + (m - 1) = m by omega]
        exact (mem_catFrom _ _).mpr ⟨k - 1, by omega, by rw [show 1 + (k - 1) = k by omega]; exact List.mem_singleton.mpr rfl⟩
      exact h.e16 _ (by simp only [nodes16, List.mem_append, hx, true_or, or_true])
  exact hn.val (evS_split σ h.one _ _ _ _ (h.ev_cmp h1 h2 hk) hr.1 hr.2.1)

theorem ev_dig (h : DivIn σ u a b q t) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hk : k < 10) :
    ev σ (cDig m k) = ((cmpN u a b q t m k % 16 : ℕ) : ℚ) := by
  unfold cDig
  rw [ev_append, ev_smul, ev_dim, h.cc h1 h2 hk, h.ev_cmp h1 h2 hk]
  have := Nat.div_add_mod (cmpN u a b q t m k) 16
  have e : ((cmpN u a b q t m k : ℕ) : ℚ) = 16 * ((cmpN u a b q t m k / 16 : ℕ) : ℚ) + ((cmpN u a b q t m k % 16 : ℕ) : ℚ) := by exact_mod_cast this.symm
  rw [e]; push_cast; ring

/-- the digit sum of a place above the lowest one -/
theorem ev_csum (h : DivIn σ u a b q t) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (h3 : 1 ≤ k) (hk : k < 10) :
    ev σ (cSum m k) = ((digSum (cmpN u a b q t m) k : ℕ) : ℚ) := by
  unfold cSum digSum
  rw [ev_append, ev_dim, h.ev_dig h1 h2 hk, h.cc h1 h2 (by omega), ite_eq_right (by omega)]; push_cast; ring

/-- its largest value is the one for which its gates are made -/
theorem csum_le (u a b q t : ℕ) {m k : ℕ} (h2 : m ≤ 15) (h3 : 1 ≤ k) (hk : k < 10) : digSum (cmpN u a b q t m) k ≤ cTop k := by
  have hr := (cmpN_range h2 u a b q t (k := k - 1) (by omega)).2.1
  unfold digSum cTop
  rw [ite_eq_right (by omega)]
  have := Nat.mod_lt (cmpN u a b q t m k) (show 0 < 16 by norm_num)
  have := Nat.div_le_div_right (c := 16) hr
  omega

theorem csum_le30 (u a b q t : ℕ) {m k : ℕ} (h2 : m ≤ 15) (hk : k < 10) : digSum (cmpN u a b q t m) k ≤ 30 := by
  refine digSum_le _ _ fun j hj => (cmpN_range h2 u a b q t (by omega)).2.1.trans ?_
  have : ∀ j, j < 10 → cHi j ≤ 255 := by decide
  exact this j (by omega)

/-! ### the look-ahead -/

theorem node18 (h : DivIn σ u a b q t) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) {x : Node}
    (hx : x ∈ catFrom (fun i => [⟨cgId m i, tGe (cSum m i) 16 0 (cTop i : ℕ), 0⟩, ⟨cpId m i, tEq (cSum m i) 15 0 (cTop i : ℕ), 0⟩]) 1 8 ++
      cat 2 (fun inc => [⟨cuId m inc, catFrom (fun θ =>
        let new := (θ + inc) % 16 / 8
        let old := (θ - 1 + inc) % 16 / 8
        bif Nat.beq new old then [] else tGe (cSum m 9) θ 0 (cTop 9 : ℕ) (bif Nat.beq new 1 then 1 else -1)) 1 (cTop 9), 0⟩])) : Eqn σ x := by
  have hy : x ∈ catFrom (fun m => catFrom (fun i => [⟨cgId m i, tGe (cSum m i) 16 0 (cTop i : ℕ), 0⟩, ⟨cpId m i, tEq (cSum m i) 15 0 (cTop i : ℕ), 0⟩]) 1 8 ++
      cat 2 (fun inc => [⟨cuId m inc, catFrom (fun θ =>
        let new := (θ + inc) % 16 / 8
        let old := (θ - 1 + inc) % 16 / 8
        bif Nat.beq new old then [] else tGe (cSum m 9) θ 0 (cTop 9 : ℕ) (bif Nat.beq new 1 then 1 else -1)) 1 (cTop 9), 0⟩])) 1 15 :=
    (mem_catFrom _ _).mpr ⟨m - 1, by omega, by rw [show 1 + (m - 1) = m by omega]; exact hx⟩
  refine h.e18 _ ?_
  unfold nodes18
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hy)))))

/-- the generate bit of place `k`; the lowest place has none, because its digit sum is at most 15 -/
theorem cg (h : DivIn σ u a b q t) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hk : k < 9) :
    ev σ (cgF m k) = B (16 ≤ digSum (cmpN u a b q t m) k) := by
  unfold cgF
  by_cases h0 : k = 0
  · rw [beqT h0, Bool.cond_true, ev_nil, B_false]
    have := Nat.mod_lt (cmpN u a b q t m k) (show 0 < 16 by norm_num)
    unfold digSum; rw [ite_eq_left h0]; omega
  · rw [beqF h0, Bool.cond_false, ev_dim]
    have hn := h.node18 h1 h2 (x := ⟨cgId m k, tGe (cSum m k) 16 0 (cTop k : ℕ), 0⟩) (List.mem_append.mpr (Or.inl ((mem_catFrom _ _).mpr
      ⟨k - 1, by omega, by rw [show 1 + (k - 1) = k by omega]; exact List.mem_cons_self⟩)))
    refine hn.val ?_
    rw [evS_tGe σ h.one _ 16 0 (cTop k : ℕ) 1 [] (by simp) ((digSum (cmpN u a b q t m) k : ℕ) : ℤ)
      (by rw [h.ev_csum h1 h2 (by omega) (by omega)]; push_cast; rfl) (by omega) (by exact_mod_cast csum_le u a b q t h2 (by omega) (by omega)) (by norm_num)]
    rw [Int.cast_one, one_mul]; congr 1; apply B_congr
    simp only [all_nil, and_true]; omega

/-- the propagate bit of place `k` -/
theorem cp (h : DivIn σ u a b q t) {m k : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hk : k < 9) :
    σ (cpId m k) = B (digSum (cmpN u a b q t m) k = 15) := by
  by_cases h0 : k = 0
  · subst h0
    have hx : (⟨cpId m 0, tEq (cDig m 0) 15 0 15, 0⟩ : Node) ∈
        catFrom (fun m => catFrom (fun i => [⟨ccId m i, split (cmpF m i) (cLo i) (cHi i), 0⟩]) 1 9 ++ [⟨cpId m 0, tEq (cDig m 0) 15 0 15, 0⟩]) 1 15 := by
      refine (mem_catFrom _ _).mpr ⟨m - 1, by omega, List.mem_append.mpr (Or.inr ?_)⟩
      rw [show 1 + (m - 1) = m by omega]; exact List.mem_singleton.mpr rfl
    have hn := h.e16 _ (show (⟨cpId m 0, tEq (cDig m 0) 15 0 15, 0⟩ : Node) ∈ nodes16 by
      simp only [nodes16, List.mem_append, hx, true_or, or_true])
    refine hn.val ?_
    have hlt := Nat.mod_lt (cmpN u a b q t m 0) (show 0 < 16 by norm_num)
    rw [evS_tEq σ h.one _ 15 0 15 1 [] (by simp) ((cmpN u a b q t m 0 % 16 : ℕ) : ℤ) (by rw [h.ev_dig h1 h2 (by norm_num)]; push_cast; rfl)
      (by omega) (by omega)]
    rw [Int.cast_one, one_mul]; congr 1; apply B_congr
    unfold digSum; rw [ite_eq_left rfl, Nat.add_zero]
    simp only [all_nil, and_true]; omega
  · have hn := h.node18 h1 h2 (x := ⟨cpId m k, tEq (cSum m k) 15 0 (cTop k : ℕ), 0⟩) (List.mem_append.mpr (Or.inl ((mem_catFrom _ _).mpr
      ⟨k - 1, by omega, by rw [show 1 + (k - 1) = k by omega]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩)))
    refine hn.val ?_
    rw [evS_tEq σ h.one _ 15 0 (cTop k : ℕ) 1 [] (by simp) ((digSum (cmpN u a b q t m) k : ℕ) : ℤ)
      (by rw [h.ev_csum h1 h2 (by omega) (by omega)]; push_cast; rfl) (by omega) (by exact_mod_cast csum_le u a b q t h2 (by omega) (by omega))]
    rw [Int.cast_one, one_mul]; congr 1; apply B_congr
    simp only [all_nil, and_true]; omega

/-- the top bit of the highest place, without and with a carry -/
theorem cu (h : DivIn σ u a b q t) {m inc : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hi : inc < 2) :
    σ (cuId m inc) = B (8 ≤ (digSum (cmpN u a b q t m) 9 + inc) % 16) := by
  have hn := h.node18 h1 h2 (x := ⟨cuId m inc, catFrom (fun θ =>
        let new := (θ + inc) % 16 / 8
        let old := (θ - 1 + inc) % 16 / 8
        bif Nat.beq new old then [] else tGe (cSum m 9) θ 0 (cTop 9 : ℕ) (bif Nat.beq new 1 then 1 else -1)) 1 (cTop 9), 0⟩)
    (List.mem_append.mpr (Or.inr ((mem_cat _).mpr ⟨inc, hi, List.mem_singleton.mpr rfl⟩)))
  refine hn.val ?_
  set s := digSum (cmpN u a b q t m) 9 with hs
  have hle : s ≤ cTop 9 := csum_le u a b q t h2 (by norm_num) (by norm_num)
  have small : ∀ x : ℕ, x % 16 / 8 = 0 ∨ x % 16 / 8 = 1 := fun x => by omega
  have term : ∀ i ∈ Finset.range (cTop 9), evS σ (let new := (1 + i + inc) % 16 / 8
        let old := (1 + i - 1 + inc) % 16 / 8
        bif Nat.beq new old then [] else tGe (cSum m 9) ((1 + i : ℕ) : ℤ) 0 (cTop 9 : ℕ) (bif Nat.beq new 1 then 1 else -1)) =
      2 * ((((i + 1 + inc) % 16 / 8 : ℕ) : ℚ) - (((i + inc) % 16 / 8 : ℕ) : ℚ)) * B (i + 1 ≤ s) := by
    intro i _
    rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega]
    have gate : ∀ c : ℤ, evS σ (tGe (cSum m 9) ((i + 1 : ℕ) : ℤ) 0 (cTop 9 : ℕ) c) = 2 * (c * B (i + 1 ≤ s)) := by
      intro c
      rw [evS_tGe σ h.one _ _ 0 (cTop 9 : ℕ) c [] (by simp) (s : ℤ) (by rw [h.ev_csum h1 h2 (by norm_num) (by norm_num)]; push_cast; rfl) (by omega)
        (by exact_mod_cast hle) (by omega)]
      congr 2; apply B_congr; simp only [all_nil, and_true]; omega
    simp only
    rcases small (i + 1 + inc) with p | p <;> rcases small (i + inc) with r | r <;> rw [p, r]
    · simp
    · simp only [show Nat.beq 0 1 = false from rfl, Bool.cond_false]; rw [gate]; push_cast; ring
    · simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_false, Bool.cond_true]; rw [gate]; push_cast; ring
    · simp
  have h0 : (0 + inc) % 16 / 8 = 0 := by omega
  have tel := sum_steps (fun x => (((x + inc) % 16 / 8 : ℕ) : ℚ)) hle
  have term' : ∀ i ∈ Finset.range (cTop 9), 2 * ((((i + 1 + inc) % 16 / 8 : ℕ) : ℚ) - (((i + inc) % 16 / 8 : ℕ) : ℚ)) * B (i + 1 ≤ s) =
      2 * (((((i + 1 + inc) % 16 / 8 : ℕ) : ℚ) - (((i + inc) % 16 / 8 : ℕ) : ℚ)) * B (i + 1 ≤ s)) := fun i _ => by ring
  rw [evS_catFrom, Finset.sum_congr rfl term, Finset.sum_congr rfl term', ← Finset.mul_sum, tel, h0]
  congr 1
  rcases small (s + inc) with p | p <;> rw [p]
  · rw [B_false (by omega)]; simp
  · rw [B_true (by omega)]; simp

/-- the sign of the comparison: bit 39 of the sum of the ten columns -/
theorem neg_bit (h : DivIn σ u a b q t) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) :
    σ (negId m) = B ((num (cmpN u a b q t m) 10).testBit 39 = true) := by
  have h0 := h.one
  set s := digSum (cmpN u a b q t m) with hs
  have le30 : ∀ k, k < 10 → s k ≤ 30 := fun k hk => csum_le30 u a b q t h2 hk
  have hg : ∀ k, k < 9 → ev σ (cgF m k) = B (16 ≤ s k) := fun k hk => h.cg h1 h2 hk
  have hp : ∀ k, k < 9 → ev σ (d1 (cpId m) k) = B (s k = 15) := fun k hk => by unfold d1; rw [ev_dim]; exact h.cp h1 h2 hk
  have h31 : ∀ k, k < 9 → s k ≤ 31 := fun k hk => (le30 k (by omega)).trans (by norm_num)
  have h30 : ∀ k, 0 < k → k < 9 → s k ≤ 30 := fun k _ hk => le30 k (by omega)
  have chain := carry_sum (g := cgF m) (p := d1 (cpId m)) hg hp h31 h30 9 le_rfl
  have src : ∀ j, j < 9 → ∀ f ∈ carrySrc (cgF m) (d1 (cpId m)) 9 j, Lit (ev σ f) := fun j hj =>
    lit_carrySrc (fun k hk => by rw [hg k hk]; exact Lit.b _) (fun k hk => by rw [hp k hk]; exact Lit.b _) le_rfl hj
  have c0 : ev σ (dim (cuId m 0)) = B (8 ≤ (s 9 + 0) % 16) := by rw [ev_dim]; exact h.cu h1 h2 (by norm_num)
  have c1 : ev σ (dim (cuId m 1)) = B (8 ≤ (s 9 + 1) % 16) := by rw [ev_dim]; exact h.cu h1 h2 (by norm_num)
  have hx : (⟨negId m, negU m, 0⟩ : Node) ∈ catFrom (fun m => [⟨negId m, negU m, 0⟩]) 1 15 :=
    (mem_catFrom _ _).mpr ⟨m - 1, by omega, by rw [show 1 + (m - 1) = m by omega]; exact List.mem_singleton.mpr rfl⟩
  have hn := h.e20 _ (show (⟨negId m, negU m, 0⟩ : Node) ∈ nodes20 by simp only [nodes20, List.mem_append, hx, true_or])
  refine hn.val ?_
  have term : ∀ j ∈ Finset.range 9, evS σ (let src := cgF m j :: row (d1 (cpId m)) (j + 1) (8 - j)
      tAnd (src ++ [dim (cuId m 1)]) ++ tAnd (src ++ [dim (cuId m 0)]) (-1)) =
      B (All σ (carrySrc (cgF m) (d1 (cpId m)) 9 j)) * (2 * (B (8 ≤ (s 9 + 1) % 16) - B (8 ≤ (s 9 + 0) % 16))) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have e : cgF m j :: row (d1 (cpId m)) (j + 1) (8 - j) = carrySrc (cgF m) (d1 (cpId m)) 9 j := by
      unfold carrySrc; rw [show 9 - (j + 1) = 8 - j by omega]
    simp only [e]
    rw [evS_append, evS_and1 h0, evS_and h0, B_all_append, B_all_append, B_all_single c0, B_all_single c1]
    · push_cast; ring
    · intro f hf; rcases List.mem_append.mp hf with hf | hf
      · exact src j hj f hf
      · rw [List.mem_singleton.mp hf, c0]; exact Lit.b _
    · intro f hf; rcases List.mem_append.mp hf with hf | hf
      · exact src j hj f hf
      · rw [List.mem_singleton.mp hf, c1]; exact Lit.b _
  unfold negU
  rw [evS_append, evS_and1 h0 (by simp only [List.mem_singleton, forall_eq]; rw [c0]; exact Lit.b _), B_all_single c0, evS_cat,
    Finset.sum_congr rfl term, ← Finset.sum_mul, chain]
  -- the carry, and the place with it
  have hlt := num_lt h31 h30 9 le_rfl
  have hd := num_digit s (k := 9) (n := 10) (by norm_num)
  have ht := testBit_digit (num s 10) 9 (b := 3) (by norm_num)
  have hm := num_digSum_mod (cmpN u a b q t m) 10
  rw [show (16 : ℕ) ^ 10 = 2 ^ 40 by norm_num] at hm
  rw [show 4 * 9 + 3 = 39 by norm_num, hd] at ht
  have top : ∀ x, x < 16 → (x.testBit 3 = true ↔ 8 ≤ x) := by decide
  have e39 : (num (cmpN u a b q t m) 10).testBit 39 = true ↔ 8 ≤ (num s 9 / 16 ^ 9 + s 9) % 16 := by
    rw [← testBit_of_mod hm (by norm_num), ht]; exact top _ (Nat.mod_lt _ (by norm_num))
  rw [B_congr e39]
  by_cases hC : 16 ^ 9 ≤ num s 9
  · have e1 : num s 9 / 16 ^ 9 = 1 := by norm_num at hC hlt ⊢; omega
    rw [B_true hC, e1, Nat.add_comm 1]; ring
  · have e1 : num s 9 / 16 ^ 9 = 0 := by norm_num at hC ⊢; omega
    rw [B_false hC, e1, Nat.zero_add, Nat.add_zero]; ring

/-- The comparison is right whenever `D` is not negative: `negId m` is 1 exactly when `D < m * |b|`. -/
theorem neg_right (h : DivIn σ u a b q t) {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hD : 16 * (q % 16 ^ 7 * mag (isNeg u b) b) ≤ topA u a t) :
    σ (negId m) = B (topA u a t - 16 * (q % 16 ^ 7 * mag (isNeg u b) b) < m * mag (isNeg u b) b) := by
  rw [h.neg_bit h1 h2]
  apply B_congr
  have key := num_cmpN h2 u q t h.a_lt h.b_lt
  have hA : topA u a t < 2 ^ 32 := by
    unfold topA; split_ifs
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (mag_lt u h.a_lt)
    · norm_num
  have hM : m * mag (isNeg u b) b ≤ 15 * 2 ^ 32 := Nat.mul_le_mul h2 (mag_le _ h.b_lt)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  generalize 16 * (q % 16 ^ 7 * mag (isNeg u b) b) = X at *
  generalize m * mag (isNeg u b) b = Y at *
  norm_num at key hA hM ⊢
  omega

end DivIn

end Chip
