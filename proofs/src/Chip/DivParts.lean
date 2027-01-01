/-
Chip.DivParts: the numbers that one step of the division works with, for all values.

A step computes one digit (base 16) of |Q| = |a| / |b|, from the highest digit on.  The quotient register holds the digits so far.  Digit `t` needs
the size of `a` without its lowest `7 - t` digits, the digits of |b|, their products with the digits so far, and the high digits of the multiples
of |b|.
-/
import Chip.DigitSums
import Chip.Signs

open scoped BigOperators

namespace Chip

/-! ### small facts -/

theorem bltT {m n : ℕ} (h : m < n) : Nat.blt m n = true := by rw [Nat.blt_eq]; exact h
theorem bltF {m n : ℕ} (h : ¬m < n) : Nat.blt m n = false := by
  cases hb : Nat.blt m n
  · rfl
  · rw [Nat.blt_eq] at hb; exact absurd hb h
theorem bleT {m n : ℕ} (h : m ≤ n) : Nat.ble m n = true := by rw [Nat.ble_eq]; exact h
theorem bleF {m n : ℕ} (h : ¬m ≤ n) : Nat.ble m n = false := by
  cases hb : Nat.ble m n
  · rfl
  · rw [Nat.ble_eq] at hb; exact absurd hb h
theorem beqT {m n : ℕ} (h : m = n) : Nat.beq m n = true := by subst h; exact Nat.beq_refl m
theorem beqF {m n : ℕ} (h : m ≠ n) : Nat.beq m n = false := by
  cases hb : Nat.beq m n
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- in a sum over marks only the marked place counts -/
theorem sum_mark {t : ℕ} (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ∑ k ∈ Finset.range n, B (k = t ∧ P k) = B (t < n ∧ P t) := by
  by_cases h : t < n
  · rw [Finset.sum_eq_single t]
    · apply B_congr; simp [h]
    · intro k _ hk; exact B_false fun x => hk x.1
    · intro x; exact absurd (Finset.mem_range.mpr h) x
  · rw [Finset.sum_eq_zero]
    · exact (B_false fun x => h x.1).symm
    · intro k hk; have := Finset.mem_range.mp hk; exact B_false fun x => h (by omega)

/-- the changes of a function up to `y` add up to its value at `y` -/
theorem sum_steps (f : ℕ → ℚ) {n y : ℕ} (h : y ≤ n) : ∑ i ∈ Finset.range n, (f (i + 1) - f i) * B (i + 1 ≤ y) = f y - f 0 := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (g := fun i => f (i + 1) - f i) fun i hi => by
      rw [B_true (by have := Finset.mem_range.mp hi; omega), mul_one]]
    exact Finset.sum_range_sub f y
  | succ n hn ih => rw [Finset.sum_range_succ, ih, B_false (by omega)]; ring

theorem pow16 (n : ℕ) : (16 : ℕ) ^ n = 2 ^ (4 * n) := by rw [pow_mul]; norm_num

/-! ### the inputs -/

/-- the mark of the digit that is computed: digit `t`, or none if `t` is not below 8 -/
def Digit (σ : Val) (t : ℕ) : Prop := ∀ k, k < 8 → ev σ (kk k) = B (k = t)

/-- what the division reads: the operation `u`, the operands `a` and `b`, the quotient register `q` and the mark of the digit `t`; every value of the
parts 10 to 20 is what its units compute -/
structure DivIn (σ : Val) (u a b q t : ℕ) : Prop where
  one : σ 0 = 1
  mark : Mark σ u
  opA : Bits σ A 32 a
  opB : Bits σ Bf 32 b
  quot : Bits σ quo 32 q
  digit : Digit σ t
  a_lt : a < 2 ^ 32
  b_lt : b < 2 ^ 32
  e10 : Eqns σ nodes10
  e12 : Eqns σ nodes12
  e14 : Eqns σ nodes14
  e16 : Eqns σ nodes16
  e18 : Eqns σ nodes18
  e20 : Eqns σ nodes20

/-- the size of the first operand without its lowest `7 - t` digits; 0 if no digit is computed -/
def topA (u a t : ℕ) : ℕ := if t < 8 then mag (isNeg u a) a / 16 ^ (7 - t) else 0
/-- the same before the one of a negative operand is added -/
def topInv (u a t : ℕ) : ℕ := if t < 8 then inv (isNeg u a) a / 16 ^ (7 - t) else 0
/-- the one of a negative operand arrives in the digits that are left when all digits below are 0 -/
def topOne (u a t : ℕ) : ℕ := if t < 8 ∧ isNeg u a = true ∧ a % 16 ^ (7 - t) = 0 then 1 else 0

theorem topA_eq (u t : ℕ) {a : ℕ} (ha : a < 2 ^ 32) : topA u a t = topInv u a t + topOne u a t := by
  unfold topA topInv topOne
  by_cases ht : t < 8
  · simp only [ht, ↓reduceIte, true_and]
    cases hs : isNeg u a
    · simp [mag, inv]
    · simp only [mag, inv, ↓reduceIte, true_and]
      obtain ⟨c, hc⟩ : 16 ^ (7 - t) ∣ 2 ^ 32 := by rw [pow16]; exact Nat.pow_dvd_pow 2 (by omega)
      have e : 2 ^ 32 - a = (2 ^ 32 - (a + 1)) + 1 := by omega
      rw [e, Nat.succ_div]
      congr 1
      apply if_congr _ rfl rfl
      rw [← e, hc, Nat.dvd_sub_iff_right (by rw [← hc]; exact ha.le) (Dvd.intro c rfl)]
      exact Nat.dvd_iff_mod_eq_zero
  · simp [ht]

theorem topInv_lt (u t : ℕ) {a : ℕ} (ha : a < 2 ^ 32) : topInv u a t < 16 ^ 8 := by
  unfold topInv; split_ifs
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (inv_lt _ ha)
  · norm_num

/-- digit `j` of |b|; the one of a negative divisor stands in digit 0, which may be 16 -/
def bd (u b j : ℕ) : ℕ := dg (inv (isNeg u b) b) j + if j = 0 ∧ isNeg u b = true then 1 else 0

theorem bd_le (u b j : ℕ) : bd u b j ≤ if j = 0 then 16 else 15 := by
  have := dg_lt (inv (isNeg u b) b) j
  unfold bd; by_cases hj : j = 0
  · rw [ite_eq_left hj]; split_ifs <;> omega
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1)]; omega

/-- the digits make |b| -/
theorem num_bd (u : ℕ) {b : ℕ} (hb : b < 2 ^ 32) : num (bd u b) 8 = mag (isNeg u b) b := by
  have h1 : num (bd u b) 8 = num (dg (inv (isNeg u b) b)) 8 + num (fun j => if j = 0 ∧ isNeg u b = true then 1 else 0) 8 := (num_add _ _ _)
  have h2 : num (fun j => if j = 0 ∧ isNeg u b = true then 1 else 0) 8 = if isNeg u b then 1 else 0 := by
    cases isNeg u b
    · simp only [Bool.false_eq_true, and_false, ↓reduceIte, num_const_zero]
    · simp only [and_true, ↓reduceIte]; exact num_one (by norm_num)
  rw [h1, h2, num_dg (n := 8) (inv_lt _ hb), mag_eq _ hb]

namespace DivIn
variable {σ : Val} {u a b q t : ℕ}

theorem sa (h : DivIn σ u a b q t) : ev σ (dim saId) = B (isNeg u a = true) := by rw [ev_dim]; exact sa_val h.one h.mark h.e10 h.opA
theorem sb (h : DivIn σ u a b q t) : ev σ (dim sbId) = B (isNeg u b = true) := by rw [ev_dim]; exact sb_val h.one h.mark h.e10 h.opB

/-! ### the first operand without its lowest digits -/

/-- the shifted complement -/
theorem ahi (h : DivIn σ u a b q t) : Bits σ (d1 ahiId) 32 (topInv u a t) := by
  have h0 := h.one
  have hE : Eqns σ (cat 32 fun i => [⟨ahiId i, cat 8 fun k => bif Nat.blt (i + 4 * (7 - k)) 32 then
      tAnd [kk k, A (i + 4 * (7 - k)), neg (dim saId)] ++ tAnd [kk k, neg (A (i + 4 * (7 - k))), dim saId] else [], 0⟩]) :=
    h.e12.of_mem fun x hx => by simp only [nodes12, List.mem_append, hx, true_or, or_true]
  intro i hi
  unfold d1; rw [ev_dim]
  refine (Eqns.cat.mp hE i hi _ (List.mem_singleton.mpr rfl)).val ?_
  have term : ∀ k ∈ Finset.range 8, evS σ (bif Nat.blt (i + 4 * (7 - k)) 32 then
      tAnd [kk k, A (i + 4 * (7 - k)), neg (dim saId)] ++ tAnd [kk k, neg (A (i + 4 * (7 - k))), dim saId] else []) =
      2 * B (k = t ∧ (inv (isNeg u a) a).testBit (i + 4 * (7 - k)) = true) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    by_cases hj : i + 4 * (7 - k) < 32
    · rw [bltT hj, Bool.cond_true, evS_append,
        (((Says.one (Says.ev_not h0 h.sa)).cons (h.opA _ hj)).cons (h.digit k hk)).gate h0,
        (((Says.one h.sa).cons (Says.ev_not h0 (h.opA _ hj))).cons (h.digit k hk)).gate h0, testBit_inv _ h.a_lt hj]
      by_cases e : k = t <;> cases a.testBit (i + 4 * (7 - k)) <;> cases isNeg u a <;> simp [B, e]
    · rw [bltF hj, Bool.cond_false, evS_nil, B_false, mul_zero]
      rintro ⟨_, x⟩
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (inv_lt _ h.a_lt) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at x
      exact absurd x (by simp)
  rw [evS_cat, Finset.sum_congr rfl term, ← Finset.mul_sum, sum_mark (fun k => (inv (isNeg u a) a).testBit (i + 4 * (7 - k)) = true)]
  congr 1; apply B_congr
  unfold topInv
  by_cases ht : t < 8
  · simp only [ht, ↓reduceIte, true_and]; rw [pow16, Nat.testBit_div_two_pow]
  · simp [ht]

/-- the one of a negative operand -/
theorem ca (h : DivIn σ u a b q t) : σ caId = ((topOne u a t : ℕ) : ℚ) := by
  have h0 := h.one
  have hn : (⟨caId, cat 8 fun k => tAnd ([kk k, dim saId] ++ nots A 0 (4 * (7 - k))), 0⟩ : Node) ∈ nodes12 := by
    simp only [nodes12, List.mem_append, List.mem_singleton, true_or, or_true]
  refine (h.e12 _ hn).val ?_
  have term : ∀ k ∈ Finset.range 8, evS σ (tAnd ([kk k, dim saId] ++ nots A 0 (4 * (7 - k)))) =
      2 * B (k = t ∧ isNeg u a = true ∧ a % 16 ^ (7 - k) = 0) := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    rw [(((Says.one h.sa).cons (h.digit k hk)).append (Says.nots h0 h.opA 0 (4 * (7 - k)) (by omega))).gate h0, Int.cast_one, one_mul]
    congr 1; apply B_congr
    rw [pow_zero, Nat.div_one, pow16, and_assoc]
  rw [evS_cat, Finset.sum_congr rfl term, ← Finset.mul_sum, sum_mark (fun k => isNeg u a = true ∧ a % 16 ^ (7 - k) = 0)]
  congr 1
  unfold topOne B
  split_ifs <;> simp

/-! ### the digits of |b| and their products with the digits so far -/

theorem bm (h : DivIn σ u a b q t) {j : ℕ} (hj : j < 8) : ev σ (bmF j) = ((bd u b j : ℕ) : ℚ) := by
  have hb := bp_bits h.one h.mark h.e10 h.opB h.b_lt
  unfold bmF bd
  rw [ev_append, ev_hex hb j (by omega)]
  by_cases h0 : j = 0
  · rw [beqT h0, Bool.cond_true, h.sb]
    push_cast
    congr 1
    cases isNeg u b <;> simp [B, h0]
  · rw [beqF h0, Bool.cond_false, ite_eq_right (fun x => h0 x.1)]; simp; rfl

/-- the products of a digit so far and a digit of |b| -/
theorem dp (h : DivIn σ u a b q t) {i j : ℕ} (hi : i < 7) (hj : j < 8) : σ (dpId i j) = ((dg q i * bd u b j : ℕ) : ℚ) := by
  have h0 := h.one
  have hE : Eqns σ (cat 56 fun m => [⟨dpId (m / 8) (m % 8), catFrom (fun v => tAnd (litsOf (four quo (4 * (m / 8))) v) v (bmF (m % 8))) 1 15, 0⟩]) :=
    h.e12.of_mem fun x hx => by simp only [nodes12, List.mem_append, hx, true_or, or_true]
  have hn := Eqns.cat.mp hE (8 * i + j) (by omega) _ (List.mem_singleton.mpr rfl)
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] at hn
  refine hn.val ?_
  have term : ∀ v ∈ Finset.range 15, evS σ (tAnd (litsOf (four quo (4 * i)) (1 + v)) ((1 + v : ℕ) : ℤ) (bmF j)) =
      2 * ((bd u b j : ℚ) * (((1 + v : ℕ) : ℚ) * B (dg q i = 1 + v))) := by
    intro v hv
    have hv' : 1 + v < 2 ^ 4 := by have := Finset.mem_range.mp hv; norm_num; omega
    have sp := Says.spell h0 h.quot (4 * i) 4 (1 + v) (by omega) hv'
    have e : q / 2 ^ (4 * i) % 2 ^ 4 = dg q i := by unfold dg; rw [pow16]; norm_num
    rw [e] at sp
    unfold four
    rw [evS_tAnd σ h0 _ _ _ sp.lit, B_congr sp.iff, h.bm hj]
    push_cast; ring
  rw [evS_catFrom, Finset.sum_congr rfl term, ← Finset.mul_sum, ← Finset.mul_sum, sum_pick15 _ (dg_lt _ _)]
  push_cast; ring

theorem dp_le (q u b i j : ℕ) : dg q i * bd u b j ≤ if j = 0 then 240 else 225 := by
  have h1 := dg_lt q i
  have h2 := bd_le u b j
  split_ifs at h2 ⊢ with hj
  · calc _ ≤ 15 * 16 := Nat.mul_le_mul (by omega) h2
      _ = 240 := by norm_num
  · calc _ ≤ 15 * 15 := Nat.mul_le_mul (by omega) h2
      _ = 225 := by norm_num

/-- their high digits -/
theorem dhi (h : DivIn σ u a b q t) {i j : ℕ} (hi : i < 7) (hj : j < 8) : σ (dhiId i j) = ((dg q i * bd u b j / 16 : ℕ) : ℚ) := by
  have hE : Eqns σ (cat 56 fun m => [⟨dhiId (m / 8) (m % 8), split (dim (dpId (m / 8) (m % 8))) 0 (bif Nat.beq (m % 8) 0 then 240 else 225), 0⟩]) :=
    h.e14.of_mem fun x hx => by simp only [nodes14, List.mem_append, hx, true_or, or_true]
  have hn := Eqns.cat.mp hE (8 * i + j) (by omega) _ (List.mem_singleton.mpr rfl)
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] at hn
  refine hn.val (evS_split σ h.one _ 0 _ _ (by rw [ev_dim]; exact h.dp hi hj) (Nat.zero_le _) ?_)
  have := dp_le q u b i j
  by_cases h0 : j = 0
  · rw [beqT h0, Bool.cond_true]; rwa [ite_eq_left h0] at this
  · rw [beqF h0, Bool.cond_false]; rwa [ite_eq_right h0] at this

/-- their low digits -/
theorem dlo (h : DivIn σ u a b q t) {i j : ℕ} (hi : i < 7) (hj : j < 8) : ev σ (dloF i j) = ((dg q i * bd u b j % 16 : ℕ) : ℚ) := by
  unfold dloF
  rw [ev_append, ev_smul, ev_dim, ev_dim, h.dp hi hj, h.dhi hi hj]
  have := Nat.div_add_mod (dg q i * bd u b j) 16
  have e : ((dg q i * bd u b j : ℕ) : ℚ) = 16 * ((dg q i * bd u b j / 16 : ℕ) : ℚ) + ((dg q i * bd u b j % 16 : ℕ) : ℚ) := by exact_mod_cast this.symm
  rw [e]; push_cast; ring

/-! ### the multiples of |b| -/

/-- the high digits of `m` times a digit of |b| -/
theorem him (h : DivIn σ u a b q t) {m j : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hj : j < 8) : ev σ (himF m j) = ((m * bd u b j / 16 : ℕ) : ℚ) := by
  have hle := bd_le u b j
  unfold himF
  by_cases hc : m = 1 ∧ 0 < j
  · rw [beqT hc.1, bltT hc.2, Bool.and_true, Bool.cond_true, ev_nil]
    rw [ite_eq_right (by omega)] at hle
    have : m * bd u b j / 16 = 0 := by rw [hc.1]; omega
    rw [this]; simp
  · have hb : (Nat.beq m 1 && Nat.blt 0 j) = false := by
      by_cases hm : m = 1
      · rw [bltF (fun x => hc ⟨hm, x⟩), Bool.and_false]
      · rw [beqF hm, Bool.false_and]
    rw [hb, Bool.cond_false, ev_dim]
    have hn : (⟨himId m j, catFrom (fun x =>
        let dd := m * x / 16 - m * (x - 1) / 16
        bif Nat.beq dd 0 then [] else tGe (bmF j) x 0 (bif Nat.beq j 0 then 16 else 15) dd) 1 (bif Nat.beq j 0 then 16 else 15), 0⟩ : Node) ∈ nodes12 := by
      have hx : (⟨himId m j, catFrom (fun x =>
          let dd := m * x / 16 - m * (x - 1) / 16
          bif Nat.beq dd 0 then [] else tGe (bmF j) x 0 (bif Nat.beq j 0 then 16 else 15) dd) 1 (bif Nat.beq j 0 then 16 else 15), 0⟩ : Node) ∈
          catFrom (fun m => cat 8 fun b => bif (Nat.beq m 1 && Nat.blt 0 b) then [] else
            [⟨himId m b, catFrom (fun x =>
              let dd := m * x / 16 - m * (x - 1) / 16
              bif Nat.beq dd 0 then [] else tGe (bmF b) x 0 (bif Nat.beq b 0 then 16 else 15) dd) 1 (bif Nat.beq b 0 then 16 else 15), 0⟩]) 1 15 := by
        refine (mem_catFrom _ _).mpr ⟨m - 1, by omega, (mem_cat _).mpr ⟨j, hj, ?_⟩⟩
        rw [show 1 + (m - 1) = m by omega, hb, Bool.cond_false]
        exact List.mem_singleton.mpr rfl
      unfold nodes12
      simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inr hx))
    refine (h.e12 _ hn).val ?_
    set top : ℕ := bif Nat.beq j 0 then 16 else 15 with htop
    have hz : ((bif Nat.beq j 0 then 16 else 15 : ℤ)) = (top : ℤ) := by rw [htop]; cases Nat.beq j 0 <;> rfl
    have hle' : bd u b j ≤ top := by
      rw [htop]; by_cases h0 : j = 0
      · rw [beqT h0, Bool.cond_true]; rwa [ite_eq_left h0] at hle
      · rw [beqF h0, Bool.cond_false]; rwa [ite_eq_right h0] at hle
    have term : ∀ i ∈ Finset.range top, evS σ (let dd := m * (1 + i) / 16 - m * (1 + i - 1) / 16
        bif Nat.beq dd 0 then [] else tGe (bmF j) ((1 + i : ℕ) : ℤ) 0 (bif Nat.beq j 0 then 16 else 15) dd) =
        2 * ((((m * (i + 1) / 16 : ℕ) : ℚ) - ((m * i / 16 : ℕ) : ℚ)) * B (i + 1 ≤ bd u b j)) := by
      intro i _
      rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega, hz]
      have mono : m * i / 16 ≤ m * (i + 1) / 16 := Nat.div_le_div_right (Nat.mul_le_mul_left m (by omega))
      simp only
      by_cases hd : m * (i + 1) / 16 - m * i / 16 = 0
      · rw [beqT hd, Bool.cond_true, evS_nil]
        have : m * (i + 1) / 16 = m * i / 16 := by omega
        rw [this]; ring
      · rw [beqF hd, Bool.cond_false, evS_tGe σ h.one _ _ 0 top _ [] (by simp) ((bd u b j : ℕ) : ℤ)
          (by rw [h.bm hj]; push_cast; rfl) (by omega) (by exact_mod_cast hle') (by omega)]
        have e : B (((i + 1 : ℕ) : ℤ) ≤ ((bd u b j : ℕ) : ℤ) ∧ All σ []) = B (i + 1 ≤ bd u b j) := by
          apply B_congr; simp only [all_nil, and_true]; omega
        rw [e, Int.cast_natCast, Nat.cast_sub mono]
    rw [evS_catFrom, Finset.sum_congr rfl term, ← Finset.mul_sum, sum_steps (fun i => ((m * i / 16 : ℕ) : ℚ)) hle']
    simp

/-- the low digits of `m` times a digit of |b| -/
theorem lom (h : DivIn σ u a b q t) {m j : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ 15) (hj : j < 8) : ev σ (lomF m j) = ((m * bd u b j % 16 : ℕ) : ℚ) := by
  unfold lomF
  rw [ev_append, ev_smul, ev_smul, h.bm hj, h.him h1 h2 hj]
  have := Nat.div_add_mod (m * bd u b j) 16
  have e : ((m : ℕ) : ℚ) * ((bd u b j : ℕ) : ℚ) = 16 * ((m * bd u b j / 16 : ℕ) : ℚ) + ((m * bd u b j % 16 : ℕ) : ℚ) := by exact_mod_cast this.symm
  rw [Int.cast_natCast, e]; push_cast; ring

end DivIn

end Chip
