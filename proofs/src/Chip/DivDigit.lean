/-
Chip.DivDigit: the digit that a step of the division gives, and the digit with which a division starts, for all values.

The next token reads the four bits of the digit from the fifteen comparisons.  When `D` is not negative these are the bits of `D / |b|`, or of 15 if the
divisor is 0.  For every other content of the registers they are still the bits of some digit, because the fifteen signs change at most once.
-/
import Chip.DivStep
import Chip.Exit

open scoped BigOperators

namespace Chip

/-! ### the digit -/

/-- the largest digit `m` with `m * M ≤ E` -/
def digOf (E M : ℕ) : ℕ := if M = 0 then 15 else min 15 (E / M)

theorem digOf_le (E M : ℕ) : digOf E M ≤ 15 := by unfold digOf; split_ifs <;> omega

theorem digOf_iff {E M m : ℕ} (hm : m ≤ 15) : m * M ≤ E ↔ m ≤ digOf E M := by
  unfold digOf
  by_cases h : M = 0
  · subst h; simp [hm]
  · rw [ite_eq_right h, le_min_iff, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    exact ⟨fun x => ⟨hm, x⟩, fun x => x.2⟩

theorem bit_eq (d bit : ℕ) : ((d / 2 ^ bit % 2 : ℕ) : ℚ) = B (d.testBit bit = true) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (d / 2 ^ bit) with h | h <;> simp [B, h]

namespace DivIn
variable {σ : Val} {u a b q t : ℕ}

/-- bit `bit` of the digit as the last part reads it: `1 - negId m` says that `m * |b|` fits, and counts with the change of the bit from `m - 1` to `m` -/
theorem ev_digitF (h : DivIn σ u a b q t) (bit : ℕ) : ev σ (digitF bit) =
    ∑ i ∈ Finset.range 15, ((((i + 1) / 2 ^ bit % 2 : ℕ) : ℚ) - ((i / 2 ^ bit % 2 : ℕ) : ℚ)) * (1 - σ (negId (i + 1))) := by
  unfold digitF
  rw [ev_catFrom]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 1 + i - 1 = i by omega, show 1 + i = i + 1 by omega]
  have e : ev σ (neg (dim (negId (i + 1)))) = 1 - σ (negId (i + 1)) := by rw [ev_neg σ h.one, ev_dim]
  rcases Nat.mod_two_eq_zero_or_one ((i + 1) / 2 ^ bit) with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ bit) with h2 | h2 <;> rw [h1, h2]
  · simp
  · rw [show Nat.beq 0 1 = false from rfl, Bool.cond_false, Bool.cond_false, ev_smul, e]; push_cast; ring
  · rw [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_false, Bool.cond_true, ev_smul, e]; push_cast; ring
  · simp

/-- fifteen comparisons that say `m ≤ d` give the bits of `d` -/
theorem digit_of_cut (h : DivIn σ u a b q t) {d : ℕ} (hd : d ≤ 15) (hc : ∀ m, 1 ≤ m → m ≤ 15 → 1 - σ (negId m) = B (m ≤ d)) (bit : ℕ) :
    ev σ (digitF bit) = B (d.testBit bit = true) := by
  rw [h.ev_digitF, Finset.sum_congr rfl fun i hi => by rw [hc (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)],
    sum_steps (fun x => ((x / 2 ^ bit % 2 : ℕ) : ℚ)) hd, ← bit_eq]
  simp

/-- the digit is right whenever `D` is not negative: the bits of `D / |b|` (at most 15), or of 15 if the divisor is 0 -/
theorem digit_right (h : DivIn σ u a b q t) (hD : 16 * (q % 16 ^ 7 * mag (isNeg u b) b) ≤ topA u a t) (bit : ℕ) :
    ev σ (digitF bit) = B ((digOf (topA u a t - 16 * (q % 16 ^ 7 * mag (isNeg u b) b)) (mag (isNeg u b) b)).testBit bit = true) := by
  refine h.digit_of_cut (digOf_le _ _) (fun m h1 h2 => ?_) bit
  rw [h.neg_right h1 h2 hD, ← B_not]
  apply B_congr
  rw [not_lt]; exact digOf_iff h2

/-- For every content of the registers the four numbers are the bits of some digit; in particular each is 0 or 1. -/
theorem digit_any (h : DivIn σ u a b q t) : ∃ e, e ≤ 15 ∧ ∀ bit, bit < 4 → ev σ (digitF bit) = B (e.testBit bit = true) := by
  have hM : mag (isNeg u b) b ≤ 2 ^ 32 := mag_le _ h.b_lt
  have key : ∀ m, m ≤ 15 → _ := fun m h2 => num_cmpN (m := m) h2 u q t h.a_lt h.b_lt
  have hN : ∀ m, 1 ≤ m → m ≤ 15 → σ (negId m) = B (num (cmpN u a b q t m) 10 / 2 ^ 39 % 2 = 1) := by
    intro m h1 h2
    rw [h.neg_bit h1 h2]; apply B_congr
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  generalize 16 * (q % 16 ^ 7 * mag (isNeg u b) b) = X at key
  generalize mag (isNeg u b) b = M at *
  generalize topA u a t = H at key
  -- `Z` is `H - X` modulo `2^40`
  obtain ⟨Z, hZ, hZ'⟩ : ∃ Z, Z < 2 ^ 40 ∧ ∀ m, m ≤ 15 → (num (cmpN u a b q t m) 10 + m * M) % 2 ^ 40 = Z := by
    refine ⟨(H + (2 ^ 40 - X % 2 ^ 40)) % 2 ^ 40, Nat.mod_lt _ (by positivity), fun m h2 => ?_⟩
    have := key m h2
    generalize m * M = Y at *
    norm_num at this ⊢; omega
  have small : ∀ m, m ≤ 15 → m * M ≤ 15 * 2 ^ 32 := fun m h2 => Nat.mul_le_mul h2 hM
  rcases Nat.lt_or_ge Z (2 ^ 39) with hlt | hge
  · -- not negative at the start: the signs turn to negative once
    refine ⟨digOf Z M, digOf_le _ _, fun bit _ => h.digit_of_cut (digOf_le _ _) (fun m h1 h2 => ?_) bit⟩
    rw [hN m h1 h2, ← B_not]; apply B_congr
    rw [← digOf_iff h2]
    have e1 := hZ' m h2
    have e2 := small m h2
    generalize m * M = Y at *
    norm_num at e1 e2 hlt hZ ⊢; omega
  · -- negative at the start: the signs turn to positive once
    refine ⟨15 - digOf (Z - 2 ^ 39) M, by omega, fun bit hbit => ?_⟩
    have hd := digOf_le (Z - 2 ^ 39) M
    have hc : ∀ m, 1 ≤ m → m ≤ 15 → 1 - σ (negId m) = 1 - B (m ≤ digOf (Z - 2 ^ 39) M) := by
      intro m h1 h2
      rw [hN m h1 h2]; congr 1; apply B_congr
      rw [← digOf_iff h2]
      have e1 := hZ' m h2
      have e2 := small m h2
      generalize m * M = Y at *
      norm_num at e1 e2 hge hZ ⊢; omega
    generalize digOf (Z - 2 ^ 39) M = d at *
    have e1 : ev σ (digitF bit) = ((15 / 2 ^ bit % 2 : ℕ) : ℚ) - ((d / 2 ^ bit % 2 : ℕ) : ℚ) := by
      have s1 := sum_steps (fun x => ((x / 2 ^ bit % 2 : ℕ) : ℚ)) (n := 15) (y := 15) le_rfl
      have s2 := sum_steps (fun x => ((x / 2 ^ bit % 2 : ℕ) : ℚ)) (n := 15) (y := d) hd
      rw [h.ev_digitF]
      have e : ∀ i ∈ Finset.range 15, ((((i + 1) / 2 ^ bit % 2 : ℕ) : ℚ) - ((i / 2 ^ bit % 2 : ℕ) : ℚ)) * (1 - σ (negId (i + 1))) =
          ((((i + 1) / 2 ^ bit % 2 : ℕ) : ℚ) - ((i / 2 ^ bit % 2 : ℕ) : ℚ)) * B (i + 1 ≤ 15) -
          ((((i + 1) / 2 ^ bit % 2 : ℕ) : ℚ) - ((i / 2 ^ bit % 2 : ℕ) : ℚ)) * B (i + 1 ≤ d) := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        rw [hc (i + 1) (by omega) (by omega), B_true (p := i + 1 ≤ 15) (by omega)]; ring
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, s1, s2]; ring
    have e2 : ∀ d, d ≤ 15 → ∀ bit, bit < 4 → 15 / 2 ^ bit % 2 = 1 ∧ d / 2 ^ bit % 2 + (15 - d) / 2 ^ bit % 2 = 1 := by decide
    obtain ⟨r1, r2⟩ := e2 d hd bit hbit
    rw [e1, r1, ← bit_eq]
    have : ((d / 2 ^ bit % 2 : ℕ) : ℚ) + (((15 - d) / 2 ^ bit % 2 : ℕ) : ℚ) = 1 := by exact_mod_cast r2
    push_cast at this ⊢; linarith

theorem digit_bool (h : DivIn σ u a b q t) {bit : ℕ} (hb : bit < 4) : Bool01 σ (digitF bit) := by
  obtain ⟨e, _, he⟩ := h.digit_any
  unfold Bool01; rw [he bit hb]
  by_cases hh : e.testBit bit = true
  · right; exact B_true hh
  · left; exact B_false hh

end DivIn

/-! ### the first digit that is computed -/

/-- how many of the eight digit places of a number are needed: the places `i` with `16 ^ i ≤ x` -/
def len16 (x : ℕ) : ℕ := ∑ i ∈ Finset.range 8, if x / 16 ^ i = 0 then 0 else 1

theorem len16_spec {x : ℕ} (hx : x < 16 ^ 8) : len16 x ≤ 8 ∧ x < 16 ^ len16 x ∧ ∀ i, i < len16 x → 16 ^ i ≤ x := by
  obtain ⟨n, h1, h2, h3⟩ : ∃ n, n ≤ 8 ∧ x < 16 ^ n ∧ ∀ i, i < n → 16 ^ i ≤ x := by
    have ex : ∃ n, x < 16 ^ n := ⟨8, hx⟩
    refine ⟨Nat.find ex, Nat.find_min' ex hx, Nat.find_spec ex, fun i hi => ?_⟩
    have := Nat.find_min ex hi; omega
  have e : len16 x = n := by
    unfold len16
    have : ∀ i ∈ Finset.range 8, (if x / 16 ^ i = 0 then 0 else 1) = if i < n then 1 else 0 := by
      intro i _
      have hp : 0 < 16 ^ i := by positivity
      by_cases hi : i < n
      · have := Nat.div_pos (h3 i hi) hp
        rw [ite_eq_left hi, ite_eq_right (by omega)]
      · have : x < 16 ^ i := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [ite_eq_right hi, ite_eq_left (Nat.div_eq_of_lt this)]
    have count : ∀ n, n ≤ 8 → (∑ i ∈ Finset.range 8, if i < n then 1 else 0) = n := by decide
    rw [Finset.sum_congr rfl this, count n h1]
  rw [e]; exact ⟨h1, h2, h3⟩

/-- the digit with which the division starts: 7 minus the length of `a` plus the length of |b|, between 0 and 8, and 0 if the divisor is 0 -/
def startK (u a b : ℕ) : ℕ := if b = 0 then 0 else min 8 (7 + len16 (inv (isNeg u b) b) - len16 a)

theorem startK_le (u a b : ℕ) : startK u a b ≤ 8 := by unfold startK; split_ifs <;> omega

/-- Leaving out the digits before the first one is right: the quotient has no digit there, because `|a| < 16 ^ (8 - k0) * |b|`. -/
theorem startK_right (u : ℕ) {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h0 : b ≠ 0) :
    mag (isNeg u a) a < 16 ^ (8 - startK u a b) * mag (isNeg u b) b := by
  obtain ⟨a1, a2, _⟩ := len16_spec (x := a) (by norm_num at ha ⊢; exact ha)
  obtain ⟨b1, _, b3⟩ := len16_spec (x := inv (isNeg u b) b) (by have := inv_lt (isNeg u b) hb; norm_num at this ⊢; exact this)
  have hM0 : mag (isNeg u b) b ≠ 0 := fun h => h0 ((mag_eq_zero u hb).mp h)
  have hM := mag_eq (isNeg u b) hb
  -- |a| is below 16 ^ (length of a)
  have hA : mag (isNeg u a) a < 16 ^ len16 a := by
    unfold mag; split_ifs with hs
    · have h31 : 2 ^ 31 ≤ a := by
        unfold isNeg at hs
        have : a.testBit 31 = true := by revert hs; cases sgn u <;> simp
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at this
        norm_num at this ha ⊢; omega
      have h8 : len16 a = 8 := by
        by_contra hne
        have : a < 16 ^ 7 := lt_of_lt_of_le a2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        norm_num at this h31; omega
      rw [h8]; norm_num at h31 ha ⊢; omega
    · exact a2
  refine lt_of_lt_of_le hA ?_
  unfold startK; rw [ite_eq_right h0]
  set dA := len16 a
  set dB := len16 (inv (isNeg u b) b)
  rcases Nat.eq_zero_or_pos dB with hz | hp
  · calc 16 ^ dA ≤ 16 ^ (8 - min 8 (7 + dB - dA)) * 1 := by rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hM0)
  · have h3 := b3 (dB - 1) (by omega)
    calc 16 ^ dA ≤ 16 ^ (8 - min 8 (7 + dB - dA) + (dB - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 ^ (8 - min 8 (7 + dB - dA)) * 16 ^ (dB - 1) := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

namespace DivIn
variable {σ : Val} {u a b q t : ℕ}

/-- the numbers of needed places, as the circuit counts them -/
theorem nz_sum (h0 : σ 0 = 1) {f : ℕ → Form} {id : ℕ → ℕ} {x : ℕ} (hx : x < 2 ^ 32) (hf : Bits σ f 32 x)
    (hE : Eqns σ (cat 8 fun i => [⟨id i, tConst 1 ++ tAnd (nots f (4 * i) (32 - 4 * i)) (-1), 0⟩])) :
    ev σ (sum (row (d1 id) 0 8)) = ((len16 x : ℕ) : ℚ) := by
  rw [ev_sum_row]
  unfold len16
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi := Finset.mem_range.mp hi
  unfold d1; rw [ev_dim, Nat.zero_add]
  refine (Eqns.cat.mp hE i hi _ (List.mem_singleton.mpr rfl)).val ?_
  rw [evS_append, evS_tConst σ h0, (Says.nots h0 hf (4 * i) (32 - 4 * i) (by omega)).gate h0]
  have e : x / 2 ^ (4 * i) % 2 ^ (32 - 4 * i) = x / 16 ^ i := by
    rw [← pow16]
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by positivity), pow16, ← pow_add]
    rwa [show 32 - 4 * i + 4 * i = 32 by omega]
  rw [e]
  by_cases hz : x / 16 ^ i = 0
  · rw [B_true hz, ite_eq_left hz]; push_cast; ring
  · rw [B_false hz, ite_eq_right hz]; push_cast; ring

/-- the four bits of the start digit -/
theorem k0 (h : DivIn σ u a b q t) {bit : ℕ} (hb : bit < 4) : σ (k0bId bit) = B ((startK u a b).testBit bit = true) := by
  have h0 := h.one
  have hbz : ev σ (neg (dim bzId)) = B (¬b = 0) := Says.ev_not h0 (by rw [ev_dim]; exact bz_val h0 h.e10 h.opB h.b_lt)
  have hA := nz_sum (id := nzaId) h0 h.a_lt h.opA (h.e10.of_mem fun x hx => by simp only [nodes10, List.mem_append, hx, true_or, or_true])
  have hB := nz_sum (id := nzbId) h0 (inv_lt (isNeg u b) h.b_lt) (bp_bits h0 h.mark h.e10 h.opB h.b_lt)
    (h.e12.of_mem fun x hx => by simp only [nodes12, List.mem_append, hx, true_or, or_true])
  have a1 := (len16_spec (x := a) (by have := h.a_lt; norm_num at this ⊢; exact this)).1
  have b1 := (len16_spec (x := inv (isNeg u b) b) (by have := inv_lt (isNeg u b) h.b_lt; norm_num at this ⊢; exact this)).1
  set kv : Form := cst 7 ++ smul (-1) (sum (row (d1 nzaId) 0 8)) ++ sum (row (d1 nzbId) 0 8) with hkv
  set y : ℤ := 7 - (len16 a : ℤ) + (len16 (inv (isNeg u b) b) : ℤ) with hy
  have ey : ev σ kv = (y : ℚ) := by
    rw [hkv, ev_append, ev_append, ev_cst σ h0, ev_smul, hA, hB, hy]; push_cast; ring
  have r1 : -1 ≤ y := by omega
  have r2 : y ≤ 15 := by omega
  have lits : ∀ l ∈ [neg (dim bzId)], Lit (ev σ l) := by simp only [List.mem_singleton, forall_eq]; rw [hbz]; exact Lit.b _
  have hall : All σ [neg (dim bzId)] ↔ ¬b = 0 := by rw [all_cons, hbz, B_eq_one]; simp [all_nil]
  have hE : Eqns σ (cat 4 fun b => [⟨k0bId b, catFrom (fun v => bif Nat.beq (v / 2 ^ b % 2) 1 then tEq kv v (-1) 15 1 [neg (dim bzId)] else []) 1 7 ++
      bif Nat.beq b 3 then tGe kv 8 (-1) 15 1 [neg (dim bzId)] else [], 0⟩]) :=
    h.e14.of_mem fun x hx => by simp only [nodes14, List.mem_append, ← hkv, hx, true_or, or_true]
  refine (Eqns.cat.mp hE bit hb _ (List.mem_singleton.mpr rfl)).val ?_
  -- the clamped number
  set st := startK u a b with hst
  have hst8 : st ≤ 8 := startK_le u a b
  have e1 : ∀ v : ℕ, 1 ≤ v → v ≤ 7 → ((y = (v : ℤ) ∧ All σ [neg (dim bzId)]) ↔ st = v) := by
    intro v h1 h2
    rw [hall, hst, hy]; unfold startK
    by_cases hz : b = 0
    · rw [ite_eq_left hz]; constructor
      · rintro ⟨_, x⟩; exact absurd hz x
      · intro x; omega
    · rw [ite_eq_right hz]; constructor
      · rintro ⟨x, _⟩; omega
      · intro x; exact ⟨by omega, hz⟩
  have e2 : ((8 : ℤ) ≤ y ∧ All σ [neg (dim bzId)]) ↔ st = 8 := by
    rw [hall, hst, hy]; unfold startK
    by_cases hz : b = 0
    · rw [ite_eq_left hz]; constructor
      · rintro ⟨_, x⟩; exact absurd hz x
      · intro x; omega
    · rw [ite_eq_right hz]; constructor
      · rintro ⟨x, _⟩; omega
      · intro x; exact ⟨by omega, hz⟩
  have term : ∀ i ∈ Finset.range 7, evS σ (bif Nat.beq ((1 + i) / 2 ^ bit % 2) 1 then tEq kv ((1 + i : ℕ) : ℤ) (-1) 15 1 [neg (dim bzId)] else []) =
      2 * (if (1 + i) / 2 ^ bit % 2 = 1 then B (st = 1 + i) else 0) := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    by_cases hh : (1 + i) / 2 ^ bit % 2 = 1
    · rw [beqT hh, Bool.cond_true, ite_eq_left hh, evS_tEq σ h0 kv _ (-1) 15 1 _ lits y ey r1 r2, B_congr (e1 (1 + i) (by omega) (by omega)),
        Int.cast_one, one_mul]
    · rw [beqF hh, Bool.cond_false, ite_eq_right hh, evS_nil, mul_zero]
  have last : evS σ (bif Nat.beq bit 3 then tGe kv 8 (-1) 15 1 [neg (dim bzId)] else []) = 2 * (if bit = 3 then B (st = 8) else 0) := by
    by_cases hh : bit = 3
    · rw [beqT hh, Bool.cond_true, ite_eq_left hh, evS_tGe σ h0 kv 8 (-1) 15 1 _ lits y ey r1 r2 (by norm_num), B_congr e2, Int.cast_one, one_mul]
    · rw [beqF hh, Bool.cond_false, ite_eq_right hh, evS_nil, mul_zero]
  rw [evS_append, evS_catFrom, Finset.sum_congr rfl term, last, ← Finset.mul_sum, ← mul_add]
  congr 1
  clear_value st
  clear e1 e2 term last hE hkv
  interval_cases st <;> interval_cases bit <;> simp [Finset.sum_range_succ, B] <;> decide

end DivIn

end Chip
