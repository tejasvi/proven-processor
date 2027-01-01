/-
Chip.FloatNorm: the norm in front of every part of the machine's layers.  At every position of a run the columns stay in their ranges; so the 62 columns of the constant outweigh all others, and the
norm divides every column by `2 ^ 37`, exactly.
-/
import Chip.RangeAll

open scoped BigOperators

namespace Chip

/-! ### every column is in its range -/

/-- the numbers of the values end at 2953; what comes behind the last part has numbers from 2954 on, and the place of an empty column is 4095 -/
theorem slots_end : ((List.range 1141).all fun i => Nat.blt (T0.slot (2954 + i)) 62 || Nat.blt 22 (T0.level (2954 + i))) = true := by decide +kernel

/-- a column holds a value or nothing -/
theorem own_small (D : DataOk) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {s : ℕ} (hs : 62 ≤ s) (hs' : s < 1408) : T0.own l s < 2954 ∨ T0.own l s = 4095 := by
  have key : T0.own l s = 4095 ∨ (T0.slot (T0.own l s) = s ∧ T0.level (T0.own l s) ≤ 22 ∧ T0.own l s < 4095) := by
    by_cases h : l < 22
    · rcases (chkTransC_sound (D.trans l h1 h) s hs (by omega)).1 with h | ⟨c, a, _, b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, by omega, b⟩
    · obtain rfl : l = 22 := by omega
      obtain ⟨p, _, q⟩ := chkTransC_sound (D.trans 21 (by norm_num) (by norm_num)) s hs (by omega)
      rcases q rfl with h | ⟨c, a, _, b⟩
      · rw [show (22 : ℕ) = 21 + 1 from rfl, h]
        rcases p with h | ⟨c, a, _, b⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, by omega, b⟩
      · exact Or.inr ⟨a, (show T0.level (T0.own 22 s) = 22 from c).le, b⟩
  rcases key with h | ⟨a, c, b⟩
  · exact Or.inr h
  · left
    by_contra hc
    have := List.all_eq_true.mp slots_end (T0.own l s - 2954) (List.mem_range.mpr (by omega))
    rw [show 2954 + (T0.own l s - 2954) = T0.own l s by omega, a, Bool.or_eq_true] at this
    rcases this with h | h
    · have : s < 62 := by simpa [Nat.blt_eq] using h
      omega
    · have : 22 < T0.level (T0.own l s) := by simpa [Nat.blt_eq] using h
      omega

/-- before every part every column is in its range -/
theorem column_range (D : DataOk) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {x : Col} {σ : Val} (H : Holds (T0.own l) x σ) (z : σ 4095 = 0) (S : ∀ v, v < 2954 → Ranged (σ v) (rgV v)) {s : ℕ}
    (hs : s < 1408) : Ranged (x s) (rgC l s) := by
  unfold rgC
  by_cases h : s < 62
  · rw [ite_eq_left h, H.cst s h]
    exact ranged_int rfl (z := 2 ^ 40) (by norm_num) le_rfl le_rfl
  · rw [ite_eq_right h, H.col s (by omega)]
    rcases own_small D h1 h2 (by omega) hs with h | h
    · exact S _ h
    · rw [h, z]
      have r : rgV 4095 = ⟨0, 0, 0⟩ := by unfold rgV; rw [ite_eq_right (by decide)]
      rw [r]; exact ranged_int rfl (z := 0) (by norm_num) le_rfl le_rfl

/-! ### columns are short numbers, and small beside the constant -/

/-- every range of the table lies between -256 and 256 -/
theorem table_small : ((List.range 2954).all fun v => decide (-256 ≤ (rgV v).lo) && decide ((rgV v).hi ≤ 256)) = true := by decide +kernel
theorem rgV_small (v : ℕ) : -256 ≤ (rgV v).lo ∧ (rgV v).hi ≤ 256 := by
  by_cases h : v < 2954
  · have := List.all_eq_true.mp table_small v (List.mem_range.mpr h)
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  · have : rgV v = ⟨0, 0, 0⟩ := by unfold rgV; exact ite_eq_right h
    rw [this]; norm_num

/-- a number in one of these ranges is short, also behind the norm, and at most 256 in size -/
theorem ranged_short {y : ℚ} {v : ℕ} (h : Ranged y (rgV v)) : Short (y / 2 ^ 37) ∧ |y| ≤ 256 := by
  obtain ⟨b1, b2⟩ := rgV_small v
  have two : (2 : ℚ) ≠ 0 := by norm_num
  by_cases hk : (rgV v).k ≤ KM
  · obtain ⟨z, hz, h1, h2⟩ := h.1 hk
    have hz1 : |z| ≤ 256 := abs_le.mpr ⟨by omega, by omega⟩
    unfold KM at hk
    refine ⟨⟨z, -((rgV v).k + 37 : ℕ), hz1, by omega, by omega, ?_⟩, ?_⟩
    · rw [hz, zpow_neg, zpow_natCast, pow_add]; field_simp
    · rw [hz, abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ (rgV v).k by positivity), div_le_iff₀ (by positivity)]
      have a : |(z : ℚ)| ≤ 256 := by exact_mod_cast hz1
      have b : (1 : ℚ) ≤ 2 ^ (rgV v).k := one_le_pow₀ (by norm_num)
      nlinarith
  · rcases h.2 hk with h | ⟨n, hn, h⟩
    · rw [h, zero_div, abs_zero]; exact ⟨short_zero, by norm_num⟩
    · refine ⟨⟨1, -((n + 37 : ℕ) : ℤ), by norm_num, by omega, by omega, ?_⟩, ?_⟩
      · rw [h, zpow_neg, zpow_natCast, pow_add]; push_cast; field_simp
      · rw [h, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
        have b : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
        linarith

theorem mix_low (x : Col) (o : ℕ → ℚ) {s : ℕ} (hs : s < 1408) : mix x o s = x s := by unfold mix; exact ite_eq_left hs
theorem mix_high (x : Col) (o : ℕ → ℚ) (k : ℕ) : mix x o (1408 + k) = o k := by unfold mix; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- the squares of a stream with 62 constants, small other machine columns, and numbers of size at most `2 ^ 16` in the original columns -/
theorem square_sum {x : Col} {o : ℕ → ℚ} (h0 : ∀ s, s < 62 → x s = 2 ^ 40) (h1 : ∀ s, 62 ≤ s → s < 1408 → |x s| ≤ 256) (ho : ∀ k, |o k| ≤ 2 ^ 16) :
    ∃ R : ℚ, 0 ≤ R ∧ R ≤ 2 ^ 70 ∧ ∑ k ∈ Finset.range 3968, mix x o k ^ 2 = 62 * (2 ^ 40) ^ 2 + R := by
  refine ⟨∑ i ∈ Finset.range 1346, x (62 + i) ^ 2 + ∑ k ∈ Finset.range 2560, o k ^ 2, add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _), ?_, ?_⟩
  · have each : ∀ i ∈ Finset.range 1346, x (62 + i) ^ 2 ≤ 256 ^ 2 := by
      intro i hi
      have := h1 (62 + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have other : ∀ k ∈ Finset.range 2560, o k ^ 2 ≤ (2 ^ 16) ^ 2 := fun k _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ho k) 2
    refine (add_le_add (Finset.sum_le_sum each) (Finset.sum_le_sum other)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  · have a : ∑ k ∈ Finset.range 3968, mix x o k ^ 2 = ∑ k ∈ Finset.range 1408, x k ^ 2 + ∑ k ∈ Finset.range 2560, o k ^ 2 := by
      have e1 : ∑ k ∈ Finset.range 1408, mix x o k ^ 2 = ∑ k ∈ Finset.range 1408, x k ^ 2 := Finset.sum_congr rfl fun k hk => by rw [mix_low x o (Finset.mem_range.mp hk)]
      have e2 : ∑ k ∈ Finset.range 2560, mix x o (1408 + k) ^ 2 = ∑ k ∈ Finset.range 2560, o k ^ 2 := Finset.sum_congr rfl fun k _ => by rw [mix_high]
      rw [show 3968 = 1408 + 2560 from rfl, Finset.sum_range_add, e1, e2]
    have b : ∑ k ∈ Finset.range 62, x k ^ 2 = 62 * (2 ^ 40) ^ 2 := by
      rw [Finset.sum_congr rfl fun k hk => by rw [h0 k (Finset.mem_range.mp hk)], Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    rw [a, show 1408 = 62 + 1346 from rfl, Finset.sum_range_add, b, add_assoc]

/-- **The norm in front of a part.**  Let the rounded stream `x'` before the part be the exact one, `x`, with the constant in 62 columns and short, small numbers in all others.  Then the norm gives every column divided by
`2 ^ 37`, without any error. -/
theorem stream_norm_of {x : Col} (cst : ∀ s, s < 62 → x s = 2 ^ 40) (small : ∀ s, 62 ≤ s → s < 1408 → Short (x s / 2 ^ 37) ∧ |x s| ≤ 256) {A : Arith} {x' nx : Col}
    (hx : ∀ s, s < 1408 → x' s = x s) (hn : StreamNorm A x' nx) : ∀ s, s < 1408 → nx s = x s / 2 ^ 37 := by
  obtain ⟨o, no, ho, hn⟩ := hn
  obtain ⟨R, R0, R1, hR⟩ := square_sum (x := x') (fun s hs => by rw [hx s (by omega), cst s hs]) (fun s hs hs' => by rw [hx s hs']; exact (small s hs hs').2) ho
  intro s hs
  have sh : Short (x s / 2 ^ 37) := by
    by_cases h : s < 62
    · rw [cst s h]; exact ⟨8, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact (small s (by omega) hs).1
  have := hn.stream R R1 R0 hR (k := s) (by omega) (y := x s / 2 ^ 37) (by rw [mix_low _ _ hs, hx s hs]) sh
  rwa [mix_low _ _ hs] at this

/-- a column behind the constants is short and small -/
theorem column_small (D : DataOk) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {x : Col} {σ : Val} (H : Holds (T0.own l) x σ) (z : σ 4095 = 0) (S : ∀ v, v < 2954 → Ranged (σ v) (rgV v)) {s : ℕ} (hs : 62 ≤ s) (hs' : s < 1408) :
    Short (x s / 2 ^ 37) ∧ |x s| ≤ 256 := by
  have := column_range D h1 h2 H z S hs'
  unfold rgC at this; rw [ite_eq_right (by omega)] at this
  exact ranged_short this

theorem stream_norm (D : DataOk) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {x : Col} {σ : Val} (H : Holds (T0.own l) x σ) (z : σ 4095 = 0) (S : ∀ v, v < 2954 → Ranged (σ v) (rgV v)) {A : Arith} {x' nx : Col}
    (hx : ∀ s, s < 1408 → x' s = x s) (hn : StreamNorm A x' nx) : ∀ s, s < 1408 → nx s = x s / 2 ^ 37 :=
  stream_norm_of H.cst (fun _ hs hs' => column_small D h1 h2 H z S hs hs') hx hn

end Chip
