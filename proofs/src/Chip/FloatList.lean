/-
Chip.FloatList: all units of a feed-forward part in the machine's arithmetic.  Most units pass the check of one unit; the marks of the counters are pairs of units whose gates hold
fractions: there each rounded product may differ from the exact one, but the difference of the two does not.
-/
import Chip.FloatFF

open scoped BigOperators

namespace Chip

/-- 0 or a power of one half, as a counter holds it -/
def Halving (y : ℚ) : Prop := y = 0 ∨ ∃ n : ℕ, n ≤ 80 ∧ y = 1 / 2 ^ n

/-! ### the two gates of a mark -/

/-- The gate `7 * 128 - 2 ^ m * 1024 y` and the gate `6 * 128 - …` after rounding and activation: their difference is 128 or 0, as in exact arithmetic, and both are small multiples of 4. -/
theorem mark_gates {A : Arith} {y : ℚ} (hy : Halving y) (m : ℕ) (hm : m ≤ 100) {g g' : ℚ} (h : RowRule A [896, -(2 ^ m * 1024 * y)] g) (h' : RowRule A [768, -(2 ^ m * 1024 * y)] g') :
    ∃ a b : ℤ, A.silu16 g = 4 * a ∧ A.silu16 g' = 4 * b ∧ 0 ≤ a ∧ a ≤ 224 ∧ 0 ≤ b ∧ b ≤ 224 ∧ ((a = 0 ∧ b = 0) ∨ a - b = 32) ∧
      ((4 * a - 4 * b : ℤ) : ℚ) = max (896 - 2 ^ m * 1024 * y) 0 - max (768 - 2 ^ m * 1024 * y) 0 := by
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = 2 ^ m * 1024 * y := ⟨_, rfl⟩
  rw [← ht] at h h' ⊢
  -- the size of the second term: 0, a power of two at least 4, 2, 1, or less than 1
  have cases : t = 0 ∨ (∃ k : ℕ, k ≤ 100 ∧ t = 1024 * 2 ^ k) ∨ t = 512 ∨ t = 256 ∨ t = 128 ∨ t = 64 ∨ t = 32 ∨ t = 16 ∨ t = 8 ∨ t = 4 ∨ t = 2 ∨ t = 1 ∨ (0 < t ∧ t ≤ 1 / 2) := by
    rcases hy with rfl | ⟨n, _, rfl⟩
    · left; rw [ht]; ring
    · right
      by_cases hn : n ≤ m
      · left; refine ⟨m - n, by omega, ?_⟩
        rw [ht]
        have : (2 : ℚ) ^ m = 2 ^ (m - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
        rw [this]; field_simp
      · right
        obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
        have e : t = 512 / 2 ^ d := by
          rw [ht, pow_succ, pow_add]; field_simp; norm_num
        by_cases hd : d < 10
        · interval_cases d <;> norm_num at e <;> simp only [e] <;> norm_num
        · have : (1024 : ℚ) ≤ 2 ^ d := by
            calc (1024 : ℚ) = 2 ^ 10 := by norm_num
              _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
          iterate 10 right
          refine ⟨by rw [e]; positivity, ?_⟩
          rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- sums with a second term that is a multiple of `2 ^ e`
  have ex : ∀ (c : ℚ) (e : ℤ) (u v : ℤ), c = u * (2 : ℚ) ^ e → t = v * (2 : ℚ) ^ e → |c| + |t| ≤ 2 ^ 24 * (2 : ℚ) ^ e → -126 ≤ e ∧ e ≤ 102 → Exact24 [c, -t] := by
    intro c e u v h1 h2 h3 h4
    refine exact24_of e (fun w hw => ?_) (by simpa using h3) h4.1 h4.2
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨u, h1⟩
    · rw [List.mem_singleton.mp hw]; exact ⟨-v, by rw [h2]; push_cast; ring⟩
  -- a gate with an exact, short, positive sum
  have good : ∀ {c g : ℚ} (z : ℤ), RowRule A [c, -t] g → Exact24 [c, -t] → c - t = 4 * z → 32 ≤ z → z ≤ 256 → A.silu16 g = 4 * z := by
    intro c g z hr he hs h1 h2
    have s : ([c, -t] : List ℚ).sum = 4 * z := by simp; linarith
    have sh : Short ([c, -t] : List ℚ).sum := ⟨z, 2, by rw [abs_of_nonneg (by omega)]; exact h2, by norm_num, by norm_num, by rw [s]; norm_num; ring⟩
    have q : (32 : ℚ) ≤ z := by exact_mod_cast h1
    rw [hr.short he sh, s, A.silu16_id _ (by linarith)]
  -- a gate that rounds to the full constant
  have full : ∀ {c g s : ℚ} (z : ℤ), c = 4 * z → 128 ≤ z → z ≤ 256 → g = A.rb s → |s - c| ≤ c / 600 → A.silu16 g = 4 * z := by
    intro c g s z hc h1 h2 hg hs
    have q : (128 : ℚ) ≤ z := by exact_mod_cast h1
    have sh : Short c := ⟨z, 2, by rw [abs_of_nonneg (by omega)]; exact h2, by norm_num, by norm_num, by rw [hc]; norm_num; ring⟩
    have cp : 0 < c := by rw [hc]; linarith
    rw [hg, A.rb_near c s sh (by rw [abs_of_pos cp]; exact hs), hc, A.silu16_id _ (by linarith)]
  rcases cases with h0 | ⟨k, k100, h0⟩ | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | ⟨h0, h1⟩
  · refine ⟨224, 192, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
    · exact good 224 h (ex 896 2 224 0 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num)
    · exact good 192 h' (ex 768 2 192 0 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num)
  · -- not counted yet: both gates are shut
    have p : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have low : ∀ {c g : ℚ}, 0 ≤ c → c ≤ 896 → (c = 896 ∨ c ≤ 768) → RowRule A [c, -t] g → A.silu16 g = 0 := by
      intro c g c0 c1 cmax h
      by_cases hk : k = 0 ∧ c = 896
      · -- exactly at the border: the sum is exact
        obtain ⟨rfl, rfl⟩ := hk
        have e := ex 896 7 7 8 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)
        exact A.silu16_zero _ (Or.inl (h.low e (by rw [h0]; norm_num)))
      have s1 : ([c, -t] : List ℚ).sum = c - t := by simp; ring
      have s2 : (([c, -t] : List ℚ).map abs).sum = c + t := by simp [abs_of_nonneg c0, abs_of_nonneg (show 0 ≤ t by rw [h0]; positivity)]
      have pk : (2 : ℚ) ^ k ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) k100
      obtain ⟨s, e1, e2, _⟩ := h.near (by simp) (by rw [s2, h0]; norm_num at pk ⊢; linarith)
      refine A.silu16_zero _ (Or.inl ?_)
      rw [s1, s2] at e2
      have e3 := (abs_le.mp e2).2
      have e4 : s ≤ -128 := by
        by_cases k0 : k = 0
        · have c2 : c ≤ 768 := cmax.resolve_left fun h => hk ⟨k0, h⟩
          rw [h0, k0] at e3; norm_num at e3; linarith
        · have p2 : (2 : ℚ) ≤ 2 ^ k := by
            calc (2 : ℚ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [h0] at e3; linarith
      rw [e1]
      have := A.rb_mono _ _ e4
      rwa [A.rb_short (-128) (by have := short_int (z := -128) (by norm_num); simpa using this)] at this
    refine ⟨0, 0, by rw [low (by norm_num) (by norm_num) (Or.inl rfl) h]; simp, by rw [low (by norm_num) (by norm_num) (Or.inr le_rfl) h']; simp, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨rfl, rfl⟩, ?_⟩
    rw [max_eq_right (by rw [h0]; linarith), max_eq_right (by rw [h0]; linarith)]; norm_num
  · exact ⟨96, 64, good 96 h (ex 896 2 224 128 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 64 h' (ex 768 2 192 128 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨160, 128, good 160 h (ex 896 2 224 64 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 128 h' (ex 768 2 192 64 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨192, 160, good 192 h (ex 896 2 224 32 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 160 h' (ex 768 2 192 32 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨208, 176, good 208 h (ex 896 2 224 16 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 176 h' (ex 768 2 192 16 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨216, 184, good 216 h (ex 896 2 224 8 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 184 h' (ex 768 2 192 8 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨220, 188, good 220 h (ex 896 2 224 4 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 188 h' (ex 768 2 192 4 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨222, 190, good 222 h (ex 896 2 224 2 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 190 h' (ex 768 2 192 2 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · exact ⟨223, 191, good 223 h (ex 896 2 224 1 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      good 191 h' (ex 768 2 192 1 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)) (by rw [h0]; norm_num) (by norm_num) (by norm_num),
      by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · -- the two ties
    have e1 := ex 896 1 448 1 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)
    have e2 := ex 768 1 384 1 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)
    have a1 := h.1 e1
    have b1 := h'.1 e2
    rw [h0, show ([896, -2] : List ℚ).sum = 894 by norm_num] at a1
    rw [h0, show ([768, -2] : List ℚ).sum = 766 by norm_num] at b1
    refine ⟨224, 192, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
    · rw [a1, A.rb_tie.1, A.silu16_id _ (by norm_num)]; norm_num
    · rw [b1, A.rb_tie.2.1, A.silu16_id _ (by norm_num)]; norm_num
  · have e1 := ex 896 0 896 1 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)
    have e2 := ex 768 0 768 1 (by norm_num) (by rw [h0]; norm_num) (by rw [h0]; norm_num) (by norm_num)
    have a1 := h.1 e1
    have b1 := h'.1 e2
    rw [h0] at a1 b1
    refine ⟨224, 192, full (c := 896) 224 (by norm_num) (by norm_num) (by norm_num) a1 (by norm_num [abs_of_neg]),
      full (c := 768) 192 (by norm_num) (by norm_num) (by norm_num) b1 (by norm_num [abs_of_neg]), by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), by rw [h0]; norm_num⟩
  · have at' : |t| = t := abs_of_pos h0
    obtain ⟨s, a1, a2, _⟩ := h.near (by simp) (by simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, abs_neg, at']; norm_num; linarith)
    obtain ⟨s', b1, b2, _⟩ := h'.near (by simp) (by simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, abs_neg, at']; norm_num; linarith)
    simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, abs_neg, at', add_zero] at a2 b2
    rw [abs_of_pos (show (0 : ℚ) < 896 by norm_num)] at a2
    rw [abs_of_pos (show (0 : ℚ) < 768 by norm_num)] at b2
    obtain ⟨p1, p2⟩ := abs_le.mp a2
    obtain ⟨q1, q2⟩ := abs_le.mp b2
    refine ⟨224, 192, full (c := 896) 224 (by norm_num) (by norm_num) (by norm_num) a1 (by rw [abs_le]; constructor <;> linarith),
      full (c := 768) 192 (by norm_num) (by norm_num) (by norm_num) b1 (by rw [abs_le]; constructor <;> linarith), by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num), ?_⟩
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; push_cast; ring

/-! ### a mark that takes over the column of a counter -/

/-- a multiple of `1 / 32` that is not large -/
theorem exact_mark {t1 t2 y : ℚ} {a b : ℤ} (h1 : t1 = a / 32) (h2 : t2 = b / 32) (hs : |t1| + |t2| ≤ 16) {n : ℕ} (hn : n ≤ 9) (hy : y = 1 / 2 ^ n) : Exact24 [t1, t2, -y] := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e9 : (2 : ℚ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
  have y1 : |y| ≤ 1 := by rw [hy, abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  refine exact24_of (-9) (fun t ht => ?_) ?_ (by norm_num) (by norm_num)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rw [Multiple, e9]
    rcases ht with rfl | rfl | rfl
    · exact ⟨16 * a, by rw [h1]; push_cast; ring⟩
    · exact ⟨16 * b, by rw [h2]; push_cast; ring⟩
    · refine ⟨-2 ^ (9 - n), ?_⟩
      have : (2 : ℚ) ^ 9 = 2 ^ (9 - n) * 2 ^ n := by rw [← pow_add]; congr 1; omega
      rw [hy]; push_cast
      have h9 : (512 : ℚ) = 2 ^ (9 - n) * 2 ^ n := by rw [← this]; norm_num
      rw [h9]; field_simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, e9]
    norm_num; linarith

/-- The column of a counter's old value `y` gets a mark `m` (0 or 1): the sum of the mark's two terms and `-y` is rounded, then added to `y` and rounded again; the result is the mark. -/
theorem mark_over {A : Arith} {y t1 t2 d m : ℚ} (hy : Halving y) {a b : ℤ} (h1 : t1 = a / 32) (h2 : t2 = b / 32) (hs : |t1| + |t2| ≤ 16)
    (hm : (t1 = 0 ∧ t2 = 0 ∧ m = 0) ∨ (t1 + t2 = 1 ∧ m = 1)) (hd : RowRule A [t1, t2, -y] d) {r : ℚ} (hr : RowRule A [y, d] r) : r = m := by
  have s1 : Short 1 := by simpa using short_int (z := 1) (by norm_num)
  have sum : ([t1, t2, -y] : List ℚ).sum = t1 + t2 - y := by simp; ring
  have two : (2 : ℚ) ≠ 0 := by norm_num
  rcases hm with ⟨z1, z2, rfl⟩ | ⟨z, rfl⟩
  · -- no mark: the sum is -y
    have ex : Exact24 [t1, t2, -y] ∧ Short (-y) := by
      rcases hy with rfl | ⟨n, hn, rfl⟩
      · refine ⟨exact24_of 0 (fun t ht => ⟨0, ?_⟩) (by simp [z1, z2]) (by norm_num) (by norm_num), by simpa using short_zero⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · rw [z1]; simp
        · rw [z2]; simp
        · simp
      · have e : (1 : ℚ) / 2 ^ n = 2 ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast]; simp
        refine ⟨exact24_of (-(n : ℤ)) (fun t ht => ?_) ?_ (by omega) (by omega), (show Short (1 / 2 ^ n) from ⟨1, -(n : ℤ), by norm_num, by omega, by omega, by rw [e]; simp⟩).neg⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨0, by rw [z1]; simp⟩
          · exact ⟨0, by rw [z2]; simp⟩
          · exact ⟨-1, by rw [e]; push_cast; ring⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, z1, z2, abs_zero, e]
          rw [abs_of_pos (by positivity)]
          have : (0 : ℚ) < 2 ^ (-(n : ℤ)) := by positivity
          linarith
    have := hd.short ex.1 (by rw [sum, z1, z2]; simpa using ex.2)
    rw [sum, z1, z2] at this
    have e : d = -y := by rw [this]; ring
    rw [e] at hr
    rw [hr.pair (by simpa using ex.2.neg) ex.2 (by rw [add_neg_cancel]; exact short_zero), add_neg_cancel]
  · rcases hy with rfl | ⟨n, hn, hy⟩
    · -- the counter reads 0
      have ex : Exact24 [t1, t2, -0] := by
        refine exact24_of (-5) (fun t ht => ?_) ?_ (by norm_num) (by norm_num)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨a, by rw [h1]; norm_num; ring⟩
          · exact ⟨b, by rw [h2]; norm_num; ring⟩
          · exact ⟨0, by simp⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, neg_zero, abs_zero]; norm_num; linarith
      have := hd.short ex (by rw [sum, z, sub_zero]; exact s1)
      rw [sum, z, sub_zero] at this
      rw [this] at hr
      rw [hr.pair short_zero s1 (by rwa [zero_add]), zero_add]
    · have yp : 0 < y := by rw [hy]; positivity
      by_cases h9 : n ≤ 9
      · have ex := exact_mark h1 h2 hs h9 hy
        by_cases h8 : n = 9
        · subst h8
          have e4 := hd.1 ex
          rw [sum, z, hy] at e4
          have : d = 1 := by rw [e4, show (1 : ℚ) - 1 / 2 ^ 9 = 511 / 512 by norm_num]; exact A.rb_tie.2.2.1
          rw [this, hy] at hr
          have q4 := hr.1 (exact24_of (-9) (fun t ht => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl
            · exact ⟨1, by norm_num⟩
            · exact ⟨512, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num))
          rw [q4, show ([1 / 2 ^ 9, 1] : List ℚ).sum = 513 / 512 by norm_num]; exact A.rb_tie.2.2.2
        · have sh : Short (1 - y) := by
            refine ⟨2 ^ n - 1, -(n : ℤ), ?_, by omega, by omega, ?_⟩
            · have p1 : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
              have p2 : (2 : ℤ) ^ n ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
              rw [abs_of_nonneg (by omega)]; norm_num at p2; omega
            · rw [hy, zpow_neg, zpow_natCast]; push_cast; field_simp
          have := hd.short ex (by rw [sum, z]; exact sh)
          rw [sum, z] at this
          rw [this] at hr
          have sy : Short y := by rw [hy]; exact ⟨1, -(n : ℤ), by norm_num, by omega, by omega, by rw [zpow_neg, zpow_natCast]; simp⟩
          rw [hr.pair sy sh (by rw [add_sub_cancel]; exact s1), add_sub_cancel]
      · -- a tiny old value
        have y10 : y ≤ 1 / 1024 := by
          rw [hy, show (1024 : ℚ) = 2 ^ 10 by norm_num]
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
        have sz : (([t1, t2, -y] : List ℚ).map abs).sum ≤ 17 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, abs_of_pos yp]; linarith
        obtain ⟨s, e1, e2, _⟩ := hd.bound (m := 3) (by simp) (by norm_num) (sz.trans (by norm_num))
        have e3 : |s - (1 - y)| ≤ 68 / 2 ^ 23 := by
          rw [sum, z] at e2
          refine e2.trans ?_
          generalize (([t1, t2, -y] : List ℚ).map abs).sum = q at sz ⊢
          norm_num; linarith
        have : d = 1 := by
          rw [e1]
          refine A.rb_near 1 s s1 ?_
          have t : s - 1 = (s - (1 - y)) - y := by ring
          rw [t]
          refine (abs_sub _ _).trans ?_
          rw [abs_of_pos yp, abs_one]
          norm_num at e3 ⊢; linarith
        rw [this] at hr
        obtain ⟨s', q1, q2, _⟩ := hr.bound (m := 2) (by simp) (by norm_num) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_one, abs_of_pos yp]; norm_num; linarith)
        have q3 : |s' - (y + 1)| ≤ 6 / 2 ^ 23 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_one, abs_of_pos yp] at q2
          refine q2.trans ?_
          norm_num; linarith
        rw [q1]
        refine A.rb_near 1 _ s1 ?_
        have t : s' - 1 = (s' - (y + 1)) + y := by ring
        rw [t]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos yp, abs_one]; norm_num at y10 q3 ⊢; linarith

end Chip
