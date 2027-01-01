/-
Chip.LibSampler: how a library chooses the next token, line by line, in 32 bits.  The main proof uses seven rules, (S1) to (S7), about the sampler (`SamplerRules`); here they are proven from the single operations and from three
values of the exponential that can be tested for every 32-bit number.
The code: `TemperatureLogitsWarper` (generation/logits_process.py of transformers 5.27.1), and the softmax of PyTorch, which `generate` calls for the scores that come out of it.

The rules speak about all scores up to `2 ^ 20`, not about one run.  So the format has its true lower end here: results below `2 ^ -126` lose digits or become 0, as they do on a machine.
-/
import Chip.LibOp
import Chip.Sampler

open scoped BigOperators

namespace Chip

/-! ### the definitions -/

/-- **The 32-bit number that stands for `x`** (IEEE 754): `x` rounded to 24 significant bits, and below `2 ^ -126` to a whole multiple of `2 ^ -149`, the smallest positive number of the format; to the nearest, and in the middle between
two to the even one.  An addition, a product or a division of two 32-bit numbers gives `round32` of the true value.  (The greatest number of the format lies near `2 ^ 128`.  Nothing in this file comes near it: the scores are at
most `2 ^ 20`, and the temperature is at least `2 ^ -16`.) -/
def round32 (x : ℚ) : ℚ := if |x| < 1 / 2 ^ 126 then near (x * 2 ^ 149) / 2 ^ 149 else roundP 24 x

/-- **What a library multiplies with to divide by `d`**, a number that is the same for all tokens: the true inverse, when it divides, so that only the quotient is rounded; or the inverse rounded to 32 bits. -/
def Over32 (d c : ℚ) : Prop := c = 1 / d ∨ c = round32 (1 / d)

/-- `g` is the greatest of the numbers `z t`, `t < V` -/
def Greatest (V : ℕ) (z : ℕ → ℚ) (g : ℚ) : Prop := (∃ t, t < V ∧ z t = g) ∧ ∀ t, t < V → z t ≤ g

/-- **The lines that make the arguments of the exponential**, in the order of the published code: first the division by the temperature, then the difference to the greatest.  `y`: the scores of `V` tokens; `θ`: the temperature;
`c` stands for 1 divided by it; `z`: the divided scores; `g`: the greatest of them; `a`: the arguments. -/
structure ArgLines (V : ℕ) (θ : ℚ) (y a : ℕ → ℚ) (c : ℚ) (z : ℕ → ℚ) (g : ℚ) : Prop where
  /-- `self.temperature`, a number of the program, goes to 32 bits; the division by it is the same for all tokens … -/
  inv : Over32 (round32 θ) c
  /-- … `scores / self.temperature` -/
  divided : ∀ t, t < V → z t = round32 (y t * c)
  /-- the softmax looks for the greatest number … -/
  top : Greatest V z g
  /-- … and takes it away from every one -/
  diff : ∀ t, t < V → a t = round32 (z t - g)

/-- `a` are the arguments that a library finds for the scores `y` at the temperature `θ` -/
def LibArg (V : ℕ) (θ : ℚ) (y a : ℕ → ℚ) : Prop := ∃ c z g, ArgLines V θ y a c z g

/-- **The last lines of the softmax**: `s` is the sum of the `V` numbers `e t`, in any order, and every one of them is divided by it, or multiplied with its rounded inverse.  Were `s` 0, nothing would be said about the results. -/
def LibShare (V : ℕ) (e p : ℕ → ℚ) : Prop := ∃ s, Sum32 (Lim Op32) ((List.range V).map e) s ∧ (s ≠ 0 → ∃ c, Over32 s c ∧ ∀ t, t < V → p t = round32 (e t * c))

/-- **A sampler as a library computes it**, for `V` tokens and temperatures up to `T0`: the arguments, the exponential, and the division by the sum.  Three things are assumed about the exponential, and each can be tested for every
32-bit number. -/
structure LibSampler (V : ℕ) (T0 : ℚ) (S : Sampler) : Prop where
  arg : ∀ θ y, Temp T0 θ → Modest V y → LibArg V θ y (S.arg θ y)
  exp_zero : S.exp 0 = 1
  exp_unit : ∀ x, x ≤ 0 → 0 ≤ S.exp x ∧ S.exp x ≤ 1
  exp_under : ∀ x, x ≤ -128 → S.exp x = 0
  share : ∀ e, (∀ t, t < V → 0 ≤ e t ∧ e t ≤ 1) → LibShare V e (S.norm e)

/-! ### rounding to the format -/

theorem round32_zero : round32 0 = 0 := by
  unfold round32
  rw [ite_eq_left (by norm_num), zero_mul, show (0 : ℚ) = ((0 : ℤ) : ℚ) by norm_num, near_int]; norm_num

/-- above the lower end of the format the error is at most one part in `2 ^ 24` -/
theorem round32_normal {x : ℚ} (h : 1 / 2 ^ 126 ≤ |x|) : |round32 x - x| ≤ |x| / 2 ^ 24 := by
  unfold round32; rw [ite_eq_right (not_lt.mpr h)]; exact roundP_close 24 x

theorem round32_close (x : ℚ) : |round32 x - x| ≤ |x| / 2 ^ 24 + 1 / 2 ^ 150 := by
  by_cases h : |x| < 1 / 2 ^ 126
  · unfold round32; rw [ite_eq_left h]
    have a := (near_spec (x * 2 ^ 149)).1
    have e : near (x * 2 ^ 149) / 2 ^ 149 - x = -(x * 2 ^ 149 - near (x * 2 ^ 149)) / 2 ^ 149 := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos (show (0 : ℚ) < 2 ^ 149 by positivity)]
    have b := div_le_div_of_nonneg_right a (show (0 : ℚ) ≤ 2 ^ 149 by positivity)
    have c : (1 : ℚ) / 2 / 2 ^ 149 = 1 / 2 ^ 150 := by norm_num
    rw [c] at b
    exact b.trans (le_add_of_nonneg_left (by positivity))
  · exact (round32_normal (not_lt.mp h)).trans (le_add_of_nonneg_right (by positivity))

/-- the lower end of the normal numbers is a number with few bits -/
theorem bits24_low : Bits24 (1 / 2 ^ 126) := ⟨1, -126, by norm_num, by norm_num⟩

/-- rounding to 24 bits keeps the order -/
theorem roundP24_mono {x x' : ℚ} (h : x ≤ x') : roundP 24 x ≤ roundP 24 x' := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  by_contra hc
  have hc := not_le.mp hc
  have i := ieee32_round x
  have i' := ieee32_round x'
  have a := sq_le_sq.mpr (i.near _ i'.bits)
  have b := sq_le_sq.mpr (i'.near _ i.bits)
  generalize roundP 24 x = y at *
  generalize roundP 24 x' = y' at *
  have a' : (y - y') * (y + y' - 2 * x) ≤ 0 := by linarith [show (y - x) ^ 2 - (y' - x) ^ 2 = (y - y') * (y + y' - 2 * x) by ring]
  have b' : 0 ≤ (y - y') * (y + y' - 2 * x') := by linarith [show (y - x') ^ 2 - (y' - x') ^ 2 = (y - y') * (y + y' - 2 * x') by ring]
  have d : 0 < y - y' := by linarith
  have a2 := nonpos_of_mul_nonpos_right a' d
  have b2 := nonneg_of_mul_nonneg_right b' d
  linarith

/-- **Rounding to the format keeps the order.** -/
theorem round32_mono {x x' : ℚ} (h : x ≤ x') : round32 x ≤ round32 x' := by
  have two : (0 : ℚ) < 2 ^ 149 := by positivity
  have e23 : (1 : ℚ) / 2 ^ 126 = ((8388608 : ℤ) : ℚ) / 2 ^ 149 := by norm_num
  have e23' : -((1 : ℚ) / 2 ^ 126) = ((-8388608 : ℤ) : ℚ) / 2 ^ 149 := by norm_num
  -- rounding does not cross the two ends
  have up : ∀ x : ℚ, 1 / 2 ^ 126 ≤ x → 1 / 2 ^ 126 ≤ roundP 24 x := by
    intro x h; have := roundP24_mono h; rwa [roundP_exact (by norm_num) bits24_low] at this
  have down : ∀ x : ℚ, x ≤ -(1 / 2 ^ 126) → roundP 24 x ≤ -(1 / 2 ^ 126) := by
    intro x h; have := roundP24_mono h; rwa [roundP_exact (by norm_num) bits24_low.neg] at this
  have small : ∀ x : ℚ, |x| < 1 / 2 ^ 126 → -(1 / 2 ^ 126) ≤ (near (x * 2 ^ 149) : ℚ) / 2 ^ 149 ∧ (near (x * 2 ^ 149) : ℚ) / 2 ^ 149 ≤ 1 / 2 ^ 126 := by
    intro x h
    obtain ⟨h1, h2⟩ := abs_lt.mp h
    rw [e23'] at h1 ⊢
    rw [e23] at h2 ⊢
    have a := near_mono (x := ((-8388608 : ℤ) : ℚ)) (y := x * 2 ^ 149) (by rw [div_lt_iff₀ two] at h1; exact h1.le)
    have b := near_mono (x := x * 2 ^ 149) (y := ((8388608 : ℤ) : ℚ)) (by rw [lt_div_iff₀ two] at h2; exact h2.le)
    rw [near_int] at a b
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast a) two.le, div_le_div_of_nonneg_right (by exact_mod_cast b) two.le⟩
  unfold round32
  by_cases h1 : |x| < 1 / 2 ^ 126 <;> by_cases h2 : |x'| < 1 / 2 ^ 126
  · rw [ite_eq_left h1, ite_eq_left h2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast near_mono (mul_le_mul_of_nonneg_right h two.le)) two.le
  · rw [ite_eq_left h1, ite_eq_right h2]
    have : 1 / 2 ^ 126 ≤ x' := by
      rcases le_abs.mp (not_lt.mp h2) with c | c
      · exact c
      · have := (abs_lt.mp h1).1; linarith
    exact (small x h1).2.trans (up x' this)
  · rw [ite_eq_right h1, ite_eq_left h2]
    have : x ≤ -(1 / 2 ^ 126) := by
      rcases le_abs.mp (not_lt.mp h1) with c | c
      · have := (abs_lt.mp h2).2; linarith
      · linarith
    exact (down x this).trans (small x' h2).1
  · rw [ite_eq_right h1, ite_eq_right h2]; exact roundP24_mono h

theorem round32_nonpos {x : ℚ} (h : x ≤ 0) : round32 x ≤ 0 := by have := round32_mono h; rwa [round32_zero] at this

/-! ### the arguments -/

/-- what the library multiplies with is right to one part in `2 ^ 22` -/
theorem over_close {θ c : ℚ} (h0 : 1 / 2 ^ 16 ≤ θ) (h1 : θ ≤ 2 ^ 100) (h : Over32 (round32 θ) c) : 0 < c ∧ |c - 1 / θ| ≤ 1 / θ * (1 / 2 ^ 22) := by
  have θ0 : 0 < θ := lt_of_lt_of_le (by norm_num) h0
  have t := round32_normal (x := θ) (by rw [abs_of_pos θ0]; refine le_trans ?_ h0; norm_num)
  obtain ⟨T, hT⟩ : ∃ T, T = round32 θ := ⟨_, rfl⟩
  rw [← hT] at t h
  rw [abs_of_pos θ0] at t
  obtain ⟨t1, t2⟩ := abs_le.mp t
  have T0 : 0 < T := by norm_num at *; linarith
  have T1 : T ≤ 2 ^ 101 := by norm_num at *; linarith
  have i0 : 0 < 1 / T := one_div_pos.mpr T0
  have i1 : 1 / 2 ^ 126 ≤ 1 / T := one_div_le_one_div_of_le T0 (T1.trans (by norm_num))
  have j0 : 0 < 1 / θ := one_div_pos.mpr θ0
  have e : 1 / θ * θ = 1 := one_div_mul_cancel (ne_of_gt θ0)
  have a : 1 / T ≤ 1 / θ * (1 + 1 / 2 ^ 23) := by
    rw [div_le_iff₀ T0]
    have := mul_le_mul_of_nonneg_left (show θ * (1 - 1 / 2 ^ 24) ≤ T by linarith) (mul_nonneg j0.le (show (0 : ℚ) ≤ 1 + 1 / 2 ^ 23 by norm_num))
    rw [show 1 / θ * (1 + 1 / 2 ^ 23) * (θ * (1 - 1 / 2 ^ 24)) = (1 / θ * θ) * ((1 + 1 / 2 ^ 23) * (1 - 1 / 2 ^ 24)) by ring, e] at this
    exact le_trans (by norm_num) this
  have b : 1 / θ * (1 - 1 / 2 ^ 23) ≤ 1 / T := by
    rw [le_div_iff₀ T0]
    have := mul_le_mul_of_nonneg_left (show T ≤ θ * (1 + 1 / 2 ^ 24) by linarith) (mul_nonneg j0.le (show (0 : ℚ) ≤ 1 - 1 / 2 ^ 23 by norm_num))
    rw [show 1 / θ * (1 - 1 / 2 ^ 23) * (θ * (1 + 1 / 2 ^ 24)) = (1 / θ * θ) * ((1 - 1 / 2 ^ 23) * (1 + 1 / 2 ^ 24)) by ring, e] at this
    exact this.trans (by norm_num)
  have k : |c - 1 / T| ≤ 1 / T / 2 ^ 24 := by
    rcases h with rfl | rfl
    · rw [sub_self, abs_zero]; positivity
    · have := round32_normal (x := 1 / T) (by rw [abs_of_pos i0]; exact i1)
      rwa [abs_of_pos i0] at this
  clear hT i1 h h0 h1 e t t1 t2
  generalize 1 / T = i at *
  generalize 1 / θ = j at *
  obtain ⟨k1, k2⟩ := abs_le.mp k
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- what follows for the arguments -/
theorem ArgLines.rules {V : ℕ} {θ : ℚ} {y a : ℕ → ℚ} {c : ℚ} {z : ℕ → ℚ} {g : ℚ} (h : ArgLines V θ y a c z g) (h0 : 1 / 2 ^ 16 ≤ θ) (h1 : θ ≤ 2 ^ 100) :
    (∀ t, t < V → a t ≤ 0) ∧ ∀ w, w < V → (∀ t, t < V → y t ≤ y w) → a w = 0 ∧ ∀ t, t < V → |a t - (y t - y w) / θ| ≤ (|y t| + |y w|) / (2 ^ 20 * θ) + 1 / 2 ^ 140 := by
  obtain ⟨c0, c1⟩ := over_close h0 h1 h.inv
  have θ0 : 0 < θ := lt_of_lt_of_le (by norm_num) h0
  refine ⟨fun t ht => by rw [h.diff t ht]; exact round32_nonpos (sub_nonpos.mpr (h.top.2 t ht)), fun w hw hm => ?_⟩
  -- the token with the greatest score has the greatest number behind the division
  have gw : g = z w := by
    obtain ⟨⟨t, ht, e⟩, top⟩ := h.top
    exact le_antisymm (by rw [← e, h.divided t ht, h.divided w hw]; exact round32_mono (mul_le_mul_of_nonneg_right (hm t ht) c0.le)) (top w hw)
  have d := h.diff
  rw [gw] at d
  refine ⟨by rw [d w hw, sub_self, round32_zero], fun t ht => ?_⟩
  have j0 : 0 < 1 / θ := one_div_pos.mpr θ0
  -- each divided score is right to one part in `2 ^ 21`, but for the lower end of the format
  have near : ∀ t, t < V → |z t - y t * (1 / θ)| ≤ |y t| * (1 / θ) * (1 / 2 ^ 21) + 1 / 2 ^ 150 := by
    intro t ht
    have a := round32_close (y t * c)
    rw [← h.divided t ht] at a
    have b : |y t * c - y t * (1 / θ)| ≤ |y t| * (1 / θ) * (1 / 2 ^ 22) := by
      rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
    have s : |y t * c| ≤ |y t| * (1 / θ) * (1 + 1 / 2 ^ 22) := by
      have := abs_add_le (y t * c - y t * (1 / θ)) (y t * (1 / θ))
      rw [sub_add_cancel, abs_mul (y t) (1 / θ), abs_of_pos j0] at this; linarith
    have := abs_sub_le (z t) (y t * c) (y t * (1 / θ))
    have p := mul_nonneg (abs_nonneg (y t)) j0.le
    generalize |y t| * (1 / θ) = P at *
    norm_num at *; linarith
  have n1 := near t ht
  have n2 := near w hw
  have n3 := round32_close (z t - z w)
  rw [← d t ht] at n3
  rw [div_eq_mul_one_div _ θ]
  have p1 := mul_nonneg (abs_nonneg (y t)) j0.le
  have p2 := mul_nonneg (abs_nonneg (y w)) j0.le
  have q : (|y t| + |y w|) / (2 ^ 20 * θ) = (|y t| * (1 / θ) + |y w| * (1 / θ)) * (1 / 2 ^ 20) := by field_simp
  have s1 : |z t - z w| ≤ |y t| * (1 / θ) * (1 + 1 / 2 ^ 21) + |y w| * (1 / θ) * (1 + 1 / 2 ^ 21) + 1 / 2 ^ 149 := by
    have r1 := abs_sub (z t) (z w)
    have r2 := abs_add_le (z t - y t * (1 / θ)) (y t * (1 / θ))
    have r3 := abs_add_le (z w - y w * (1 / θ)) (y w * (1 / θ))
    rw [sub_add_cancel, abs_mul (y t) (1 / θ), abs_of_pos j0] at r2
    rw [sub_add_cancel, abs_mul (y w) (1 / θ), abs_of_pos j0] at r3
    have : (1 : ℚ) / 2 ^ 150 + 1 / 2 ^ 150 = 1 / 2 ^ 149 := by norm_num
    linarith
  have e : |a t - (y t - y w) * (1 / θ)| ≤ |a t - (z t - z w)| + (|z t - y t * (1 / θ)| + |z w - y w * (1 / θ)|) := by
    have r1 := abs_sub_le (a t) (z t - z w) ((y t - y w) * (1 / θ))
    have r2 : |z t - z w - (y t - y w) * (1 / θ)| ≤ |z t - y t * (1 / θ)| + |z w - y w * (1 / θ)| := by
      rw [show z t - z w - (y t - y w) * (1 / θ) = (z t - y t * (1 / θ)) - (z w - y w * (1 / θ)) by ring]; exact abs_sub _ _
    linarith
  rw [q]
  generalize |y t| * (1 / θ) = P at *
  generalize |y w| * (1 / θ) = Q at *
  norm_num at *; linarith

/-! ### the sum is not 0 -/

/-- numbers between 0 and 1, one of them 1: their sum in 32 bits is not 0, so the division by it makes sense -/
theorem share_sum {V : ℕ} (hV : V ≤ 2 ^ 21) {e : ℕ → ℚ} {s : ℚ} (hs : Sum32 (Lim Op32) ((List.range V).map e) s) (he : ∀ t, t < V → 0 ≤ e t ∧ e t ≤ 1) (h1 : ∃ u, u < V ∧ e u = 1) : 0 < s := by
  obtain ⟨ts, hts⟩ : ∃ ts, ts = (List.range V).map e := ⟨_, rfl⟩
  rw [← hts] at hs
  have pos : ∀ t ∈ ts, 0 ≤ t := by
    intro t ht; rw [hts] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact (he u (List.mem_range.mp hu)).1
  have ab : (ts.map abs).sum = ts.sum := by
    congr 1
    exact (List.map_congr_left fun t ht => abs_of_nonneg (pos t ht)).trans (List.map_id _)
  have one : 1 ≤ ts.sum := by
    obtain ⟨u, hu, e1⟩ := h1
    have mem : (1 : ℚ) ∈ ts := by rw [hts]; exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, e1⟩
    exact List.single_le_sum pos 1 mem
  have nV : nz ts ≤ V := by unfold nz; refine (List.length_filter_le _ _).trans ?_; rw [hts, List.length_map, List.length_range]
  have n : (nz ts : ℚ) ≤ 2097152 := by exact_mod_cast nV.trans hV
  have top : ts.sum ≤ 2 ^ 126 := by
    have : ∀ t ∈ ts, t ≤ 1 := by
      intro t ht; rw [hts] at ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact (he u (List.mem_range.mp hu)).2
    have a := List.sum_le_length_nsmul ts 1 this
    have l : (ts.length : ℚ) ≤ 2097152 := by rw [hts, List.length_map, List.length_range]; exact_mod_cast hV
    rw [nsmul_eq_mul, mul_one] at a
    exact a.trans (l.trans (by norm_num))
  have b := pow_bound (u := 1 / 2 ^ 23) (n := nz ts) (by norm_num) (by rw [show (1 : ℚ) / 2 ^ 23 = 1 / 8388608 by norm_num]; linarith)
  have c : 1 / (1 - (nz ts : ℚ) * (1 / 2 ^ 23)) ≤ 1 + 1 / 2 := by
    rw [show (1 : ℚ) / 2 ^ 23 = 1 / 8388608 by norm_num, div_le_iff₀ (by linarith)]; linarith
  have d := hs.closeL (by rw [ab]; exact top) ((nV.trans hV).trans (by norm_num))
  unfold sizesL at d
  rw [ab] at d
  have f := (abs_le.mp d).1
  have m : (nz ts : ℚ) / 2 ^ 101 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; exact n.trans (by norm_num)
  have g := mul_le_mul (show (1 + 1 / 2 ^ 23 : ℚ) ^ nz ts - 1 ≤ 1 / 2 by linarith) (show ts.sum + nz ts / 2 ^ 101 ≤ ts.sum + 1 / 2 by linarith) (by positivity) (by norm_num)
  linarith

/-! ### the seven rules -/

/-- **The seven rules hold**: a sampler that a library computes line by line follows `SamplerRules`, the rules that the main proof uses, for up to `2 ^ 21` tokens. -/
theorem LibSampler.rules {V : ℕ} {T0 : ℚ} {S : Sampler} (h : LibSampler V T0 S) (hV : V ≤ 2 ^ 21 := by norm_num) (hT : T0 ≤ 2 ^ 100 := by norm_num) : SamplerRules S V T0 := by
  have arg : ∀ θ y, Temp T0 θ → Modest V y → (∀ t, t < V → S.arg θ y t ≤ 0) ∧
      ∀ w, w < V → (∀ t, t < V → y t ≤ y w) → S.arg θ y w = 0 ∧ ∀ t, t < V → |S.arg θ y t - (y t - y w) / θ| ≤ (|y t| + |y w|) / (2 ^ 20 * θ) + 1 / 2 ^ 140 := by
    intro θ y hθ hy
    obtain ⟨c, z, g, a⟩ := h.arg θ y hθ hy
    exact a.rules hθ.1 (hθ.2.trans hT)
  refine ⟨fun θ y w hθ hy hw hm => ((arg θ y hθ hy).2 w hw hm).1, fun θ y t hθ hy ht => (arg θ y hθ hy).1 t ht, fun θ y t w hθ hy ht hw hm => ((arg θ y hθ hy).2 w hw hm).2 t ht, h.exp_zero, h.exp_unit,
    h.exp_under, fun e he h1 t ht h0 => ?_⟩
  obtain ⟨s, hs, hp⟩ := h.share e he
  obtain ⟨c, _, hc⟩ := hp (ne_of_gt (share_sum hV hs he h1))
  rw [hc t ht, h0, zero_mul, round32_zero]

/-! ### such a sampler exists -/

theorem greatest_exists {V : ℕ} (hV : 0 < V) (z : ℕ → ℚ) : ∃ g, Greatest V z g := by
  obtain ⟨w, hw, h⟩ := Finset.exists_max_image (Finset.range V) z ⟨0, Finset.mem_range.mpr hV⟩
  exact ⟨z w, ⟨w, Finset.mem_range.mp hw, rfl⟩, fun t ht => h t (Finset.mem_range.mpr ht)⟩

/-- three steps in the place of the exponential: 1 at 0, a half below 0, and 0 from -128 down -/
def expSteps (x : ℚ) : ℚ := if x = 0 then 1 else if -128 < x then 1 / 2 else 0

/-- **There is such a sampler**, for every number of tokens and all temperatures. -/
theorem libSampler_exists {V : ℕ} (hV : 0 < V) (T0 : ℚ) : ∃ S, LibSampler V T0 S := by
  have arg : ∀ (θ : ℚ) (y : ℕ → ℚ), ∃ a, LibArg V θ y a := by
    intro θ y
    obtain ⟨g, hg⟩ := greatest_exists hV fun t => round32 (y t * (1 / round32 θ))
    exact ⟨fun t => round32 (round32 (y t * (1 / round32 θ)) - g), _, _, g, ⟨Or.inl rfl, fun _ _ => rfl, hg, fun _ _ => rfl⟩⟩
  have share : ∀ e : ℕ → ℚ, ∃ p, LibShare V e p := fun e =>
    ⟨fun t => round32 (e t * (1 / sumLeft ((List.range V).map e))), _, sumLeft_lim _, fun _ => ⟨_, Or.inl rfl, fun _ _ => rfl⟩⟩
  choose a ha using arg
  choose p hp using share
  refine ⟨⟨a, expSteps, p⟩, ⟨fun θ y _ _ => ha θ y, ?_, fun x _ => ?_, fun x hx => ?_, fun e _ => hp e⟩⟩
  · show expSteps 0 = 1
    unfold expSteps; exact ite_eq_left rfl
  · show 0 ≤ expSteps x ∧ expSteps x ≤ 1
    unfold expSteps; split_ifs <;> norm_num
  · show expSteps x = 0
    unfold expSteps; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

end Chip
