/-
Chip.LongHead: tool calls with many tokens.  The counter of caught text is kept as a number 128 / 2 ^ k.  Behind more than 80 tokens this number is too small to stay exact in 16 bits on its way through the model, and in very long calls
it falls below the range of the format.  But no unit can tell it from 0 then: the 80 marks that are made from it are 1 in both cases.  So the machine's run is still an exact run, namely the one in which the row of this counter is empty from
the 81st token on.  This file has the head of the counter.
-/
import Chip.FloatTab

open scoped BigOperators

namespace Chip

/-! ### small numbers, rounded to 16 bits -/

theorem short_half {k : ℕ} (hk : k ≤ 120) : Short (1 / 2 ^ k) := ⟨1, -(k : ℤ), by norm_num, by omega, by omega, by rw [zpow_neg, zpow_natCast]; push_cast; rw [one_mul, one_div]⟩

/-- a number that is at most a power of one half, up to a small relative error, is at most this power when it is rounded -/
theorem Arith.cap (A : Arith) {w : ℚ} {k : ℕ} (hk : k ≤ 120) (h : w ≤ 1 / 2 ^ k * (1 + 1 / 600)) : A.rb w ≤ 1 / 2 ^ k := by
  have p : (0 : ℚ) < 1 / 2 ^ k := by positivity
  have := A.rb_mono _ _ h
  rwa [A.rb_near (1 / 2 ^ k) (1 / 2 ^ k * (1 + 1 / 600)) (short_half hk) (by rw [abs_of_pos p, show 1 / 2 ^ k * (1 + 1 / 600) - 1 / 2 ^ k = (1 : ℚ) / 2 ^ k / 600 by ring, abs_of_pos (by positivity)])] at this

theorem Arith.floor (A : Arith) {w : ℚ} {k : ℕ} (hk : k ≤ 120) (h : -(1 / 2 ^ k) ≤ w) : -(1 / 2 ^ k) ≤ A.rb w := by
  have := A.rb_mono _ _ h
  rwa [A.rb_short _ (short_half hk).neg] at this

/-- a row with one product that is small -/
theorem RowRule.small {A : Arith} {ts : List ℚ} {out : ℚ} (h : RowRule A ts out) (hn : nz ts ≤ 1) (hs : (ts.map abs).sum = |ts.sum|) {a b : ℕ} (ha : a ≤ 119) (hb : b ≤ 100) (h0 : -(1 / 2 ^ (a + 1)) ≤ ts.sum) (h1 : ts.sum ≤ 1 / 2 ^ b) :
    -(1 / 2 ^ a) ≤ out ∧ out ≤ 1 / 2 ^ b := by
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1 / 2 ^ (a + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ, Q = 1 / 2 ^ b := ⟨_, rfl⟩
  have P0 : 1 / 2 ^ 120 ≤ P := by rw [hP]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have P1 : P ≤ 1 := by rw [hP]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have Q0 : 1 / 2 ^ 100 ≤ Q := by rw [hQ]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have Q1 : Q ≤ 1 := by rw [hQ]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have P2 : (1 : ℚ) / 2 ^ a = 2 * P := by rw [hP, pow_succ]; field_simp
  rw [← hP] at h0
  rw [← hQ] at h1
  have size : |ts.sum| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨s, e1, e2⟩ := h.2 (by rw [hs]; exact size.trans (by norm_num)) (hn.trans (by norm_num))
  rw [hs] at e2
  have n1 : (nz ts : ℚ) ≤ 1 := by exact_mod_cast hn
  have pw : (1 + 1 / 2 ^ 23 : ℚ) ^ nz ts - 1 ≤ 1 / 2 ^ 23 := by
    have := pow_le_pow_right₀ (a := (1 + 1 / 2 ^ 23 : ℚ)) (by norm_num) hn
    rw [pow_one] at this; linarith
  have e3 : |s - ts.sum| ≤ 1 / 2 ^ 23 * (|ts.sum| + 1 / 2 ^ 100) := by
    refine e2.trans (mul_le_mul pw ?_ (add_nonneg (abs_nonneg _) (by positivity)) (by norm_num))
    have := div_le_div_of_nonneg_right n1 (show (0 : ℚ) ≤ 2 ^ 100 by positivity)
    linarith
  obtain ⟨c1, c2⟩ := abs_le.mp e3
  have bound : -(2 * P) ≤ s ∧ s ≤ Q * (1 + 1 / 600) ∨ ts.sum ≤ 0 ∧ -(2 * P) ≤ s ∧ s ≤ 1 / 2 ^ 100 := by
    rcases le_total 0 ts.sum with h | h
    · left; rw [abs_of_nonneg h] at c1 c2
      norm_num at c1 c2 P0 Q0 ⊢; constructor <;> linarith
    · right; rw [abs_of_nonpos h] at c1 c2
      norm_num at c1 c2 P0 Q0 ⊢; exact ⟨h, by linarith, by linarith⟩
  rw [e1]
  constructor
  · refine A.floor (by omega) ?_
    rw [P2]; rcases bound with h | h
    · exact h.1
    · exact h.2.1
  · refine A.cap (by omega) ?_
    rw [← hQ]; rcases bound with h | h
    · exact h.2
    · refine h.2.2.trans ?_; norm_num at Q0 ⊢; linarith

/-- the factor of a norm when the mean of the squares is at least `4 ^ k` -/
theorem factor_small {f m : ℚ} {k : ℕ} (h : |f ^ 2 * (m + 1 / 10 ^ 6) - 1| ≤ 1 / 4096) (hm : (2 : ℚ) ^ (2 * k) ≤ m) : f ≤ (1 + 1 / 4096) / 2 ^ k := by
  have p : (0 : ℚ) < 2 ^ k := by positivity
  by_contra hc
  have hc := not_le.mp hc
  rw [div_lt_iff₀ p] at hc
  have h2 := (abs_le.mp h).2
  have q : (1 + 1 / 4096 : ℚ) ^ 2 < (f * 2 ^ k) ^ 2 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have e : (f * 2 ^ k) ^ 2 = f ^ 2 * 2 ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  rw [e] at q
  have r : f ^ 2 * 2 ^ (2 * k) ≤ f ^ 2 * (m + 1 / 10 ^ 6) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg f)
  norm_num at q; linarith

/-! ### the head of the counter -/

/-- The exact state `S` and the machine's state `T` of the counter of caught text, when more than 80 tokens were caught: the row of the count is empty in the exact state and holds a small number, at most `β`, in the machine's; the row of the
constants is the same.  (A number below the range of the format may have either sign.) -/
structure KeptB (β : ℚ) (S T : St) : Prop where
  empty : ∀ c, S 0 c = 0
  rest : ∀ c, c < 128 → c ≠ 2 → T 0 c = 0
  tiny : -(1 / 2 ^ 126) ≤ T 0 2 ∧ T 0 2 ≤ β
  row1 : ((∀ c, S 1 c = 0) ∨ ∀ c, S 1 c = if c < 2 then 16777216 else 0) ∧ ∀ c, c < 128 → T 1 c = S 1 c

theorem KeptB.mono {β β' : ℚ} {S T : St} (h : KeptB β S T) (hb : β ≤ β') : KeptB β' S T := ⟨h.empty, h.rest, ⟨h.tiny.1, h.tiny.2.trans hb⟩, h.row1⟩

section
variable {A : Arith} {x : ℕ → Col} {n : ℕ} {nx : Col} {c : ℕ → RRow → ℚ} {h : List RRow} (K : HeadOk A x n nx c h)
include K

/-- **The counter behind more than 80 tokens, at a token that does not set it back.**  The machine's number stays small, and what is read is small.  The number that is there before is at most about `128 / 2 ^ 81`, or twice as much if this
token is counted. -/
theorem head_tiny {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (H : HeadRun A nx c h T T' f) (hne : kind 10 h ≠ []) (C : CrispR x n h 0)
    (hq : onR x n (kind 0 h) = [0, 1]) (hk : onR x n (kind 1 h) = [1]) (hv : ∀ c, newR x n (kind 2 h) c = if c < 2 then 16777216 else 0)
    (ha : formR (x n) (kind 6 h) 0 = 0 ∨ formR (x n) (kind 6 h) 0 = 110) (hb : formR (x n) (kind 8 h) 0 = 128) {S : St} {β : ℚ} (hS : KeptB β S (T 0))
    (hβ : β ≤ 1025 / 2 ^ 84 ∨ β ≤ 2049 / 2 ^ 84 ∧ formR (x n) (kind 6 h) 0 = 110) :
    KeptB (1025 / 2 ^ 84) (stepR x n h 0 S) (T' 0) ∧ (∀ c, stepR x n h 0 S 1 c = if c < 2 then 16777216 else 0) ∧ -(1 / 2 ^ 118) ≤ f 0 2 ∧ f 0 2 ≤ 1 / 2 ^ 88 := by
  obtain ⟨Q, Ky, hQ, hK, run⟩ := H.run
  obtain ⟨V, z, o, y, a, b, hV, hz, ha', hb', hSt, hRd, hNm, hf⟩ := run 0 (by norm_num) hne
  have ea := at_lin (fun r hr v hv => K.lin 6 (by omega) r hr v hv) ha'
  have eb := at_lin (fun r hr v hv => K.lin 8 (by omega) r hr v hv) hb'
  rw [hb] at eb
  have hp : 0 < formR (x n) (kind (8 + 0) h) 0 := by rw [show 8 + 0 = 8 from rfl, hb]; norm_num
  have ky1 : ∀ i, i < 128 → Ky i = if i = 1 then 128 else 0 := fun i hi => by
    rw [K.chan (by norm_num) (hK i hi), sharp_vec (K.nd 1 (by norm_num)) (C.key hp).1, hk]; simp
  have vv : ∀ c, c < 128 → V c = newR x n (kind 2 h) c := fun c hc => by
    rw [K.chan (by norm_num) (hV c hc), newR_chanR]
    refine silu16_part (chanR_of (P := fun y => (y = 0 ∨ y = 16777216) ∨ ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) (Or.inl (Or.inl rfl)) fun r hr hi => ?_)
    by_cases h2 : r.i < 2
    · exact Or.inl ((C.value hp r hr).1 h2)
    · exact Or.inr ((C.value hp r hr).2 (by omega))
  have st : ∀ r c, stepR x n h 0 S r c = if r ∈ onR x n (kind 1 h) then newR x n (kind 2 h) c else fade (formR (x n) (kind 6 h) 0) * S r c := fun r c => by
    unfold stepR
    simp only [show 8 + 0 = 8 from rfl, show 2 + 0 = 2 from rfl, show 6 + 0 = 6 from rfl, hb, show (0 : ℚ) < 128 by norm_num, and_true]
  have q := K.query C hQ
  have a3 : a = 0 ∨ a = 110 := by rw [ea]; exact ha
  have w1 : ∀ c, c < 128 → WellIn (T 0 1 c) := fun c hc => by
    rw [hS.row1.2 c hc]
    rcases hS.row1.1 with h | h <;> rw [h c]
    · exact Or.inl rfl
    · split_ifs
      · exact wellIn_nat (n := 16777216) (by norm_num)
      · exact Or.inl rfl
  -- row 1 takes the constants
  have s1 : ∀ c, stepR x n h 0 S 1 c = if c < 2 then 16777216 else 0 := fun c => by rw [st, hk, ite_eq_left (by simp), hv]
  have t1 : ∀ c, c < 128 → T' 0 1 c = stepR x n h 0 S 1 c := by
    intro c hc
    rw [s1, ← hv c, ← vv c hc]
    have r1 := hS.row1.2 c hc
    refine hSt.write 1 c (by norm_num) hc (w1 c hc) (by rw [eb]) ky1 (by tauto) ?_ ?_
    · rw [r1]; rcases hS.row1.1 with h | h <;> rw [h c]; split_ifs <;> norm_num
    · rw [vv c hc, hv]
      by_cases h2 : c < 2
      · right
        rw [ite_eq_left h2]
        refine ⟨Or.inr rfl, ?_⟩
        rw [r1]; rcases hS.row1.1 with h | h <;> rw [h c]
        · norm_num
        · rw [ite_eq_left h2]
      · left; exact ite_eq_right h2
  -- row 0 stays or is halved
  have s0 : ∀ c, stepR x n h 0 S 0 c = 0 := fun c => by rw [st, hk, ite_eq_right (by simp), hS.empty, mul_zero]
  have why : b ≤ -128 ∨ (∀ i, i < 128 → Ky i = 0) ∨ (∃ r0, r0 < 128 ∧ 0 ≠ r0 ∧ ∀ i, i < 128 → Ky i = if i = r0 then 128 else 0) := Or.inr (Or.inr ⟨1, by norm_num, by norm_num, ky1⟩)
  have t0 : ∀ c, c < 128 → c ≠ 2 → T' 0 0 c = 0 := by
    intro c hc hne
    have h := hS.rest c hc hne
    obtain ⟨k0, k1, _⟩ := hSt.keep 0 c (by norm_num) hc (Or.inl h) why
    rcases a3 with h' | h'
    · rw [k0 h', h]
    · have := k1 h'
      rw [h, zero_div, sub_zero, abs_zero, zero_div] at this
      exact abs_nonpos_iff.mp this
  have t2 : -(1 / 2 ^ 126) ≤ T' 0 0 2 ∧ T' 0 0 2 ≤ 1025 / 2 ^ 84 := by
    obtain ⟨p1, p2⟩ := hS.tiny
    have p3 : T 0 0 2 ≤ 2049 / 2 ^ 84 := by rcases hβ with h | ⟨h, _⟩ <;> norm_num at h ⊢ <;> linarith
    obtain ⟨k0, k1, _⟩ := hSt.low 0 2 (by norm_num) (by norm_num) p1 (by norm_num at p3 ⊢; linarith) why
    rcases a3 with h' | h'
    · have small : T 0 0 2 ≤ 1025 / 2 ^ 84 := by
        rcases hβ with h | ⟨_, h⟩
        · exact p2.trans h
        · rw [← ea, h'] at h; norm_num at h
      have := (k0 h').mono small
      exact ⟨this.1, this.le (by norm_num)⟩
    · have := (k1 h').mono (β' := 1025 / 2 ^ 84) (by norm_num at p3 ⊢; linarith)
      exact ⟨this.1, this.le (by norm_num)⟩
  refine ⟨⟨s0, t0, t2, Or.inr s1, t1⟩, s1, ?_⟩
  -- what is read
  have qq : ∀ i, i < 128 → Q i = if i = 0 ∨ i = 1 then 128 else 0 := fun i hi => by rw [q i hi, hq]; simp
  have t12 : T' 0 1 2 = 0 := by rw [t1 2 (by norm_num), s1, ite_eq_right (by norm_num)]
  have rd := fun c (hc : c < 128) (h2 : c ≠ 2) => hRd.two 0 1 (by norm_num) (by norm_num) (by norm_num) qq c hc (Or.inl (t0 c hc h2))
    (by rw [t1 c hc, s1]; split_ifs; exacts [wellIn_nat (n := 16777216) (by norm_num), Or.inl rfl]) (by rw [t0 c hc h2]) (by rw [t1 c hc, s1]; split_ifs <;> norm_num)
  have o01 : ∀ c, c < 2 → o c = 2 ^ 20 := by
    intro c hc
    obtain ⟨w, w1, w2⟩ := rd c (by omega) (by omega)
    rw [t0 c (by omega) (by omega), t1 c (by omega), s1, ite_eq_left hc] at w2
    rw [w1]
    refine A.rb_near _ w ⟨1, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩ (le_trans ?_ (show (1 : ℚ) ≤ |2 ^ 20| / 600 by norm_num [abs_of_pos]))
    norm_num at w2 ⊢; exact w2
  have o3 : ∀ c, 3 ≤ c → c < 128 → o c = 0 := by
    intro c h3 hc
    obtain ⟨w, w1, w2⟩ := rd c hc (by omega)
    rw [t0 c hc (by omega), t1 c hc, s1, ite_eq_right (by omega)] at w2
    norm_num at w2
    rw [w1, w2, A.rb_short 0 short_zero]
  have o2 : -(1 / 2 ^ 126) ≤ o 2 ∧ o 2 ≤ 1 / 2 ^ 78 := by
    obtain ⟨p1, p2⟩ := t2
    obtain ⟨w, w1, w2⟩ := hRd.low 0 1 (by norm_num) (by norm_num) (by norm_num) qq 2 (by norm_num) t12 p1 (by norm_num at p2 ⊢; linarith)
    have w3 := w2.mono (β' := 1 / 2 ^ 78 * (1 + 1 / 600)) (by norm_num at p2 ⊢; linarith)
    rw [w1]
    refine ⟨?_, A.cap (by norm_num) (w3.le (by norm_num))⟩
    have := A.rb_mono _ _ w3.1
    rwa [A.rb_low] at this
  have o2s : |o 2| ≤ 1 := abs_le.mpr ⟨le_trans (by norm_num) o2.1, o2.2.trans (by norm_num)⟩
  have y2 : -(1 / 2 ^ 126) ≤ y 2 ∧ y 2 ≤ 1 / 2 ^ 95 := by
    have total : ∑ k ∈ Finset.range 128, o k ^ 2 = 2 ^ 41 + o 2 ^ 2 := by
      rw [show 128 = 3 + 125 from rfl, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range 125) fun k hk => by rw [o3 (3 + k) (by omega) (by have := Finset.mem_range.mp hk; omega)]; norm_num,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, o01 0 (by norm_num), o01 1 (by norm_num)]
      norm_num
    have sq : 0 ≤ o 2 ^ 2 ∧ o 2 ^ 2 ≤ 1 := ⟨sq_nonneg _, by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) o2s⟩
    obtain ⟨g, g0, g1, _, g2⟩ := hNm (by rw [total]; exact (add_le_add le_rfl sq.2).trans (by norm_num))
    have mean : (2 : ℚ) ^ (2 * 17) ≤ (∑ k ∈ Finset.range 128, o k ^ 2) / (128 : ℕ) := by
      rw [total, le_div_iff₀ (by norm_num)]; norm_num; linarith [sq.1]
    have gl := factor_small g1 mean
    have g3 : g ≤ 1 / 2 ^ 16 := gl.trans (by norm_num)
    have lo : -(1 / 2 ^ 127) ≤ o 2 * g := by
      have := mul_le_mul_of_nonneg_right o2.1 g0.le
      norm_num at this g3 ⊢; linarith
    have up : o 2 * g ≤ 1 / 2 ^ 95 * (1 + 1 / 4096) := by
      have := mul_le_mul_of_nonneg_right o2.2 g0.le
      norm_num at this gl ⊢; linarith
    obtain ⟨v, v1, v2⟩ := g2 2 (by norm_num) lo (up.trans (by norm_num))
    have v3 := v2.mono (β' := 1 / 2 ^ 95 * (1 + 1 / 600)) (by norm_num at up ⊢; linarith)
    rw [v1]
    refine ⟨?_, A.cap (by norm_num) (v3.le (by norm_num))⟩
    have := A.rb_mono _ _ v3.1
    rwa [A.rb_low] at this
  have g : A.silu (z 2) = 0 ∨ A.silu (z 2) = 128 := by
    have e := at_lin (fun r hr v hv => K.lin 4 (by omega) r hr v hv) (hz 2 (by norm_num))
    obtain ⟨k, h1, h2⟩ : ∃ k : ℤ, formR (x n) (kind 4 h) 2 = 128 * k ∧ k ≤ 1 := formR_of (P := fun y => ∃ k : ℤ, y = 128 * k ∧ k ≤ 1) ⟨0, by simp, by norm_num⟩ fun r hr _ => C.gates r hr
    rw [e, silu_part (Or.inr ⟨k, h1, h2⟩), h1]
    rcases (by omega : k = 1 ∨ k ≤ 0) with rfl | h
    · right; norm_num
    · left; have : (k : ℚ) ≤ 0 := by exact_mod_cast h
      exact max_eq_right (by linarith)
  have f2 := hf 2 (by norm_num)
  have one : nz [y 2 * A.silu (z 2)] ≤ 1 := by unfold nz; exact (List.length_filter_le _ _).trans (by simp)
  have sum : ([y 2 * A.silu (z 2)] : List ℚ).sum = y 2 * A.silu (z 2) := by simp
  refine f2.small one (by simp) (a := 118) (b := 88) (by norm_num) (by norm_num) ?_ ?_
  · rw [sum]; rcases g with h | h <;> rw [h] <;> norm_num at y2 ⊢ <;> linarith [y2.1]
  · rw [sum]; rcases g with h | h <;> rw [h] <;> norm_num at y2 ⊢ <;> linarith [y2.2]

end

/-! ### the token that opens the next call -/

/-- **Where everything old is cleared, a small old number may be replaced by 0.** -/
theorem StateRule.cleared {K V : ℕ → ℚ} {a b : ℚ} {S S' : St} (h : StateRule K V a b S S') (ha : a = 238) {r0 c0 : ℕ} (t0 : -(1 / 2 ^ 126) ≤ S r0 c0) (t1 : S r0 c0 ≤ 1) :
    StateRule K V a b (fun r c => if r = r0 ∧ c = c0 then 0 else S r c) S' where
  keep r c hr hc hi why := by
    by_cases e : r = r0 ∧ c = c0
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨fun h' => by rw [ha] at h'; norm_num at h', fun h' => by rw [ha] at h'; norm_num at h', fun _ => (h.low r c hr hc t0 t1 why).2.2 ha⟩
    · simp only [ite_eq_right e] at hi ⊢; exact h.keep r c hr hc hi why
  write r c hr hc hi hb hK ha' h0 hV := by
    by_cases e : r = r0 ∧ c = c0
    · exact h.fresh r c hr hc hb hK ha (by rcases hV with h | ⟨h | h, _⟩ <;> tauto)
    · simp only [ite_eq_right e] at hi h0 hV; exact h.write r c hr hc hi hb hK ha' h0 hV
  low r c hr hc s0 s1 why := by
    by_cases e : r = r0 ∧ c = c0
    · obtain ⟨rfl, rfl⟩ := e
      exact ⟨fun h' => by rw [ha] at h'; norm_num at h', fun h' => by rw [ha] at h'; norm_num at h', fun _ => (h.low r c hr hc t0 t1 why).2.2 ha⟩
    · simp only [ite_eq_right e] at s0 s1 ⊢; exact h.low r c hr hc s0 s1 why
  fresh := h.fresh

end Chip
