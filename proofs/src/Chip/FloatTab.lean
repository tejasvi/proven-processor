/-
Chip.FloatTab: one key head at one position, in the machine's arithmetic, when it is a read-only table of bytes, or one of the four halving counters.  The counters are the only states that are not
exact in the machine: each halving adds a relative error of at most 2^-19, and after at most 80 halvings what is read is still the exact number.
-/
import Chip.FloatOne

open scoped BigOperators

namespace Chip

/-! ### read-only tables -/

/-- a read-only table: every row holds the constants, and the rows `p` and `p + 64` together hold bytes; all entries are well inside the range of the format -/
def TabRows (S : St) : Prop := (∀ r, r < 128 → S r 0 = 16777216 ∧ S r 1 = 16777216) ∧
  (∀ p, p < 64 → ∀ c, 2 ≤ c → c < 128 → 0 ≤ S p c ∧ 0 ≤ S (p + 64) c ∧ ∃ z : ℕ, z ≤ 255 ∧ S p c + S (p + 64) c = z) ∧ ∀ r c, r < 128 → c < 128 → WellIn (S r c)

theorem stepR_none {x : ℕ → Col} {n : ℕ} {h : List RRow} {w : ℕ} (hk : kind 1 h = []) (ha : formR (x n) (kind (6 + w) h) 0 = 0) (S : St) : stepR x n h w S = S := by
  funext r c
  unfold stepR
  rw [hk, ha, fade_zero, one_mul]
  exact ite_eq_right fun hh => by simp [onR] at hh

section
variable {A : Arith} {x : ℕ → Col} {n : ℕ} {nx : Col} {c : ℕ → RRow → ℚ} {h : List RRow} (K : HeadOk A x n nx c h)
include K

/-- A head that is a read-only table. -/
theorem head_table {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (H : HeadRun A nx c h T T' f) {w : ℕ} (hw : w < 2) (hne : kind (10 + w) h ≠ []) (C : CrispR x n h w)
    (ha : formR (x n) (kind (6 + w) h) 0 = 0) (hk : kind 1 h = []) (hq : onR x n (kind 0 h) = [] ∨ ∃ p, p < 64 ∧ onR x n (kind 0 h) = [p, p + 64]) {S : St} (hS : TabRows S)
    (hT : SameSt (T w) S) :
    SameSt (T' w) (stepR x n h w S) ∧ TabRows (stepR x n h w S) ∧ ∀ r ∈ kind (10 + w) h,
      f w r.i = max (formR (x n) (kind (4 + w) h) r.i) 0 * readCol (stepR x n h w S) (onR x n (kind 0 h)) r.i ∧ ∃ z : ℕ, z ≤ 256 ∧ f w r.i = (z : ℚ) / 2 ^ 15 := by
  obtain ⟨Q, Ky, hQ, hK, run⟩ := H.run
  obtain ⟨V, z, o, y, a, b, hV, hz, ha', hb', hSt, hRd, hNm, hf⟩ := run w hw hne
  have ea := at_lin (fun r hr v hv => K.lin (6 + w) (by omega) r hr v hv) ha'
  rw [ha] at ea
  rw [stepR_none hk ha]
  have k0 : ∀ i, i < 128 → Ky i = 0 := fun i hi => by have := hK i hi; rw [hk] at this; exact this
  have s1 : SameSt (T' w) S := fun r c hr hc => by
    rw [← hT r c hr hc]
    exact (hSt.keep r c hr hc (by rw [hT r c hr hc]; exact hS.2.2 r c hr hc) (Or.inr (Or.inl k0))).1 ea
  refine ⟨s1, hS, fun r hr => ?_⟩
  obtain ⟨o1, o2⟩ := K.out w hw r hr
  have q := K.query C hQ
  have rd : y r.i = readCol S (onR x n (kind 0 h)) r.i ∧ ∃ z : ℕ, z ≤ 256 ∧ readCol S (onR x n (kind 0 h)) r.i = (z : ℚ) / 2 ^ 22 := by
    rcases hq with hq | ⟨p, hp, hq⟩
    · rw [hq, readCol_nil]
      refine ⟨hNm.zero (fun c hc => hRd.none (fun i hi => ?_) c hc) o2, 0, by norm_num, by norm_num⟩
      rw [q i hi, hq]; simp
    · rw [hq]
      obtain ⟨c1, c2⟩ := hS.1 p (by omega)
      obtain ⟨c3, c4⟩ := hS.1 (p + 64) (by omega)
      have pos : ∀ c, c < 128 → 0 ≤ S p c ∧ 0 ≤ S (p + 64) c := by
        intro c hc
        by_cases h2 : c < 2
        · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
          · rw [c1, c3]; norm_num
          · rw [c2, c4]; norm_num
        · obtain ⟨a, b, _⟩ := hS.2.1 p hp c (by omega) hc; exact ⟨a, b⟩
      refine ⟨read_pair hRd hNm s1 (by omega) (by omega) (by omega) (fun i hi => by rw [q i hi, hq]; simp) (k := 25) (Or.inr rfl) (by rw [c1, c3]; norm_num) (by rw [c2, c4]; norm_num) pos
        (fun c h2 hc => ?_) (fun c hc => ⟨hS.2.2 p c (by omega) hc, hS.2.2 (p + 64) c (by omega) hc⟩) o2 o1, ?_⟩
      · obtain ⟨_, _, z, hz, e⟩ := hS.2.1 p hp c h2 hc
        exact ⟨z, by omega, e⟩
      · obtain ⟨_, _, z, hz, e⟩ := hS.2.1 p hp r.i o1 o2
        exact ⟨z, by omega, by rw [readCol_two S p (p + 64) _ 33554432 (by norm_num) (by rw [c1, c3]; norm_num), e]; ring⟩
  obtain ⟨e1, e2⟩ := K.hand hw C hz o2 rd.1 rd.2 (hf r.i o2)
  rw [e1]
  exact ⟨rfl, e2⟩

/-! ### halving counters -/

omit K in
/-- The state of a counter.  Row 0 is empty, or holds `128 / 2 ^ m` in column 2, in the machine up to `m` errors of `2 ^ -19`; row 1 is empty or holds the constants. -/
structure KeptC (S T : St) : Prop where
  row0 : ((∀ c, S 0 c = 0) ∧ ∀ c, c < 128 → T 0 c = 0) ∨
    ∃ m : ℕ, m ≤ 80 ∧ CntRow S m ∧ (∀ c, c < 128 → c ≠ 2 → T 0 c = 0) ∧ |T 0 2 - S 0 2| ≤ m / 2 ^ 19 * S 0 2
  row1 : ((∀ c, S 1 c = 0) ∨ ∀ c, S 1 c = if c < 2 then 16777216 else 0) ∧ ∀ c, c < 128 → T 1 c = S 1 c

omit K in
theorem half_pos (m : ℕ) : (0 : ℚ) < (1 / 2) ^ m ∧ (1 / 2 : ℚ) ^ m ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

omit K in
/-- the counting number itself: not negative, and at most 128 -/
theorem KeptC.old {S T : St} (h : KeptC S T) : ∀ c, c < 128 → 0 ≤ T 0 c ∧ T 0 c ≤ 128 := by
  intro c hc
  rcases h.row0 with ⟨_, h⟩ | ⟨m, hm, hS, h0, h2⟩
  · rw [h c hc]; norm_num
  · by_cases h' : c = 2
    · subst h'
      have s := hS 2
      rw [ite_eq_left rfl] at s
      obtain ⟨p1, p2⟩ := half_pos m
      have m1 : (m : ℚ) ≤ 80 := by exact_mod_cast hm
      obtain ⟨a1, a2⟩ := abs_le.mp h2
      rw [s] at a1 a2
      have e : (m : ℚ) / 2 ^ 19 * (128 * (1 / 2) ^ m) ≤ 80 / 2 ^ 19 * (128 * (1 / 2) ^ m) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m1 (by norm_num)) (by positivity)
      refine ⟨by linarith, ?_⟩
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · norm_num at a2 ⊢; linarith
      · have : (1 / 2 : ℚ) ^ m ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hpos
        rw [pow_one] at this
        linarith
    · rw [h0 c hc h']; norm_num

omit K in
/-- the two rows of a counter are well inside the range of the format -/
theorem KeptC.wellIn {S T : St} (h : KeptC S T) : ∀ c, c < 128 → WellIn (T 0 c) ∧ WellIn (T 1 c) := by
  intro c hc
  constructor
  · obtain ⟨a1, a2⟩ := h.old c hc
    rcases h.row0 with ⟨_, h⟩ | ⟨m, hm, hS, h0, h2⟩
    · exact Or.inl (h c hc)
    · by_cases h' : c = 2
      · subst h'
        right
        have s := hS 2
        rw [ite_eq_left rfl] at s
        have m1 : (m : ℚ) ≤ 80 := by exact_mod_cast hm
        have p : (1 / 2 : ℚ) ^ 80 ≤ (1 / 2) ^ m := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        have sp : 0 ≤ S 0 2 := by rw [s]; positivity
        have e : (m : ℚ) / 2 ^ 19 * S 0 2 ≤ 80 / 2 ^ 19 * S 0 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m1 (by norm_num)) sp
        have b := (abs_le.mp h2).1
        rw [abs_of_nonneg a1]
        norm_num at p s e b ⊢
        constructor <;> linarith
      · exact Or.inl (h0 c hc h')
  · rw [h.row1.2 c hc]
    rcases h.row1.1 with h | h <;> rw [h c]
    · exact Or.inl rfl
    · split_ifs
      · exact wellIn_nat (n := 16777216) (by norm_num)
      · exact Or.inl rfl

/-- A head that is a halving counter.  `ρ` is 1 at a reset, else 0. -/
theorem head_counter {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (H : HeadRun A nx c h T T' f) (hne : kind 10 h ≠ []) (C : CrispR x n h 0) {ρ : ℚ} (hρ : ρ = 0 ∨ ρ = 1)
    (hq : onR x n (kind 0 h) = if ρ = 1 then [] else [0, 1]) (hk : onR x n (kind 1 h) = if ρ = 1 then [0] else [1])
    (hv : ∀ c, newR x n (kind 2 h) c = if c < 2 then 16777216 * (1 - ρ) else if c = 2 then 128 * ρ else 0) (ha1 : ρ = 1 → formR (x n) (kind 6 h) 0 = 238)
    (ha0 : ρ = 0 → formR (x n) (kind 6 h) 0 = 0 ∨ formR (x n) (kind 6 h) 0 = 110) (hb : formR (x n) (kind 8 h) 0 = 128) {S : St} (hS : KeptC S (T 0))
    (h80 : ρ = 0 → ∀ m, CntRow (stepR x n h 0 S) m → m ≤ 80) (hout : ∀ r ∈ kind 10 h, r.i = 2) :
    KeptC (stepR x n h 0 S) (T' 0) ∧ ∀ r ∈ kind 10 h,
      f 0 r.i = max (formR (x n) (kind 4 h) r.i) 0 * readCol (stepR x n h 0 S) (onR x n (kind 0 h)) r.i ∧ Short (128 * f 0 r.i) := by
  obtain ⟨Q, Ky, hQ, hK, run⟩ := H.run
  obtain ⟨V, z, o, y, a, b, hV, hz, ha', hb', hSt, hRd, hNm, hf⟩ := run 0 (by norm_num) hne
  have ea := at_lin (fun r hr v hv => K.lin 6 (by omega) r hr v hv) ha'
  have eb := at_lin (fun r hr v hv => K.lin 8 (by omega) r hr v hv) hb'
  rw [hb] at eb
  have hp : 0 < formR (x n) (kind (8 + 0) h) 0 := by rw [show 8 + 0 = 8 from rfl, hb]; norm_num
  have ky : ∀ i, i < 128 → Ky i = if i ∈ onR x n (kind 1 h) then 128 else 0 := fun i hi => by
    rw [K.chan (by norm_num) (hK i hi), sharp_vec (K.nd 1 (by norm_num)) (C.key hp).1]
  have vv : ∀ c, c < 128 → V c = newR x n (kind 2 h) c := fun c hc => by
    rw [K.chan (by norm_num) (hV c hc), newR_chanR]
    refine silu16_part (chanR_of (P := fun y => (y = 0 ∨ y = 16777216) ∨ ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) (Or.inl (Or.inl rfl)) fun r hr hi => ?_)
    by_cases h2 : r.i < 2
    · exact Or.inl ((C.value hp r hr).1 h2)
    · exact Or.inr ((C.value hp r hr).2 (by omega))
  have old := hS.old
  have st : ∀ r c, stepR x n h 0 S r c = if r ∈ onR x n (kind 1 h) then newR x n (kind 2 h) c else fade (formR (x n) (kind 6 h) 0) * S r c := fun r c => by
    unfold stepR
    simp only [show 8 + 0 = 8 from rfl, show 2 + 0 = 2 from rfl, show 6 + 0 = 6 from rfl, hb, show (0 : ℚ) < 128 by norm_num, and_true]
  have q := K.query C hQ
  have g : ∀ i, i < 128 → max (formR (x n) (kind 4 h) i) 0 = 0 ∨ max (formR (x n) (kind 4 h) i) 0 = 128 := by
    intro i hi
    obtain ⟨z, h1, h2⟩ : ∃ z : ℤ, formR (x n) (kind 4 h) i = 128 * z ∧ z ≤ 1 := formR_of (P := fun y => ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) ⟨0, by simp, by norm_num⟩ fun r hr _ => C.gates r hr
    rw [h1]
    rcases (by omega : z = 1 ∨ z ≤ 0) with rfl | h
    · right; norm_num
    · left; have : (z : ℚ) ≤ 0 := by exact_mod_cast h
      exact max_eq_right (by linarith)
  have zz : ∀ i, i < 128 → A.silu (z i) = max (formR (x n) (kind 4 h) i) 0 := fun i hi => by
    rw [at_lin (fun r hr v hv => K.lin 4 (by omega) r hr v hv) (hz i hi)]
    exact silu_part (Or.inr (formR_of (P := fun y => ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) ⟨0, by simp, by norm_num⟩ fun r hr _ => C.gates r hr))
  rcases hρ with rfl | rfl
  · -- the count goes on
    rw [ite_eq_right (by norm_num)] at hq hk
    simp only [sub_zero, mul_one, mul_zero, ite_self] at hv
    have ky1 : ∀ i, i < 128 → Ky i = if i = 1 then 128 else 0 := fun i hi => by rw [ky i hi, hk]; simp
    have a3 : a = 0 ∨ a = 110 := by rw [ea]; exact ha0 rfl
    -- row 1 takes the constants
    have s1 : ∀ c, stepR x n h 0 S 1 c = if c < 2 then 16777216 else 0 := fun c => by rw [st, hk, ite_eq_left (by simp), hv]
    have t1 : ∀ c, c < 128 → T' 0 1 c = stepR x n h 0 S 1 c := by
      intro c hc
      rw [s1, ← hv c, ← vv c hc]
      have r1 := hS.row1.2 c hc
      refine hSt.write 1 c (by norm_num) hc (hS.wellIn c hc).2 (by rw [eb]) ky1 (by tauto) ?_ ?_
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
    have s0 : ∀ c, stepR x n h 0 S 0 c = fade a * S 0 c := fun c => by rw [st, hk, ite_eq_right (by simp), ea]
    have keep := fun c (hc : c < 128) => hSt.keep 0 c (by norm_num) hc (hS.wellIn c hc).1 (Or.inr (Or.inr ⟨1, by norm_num, by norm_num, ky1⟩))
    have t0 : ∀ c, c < 128 → T 0 0 c = 0 → T' 0 0 c = 0 := by
      intro c hc h
      obtain ⟨k0, k1, _⟩ := keep c hc
      rcases a3 with h' | h'
      · rw [k0 h', h]
      · have := k1 h'
        rw [h, zero_div, sub_zero, abs_zero, zero_div] at this
        exact abs_nonpos_iff.mp this
    have row0 : ((∀ c, stepR x n h 0 S 0 c = 0) ∧ ∀ c, c < 128 → T' 0 0 c = 0) ∨
        ∃ m : ℕ, m ≤ 80 ∧ CntRow (stepR x n h 0 S) m ∧ (∀ c, c < 128 → c ≠ 2 → T' 0 0 c = 0) ∧ |T' 0 0 2 - stepR x n h 0 S 0 2| ≤ m / 2 ^ 19 * stepR x n h 0 S 0 2 := by
      rcases hS.row0 with ⟨h1, h2⟩ | ⟨m, hm, h1, h2, h3⟩
      · exact Or.inl ⟨fun c => by rw [s0, h1 c, mul_zero], fun c hc => t0 c hc (h2 c hc)⟩
      · right
        have s2 := h1 2
        rw [ite_eq_left rfl] at s2
        obtain ⟨p1, _⟩ := half_pos m
        obtain ⟨k0, k1, _⟩ := keep 2 (by norm_num)
        rcases a3 with h' | h'
        · have cr : CntRow (stepR x n h 0 S) m := fun c => by rw [s0, h', fade_zero, one_mul]; exact h1 c
          refine ⟨m, h80 rfl m cr, cr, fun c hc hne => t0 c hc (h2 c hc hne), ?_⟩
          rw [k0 h', s0, h', fade_zero, one_mul]; exact h3
        · have f2 : fade a = 1 / 2 := by rw [h']; unfold fade; norm_num
          have cr : CntRow (stepR x n h 0 S) (m + 1) := fun c => by
            rw [s0, f2, h1 c]
            split_ifs
            · rw [pow_succ]; ring
            · ring
          refine ⟨m + 1, h80 rfl _ cr, cr, fun c hc hne => t0 c hc (h2 c hc hne), ?_⟩
          have k := k1 h'
          have o2 := (old 2 (by norm_num)).1
          rw [abs_of_nonneg o2] at k
          rw [s0, f2]
          have m1 : (m : ℚ) ≤ 80 := by exact_mod_cast hm
          have sp : 0 < S 0 2 := by rw [s2]; positivity
          obtain ⟨a1, a2⟩ := abs_le.mp h3
          have e : (m : ℚ) / 2 ^ 19 * S 0 2 ≤ 80 / 2 ^ 19 * S 0 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m1 (by norm_num)) sp.le
          have t : T' 0 0 2 - 1 / 2 * S 0 2 = (T' 0 0 2 - T 0 0 2 / 2) + (T 0 0 2 - S 0 2) / 2 := by ring
          rw [t]
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_of_pos (show (0 : ℚ) < 2 by norm_num)]
          push_cast
          have : (m + 1 : ℚ) / 2 ^ 19 * (1 / 2 * S 0 2) = (m / 2 ^ 19 * S 0 2) / 2 + S 0 2 / 2 ^ 20 := by ring
          rw [this]
          have q1 : T 0 0 2 / 2 ^ 21 ≤ S 0 2 / 2 ^ 20 := by
            rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num at e ⊢; linarith
          linarith
    have kept : KeptC (stepR x n h 0 S) (T' 0) := ⟨row0, Or.inr s1, t1⟩
    refine ⟨kept, fun r hr => ?_⟩
    have f2 := hf 2 (by norm_num)
    rw [zz 2 (by norm_num)] at f2
    rw [hout r hr, hq]
    -- the sum of the two rows in column 2
    have total : ∀ c, 2 ≤ c → ∃ z a : ℤ, |z| ≤ 256 ∧ -90 ≤ a ∧ a ≤ 0 ∧ stepR x n h 0 S 0 c + stepR x n h 0 S 1 c = z * (2 : ℚ) ^ a := by
      intro c h2
      rw [s1 c, ite_eq_right (by omega), add_zero]
      rcases row0 with ⟨h1, _⟩ | ⟨m, hm, h1, _, _⟩
      · exact ⟨0, 0, by norm_num, by norm_num, le_rfl, by rw [h1 c]; simp⟩
      · rw [h1 c]
        by_cases h' : c = 2
        · rw [ite_eq_left h']
          have two : (2 : ℚ) ≠ 0 := by norm_num
          by_cases h7 : m ≤ 7
          · refine ⟨2 ^ (7 - m), 0, ?_, by norm_num, le_rfl, ?_⟩
            · rw [abs_of_pos (by positivity)]
              calc (2 : ℤ) ^ (7 - m) ≤ 2 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
                _ ≤ 256 := by norm_num
            · have : (2 : ℚ) ^ 7 = 2 ^ (7 - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
              rw [show (128 : ℚ) = 2 ^ 7 by norm_num, this, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity)]; push_cast; ring
          · refine ⟨1, 7 - m, by norm_num, by omega, by omega, ?_⟩
            rw [zpow_sub₀ two, zpow_natCast, show (128 : ℚ) = 2 ^ (7 : ℤ) by norm_num, one_div, inv_pow]; push_cast; ring
        · rw [ite_eq_right h']; exact ⟨0, 0, by norm_num, by norm_num, le_rfl, by simp⟩
    have z0 : ∀ c, c < 2 → stepR x n h 0 S 0 c = 0 := by
      intro c hc
      rcases row0 with ⟨h1, _⟩ | ⟨m, _, h1, _, _⟩
      · exact h1 c
      · rw [h1 c, ite_eq_right (by omega)]
    have pos0 : ∀ c, 0 ≤ stepR x n h 0 S 0 c := by
      intro c
      rcases row0 with ⟨h1, _⟩ | ⟨m, _, h1, _, _⟩
      · rw [h1 c]
      · rw [h1 c]; split_ifs
        · positivity
        · exact le_rfl
    have rd : y 2 = (stepR x n h 0 S 0 2 + stepR x n h 0 S 1 2) * 8 / (2 : ℚ) ^ (24 : ℤ) := by
      refine read_two hRd hNm (e := 80 / 2 ^ 19) (by norm_num) (r := 0) (r' := 1) (fun q hq c hc => ?_)
        (fun q hq c hc => by rcases hq with rfl | rfl; exacts [(kept.wellIn c hc).1, (kept.wellIn c hc).2]) (by norm_num) (by norm_num) (by norm_num) (fun i hi => by rw [q i hi, hq]; simp)
        (Or.inl rfl) (by rw [z0 0 (by norm_num), s1 0]; norm_num) (by rw [z0 1 (by norm_num), s1 1]; norm_num) (fun c _ => ⟨pos0 c, ?_⟩) (fun c h2 _ => total c h2) (by norm_num) le_rfl
      · rcases hq with rfl | rfl
        · rcases row0 with ⟨h1, h2⟩ | ⟨m, hm, h1, h2, h3⟩
          · rw [h1 c, h2 c hc]; simp
          · by_cases h' : c = 2
            · subst h'
              refine h3.trans ?_
              rw [abs_of_nonneg (pos0 2)]
              have m1 : (m : ℚ) ≤ 80 := by exact_mod_cast hm
              exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m1 (by norm_num)) (pos0 2)
            · rw [h1 c, h2 c hc h', ite_eq_right h']; simp
        · rw [t1 c hc, sub_self, abs_zero]; positivity
      · rw [s1 c]; split_ifs <;> norm_num
    have rc : readCol (stepR x n h 0 S) [0, 1] 2 = (stepR x n h 0 S 0 2 + stepR x n h 0 S 1 2) * 8 / (2 : ℚ) ^ (24 : ℤ) :=
      readCol_two _ 0 1 2 _ (by positivity) (by rw [z0 0 (by norm_num), s1 0]; norm_num)
    rw [rd] at f2
    rw [rc]
    obtain ⟨k, e, hk1, hk2, hk3, hs⟩ := total 2 le_rfl
    rw [hs] at f2 ⊢
    have two : (2 : ℚ) ≠ 0 := by norm_num
    rcases g 2 (by norm_num) with m | m <;> rw [m] at f2 ⊢
    · rw [mul_zero] at f2; rw [f2.one short_zero, zero_mul, mul_zero]; exact ⟨rfl, short_zero⟩
    · have v : (k : ℚ) * 2 ^ e * 8 / 2 ^ (24 : ℤ) * 128 = k * 2 ^ (e - 14) := by
        rw [show e - 14 = e + 3 - 24 + 7 by ring, zpow_add₀ two, zpow_sub₀ two, zpow_add₀ two]; norm_num; ring
      have w : (128 : ℚ) * (k * 2 ^ (e - 14)) = k * 2 ^ (e - 7) := by
        rw [show e - 7 = e - 14 + 7 by ring, zpow_add₀ two]; norm_num; ring
      rw [v] at f2
      rw [f2.one ⟨k, e - 14, hk1, by omega, by omega, rfl⟩]
      refine ⟨by rw [← v]; ring, ?_⟩
      rw [w]; exact ⟨k, e - 7, hk1, by omega, by omega, rfl⟩
  · -- a reset
    rw [ite_eq_left rfl] at hq hk
    simp only [sub_self, mul_zero, mul_one] at hv
    have ky1 : ∀ i, i < 128 → Ky i = if i = 0 then 128 else 0 := fun i hi => by rw [ky i hi, hk]; simp
    have a3 : a = 238 := by rw [ea]; exact ha1 rfl
    have s0 : ∀ c, stepR x n h 0 S 0 c = if c = 2 then 128 else 0 := fun c => by
      rw [st, hk, ite_eq_left (by simp), hv]
      by_cases h2 : c < 2
      · rw [ite_eq_left h2, ite_eq_right (by omega)]
      · rw [ite_eq_right h2]
    have t0 : ∀ c, c < 128 → T' 0 0 c = stepR x n h 0 S 0 c := by
      intro c hc
      have e : V c = stepR x n h 0 S 0 c := by rw [vv c hc, st, hk, ite_eq_left (by simp)]
      rw [← e]
      obtain ⟨p1, p2⟩ := old c hc
      refine hSt.write 0 c (by norm_num) hc (hS.wellIn c hc).1 (by rw [eb]) ky1 (by tauto) p1 ?_
      rw [e, s0]
      split_ifs
      · exact Or.inr ⟨Or.inl rfl, p2⟩
      · exact Or.inl rfl
    have s1 : ∀ c, stepR x n h 0 S 1 c = 0 := fun c => by rw [st, hk, ite_eq_right (by simp), ← ea, a3]; unfold fade; norm_num
    have t1 : ∀ c, c < 128 → T' 0 1 c = 0 := fun c hc => (hSt.keep 1 c (by norm_num) hc (hS.wellIn c hc).2 (Or.inr (Or.inr ⟨0, by norm_num, by norm_num, ky1⟩))).2.2 a3
    refine ⟨⟨Or.inr ⟨0, by norm_num, fun c => by rw [s0]; norm_num, fun c hc hne => by rw [t0 c hc, s0, ite_eq_right hne], by rw [t0 2 (by norm_num)]; simp⟩, Or.inl s1, fun c hc => by rw [t1 c hc, s1]⟩,
      fun r hr => ?_⟩
    have f2 := hf 2 (by norm_num)
    rw [hNm.zero (fun c hc => hRd.none (fun i hi => by rw [q i hi, hq]; simp) c hc) (by norm_num), zero_mul] at f2
    rw [hout r hr, hq, readCol_nil, mul_zero, f2.one short_zero, mul_zero]
    exact ⟨rfl, short_zero⟩

end

end Chip
