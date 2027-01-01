/-
Chip.LongSwap: part 4 of the machine's layers makes 80 marks from the counter of caught text.  It cannot tell a small number in the column of the counter from 0: two units make each mark, and their gates, 896 and 768 less a multiple of this
number, are rounded in the same way, because between 512 and 1,024 the 16-bit numbers lie at equal distances.  So their difference is 128 whatever the number is.
-/
import Chip.LongHead
import Chip.FloatParts
import Chip.FloatPart
import Chip.FloatSeq
import Chip.FloatMain

open scoped BigOperators

namespace Chip

/-! ### the units of part 4 that read the counter -/

/-- the column of mark `i`, for the first 78 marks -/
def markCol (i : ℕ) : ℕ := T0.slot (441 + i)
/-- the up row of a unit that makes a mark: 1 / 128, or less at the token that opens a call -/
def markUp : List (ℕ × ℕ) := [(0, 14976), (218, 52864)]
/-- the three units of mark `i`: two with the gates 896 and 768 less `2 ^ (47 + i)` times the counter, and one that takes the old number of the column away -/
def markUnits (i : ℕ) : List Raw :=
  [⟨markCol i, 16256, markUp, [(0, 17120), (720, 55040 + 128 * i)]⟩, ⟨markCol i, 49024, markUp, [(0, 17088), (720, 55040 + 128 * i)]⟩, ⟨markCol i, 49024, [(markCol i, 20096)], [(0, 16768)]⟩]
/-- the units of the last two marks; mark 78 takes the column of the counter itself, and mark 79 an empty one -/
def lastUnits : List Raw :=
  [⟨720, 16256, markUp, [(0, 17120), (720, 65024)]⟩, ⟨720, 49024, markUp, [(0, 17088), (720, 65024)]⟩, ⟨720, 49024, [(720, 20096)], [(0, 16768)]⟩,
    ⟨721, 16256, markUp, [(0, 17120), (720, 65152)]⟩, ⟨721, 49024, markUp, [(0, 17088), (720, 65152)]⟩]

def esB : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | (a, b) :: l, (c, d) :: m => Nat.beq a c && Nat.beq b d && esB l m
  | _, _ => false
theorem esB_sound : ∀ {l m : List (ℕ × ℕ)}, esB l m = true → l = m
  | [], [], _ => rfl
  | (a, b) :: l, (c, d) :: m, h => by
    simp only [esB, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, esB_sound h.2]
  | [], _ :: _, h => by simp [esB] at h
  | _ :: _, [], h => by simp [esB] at h

def unitsB : List Raw → List Raw → Bool
  | [], [] => true
  | r :: l, q :: m => Nat.beq r.out q.out && Nat.beq r.c q.c && esB r.up q.up && esB r.gate q.gate && unitsB l m
  | _, _ => false
theorem unitsB_sound : ∀ {l m : List Raw}, unitsB l m = true → l = m
  | [], [], _ => rfl
  | ⟨a, b, c, d⟩ :: l, ⟨a', b', c', d'⟩ :: m, h => by
    simp only [unitsB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have h1 := Nat.eq_of_beq_eq_true h1
    have h2 := Nat.eq_of_beq_eq_true h2
    have h3 := esB_sound h3
    have h4 := esB_sound h4
    rw [h1, h2, h3, h4, unitsB_sound h5]
  | [], _ :: _, h => by simp [unitsB] at h
  | _ :: _, [], h => by simp [unitsB] at h

/-- the row does not read the column of the counter -/
def freeB (es : List (ℕ × ℕ)) : Bool := es.all fun e => !Nat.beq e.1 720 && Nat.blt e.1 1408
/-- a unit that does not read the counter and writes no column of a mark -/
def otherB (r : Raw) : Bool := freeB r.up && freeB r.gate && !(Nat.ble 441 (T0.own 5 r.out) && Nat.ble (T0.own 5 r.out) 520)

/-- the units of part 4: three for each of the first 78 marks, five for the last two, and others -/
theorem ff4_units : unitsB ((ff 4).take 234) ((List.range 78).flatMap markUnits) = true ∧ unitsB (((ff 4).drop 234).take 5) lastUnits = true ∧ ((ff 4).drop 239).all otherB = true := by decide +kernel
/-- the columns of the marks: value `441 + i` stands there behind part 4, and a bit before it -/
theorem mark_cols : ((List.range 78).all fun i => Nat.beq (T0.own 5 (markCol i)) (441 + i) && Nat.blt (markCol i) 1408 && Nat.ble 62 (markCol i) && !Nat.beq (markCol i) 720 && !Nat.beq (markCol i) 721 &&
    Nat.beq (rgC 4 (markCol i)).k 0 && decide ((rgC 4 (markCol i)).lo = 0) && decide ((rgC 4 (markCol i)).hi = 1) && (ival (55040 + 128 * i) == -(2 ^ (47 + i) * 2 ^ 133))) = true := by decide +kernel
theorem last_cols : Nat.beq (T0.own 5 720) 519 = true ∧ Nat.beq (T0.own 5 721) 520 = true := by decide +kernel

theorem mark_col {i : ℕ} (hi : i < 78) : T0.own 5 (markCol i) = 441 + i ∧ markCol i < 1408 ∧ 62 ≤ markCol i ∧ markCol i ≠ 720 ∧ markCol i ≠ 721 ∧ ((rgC 4 (markCol i)).k = 0 ∧ (rgC 4 (markCol i)).lo = 0 ∧ (rgC 4 (markCol i)).hi = 1) ∧
    val16 (55040 + 128 * i) = -2 ^ (47 + i) := by
  have := List.all_eq_true.mp mark_cols i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, k⟩ := this
  refine ⟨Nat.eq_of_beq_eq_true a, by simpa [Nat.blt_eq] using b, Nat.le_of_ble_eq_true c, fun h => ?_, fun h => ?_, ⟨Nat.eq_of_beq_eq_true f, g, h⟩, ?_⟩
  · rw [h] at d; simp at d
  · rw [h] at e; simp at e
  · rw [val16, k, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, neg_div, mul_div_assoc, div_self (by positivity), mul_one]

/-- the stored numbers of these units -/
theorem mark_vals : val16 16256 = 1 ∧ val16 49024 = -1 ∧ val16 14976 = 1 / 1024 ∧ val16 17120 = 112 ∧ val16 17088 = 96 ∧ val16 20096 = 2 ^ 30 ∧ val16 16768 = 16 ∧ val16 65024 = -2 ^ 125 ∧ val16 65152 = -2 ^ 126 := by
  have e : ∀ {b : ℕ} {z : ℤ} {q : ℚ}, ival b = z → (z : ℚ) / 2 ^ 133 = q → val16 b = q := fun h h' => by unfold val16; rw [h, h']
  refine ⟨e (z := 2 ^ 133) (by decide +kernel) (by norm_num), e (z := -2 ^ 133) (by decide +kernel) (by norm_num), e (z := 2 ^ 123) (by decide +kernel) (by norm_num),
    e (z := 112 * 2 ^ 133) (by decide +kernel) (by norm_num), e (z := 96 * 2 ^ 133) (by decide +kernel) (by norm_num), e (z := 2 ^ 163) (by decide +kernel) (by norm_num), e (z := 2 ^ 137) (by decide +kernel) (by norm_num),
    e (z := -(2 ^ 125 * 2 ^ 133)) (by decide +kernel) ?_, e (z := -(2 ^ 126 * 2 ^ 133)) (by decide +kernel) ?_⟩ <;>
    rw [Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, neg_div, mul_div_assoc, div_self (by positivity), mul_one]

/-! ### the two gates of a mark -/

theorem short_of_bits {y : ℚ} (h : ∃ z e : ℤ, |z| ≤ 256 ∧ y = z * (2 : ℚ) ^ e) (h1 : 1 / 2 ^ 20 ≤ |y|) (h2 : |y| ≤ 2 ^ 20) : Short y := by
  obtain ⟨z, e, hz, rfl⟩ := h
  have p : (0 : ℚ) < 2 ^ e := by positivity
  rw [abs_mul, abs_of_pos p] at h1 h2
  have z2 : |(z : ℚ)| ≤ 256 := by exact_mod_cast hz
  have z0 : z ≠ 0 := by rintro rfl; norm_num at h1
  have z1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs z0
  have a : (2 : ℚ) ^ (-28 : ℤ) ≤ 2 ^ e := by
    have := h1.trans (mul_le_mul_of_nonneg_right z2 p.le)
    norm_num at this ⊢; linarith
  have b : (2 : ℚ) ^ e ≤ 2 ^ (20 : ℤ) := by
    have := (mul_le_mul_of_nonneg_right z1 p.le).trans h2
    norm_num at this ⊢; linarith
  have a := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp a
  have b := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp b
  exact ⟨z, e, hz, by omega, by omega, rfl⟩

/-- **The two gates of a mark are rounded in the same way.**  `T`: a number with eight significant bits between -1 and 256, which is taken from 896 and from 768. -/
theorem gates_pair {A : Arith} {T g g' : ℚ} (hT : ∃ z e : ℤ, |z| ≤ 256 ∧ T = z * (2 : ℚ) ^ e) (h0 : -1 ≤ T) (h1 : T ≤ 256) (r : RowRule A [896, -T] g) (r' : RowRule A [768, -T] g') :
    ∃ z : ℤ, 256 ≤ z ∧ z ≤ 388 ∧ g' = 2 * z ∧ g = 2 * z + 128 ∧ Short (g / 128) ∧ Short (g' / 128) := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have s896 : Short 896 := ⟨224, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s768 : Short 768 := ⟨192, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s512 : Short 512 := ⟨128, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s776 : Short 776 := ⟨194, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have aT : |T| ≤ 256 := abs_le.mpr ⟨by linarith, h1⟩
  obtain ⟨z, e, hz, eT⟩ := hT
  have key : g = g' + 128 ∧ 512 ≤ g' ∧ g' ≤ 776 ∧ (∃ z e : ℤ, |z| ≤ 256 ∧ g' = z * (2 : ℚ) ^ e) ∧ ∃ z e : ℤ, |z| ≤ 256 ∧ g = z * (2 : ℚ) ^ e := by
    by_cases he : -13 ≤ e
    · -- both sums are exact
      obtain ⟨d, hd⟩ : ∃ d : ℕ, e = -13 + d := ⟨(e + 13).toNat, by omega⟩
      have mT : Multiple (-13) T := ⟨z * 2 ^ d, by rw [eT, hd, zpow_add₀ two, zpow_natCast]; push_cast; ring⟩
      have ex : ∀ c : ℤ, 0 ≤ c → c ≤ 896 → Exact24 [(c : ℚ), -T] := fun c c0 c1 => by
        refine exact24_of (-13) (fun t ht => ?_) ?_ (by norm_num) (by norm_num)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨c * 2 ^ 13, by push_cast; norm_num; ring⟩
          · obtain ⟨w, hw⟩ := mT; exact ⟨-w, by rw [hw]; push_cast; ring⟩
        · have c0' : (0 : ℚ) ≤ c := by exact_mod_cast c0
          have c1' : (c : ℚ) ≤ 896 := by exact_mod_cast c1
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_neg, abs_of_nonneg c0']
          norm_num; linarith
      have a := r.1 (by simpa using ex 896 (by norm_num) le_rfl)
      have b := r'.1 (by simpa using ex 768 (by norm_num) (by norm_num))
      simp only [List.sum_cons, List.sum_nil, add_zero] at a b
      have sh := A.rb_shift (768 + -T) (by linarith) (by linarith)
      rw [show (768 : ℚ) + -T + 128 = 896 + -T by ring, ← a, ← b] at sh
      refine ⟨sh, ?_, ?_, by rw [b]; exact A.rb_bits _, by rw [a]; exact A.rb_bits _⟩
      · have := A.rb_mono 512 (768 + -T) (by linarith); rwa [A.rb_short _ s512, ← b] at this
      · have := A.rb_mono (768 + -T) 776 (by linarith); rwa [A.rb_short _ s776, ← b] at this
    · -- `T` is tiny
      have tiny : |T| ≤ 1 / 64 := by
        have z2 : |(z : ℚ)| ≤ 256 := by exact_mod_cast hz
        have p : (0 : ℚ) < 2 ^ e := by positivity
        have q : (2 : ℚ) ^ e ≤ 2 ^ (-14 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [eT, abs_mul, abs_of_pos p]
        calc |(z : ℚ)| * 2 ^ e ≤ 256 * 2 ^ (-14 : ℤ) := mul_le_mul z2 q p.le (by norm_num)
          _ = 1 / 64 := by norm_num
      obtain ⟨t1, t2⟩ := abs_le.mp tiny
      have near : ∀ {c g : ℚ}, Short c → 768 ≤ c → c ≤ 896 → RowRule A [c, -T] g → g = c := by
        intro c g hc c0 c1 r
        have cp : 0 < c := by linarith
        obtain ⟨s, e1, e2, _⟩ := r.bound (m := 2) (by simp) (by norm_num) (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_neg, abs_of_pos cp]; norm_num; linarith)
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_neg, abs_of_pos cp] at e2
        have e3 : |s - (c + -T)| ≤ 1 / 1000 := e2.trans (by push_cast; norm_num; linarith)
        obtain ⟨b1, b2⟩ := abs_le.mp e3
        rw [e1]
        refine A.rb_near c s hc ?_
        rw [abs_of_pos cp, abs_le]; constructor <;> linarith
      have a := near s896 (by norm_num) le_rfl r
      have b := near s768 le_rfl (by norm_num) r'
      rw [a, b]
      exact ⟨by norm_num, by norm_num, by norm_num, ⟨192, 2, by norm_num, by norm_num⟩, ⟨224, 2, by norm_num, by norm_num⟩⟩
  obtain ⟨k1, k2, k3, b', b⟩ := key
  have sh : ∀ {y : ℚ}, (∃ z e : ℤ, |z| ≤ 256 ∧ y = z * (2 : ℚ) ^ e) → 512 ≤ y → y ≤ 1024 → Short (y / 128) := by
    rintro y ⟨z, e, hz, rfl⟩ y1 y2
    refine short_of_bits ⟨z, e - 7, hz, by rw [zpow_sub₀ two]; norm_num; ring⟩ ?_ ?_ <;> rw [abs_of_pos (by linarith)] <;> norm_num at y1 y2 ⊢ <;> linarith
  -- a number of eight bits from 512 on is even
  obtain ⟨w, hw⟩ : ∃ w : ℤ, g' = 2 * w := by
    obtain ⟨z, e, hz, rfl⟩ := b'
    have z2 : |(z : ℚ)| ≤ 256 := by exact_mod_cast hz
    have p : (0 : ℚ) < 2 ^ e := by positivity
    have q : (2 : ℚ) ^ (1 : ℤ) ≤ 2 ^ e := by
      have := (le_abs_self ((z : ℚ) * 2 ^ e)).trans (le_of_eq (by rw [abs_mul, abs_of_pos p])) |>.trans (mul_le_mul_of_nonneg_right z2 p.le)
      norm_num; linarith
    have q := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp q
    obtain ⟨d, hd⟩ : ∃ d : ℕ, e = 1 + d := ⟨(e - 1).toNat, by omega⟩
    exact ⟨z * 2 ^ d, by rw [hd, zpow_add₀ two, zpow_natCast]; push_cast; ring⟩
  refine ⟨w, ?_, ?_, hw, by rw [k1, hw], sh b (by linarith) (by linarith), sh b' k2 (by linarith)⟩
  · have : ((256 : ℤ) : ℚ) ≤ w := by push_cast; linarith
    exact_mod_cast this
  · have : (w : ℚ) ≤ ((388 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

/-! ### what the units hand over -/

/-- what a unit hands over, from a normed stream -/
def Hands (A : Arith) (nx : Col) (gate up : List (ℕ × ℕ)) (p : ℚ) : Prop := ∃ g u, RowRule A (termsOf nx gate) g ∧ RowRule A (termsOf nx up) u ∧ RowRule A [A.silu16 g * u] p

theorem row_is (A : Arith) {ts : List ℚ} {v : ℚ} (hv : Short v) (h : ts.sum = v) : RowRule A ts v := by
  have := row_exists A ts
  rwa [h, A.rb_short v hv] at this

/-- a row whose exact sum is that of another one has the same result -/
theorem RowRule.same {A : Arith} {ts ts' : List ℚ} {d : ℚ} (h : RowRule A ts' d) (he : Exact24 ts') (hs : ts.sum = ts'.sum) : RowRule A ts d := by
  rw [h.1 he, ← hs]; exact row_exists A ts

/-- a list of multiples of 1 / 64 that is not large -/
theorem exact_marks {ts : List ℚ} (h1 : ∀ t ∈ ts, Multiple (-6) t) (h2 : (ts.map abs).sum ≤ 2 ^ 16) : Exact24 ts :=
  exact24_of (-6) h1 (h2.trans (by norm_num)) (by norm_num) (by norm_num)

section
variable {A : Arith}

theorem up_mark {nx : Col} (n8 : nx 0 = 8) (n2 : nx 218 = 0) {u : ℚ} (h : RowRule A (termsOf nx markUp) u) : u = 1 / 128 := by
  have e : termsOf nx markUp = [1 / 128, 0] := by
    simp only [termsOf, markUp, List.map_cons, List.map_nil, n8, n2, mark_vals.2.2.1, mul_zero]; norm_num
  have s : Short ((1 : ℚ) / 128) := ⟨1, -7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [e] at h
  have := h.pair s short_zero (by rwa [add_zero]); rwa [add_zero] at this

theorem gate_terms {nx : Col} (n8 : nx 0 = 8) {w k : ℕ} (hw : val16 w = -2 ^ k) : termsOf nx [(0, 17120), (720, w)] = [896, -(2 ^ k * nx 720)] ∧ termsOf nx [(0, 17088), (720, w)] = [768, -(2 ^ k * nx 720)] := by
  simp only [termsOf, List.map_cons, List.map_nil, n8, mark_vals.2.2.2.1, mark_vals.2.2.2.2.1, hw]; constructor <;> norm_num

/-- the unit that takes the old number of a column away: a bit -/
theorem take_bit {nx : Col} (n8 : nx 0 = 8) {s : ℕ} (hs : nx s = 0 ∨ nx s = 1 / 2 ^ 37) {p : ℚ} (h : Hands A nx [(0, 16768)] [(s, 20096)] p) : p = 0 ∨ p = 1 := by
  have s128 : Short 128 := by simpa using short_int (z := 128) (by norm_num)
  obtain ⟨g, u, hg, hu, hp⟩ := h
  have g1 : g = 128 := by
    have e : termsOf nx [(0, 16768)] = [128] := by simp only [termsOf, List.map_cons, List.map_nil, n8, mark_vals.2.2.2.2.2.2.1]; norm_num
    rw [e] at hg; exact hg.one s128
  rw [g1, A.silu16_id 128 le_rfl] at hp
  have e : termsOf nx [(s, 20096)] = [2 ^ 30 * nx s] := by simp only [termsOf, List.map_cons, List.map_nil, mark_vals.2.2.2.2.2.1]
  rw [e] at hu
  rcases hs with h | h <;> rw [h] at hu
  · left
    rw [mul_zero] at hu
    rw [hu.one short_zero, mul_zero] at hp; exact hp.one short_zero
  · right
    have s : Short ((2 : ℚ) ^ 30 * (1 / 2 ^ 37)) := ⟨1, -7, by norm_num, by norm_num, by norm_num, by norm_num⟩
    rw [hu.one s, show (128 : ℚ) * (2 ^ 30 * (1 / 2 ^ 37)) = 1 by norm_num] at hp
    exact hp.one (by simpa using short_int (z := 1) (by norm_num))

theorem prods_cons {nx : Col} {r : Raw} {us : List Raw} {ps : List ℚ} : Prods A nx (r :: us) ps ↔ ∃ p qs, ps = p :: qs ∧ Hands A nx r.gate r.up p ∧ Prods A nx us qs := by
  cases ps with
  | nil => simp [Prods]
  | cons p qs =>
    constructor
    · rintro ⟨h, h'⟩; exact ⟨p, qs, rfl, h, h'⟩
    · rintro ⟨_, _, e, h, h'⟩; cases e; exact ⟨h, h'⟩

theorem down_cons (s : ℕ) (r : Raw) (us : List Raw) (p : ℚ) (ps : List ℚ) : downTerms s (r :: us) (p :: ps) = (if r.out = s then val16 r.c * p else 0) :: downTerms s us ps := rfl

theorem mult6 (z : ℤ) : Multiple (-6) ((z : ℚ) / 64) := ⟨z, by norm_num; ring⟩

end

section
variable {A : Arith} {nx nx' : Col} (hf : ∀ s, s < 1408 → s ≠ 720 → nx' s = nx s) (n0 : nx 720 = 0) (n8 : nx 0 = 8) (n2 : nx 218 = 0) (bits : ∃ z e : ℤ, |z| ≤ 256 ∧ nx' 720 = z * (2 : ℚ) ^ e)
  (lo : -(1 / 2 ^ 126) ≤ nx' 720) (up : nx' 720 ≤ 1 / 2 ^ 118) (bit : ∀ i, i < 78 → nx (markCol i) = 0 ∨ nx (markCol i) = 1 / 2 ^ 37)

include hf n8 n2 bits lo up in
/-- the two units of a mark, when the column of the counter holds a small number: what they hand over differs by exactly 1 -/
theorem pair_small {w k : ℕ} (hw : val16 w = -2 ^ k) (hk : k ≤ 126) {p p' : ℚ} (h : Hands A nx' [(0, 17120), (720, w)] markUp p) (h' : Hands A nx' [(0, 17088), (720, w)] markUp p') :
    ∃ z : ℤ, 256 ≤ z ∧ z ≤ 388 ∧ p = z / 64 + 1 ∧ p' = z / 64 := by
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have m8 : nx' 0 = 8 := by rw [hf 0 (by norm_num) (by norm_num), n8]
  have m2 : nx' 218 = 0 := by rw [hf 218 (by norm_num) (by norm_num), n2]
  obtain ⟨g, u, hg, hu, hp⟩ := h
  obtain ⟨g', u', hg', hu', hp'⟩ := h'
  rw [(gate_terms m8 hw).1] at hg
  rw [(gate_terms m8 hw).2] at hg'
  have uu := up_mark m8 m2 hu
  have uu' := up_mark m8 m2 hu'
  have p0 : (0 : ℚ) < 2 ^ k := by positivity
  have p1 : (2 : ℚ) ^ k ≤ 2 ^ 126 := pow_le_pow_right₀ (by norm_num) hk
  have T0 : -1 ≤ 2 ^ k * nx' 720 := by
    have a := mul_le_mul_of_nonneg_left lo p0.le
    have b : (2 : ℚ) ^ k * (1 / 2 ^ 126) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; exact p1
    linarith
  have T1 : 2 ^ k * nx' 720 ≤ 256 := by
    have a := mul_le_mul_of_nonneg_left up p0.le
    have b : (2 : ℚ) ^ k * (1 / 2 ^ 118) ≤ 256 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; exact p1.trans (by norm_num)
    exact a.trans b
  obtain ⟨z, e, hz, eν⟩ := bits
  obtain ⟨w, w1, w2, e1, e2, s1, s2⟩ := gates_pair ⟨z, e + k, hz, by rw [eν, zpow_add₀ two, zpow_natCast]; ring⟩ T0 T1 hg hg'
  have q1 : (256 : ℚ) ≤ w := by exact_mod_cast w1
  have q2 : (w : ℚ) ≤ 388 := by exact_mod_cast w2
  rw [uu, A.silu16_id g (by rw [e2]; linarith), mul_one_div] at hp
  rw [uu', A.silu16_id g' (by rw [e1]; linarith), mul_one_div] at hp'
  exact ⟨w, w1, w2, by rw [hp.one s1, e2]; ring, by rw [hp'.one s2, e1]; ring⟩

include n0 n8 n2 in
/-- … and when it holds 0 -/
theorem pair_none (w : ℕ) : Hands A nx [(0, 17120), (720, w)] markUp 7 ∧ Hands A nx [(0, 17088), (720, w)] markUp 6 := by
  have s896 : Short 896 := ⟨224, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s768 : Short 768 := ⟨192, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s7 : Short 7 := by simpa using short_int (z := 7) (by norm_num)
  have s6 : Short 6 := by simpa using short_int (z := 6) (by norm_num)
  have s : Short ((1 : ℚ) / 128) := ⟨1, -7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have u : RowRule A (termsOf nx markUp) (1 / 128) := row_is A s (by simp only [termsOf, markUp, List.map_cons, List.map_nil, n8, n2, mark_vals.2.2.1, mul_zero]; norm_num)
  refine ⟨⟨896, 1 / 128, row_is A s896 ?_, u, ?_⟩, ⟨768, 1 / 128, row_is A s768 ?_, u, ?_⟩⟩
  · simp only [termsOf, List.map_cons, List.map_nil, n8, n0, mark_vals.2.2.2.1, mul_zero]; norm_num
  · rw [A.silu16_id 896 (by norm_num)]; exact row_is A s7 (by norm_num)
  · simp only [termsOf, List.map_cons, List.map_nil, n8, n0, mark_vals.2.2.2.2.1, mul_zero]; norm_num
  · rw [A.silu16_id 768 (by norm_num)]; exact row_is A s6 (by norm_num)

include hf n0 n8 n2 bits lo up bit in
/-- **The units of the first 78 marks.**  What they hand over from the stream with the small number is replaced by what they hand over from the stream with 0 there: in every column the sum is the same, and it is exact. -/
theorem marks_swap : ∀ {is : List ℕ}, (∀ i ∈ is, i < 78) → ∀ {ps' : List ℚ}, Prods A nx' (is.flatMap markUnits) ps' → ∃ ps, Prods A nx (is.flatMap markUnits) ps ∧ (is.flatMap markUnits).length = ps.length ∧ ∀ s,
    (downTerms s (is.flatMap markUnits) ps).sum = (downTerms s (is.flatMap markUnits) ps').sum ∧ (∀ u ∈ downTerms s (is.flatMap markUnits) ps', Multiple (-6) u) ∧
      ((downTerms s (is.flatMap markUnits) ps').map abs).sum ≤ 16 * (is.length : ℚ) ∧ ((∀ i ∈ is, markCol i ≠ s) → downTerms s (is.flatMap markUnits) ps = downTerms s (is.flatMap markUnits) ps') := by
  intro is
  induction is with
  | nil =>
    intro _ ps' h
    cases ps' with
    | nil => exact ⟨[], trivial, rfl, fun s => by simp [downTerms]⟩
    | cons p ps => exact absurd h (by simp [Prods])
  | cons i is ih =>
    intro hi ps' h
    have i78 := hi i List.mem_cons_self
    obtain ⟨_, c2, _, c4, _, _, cw⟩ := mark_col i78
    have e : (i :: is).flatMap markUnits = ⟨markCol i, 16256, markUp, [(0, 17120), (720, 55040 + 128 * i)]⟩ :: ⟨markCol i, 49024, markUp, [(0, 17088), (720, 55040 + 128 * i)]⟩ :: ⟨markCol i, 49024, [(markCol i, 20096)], [(0, 16768)]⟩ ::
        is.flatMap markUnits := by rw [List.flatMap_cons]; rfl
    rw [e] at h ⊢
    obtain ⟨p1, q1, rfl, h1, h⟩ := prods_cons.mp h
    obtain ⟨p2, q2, rfl, h2, h⟩ := prods_cons.mp h
    obtain ⟨p3, q3, rfl, h3, h⟩ := prods_cons.mp h
    obtain ⟨ps, a1, a2, a3⟩ := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h
    obtain ⟨z, z1, z2, e1, e2⟩ := pair_small hf n8 n2 bits lo up cw (by omega) h1 h2
    have same : termsOf nx' [(markCol i, 20096)] = termsOf nx [(markCol i, 20096)] ∧ termsOf nx' [(0, 16768)] = termsOf nx [(0, 16768)] := by
      simp only [termsOf, List.map_cons, List.map_nil, hf _ c2 c4, hf 0 (by norm_num) (by norm_num), and_self]
    have h3' : Hands A nx [(0, 16768)] [(markCol i, 20096)] p3 := by unfold Hands at h3 ⊢; rw [← same.1, ← same.2]; exact h3
    have e3 := take_bit n8 (bit i i78) h3'
    obtain ⟨b1, b2⟩ := pair_none (A := A) n0 n8 n2 (55040 + 128 * i)
    refine ⟨7 :: 6 :: p3 :: ps, prods_cons.mpr ⟨_, _, rfl, b1, prods_cons.mpr ⟨_, _, rfl, b2, prods_cons.mpr ⟨_, _, rfl, h3', a1⟩⟩⟩, by simp only [List.length_cons, a2], fun s => ?_⟩
    obtain ⟨d1, d2, d3, d4⟩ := a3 s
    simp only [down_cons, mark_vals.1, mark_vals.2.1]
    have q1 : (256 : ℚ) ≤ z := by exact_mod_cast z1
    have q2 : (z : ℚ) ≤ 388 := by exact_mod_cast z2
    have ab : |p1| + |p2| + |p3| ≤ 16 := by
      rw [e1, e2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      rcases e3 with h | h <;> rw [h] <;> norm_num <;> linarith
    by_cases hs : markCol i = s
    · simp only [ite_eq_left hs]
      refine ⟨?_, ?_, ?_, fun h => absurd hs (h i List.mem_cons_self)⟩
      · simp only [List.sum_cons, d1, e1, e2]; ring
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | rfl | hu
        · have := mult6 (z + 64); rw [e1, one_mul]; push_cast at this; rwa [add_div, show (64 : ℚ) / 64 = 1 by norm_num] at this
        · have := mult6 (-z); rw [e2]; push_cast at this; rwa [neg_div, ← neg_one_mul (_ / _)] at this
        · rcases e3 with h | h <;> rw [h]
          · exact ⟨0, by norm_num⟩
          · exact ⟨-64, by norm_num⟩
        · exact d2 u hu
      · simp only [List.map_cons, List.sum_cons, one_mul, neg_one_mul, abs_neg, List.length_cons]; push_cast; linarith
    · simp only [ite_eq_right hs]
      refine ⟨by simp only [List.sum_cons, d1], ?_, ?_, fun h => by rw [d4 fun j hj => h j (List.mem_cons_of_mem _ hj)]⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | rfl | hu
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact ⟨0, by simp⟩
        · exact d2 u hu
      · simp only [List.map_cons, List.sum_cons, abs_zero, zero_add, List.length_cons]; push_cast; linarith

end

/-! ### the whole part -/

/-- the norm in front of part 4, when column 720 holds a small number: every other column is exact, and column 720 stays small -/
theorem norm_tiny {A : Arith} {x x' nx' : Col} (c62 : ∀ s, s < 62 → x s = 2 ^ 40) (sh : ∀ s, s < 1408 → Short (x s / 2 ^ 37)) (small : ∀ s, 62 ≤ s → s < 1408 → |x s| ≤ 256)
    (hx : ∀ s, s < 1408 → s ≠ 720 → x' s = x s) (t0 : -(1 / 2 ^ 109) ≤ x' 720) (t1 : x' 720 ≤ 1 / 2 ^ 81) (r1 : StreamNorm A x' nx') :
    (∀ s, s < 1408 → s ≠ 720 → nx' s = x s / 2 ^ 37) ∧ -(1 / 2 ^ 126) ≤ nx' 720 ∧ nx' 720 ≤ 1 / 2 ^ 118 ∧ ∃ z e : ℤ, |z| ≤ 256 ∧ nx' 720 = z * (2 : ℚ) ^ e := by
  have tiny1 : |x' 720| ≤ 1 := abs_le.mpr ⟨le_trans (by norm_num) t0, t1.trans (by norm_num)⟩
  have c' : ∀ s, s < 62 → x' s = 2 ^ 40 := fun s hs => by rw [hx s (by omega) (by omega)]; exact c62 s hs
  have b' : ∀ s, 62 ≤ s → s < 1408 → |x' s| ≤ 256 := fun s h1 h2 => by
    by_cases h : s = 720
    · rw [h]; exact tiny1.trans (by norm_num)
    · rw [hx s h2 h]; exact small s h1 h2
  obtain ⟨o, no, ho, r1⟩ := r1
  obtain ⟨R', R0, R1, hR⟩ := square_sum c' b' ho
  refine ⟨fun s hs hne => ?_, ?_⟩
  · have := r1.stream R' R1 R0 hR (k := s) (by omega) (y := x s / 2 ^ 37) (by rw [mix_low _ _ hs, hx s hs hne]) (sh s hs)
    rwa [mix_low _ _ hs] at this
  · obtain ⟨f, f0, f1, _, f2⟩ := r1 (by rw [hR]; exact (add_le_add le_rfl R1).trans (by norm_num))
    have mean : (2 : ℚ) ^ (2 * 37) ≤ (∑ k ∈ Finset.range 3968, mix x' o k ^ 2) / (3968 : ℕ) := by
      rw [hR, le_div_iff₀ (by norm_num)]; exact le_trans (by norm_num) (le_add_of_nonneg_right R0)
    have fl := factor_small f1 mean
    have f3 : f ≤ 1 / 2 ^ 36 := fl.trans (by norm_num)
    have wt : ∀ (z : Col) (o : ℕ → ℚ), mix z o 720 = z 720 := fun z o => mix_low z o (by norm_num)
    have l0 : -(1 / 2 ^ 127) ≤ x' 720 * f := by
      have a := mul_le_mul_of_nonneg_right t0 f0.le
      have b : (1 : ℚ) / 2 ^ 109 * f ≤ 1 / 2 ^ 109 * (1 / 2 ^ 36) := mul_le_mul_of_nonneg_left f3 (by positivity)
      rw [neg_mul] at a
      exact le_trans (by norm_num) (le_trans (neg_le_neg b) a)
    have l1 : x' 720 * f ≤ 1 / 2 ^ 118 * (1 + 1 / 4096) := by
      have a := mul_le_mul_of_nonneg_right t1 f0.le
      have b : (1 : ℚ) / 2 ^ 81 * f ≤ 1 / 2 ^ 81 * ((1 + 1 / 4096) / 2 ^ 37) := mul_le_mul_of_nonneg_left fl (by positivity)
      exact (a.trans b).trans (by norm_num)
    obtain ⟨v, v1, v2⟩ := f2 720 (by norm_num) (by rw [wt]; exact l0) (by rw [wt]; exact l1.trans (by norm_num))
    rw [wt] at v1 v2
    have v3 := v2.mono (β' := 1 / 2 ^ 118 * (1 + 1 / 600)) ((mul_le_mul_of_nonneg_right l1 (by norm_num)).trans (by norm_num))
    rw [v1]
    refine ⟨?_, A.cap (by norm_num) (v3.le (by norm_num)), A.rb_bits v⟩
    have := A.rb_mono _ _ v3.1
    rwa [A.rb_low] at this

/-- dividing by `2 ^ 37` is a norm of the exact stream -/
theorem norm_exact (A : Arith) {x : Col} (c62 : ∀ s, s < 62 → x s = 2 ^ 40) (sh : ∀ s, s < 1408 → Short (x s / 2 ^ 37)) (small : ∀ s, 62 ≤ s → s < 1408 → |x s| ≤ 256) :
    StreamNorm A x fun s => x s / 2 ^ 37 := by
  obtain ⟨Q, Q0, Q1, hQ⟩ := square_sum (o := fun _ => 0) c62 small fun _ => by norm_num
  have each : ∀ k, k < 3968 → ∃ y, mix (fun s => x s / 2 ^ 37) (fun _ => 0) k = A.rb y ∧ |y - mix x (fun _ => 0) k * (1 / 2 ^ 37)| ≤ |mix x (fun _ => 0) k * (1 / 2 ^ 37)| / 4096 := by
    intro k _
    by_cases h : k < 1408
    · refine ⟨x k / 2 ^ 37, ?_, ?_⟩
      · rw [mix_low _ _ h]; exact (A.rb_short _ (sh k h)).symm
      · rw [mix_low _ _ h, mul_one_div, sub_self, abs_zero]; exact div_nonneg (abs_nonneg _) (by norm_num)
    · refine ⟨0, ?_, ?_⟩
      · unfold mix; rw [ite_eq_right h]; exact (A.rb_short 0 short_zero).symm
      · unfold mix; rw [ite_eq_right h]; simp
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by norm_num, fun _ => ⟨1 / 2 ^ 37, by positivity, ?_, fun k hk _ => each k hk, fun k hk h0 _ => low_of_near (each k hk) h0⟩⟩
  rw [hQ]
  have e : ((1 : ℚ) / 2 ^ 37) ^ 2 * ((62 * (2 ^ 40) ^ 2 + Q) / (3968 : ℕ) + 1 / 10 ^ 6) - 1 = Q / (62 * 2 ^ 80) + 1 / (10 ^ 6 * 2 ^ 74) := by push_cast; ring
  have q : Q / (62 * 2 ^ 80) ≤ 2 ^ 70 / (62 * 2 ^ 80) := div_le_div_of_nonneg_right Q1 (by norm_num)
  have p : 0 ≤ Q / (62 * 2 ^ 80) + 1 / (10 ^ 6 * 2 ^ 74) := add_nonneg (div_nonneg Q0 (by norm_num)) (by norm_num)
  rw [e, abs_of_nonneg p]
  norm_num at q ⊢; linarith

theorem prods_join {A : Arith} {nx : Col} : ∀ {a b : List Raw} {pa pb : List ℚ}, Prods A nx a pa → Prods A nx b pb → Prods A nx (a ++ b) (pa ++ pb) := by
  intro a
  induction a with
  | nil => intro b pa pb h h'; cases pa with
    | nil => exact h'
    | cons p pa => exact absurd h (by simp [Prods])
  | cons r a ih => intro b pa pb h h'; cases pa with
    | nil => exact absurd h (by simp [Prods])
    | cons p pa => exact ⟨h.1, ih h.2 h'⟩

/-- **Part 4 cannot tell a small counter from an empty one.**  What the machine computes from a stream with a small number in column 720 it may also compute from the same stream with 0 there.  (`x 218`: the mark of
a token that opens a tool call.) -/
theorem ff4_swap {A : Arith} {x x' y : Col} (c62 : ∀ s, s < 62 → x s = 2 ^ 40) (sh : ∀ s, s < 1408 → Short (x s / 2 ^ 37)) (small : ∀ s, 62 ≤ s → s < 1408 → |x s| ≤ 256) (x0 : x 720 = 0) (x1 : x 218 = 0)
    (bit : ∀ i, i < 78 → x (markCol i) = 0 ∨ x (markCol i) = 1) (hx : ∀ s, s < 1408 → s ≠ 720 → x' s = x s) (t0 : -(1 / 2 ^ 109) ≤ x' 720) (t1 : x' 720 ≤ 1 / 2 ^ 81) (R : FFRun A (ff 4) x' y) : FFRun A (ff 4) x y := by
  obtain ⟨nx', ps', d, r1, r2, r3, r4⟩ := R
  obtain ⟨nf, lo, up, bits⟩ := norm_tiny c62 sh small hx t0 t1 r1
  obtain ⟨nx, hnx⟩ : ∃ nx : Col, nx = fun s => x s / 2 ^ 37 := ⟨_, rfl⟩
  have nx_at : ∀ s, nx s = x s / 2 ^ 37 := fun s => by rw [hnx]
  have N : StreamNorm A x nx := by rw [hnx]; exact norm_exact A c62 sh small
  have hf : ∀ s, s < 1408 → s ≠ 720 → nx' s = nx s := fun s h1 h2 => by rw [nf s h1 h2, nx_at]
  have n0 : nx 720 = 0 := by rw [nx_at, x0, zero_div]
  have n8 : nx 0 = 8 := by rw [nx_at, c62 0 (by norm_num)]; norm_num
  have n2 : nx 218 = 0 := by rw [nx_at, x1, zero_div]
  have nb : ∀ i, i < 78 → nx (markCol i) = 0 ∨ nx (markCol i) = 1 / 2 ^ 37 := fun i hi => by rw [nx_at]; rcases bit i hi with h | h <;> rw [h]; exacts [Or.inl (zero_div _), Or.inr rfl]
  have m8 : nx' 0 = 8 := by rw [hf 0 (by norm_num) (by norm_num), n8]
  -- the units in three pieces
  obtain ⟨u1, u2, u3⟩ := ff4_units
  have u1 := unitsB_sound u1
  have u2 := unitsB_sound u2
  obtain ⟨B, hB⟩ : ∃ B, B = (ff 4).drop 239 := ⟨_, rfl⟩
  rw [← hB] at u3
  have hu : ff 4 = (List.range 78).flatMap markUnits ++ (lastUnits ++ B) := by
    rw [← u1, ← u2, hB, show 239 = 234 + 5 from rfl, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hu] at r2 r3 ⊢
  obtain ⟨pa', pq, rfl, l1, p1, p2⟩ := prods_append r2
  obtain ⟨pm', pb, rfl, l2, p3, p4⟩ := prods_append p2
  obtain ⟨pa, a1, a2, a3⟩ := marks_swap hf n0 n8 n2 bits lo up nb (fun i hi => List.mem_range.mp hi) p1
  -- the last two marks
  unfold lastUnits at p3
  obtain ⟨q1, _, rfl, h1, p3⟩ := prods_cons.mp p3
  obtain ⟨q2, _, rfl, h2, p3⟩ := prods_cons.mp p3
  obtain ⟨q3, _, rfl, h3, p3⟩ := prods_cons.mp p3
  obtain ⟨q4, _, rfl, h4, p3⟩ := prods_cons.mp p3
  obtain ⟨q5, e5, rfl, h5, p3⟩ := prods_cons.mp p3
  obtain rfl : e5 = [] := by cases e5 with
    | nil => rfl
    | cons p ps => exact absurd p3 (by simp [Prods])
  obtain ⟨z, z1, z2, e1, e2⟩ := pair_small hf n8 n2 bits lo up (k := 125) mark_vals.2.2.2.2.2.2.2.1 (by norm_num) h1 h2
  obtain ⟨z', z3, z4, e3, e4⟩ := pair_small hf n8 n2 bits lo up (k := 126) mark_vals.2.2.2.2.2.2.2.2 (by norm_num) h4 h5
  have s128 : Short 128 := by simpa using short_int (z := 128) (by norm_num)
  have s1 : Short 1 := by simpa using short_int (z := 1) (by norm_num)
  have single : ∀ t : ℚ, nz [t] ≤ 1 ∧ (([t] : List ℚ).map abs).sum = |([t] : List ℚ).sum| ∧ ([t] : List ℚ).sum = t := fun t => ⟨by unfold nz; exact (List.length_filter_le _ _).trans (by simp), by simp, by simp⟩
  have tiny3 : |q3| ≤ 1 / 2 ^ 81 := by
    obtain ⟨g, u, hg, hu, hp⟩ := h3
    have e : termsOf nx' [(0, 16768)] = [128] := by simp only [termsOf, List.map_cons, List.map_nil, m8, mark_vals.2.2.2.2.2.2.1]; norm_num
    rw [e] at hg
    rw [hg.one s128, A.silu16_id 128 le_rfl] at hp
    have e : termsOf nx' [(720, 20096)] = [2 ^ 30 * nx' 720] := by simp only [termsOf, List.map_cons, List.map_nil, mark_vals.2.2.2.2.2.1]
    rw [e] at hu
    obtain ⟨n1, n2, n3⟩ := single (2 ^ 30 * nx' 720)
    obtain ⟨a, b⟩ := hu.small n1 n2 (a := 95) (b := 88) (by norm_num) (by norm_num)
      (by rw [n3]; have := mul_le_mul_of_nonneg_left lo (show (0 : ℚ) ≤ 2 ^ 30 by norm_num); exact le_trans (by norm_num) this)
      (by rw [n3]; have := mul_le_mul_of_nonneg_left up (show (0 : ℚ) ≤ 2 ^ 30 by norm_num); exact this.trans (by norm_num))
    obtain ⟨n1, n2, n3⟩ := single (128 * u)
    obtain ⟨a', b'⟩ := hp.small n1 n2 (a := 87) (b := 81) (by norm_num) (by norm_num)
      (by rw [n3]; have := mul_le_mul_of_nonneg_left a (show (0 : ℚ) ≤ 128 by norm_num); exact le_trans (by norm_num) this)
      (by rw [n3]; have := mul_le_mul_of_nonneg_left b (show (0 : ℚ) ≤ 128 by norm_num); exact this.trans (by norm_num))
    exact abs_le.mpr ⟨le_trans (by norm_num) a', b'⟩
  have h3' : Hands A nx [(0, 16768)] [(720, 20096)] 0 := by
    refine ⟨128, 0, row_is A s128 ?_, row_is A short_zero ?_, row_is A short_zero (by simp)⟩
    · simp only [termsOf, List.map_cons, List.map_nil, n8, mark_vals.2.2.2.2.2.2.1]; norm_num
    · simp only [termsOf, List.map_cons, List.map_nil, n0, mul_zero]; simp
  obtain ⟨b1, b2⟩ := pair_none (A := A) n0 n8 n2 65024
  obtain ⟨b4, b5⟩ := pair_none (A := A) n0 n8 n2 65152
  have mid : Prods A nx lastUnits [7, 6, 0, 7, 6] :=
    prods_cons.mpr ⟨_, _, rfl, b1, prods_cons.mpr ⟨_, _, rfl, b2, prods_cons.mpr ⟨_, _, rfl, h3', prods_cons.mpr ⟨_, _, rfl, b4, prods_cons.mpr ⟨_, _, rfl, b5, trivial⟩⟩⟩⟩⟩
  -- the other units
  have oth : ∀ r ∈ B, (∀ e ∈ r.gate ++ r.up, nx e.1 = nx' e.1) ∧ ¬(441 ≤ T0.own 5 r.out ∧ T0.own 5 r.out ≤ 520) := by
    intro r hr
    have := List.all_eq_true.mp u3 r hr
    unfold otherB freeB at this
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨fun e he => ?_, fun h => ?_⟩
    · have q : (e.1).beq 720 = false ∧ (e.1).blt 1408 = true := (List.mem_append.mp he).elim (b e) (a e)
      refine (hf e.1 (by simpa [Nat.blt_eq] using q.2) fun h => ?_).symm
      rw [h] at q; simp at q
    · rw [Nat.ble_eq.mpr h.1, Nat.ble_eq.mpr h.2] at c; simp at c
  have p4' : Prods A nx B pb := prods_congr (fun r hr => (oth r hr).1) p4
  have outA : ∀ s, (∀ i, i < 78 → markCol i ≠ s) → ∀ r ∈ (List.range 78).flatMap markUnits, r.out ≠ s := by
    intro s h r hr
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have o : r.out = markCol i := by
      unfold markUnits at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    rw [o]; exact h i (List.mem_range.mp hi)
  have outB : ∀ s, (441 ≤ T0.own 5 s ∧ T0.own 5 s ≤ 520) → ∀ r ∈ B, r.out ≠ s := fun s h r hr e => (oth r hr).2 (by rw [e]; exact h)
  have own0 := Nat.eq_of_beq_eq_true last_cols.1
  have own1 := Nat.eq_of_beq_eq_true last_cols.2
  -- the column of the counter
  have mid' : ∀ s, downTerms s lastUnits [q1, q2, q3, q4, q5] = [if 720 = s then q1 else 0, if 720 = s then -q2 else 0, if 720 = s then -q3 else 0, if 721 = s then q4 else 0, if 721 = s then -q5 else 0] := fun s => by
    unfold lastUnits; simp only [down_cons, mark_vals.1, mark_vals.2.1, one_mul, neg_one_mul]; rfl
  have midn : ∀ s, downTerms s lastUnits [7, 6, 0, 7, 6] = [if 720 = s then 7 else 0, if 720 = s then -6 else 0, if 720 = s then -0 else 0, if 721 = s then 7 else 0, if 721 = s then -6 else 0] := fun s => by
    unfold lastUnits; simp only [down_cons, mark_vals.1, mark_vals.2.1, one_mul, neg_one_mul]; rfl
  have split' : ∀ s, downTerms s ((List.range 78).flatMap markUnits ++ (lastUnits ++ B)) (pa' ++ ([q1, q2, q3, q4, q5] ++ pb)) =
      downTerms s ((List.range 78).flatMap markUnits) pa' ++ (downTerms s lastUnits [q1, q2, q3, q4, q5] ++ downTerms s B pb) := fun s => by rw [down_append l1, down_append (by rfl)]
  have split : ∀ s, downTerms s ((List.range 78).flatMap markUnits ++ (lastUnits ++ B)) (pa ++ ([7, 6, 0, 7, 6] ++ pb)) =
      downTerms s ((List.range 78).flatMap markUnits) pa ++ (downTerms s lastUnits [7, 6, 0, 7, 6] ++ downTerms s B pb) := fun s => by rw [down_append a2, down_append (by rfl)]
  have zq1 : (256 : ℚ) ≤ z := by exact_mod_cast z1
  have zq2 : (z : ℚ) ≤ 388 := by exact_mod_cast z2
  obtain ⟨w1, w2⟩ := abs_le.mp tiny3
  norm_num at w1 w2
  have d7 : d 720 = 1 := by
    have r := r3 720 (by norm_num)
    rw [split', ← List.append_assoc] at r
    have r := r.trim (down_zero (outA 720 fun i hi => (mark_col hi).2.2.2.1) pa' x).1 (down_zero (outB 720 (by rw [own0]; norm_num)) pb x).1
    rw [mid'] at r
    simp only [ite_true, show ¬(721 = 720) by norm_num, ite_false] at r
    obtain ⟨s, f1, f2, _⟩ := r.bound (m := 5) (by simp) (by norm_num) (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, abs_zero, e1, e2, abs_of_pos (show (0 : ℚ) < z / 64 + 1 by linarith), abs_of_pos (show (0 : ℚ) < z / 64 by linarith)]
      norm_num; linarith [abs_le.mpr ⟨w1, w2⟩])
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, abs_zero, e1, e2, abs_of_pos (show (0 : ℚ) < z / 64 + 1 by linarith), abs_of_pos (show (0 : ℚ) < z / 64 by linarith)] at f2
    rw [f1]
    refine A.rb_near 1 s s1 ?_
    have q : |q3| ≤ 1 / 1000 := tiny3.trans (by norm_num)
    have f3 : |s - (z / 64 + 1 + (-(z / 64) + (-q3 + (0 + (0 + 0)))))| ≤ 1 / 1000 := f2.trans (by push_cast; norm_num at q ⊢; linarith)
    obtain ⟨v1, v2⟩ := abs_le.mp f3
    obtain ⟨v3, v4⟩ := abs_le.mp q
    rw [abs_one, abs_le]; constructor <;> linarith
  have y7 : y 720 = 1 := by
    have h := r4 720 (by norm_num)
    rw [d7] at h
    have q : |x' 720| ≤ 1 / 1000 := abs_le.mpr ⟨le_trans (by norm_num) t0, t1.trans (by norm_num)⟩
    obtain ⟨s, e1, e2, _⟩ := h.bound (m := 2) (by simp) (by norm_num) (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_one]; norm_num at q ⊢; linarith)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_one] at e2
    rw [e1]
    refine A.rb_near 1 s s1 ?_
    have f3 : |s - (x' 720 + (1 + 0))| ≤ 1 / 10000 := e2.trans (by push_cast; norm_num at q ⊢; linarith)
    obtain ⟨v1, v2⟩ := abs_le.mp f3
    obtain ⟨v3, v4⟩ := abs_le.mp q
    rw [abs_one, abs_le]; constructor <;> linarith
  refine ⟨nx, pa ++ ([7, 6, 0, 7, 6] ++ pb), d, N, prods_join a1 (prods_join mid p4'), fun s hs => ?_, fun s hs => ?_⟩
  · rw [split]
    by_cases h0 : s = 720
    · subst h0
      rw [d7]
      refine row_is A s1 ?_
      rw [List.sum_append, List.sum_append, (sum_zeros (down_zero (outA 720 fun i hi => (mark_col hi).2.2.2.1) pa x).1).1, (sum_zeros (down_zero (outB 720 (by rw [own0]; norm_num)) pb x).1).1, midn]; norm_num
    have r := r3 s hs
    rw [split'] at r
    by_cases h1 : s = 721
    · subst h1
      have za' := (down_zero (outA 721 fun i hi => (mark_col hi).2.2.2.2.1) pa' x).1
      have zb := (down_zero (outB 721 (by rw [own1]; norm_num)) pb x).1
      have za := (sum_zeros (down_zero (outA 721 fun i hi => (mark_col hi).2.2.2.2.1) pa x).1).1
      have zq3 : (256 : ℚ) ≤ z' := by exact_mod_cast z3
      have zq4 : (z' : ℚ) ≤ 388 := by exact_mod_cast z4
      refine r.same (exact_marks (fun t ht => ?_) ?_) ?_
      · rw [List.mem_append, List.mem_append] at ht
        rcases ht with ht | ht | ht
        · rw [za' t ht]; exact ⟨0, by simp⟩
        · rw [mid'] at ht
          simp only [show ¬(720 = 721) by norm_num, ite_false, ite_true, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨0, by simp⟩
          · have := mult6 (z' + 64); rw [e3]; push_cast at this; rwa [add_div, show (64 : ℚ) / 64 = 1 by norm_num] at this
          · have := mult6 (-z'); rw [e4]; push_cast at this; rwa [neg_div] at this
        · rw [zb t ht]; exact ⟨0, by simp⟩
      · rw [List.map_append, List.map_append, List.sum_append, List.sum_append, (sum_zeros za').2, (sum_zeros zb).2, mid']
        simp only [show ¬(720 = 721) by norm_num, ite_false, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_neg, abs_zero, e3, e4, abs_of_pos (show (0 : ℚ) < z' / 64 + 1 by linarith),
          abs_of_pos (show (0 : ℚ) < z' / 64 by linarith)]
        norm_num; linarith
      · rw [List.sum_append, List.sum_append, List.sum_append, List.sum_append, (sum_zeros za').1, za, mid', midn]
        simp only [show ¬(720 = 721) by norm_num, ite_false, ite_true, List.sum_cons, List.sum_nil, e3, e4]; ring
    have zm : downTerms s lastUnits [q1, q2, q3, q4, q5] = [0, 0, 0, 0, 0] := by rw [mid']; simp only [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1)]
    have zn : downTerms s lastUnits [7, 6, 0, 7, 6] = [0, 0, 0, 0, 0] := by rw [midn]; simp only [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1)]
    rw [zm] at r
    rw [zn]
    obtain ⟨c1, c2, c3, c4⟩ := a3 s
    by_cases hm : ∃ i, i < 78 ∧ markCol i = s
    · obtain ⟨i, hi, hs'⟩ := hm
      have zb := (down_zero (outB s (by rw [← hs', (mark_col hi).1]; omega)) pb x).1
      refine r.same (exact_marks (fun t ht => ?_) ?_) ?_
      · rw [List.mem_append, List.mem_append] at ht
        rcases ht with ht | ht | ht
        · exact c2 t ht
        · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ht; rw [ht]; exact ⟨0, by simp⟩
        · rw [zb t ht]; exact ⟨0, by simp⟩
      · rw [List.map_append, List.map_append, List.sum_append, List.sum_append, (sum_zeros zb).2]
        rw [List.length_range] at c3
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, abs_zero]
        norm_num at c3 ⊢; linarith
      · rw [List.sum_append, List.sum_append, List.sum_append, List.sum_append, c1]
    · rw [c4 fun i hi h => hm ⟨i, List.mem_range.mp hi, h⟩]; exact r
  · by_cases h : s = 720
    · subst h
      rw [x0, d7, y7]; exact row_is A s1 (by norm_num)
    · have := r4 s hs
      rwa [hx s hs h] at this

end Chip
