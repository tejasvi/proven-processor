/-
Chip.FloatFF: a feed-forward part as the machine computes it, and a finite check on its stored units under which every 16-bit result is the exact one.
-/
import Chip.Arith
import Chip.Raw

open scoped BigOperators

namespace Chip

/-! ### the part as the machine computes it -/

/-- the products of a stored row with the normed stream -/
def termsOf (nx : Col) (es : List (ℕ × ℕ)) : List ℚ := es.map fun e => val16 e.2 * nx e.1

/-- the 16-bit numbers that the units give: rounded gate, activation, rounded product with the rounded up row -/
def Prods (A : Arith) (nx : Col) : List Raw → List ℚ → Prop
  | [], [] => True
  | r :: rs, p :: ps => (∃ g u, RowRule A (termsOf nx r.gate) g ∧ RowRule A (termsOf nx r.up) u ∧ RowRule A [A.silu16 g * u] p) ∧ Prods A nx rs ps
  | _, _ => False

/-- the products of the output row of column `s` with these numbers -/
def downTerms (s : ℕ) : List Raw → List ℚ → List ℚ
  | r :: rs, p :: ps => (if r.out = s then val16 r.c * p else 0) :: downTerms s rs ps
  | _, _ => []

/-- the 1,408 machine columns `x`, and 0 in the 2,560 original columns, as it is at a token of the machine (here the machine columns are numbered first) -/
def withText (x : Col) : ℕ → ℚ := fun k => if k < 1408 then x k else 0

/-- **The 3,968 columns of the stream**: the 1,408 machine columns `x`, which are numbered first here, and the 2,560 original columns `o` -/
def mix (x : Col) (o : ℕ → ℚ) : ℕ → ℚ := fun k => if k < 1408 then x k else o (k - 1408)

/-- **The norm in front of a part.**  It runs over all 3,968 columns.  `x` and `nx` are the machine columns before and behind it.  In the original columns stand some numbers `o` of size at most `2 ^ 16`: 0 at a token of the machine, and at a
word of the language model the word's own numbers.  What the norm makes of them, `no`, is read by no stored row of the machine. -/
def StreamNorm (A : Arith) (x nx : Col) : Prop := ∃ o no : ℕ → ℚ, (∀ k, |o k| ≤ 2 ^ 16) ∧ NormRule A 3968 (mix x o) (mix nx no)

/-- A feed-forward part in the machine's arithmetic: norm, two rows for each unit, the output rows, and the rounded sum with the stream.  `x` and `y` are the 1,408 machine columns
before and behind. -/
def FFRun (A : Arith) (units : List Raw) (x y : Col) : Prop :=
  ∃ (nx : Col) (ps : List ℚ) (d : Col), StreamNorm A x nx ∧ Prods A nx units ps ∧
    (∀ s, s < 1408 → RowRule A (downTerms s units ps) (d s)) ∧ ∀ s, s < 1408 → RowRule A [x s, d s] (y s)

/-! ### ranges -/

/-- a whole number between `lo` and `hi`, divided by `2 ^ k` -/
structure Rng where
  lo : ℤ
  hi : ℤ
  k : ℕ
def In (y : ℚ) (r : Rng) : Prop := ∃ z : ℤ, y = z / 2 ^ r.k ∧ r.lo ≤ z ∧ z ≤ r.hi

/-- fractions with at most `2 ^ 16` in the denominator are looked at; `2 ^ 186` is the common denominator of all products of a stored number with a normed one -/
def KM : ℕ := 16

/-- one product, as a whole number over `2 ^ 186`: is it a multiple of `D`, its lowest and highest value, its largest size -/
def entB (rg : ℕ → Rng) (D : ℤ) (e : ℕ × ℕ) : Bool × ℤ × ℤ × ℤ :=
  let r := rg e.1
  let w := ival e.2 * 2 ^ (KM - r.k)
  (Nat.ble r.k KM && ((w % D == 0) || (r.lo == r.hi && (w * r.lo) % D == 0)), bif decide (0 ≤ w) then w * r.lo else w * r.hi, bif decide (0 ≤ w) then w * r.hi else w * r.lo, |w| * max |r.lo| |r.hi|)

/-- A row reads only the 1,408 machine columns, and not column 217: this one holds no value of the circuit but the marker that tells the last norm whether the machine or the language model speaks. -/
def readsE (e : ℕ × ℕ) : Bool := Nat.blt e.1 1408 && !Nat.beq e.1 217
theorem readsE_ok {e : ℕ × ℕ} (h : readsE e = true) : e.1 < 1408 ∧ e.1 ≠ 217 := by
  unfold readsE at h
  rw [Bool.and_eq_true] at h
  refine ⟨by simpa [Nat.blt_eq] using h.1, fun c => ?_⟩
  have := h.2
  rw [c, show Nat.beq 217 217 = true from rfl] at this; simp at this

/-- a whole row -/
def rowB (rg : ℕ → Rng) (D : ℤ) : List (ℕ × ℕ) → Bool × ℤ × ℤ × ℤ
  | [] => (true, 0, 0, 0)
  | e :: es =>
    let a := entB rg D e
    let b := rowB rg D es
    (a.1 && b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

theorem entB_sound {rg : ℕ → Rng} {D : ℤ} {nx : Col} {e : ℕ × ℕ} (hx : ∀ x : ℚ, nx e.1 = x / 2 ^ 37 → (rg e.1).k ≤ KM → In x (rg e.1)) (h : (entB rg D e).1 = true) :
    ∃ t : ℤ, val16 e.2 * nx e.1 = (D * t : ℤ) / 2 ^ 186 ∧ (entB rg D e).2.1 ≤ D * t ∧ D * t ≤ (entB rg D e).2.2.1 ∧ |D * t| ≤ (entB rg D e).2.2.2 := by
  have hk0 : (rg e.1).k ≤ KM := by
    unfold entB at h; simp only [Bool.and_eq_true] at h; exact Nat.le_of_ble_eq_true h.1
  obtain ⟨z, hz, h1, h2⟩ := hx (nx e.1 * 2 ^ 37) (by rw [mul_div_assoc, div_self (by norm_num), mul_one]) hk0
  clear hk0
  unfold entB at h ⊢
  generalize hr : rg e.1 = r at h hz h1 h2 ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
  obtain ⟨hk, hd⟩ := h
  have hk := Nat.le_of_ble_eq_true hk
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = ival e.2 * 2 ^ (KM - r.k) := ⟨_, rfl⟩
  rw [← hw] at hd ⊢
  obtain ⟨t, ht⟩ : ∃ t : ℤ, w * z = D * t := by
    rcases hd with hd | ⟨h3, hd⟩
    · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hd
      exact ⟨c * z, by rw [← mul_assoc, ← hc]⟩
    · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hd
      have : z = r.lo := by omega
      exact ⟨c, by rw [this, hc]⟩
  refine ⟨t, ?_, ?_⟩
  · have e1 : ((D * t : ℤ) : ℚ) = (ival e.2 : ℚ) * 2 ^ (KM - r.k) * z := by
      rw [← ht, hw]; push_cast; ring
    have e2 : nx e.1 = (z : ℚ) / 2 ^ r.k / 2 ^ 37 := by rw [← hz, mul_div_assoc, div_self (by norm_num), mul_one]
    rw [e1, e2, val16]
    have e3 : (2 : ℚ) ^ 186 = 2 ^ 133 * 2 ^ 37 * (2 ^ (KM - r.k) * 2 ^ r.k) := by
      rw [← pow_add (2 : ℚ) (KM - r.k), show KM - r.k + r.k = 16 by unfold KM at *; omega]; norm_num
    rw [e3]
    have p1 : (2 : ℚ) ^ (KM - r.k) ≠ 0 := by positivity
    have p2 : (2 : ℚ) ^ r.k ≠ 0 := by positivity
    field_simp
  · rw [← ht]
    by_cases h0 : 0 ≤ w
    · simp only [h0, decide_true, Bool.cond_true]
      refine ⟨mul_le_mul_of_nonneg_left h1 h0, mul_le_mul_of_nonneg_left h2 h0, ?_⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact abs_le_max_abs_abs h1 h2
    · simp only [h0, decide_false, Bool.cond_false]
      have h0' : w ≤ 0 := by omega
      refine ⟨mul_le_mul_of_nonpos_left h2 h0', mul_le_mul_of_nonpos_left h1 h0', ?_⟩
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact abs_le_max_abs_abs h1 h2

/-- what the check of a row says about its products and their sum -/
theorem rowB_sound {rg : ℕ → Rng} {D : ℤ} {nx : Col} (es : List (ℕ × ℕ)) (hx : ∀ e ∈ es, ∀ x : ℚ, nx e.1 = x / 2 ^ 37 → (rg e.1).k ≤ KM → In x (rg e.1))
    (h : (rowB rg D es).1 = true) :
    (∀ t ∈ termsOf nx es, ∃ z : ℤ, t = (D * z : ℤ) / 2 ^ 186) ∧ (∃ z : ℤ, (termsOf nx es).sum = (D * z : ℤ) / 2 ^ 186 ∧ (rowB rg D es).2.1 ≤ D * z ∧ D * z ≤ (rowB rg D es).2.2.1) ∧
      ((termsOf nx es).map abs).sum ≤ ((rowB rg D es).2.2.2 : ℚ) / 2 ^ 186 := by
  induction es with
  | nil => exact ⟨by simp [termsOf], ⟨0, by simp [termsOf], by simp [rowB], by simp [rowB]⟩, by simp [termsOf, rowB]⟩
  | cons e es ih =>
    simp only [rowB, Bool.and_eq_true] at h
    obtain ⟨t, a1, a2, a3, a4⟩ := entB_sound (hx e List.mem_cons_self) h.1
    obtain ⟨b1, ⟨z, b2, b3, b4⟩, b5⟩ := ih (fun e' he => hx e' (List.mem_cons_of_mem _ he)) h.2
    have hc : termsOf nx (e :: es) = val16 e.2 * nx e.1 :: termsOf nx es := rfl
    rw [hc]
    refine ⟨?_, ⟨t + z, ?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨t, a1⟩
      · exact b1 u hu
    · rw [List.sum_cons, a1, b2]; push_cast; ring
    · show _ + _ ≤ _; rw [mul_add]; omega
    · show _ ≤ _ + _; rw [mul_add]; omega
    · rw [List.map_cons, List.sum_cons, a1]
      show _ ≤ (((entB rg D e).2.2.2 + (rowB rg D es).2.2.2 : ℤ) : ℚ) / 2 ^ 186
      have : |((D * t : ℤ) : ℚ) / 2 ^ 186| ≤ ((entB rg D e).2.2.2 : ℚ) / 2 ^ 186 := by
        rw [abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ 186 by norm_num)]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact_mod_cast a4
      rw [Int.cast_add, add_div]; exact add_le_add this b5

/-! ### one unit -/

/-- The check of a unit.  The gate row is a sum of multiples of 128 whose value is at most `256 * 128`; the up row, in steps of `2 ^ (j - 186)`, has at most 8 significant bits; so has the
product.  `up` is another upper bound for a row, which knows more than the range of each column. -/
def unitB (rg : ℕ → Rng) (up : List (ℕ × ℕ) → ℤ) (j : ℕ) (r : Raw) : Bool :=
  let g := rowB rg (2 ^ 193) r.gate
  let u := rowB rg (2 ^ j) r.up
  let hi := bif decide (g.2.2.1 ≤ 2 ^ 201) then g.2.2.1 else up r.gate
  g.1 && u.1 && decide (g.2.2.2 ≤ 2 ^ 217) && decide (hi ≤ 2 ^ 201) && decide (u.2.2.2 ≤ 2 ^ (j + 24)) && decide (max |u.2.1| |u.2.2.1| ≤ 2 ^ (j + 8)) &&
    decide (max hi 0 * max |u.2.1| |u.2.2.1| ≤ 2 ^ (j + 201)) && Nat.ble 66 j && Nat.ble j 220

/-- the largest size of the product of a unit, in steps of `2 ^ (j - 179)`, times `2 ^ (j + 193)` -/
def sizeB (rg : ℕ → Rng) (up : List (ℕ × ℕ) → ℤ) (j : ℕ) (r : Raw) : ℤ :=
  let g := rowB rg (2 ^ 193) r.gate
  let u := rowB rg (2 ^ j) r.up
  max (bif decide (g.2.2.1 ≤ 2 ^ 201) then g.2.2.1 else up r.gate) 0 * max |u.2.1| |u.2.2.1|

theorem exact_of_steps {ts : List ℚ} {j : ℕ} {a : ℤ} (h1 : ∀ t ∈ ts, ∃ z : ℤ, t = (2 ^ j * z : ℤ) / 2 ^ 186) (h2 : (ts.map abs).sum ≤ (a : ℚ) / 2 ^ 186) (h3 : a ≤ 2 ^ (j + 24))
    (h4 : 60 ≤ j) (h5 : j ≤ 288) : Exact24 ts := by
  have e : (2 : ℚ) ^ ((j : ℤ) - 186) = 2 ^ j / 2 ^ 186 := by rw [zpow_sub₀ (by norm_num)]; norm_cast
  refine exact24_of ((j : ℤ) - 186) (fun t ht => ?_) ?_ (by omega) (by omega)
  · obtain ⟨z, hz⟩ := h1 t ht
    exact ⟨z, by rw [hz, e]; push_cast; ring⟩
  · rw [e]
    have : (a : ℚ) ≤ 2 ^ (j + 24) := by exact_mod_cast h3
    calc (ts.map abs).sum ≤ (a : ℚ) / 2 ^ 186 := h2
      _ ≤ 2 ^ (j + 24) / 2 ^ 186 := div_le_div_of_nonneg_right this (by norm_num)
      _ = 2 ^ 24 * (2 ^ j / 2 ^ 186) := by rw [pow_add]; ring

/-- the product of a unit that passed the check: exact -/
theorem unitB_sound {A : Arith} {rg : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {j : ℕ} {r : Raw} {x nx : Col} (hn : ∀ s, s < 1408 → nx s = x s / 2 ^ 37)
    (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186)
    (hb : ∀ e ∈ r.gate ++ r.up, e.1 < 1408 ∧ ((rg e.1).k ≤ KM → In (x e.1) (rg e.1))) (h : unitB rg up j r = true) {g u p : ℚ} (hg : RowRule A (termsOf nx r.gate) g)
    (hu : RowRule A (termsOf nx r.up) u) (hp : RowRule A [A.silu16 g * u] p) :
    p = max (rdot x r.gate) 0 * rdot x r.up ∧ ∃ z : ℤ, p = z * (2 : ℚ) ^ ((j : ℤ) - 179) ∧ |z| ≤ 256 ∧ |z| * 2 ^ (j + 193) ≤ sizeB rg up j r := by
  simp only [unitB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, u1⟩, g2⟩, g3⟩, u2⟩, u3⟩, m1⟩, j1⟩, j2⟩ := h
  have j1 := Nat.le_of_ble_eq_true j1
  have j2 := Nat.le_of_ble_eq_true j2
  have hin : ∀ e ∈ r.gate ++ r.up, ∀ y : ℚ, nx e.1 = y / 2 ^ 37 → (rg e.1).k ≤ KM → In y (rg e.1) := by
    intro e he y hy
    obtain ⟨h1, h2⟩ := hb e he
    have : y = x e.1 := by
      have := hn e.1 h1; rw [hy] at this
      have p : (2 : ℚ) ^ 37 ≠ 0 := by norm_num
      field_simp at this; exact this
    rw [this]; exact h2
  have rd : ∀ es : List (ℕ × ℕ), (∀ e ∈ es, e.1 < 1408) → (termsOf nx es).sum = rdot x es := by
    intro es hes
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨s, b⟩ := e
      have hc : termsOf nx ((s, b) :: es) = val16 b * nx s :: termsOf nx es := rfl
      rw [hc, List.sum_cons, ih fun e he => hes e (List.mem_cons_of_mem _ he), hn s (hes _ List.mem_cons_self)]; rfl
  obtain ⟨a1, ⟨zg, a2, a3, a4⟩, a5⟩ := rowB_sound r.gate (fun e he => hin e (List.mem_append_left _ he)) g1
  obtain ⟨b1, ⟨zu, b2, b3, b4⟩, b5⟩ := rowB_sound r.up (fun e he => hin e (List.mem_append_right _ he)) u1
  have eg := exact_of_steps (j := 193) a1 a5 (by simpa using g2) (by norm_num) (by norm_num)
  -- the better of the two upper bounds
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = bif decide ((rowB rg (2 ^ 193) r.gate).2.2.1 ≤ 2 ^ 201) then (rowB rg (2 ^ 193) r.gate).2.2.1 else up r.gate := ⟨_, rfl⟩
  rw [← hhi] at g3 m1
  have a4 : 2 ^ 193 * zg ≤ hi := by
    rw [hhi]
    by_cases hc : (rowB rg (2 ^ 193) r.gate).2.2.1 ≤ 2 ^ 201
    · rw [decide_eq_true hc, Bool.cond_true]; exact a4
    · rw [decide_eq_false hc, Bool.cond_false]
      have := hup r.gate
      rw [← rd r.gate fun e he => (hb e (List.mem_append_left _ he)).1, a2] at this
      have := (div_le_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ 186 by norm_num)).mp this
      exact_mod_cast this
  have eu := exact_of_steps (j := j) b1 b5 u2 (by omega) (by omega)
  have sg : (termsOf nx r.gate).sum = 128 * (zg : ℚ) := by rw [a2]; push_cast; ring
  have zg1 : zg ≤ 256 := by
    have : (2 : ℤ) ^ 193 * zg ≤ 2 ^ 201 := a4.trans g3
    have p : (2 : ℤ) ^ 201 = 2 ^ 193 * 256 := by norm_num
    rw [p] at this; exact le_of_mul_le_mul_left this (by norm_num)
  have pj : (0 : ℤ) < 2 ^ j := by positivity
  have zu1 : |zu| ≤ 256 := by
    have : |(2 : ℤ) ^ j * zu| ≤ 2 ^ (j + 8) := (abs_le_max_abs_abs b3 b4).trans u3
    rw [abs_mul, abs_of_pos pj, pow_add] at this
    exact le_of_mul_le_mul_left (by simpa using this) pj
  have e2 : (2 : ℚ) ^ ((j : ℤ) - 186) = 2 ^ j / 2 ^ 186 := by rw [zpow_sub₀ (by norm_num)]; norm_cast
  have su : (termsOf nx r.up).sum = zu * (2 : ℚ) ^ ((j : ℤ) - 186) := by rw [b2, e2]; push_cast; ring
  have hu' : u = (termsOf nx r.up).sum := hu.short eu ⟨zu, (j : ℤ) - 186, zu1, by omega, by omega, su⟩
  have hg' : A.silu16 g = max (termsOf nx r.gate).sum 0 := hg.gate eg sg zg1
  have mz : max (termsOf nx r.gate).sum 0 = 128 * ((max zg 0 : ℤ) : ℚ) := by
    rw [sg]
    rcases le_total 0 zg with h | h
    · rw [max_eq_left h, max_eq_left (by have : (0 : ℚ) ≤ zg := by exact_mod_cast h
                                         linarith)]
    · rw [max_eq_right h, max_eq_right (by have : (zg : ℚ) ≤ 0 := by exact_mod_cast h
                                           linarith)]; simp
  have sz : |max zg 0 * zu| * 2 ^ (j + 193) ≤ sizeB rg up j r := by
    have es : sizeB rg up j r = max hi 0 * max |(rowB rg (2 ^ j) r.up).2.1| |(rowB rg (2 ^ j) r.up).2.2.1| := by rw [hhi]; rfl
    rw [es, abs_mul, abs_of_nonneg (le_max_right _ _)]
    by_cases h0 : zg ≤ 0
    · rw [max_eq_right h0, zero_mul, zero_mul]; exact mul_nonneg (le_max_right _ _) ((abs_nonneg _).trans (le_max_left _ _))
    · have h0' : 0 < zg := by omega
      rw [max_eq_left h0'.le]
      have c1 : (2 : ℤ) ^ 193 * zg ≤ max hi 0 := a4.trans (le_max_left _ _)
      have c2 : (2 : ℤ) ^ j * |zu| ≤ max |(rowB rg (2 ^ j) r.up).2.1| |(rowB rg (2 ^ j) r.up).2.2.1| := by
        have := abs_le_max_abs_abs b3 b4
        rwa [abs_mul, abs_of_pos pj] at this
      have c3 := mul_le_mul c1 c2 (by positivity) (le_max_right _ _)
      have c4 : (2 : ℤ) ^ 193 * zg * (2 ^ j * |zu|) = zg * |zu| * 2 ^ (j + 193) := by rw [pow_add]; ring
      rwa [c4] at c3
  have zz : |max zg 0 * zu| ≤ 256 := by
    have es : sizeB rg up j r = max hi 0 * max |(rowB rg (2 ^ j) r.up).2.1| |(rowB rg (2 ^ j) r.up).2.2.1| := by rw [hhi]; rfl
    rw [es] at sz
    have c5 : (2 : ℤ) ^ (j + 201) = 256 * 2 ^ (j + 193) := by rw [show j + 201 = j + 193 + 8 by omega, pow_add]; norm_num; ring
    have := sz.trans m1
    rw [c5] at this
    exact le_of_mul_le_mul_right this (by positivity)
  have e3 : (128 : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 186) = 2 ^ ((j : ℤ) - 179) := by
    rw [show (128 : ℚ) = 2 ^ (7 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have val : max (termsOf nx r.gate).sum 0 * (termsOf nx r.up).sum = ((max zg 0 * zu : ℤ) : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 179) := by
    rw [mz, su, ← e3]; push_cast; ring
  have ep : p = max (termsOf nx r.gate).sum 0 * (termsOf nx r.up).sum := by
    rw [hg', hu'] at hp
    exact hp.one ⟨_, _, zz, by omega, by omega, val⟩
  refine ⟨?_, ⟨_, ep.trans val, zz, sz⟩⟩
  rw [ep, rd r.gate fun e he => (hb e (List.mem_append_left _ he)).1, rd r.up fun e he => (hb e (List.mem_append_right _ he)).1]

end Chip
