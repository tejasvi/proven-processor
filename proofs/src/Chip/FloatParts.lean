/-
Chip.FloatParts: the check of the ten feed-forward parts for the machine's arithmetic: tables, the check itself, and what it gives.
-/
import Chip.FloatPart
import Chip.FloatNorm
import Chip.Data.Steps

open scoped BigOperators

namespace Chip

/-- the steps of the columns of part `l` -/
def stepOf (l s : ℕ) : ℕ :=
  let t := match l with
    | 2 => Data.steps2
    | 4 => Data.steps4
    | 8 => Data.steps8
    | 10 => Data.steps10
    | 12 => Data.steps12
    | 14 => Data.steps14
    | 16 => Data.steps16
    | 18 => Data.steps18
    | 20 => Data.steps20
    | _ => Data.steps22
  (t >>> (10 * s)) % 1024
/-- the steps of all columns lie inside the range of the format, and far from its ends -/
theorem steps_inside : ([2, 4, 8, 10, 12, 14, 16, 18, 20, 22].all fun l => (List.range 1408).all fun s => Nat.ble 186 (stepOf l s) && Nat.ble (stepOf l s) 414) = true := by decide +kernel
theorem stepOf_inside (l : ℕ) {s : ℕ} (hs : s < 1408) : 186 ≤ stepOf l s ∧ stepOf l s ≤ 414 := by
  have key : ∀ l ∈ [2, 4, 8, 10, 12, 14, 16, 18, 20, 22], 186 ≤ stepOf l s ∧ stepOf l s ≤ 414 := fun l hl => by
    have := List.all_eq_true.mp (List.all_eq_true.mp steps_inside l hl) s (List.mem_range.mpr hs)
    rw [Bool.and_eq_true] at this
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  have rest : stepOf l s = stepOf 22 s ∨ l ∈ [2, 4, 8, 10, 12, 14, 16, 18, 20, 22] := by
    unfold stepOf
    split <;> simp
  rcases rest with h | h
  · rw [h]; exact key 22 (by simp)
  · exact key l h
/-- the steps of the up rows -/
def jsOf (l : ℕ) : List ℕ := match l with
  | 8 => [179, 171]
  | 18 => [179, 171]
  | 22 => [179, 219]
  | _ => [179]
/-- the columns from which a counter is taken away, and the place of their units -/
def dropOf (l : ℕ) : List ℕ := match l with
  | 2 => [628, 629, 630]
  | 4 => [720]
  | _ => []
def dropAt (l : ℕ) : ℕ := match l with
  | 2 => 126
  | 4 => 234
  | _ => 0
/-- the bits for the size of a term, and the columns with few units that need more -/
def bitsOf (l : ℕ) : ℕ := match l with
  | 2 => 14
  | _ => 10
def rareOf (l : ℕ) : List ℕ := match l with
  | 8 => [348, 349, 350, 351]
  | 10 => (List.range 64).map fun i => 1017 + i
  | 18 => [576, 577, 578, 579]
  | _ => []
def rareBits (l : ℕ) : ℕ := match l with
  | 8 => 16
  | 18 => 16
  | _ => 13
/-- the ranges of the columns behind the last part: the code of the next token, the token's own mark, and nothing else -/
def rgOut (s : ℕ) : Rng := if 194 ≤ s ∧ s < 215 then ⟨-1, 1, 20⟩ else if s = 216 then ⟨1, 1, 0⟩ else ⟨0, 0, 0⟩
/-- the ranges of the columns behind part `l` -/
def rgN (l s : ℕ) : Rng := if l = 22 then rgOut s else rgC (l + 1) s

/-- the ranges of the columns before part `l`; before the last part it is used that the token is no token of the text (value 153) -/
def rgP (l s : ℕ) : Rng := if l = 22 ∧ T0.own l s = 153 then ⟨0, 0, 0⟩ else rgC l s

/-- the check of part `l` with the upper bound `up` -/
def partOK (l : ℕ) (up : List (ℕ × ℕ) → ℤ) : Bool := partB (rgP l) (rgN l) up (stepOf l) (jsOf l) (bitsOf l) (rareBits l) (rareOf l) (dropOf l) (dropAt l) (ff l)

/-! ### the check in pieces -/

/-- the bits for the size of a term, by column -/
def bitsAt (l s : ℕ) : ℕ := bif (rareOf l).any (Nat.beq s) then rareBits l else bitsOf l
/-- the units `k i, …, k i + k - 1` of part `l` pass -/
def pieceOK (l : ℕ) (up : List (ℕ × ℕ) → ℤ) (k i : ℕ) : Bool := listB (rgP l) up (bitsAt l) (stepOf l) (jsOf l) (((ff l).drop (k * i)).take k)
/-- what the check of a part asks besides its units one by one -/
def restOK (l : ℕ) : Bool :=
  ((ff l).all fun r => colB (rgP l r.out) (rgN l r.out)) && Nat.ble (bitsOf l) 24 && Nat.ble (rareBits l) 24 && atMost (2 ^ (24 - bitsOf l)) (ff l) &&
    (rareOf l).all fun s => atMost (2 ^ (24 - rareBits l)) ((ff l).filter fun r => Nat.beq r.out s)

/-- a part from which no counter is taken away may be checked in pieces of `k` units -/
theorem partOK_of {l : ℕ} {up : List (ℕ × ℕ) → ℤ} (hd : dropOf l = []) (h0 : dropAt l = 0) (k n : ℕ) (hp : ∀ i, i < n → pieceOK l up k i = true) (hl : atMost (k * n) (ff l) = true)
    (hr : restOK l = true) : partOK l up = true := by
  have all : listB (rgP l) up (bitsAt l) (stepOf l) (jsOf l) (ff l) = true := by
    have key : ∀ m, m ≤ n → listB (rgP l) up (bitsAt l) (stepOf l) (jsOf l) ((ff l).take (k * m)) = true := by
      intro m
      induction m with
      | zero => intro _; rw [Nat.mul_zero, List.take_zero]; rfl
      | succ m ih =>
        intro hm
        rw [Nat.mul_succ, List.take_add]
        exact listB_append _ _ _ rfl (ih (by omega)) (hp m (by omega))
    have := key n le_rfl
    rwa [List.take_of_length_le (atMost_sound _ _ hl)] at this
  simp only [restOK, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨r1, r2⟩, r3⟩, r4⟩, r5⟩ := hr
  unfold partOK partB
  rw [hd, h0]
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.take_zero, List.drop_zero, List.nil_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨rfl, all⟩, ?_⟩, rfl⟩, rfl⟩, r2⟩, r3⟩, r4⟩, r5⟩
  refine List.all_eq_true.mpr fun r hr => ?_
  rw [List.all_nil, Bool.true_and]
  exact List.all_eq_true.mp r1 r hr

/-! ### what the check gives at a position of a run -/

theorem mix_congr {x x' : Col} (o : ℕ → ℚ) (h : ∀ s, s < 1408 → x' s = x s) : mix x' o = mix x o := by
  funext k; unfold mix
  by_cases hk : k < 1408
  · rw [ite_eq_left hk, ite_eq_left hk, h k hk]
  · rw [ite_eq_right hk, ite_eq_right hk]
theorem StreamNorm.congr {A : Arith} {x x' nx : Col} (h : ∀ s, s < 1408 → x' s = x s) (H : StreamNorm A x' nx) : StreamNorm A x nx := by
  obtain ⟨o, no, ho, hn⟩ := H
  exact ⟨o, no, ho, by rwa [mix_congr o h] at hn⟩

/-- a part sees only the 1,408 machine columns -/
theorem FFRun.congr {A : Arith} {units : List Raw} {x x' y : Col} (h : ∀ s, s < 1408 → x' s = x s) (R : FFRun A units x' y) : FFRun A units x y := by
  obtain ⟨nx, ps, d, r1, r2, r3, r4⟩ := R
  exact ⟨nx, ps, d, r1.congr h, r2, r3, fun s hs => by rw [← h s hs]; exact r4 s hs⟩

/-- a range of the table has at most 16 binary places, or it is one of the counters' -/
theorem table_places : ((List.range 2954).all fun v => Nat.ble (rgV v).k KM || Nat.ble 101 (rgV v).k) = true := by decide +kernel
theorem rgV_places (v : ℕ) (h : (rgV v).k ≤ 100) : (rgV v).k ≤ KM := by
  by_cases hv : v < 2954
  · have := List.all_eq_true.mp table_places v (List.mem_range.mpr hv)
    rw [Bool.or_eq_true] at this
    rcases this with h' | h'
    · exact Nat.le_of_ble_eq_true h'
    · have := Nat.le_of_ble_eq_true h'; omega
  · have : rgV v = ⟨0, 0, 0⟩ := by unfold rgV; exact ite_eq_right hv
    rw [this]; exact Nat.zero_le _

theorem Short.of_norm {y : ℚ} (h : Short (y / 2 ^ 37)) (hy : |y| ≤ 256 ∨ y = 2 ^ 40) : Short y := by
  rcases hy with hy | rfl
  · obtain ⟨z, e, h1, h2, h3, h4⟩ := h
    have two : (2 : ℚ) ≠ 0 := by norm_num
    have e1 : y = z * (2 : ℚ) ^ (e + 37) := by
      rw [zpow_add₀ two, ← mul_assoc, ← h4]; norm_num
    by_cases hz : z = 0
    · rw [e1, hz]; simpa using short_zero
    · refine ⟨z, e + 37, h1, by omega, ?_, e1⟩
      by_contra hc
      have : (2 : ℚ) ^ (101 : ℤ) ≤ (2 : ℚ) ^ (e + 37) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have z1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
      rw [e1, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ (e + 37) by positivity)] at hy
      have h5 : (1 : ℚ) * 2 ^ (101 : ℤ) ≤ |(z : ℚ)| * 2 ^ (e + 37) := mul_le_mul z1 this (by positivity) (abs_nonneg _)
      norm_num at h5
      linarith
  · exact ⟨1, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩

section
variable (D : DataOk) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ 22) {x : Col} {σ : Val} (H : Holds (T0.own l) x σ) (z : σ 4095 = 0) (S : ∀ v, v < 2954 → Ranged (σ v) (rgV v))
include D h1 h2 H z S

/-- before every part every column is a short number -/
theorem column_short {s : ℕ} (hs : s < 1408) : Short (x s) := by
  by_cases h : s < 62
  · rw [H.cst s h]; exact ⟨1, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · have := column_range D h1 h2 H z S hs
    unfold rgC at this; rw [ite_eq_right h] at this
    obtain ⟨a, b⟩ := ranged_short this
    exact a.of_norm (Or.inl b)

/-- before the last part the mark of a token of the text is 0 -/
theorem column_rangeP (t0 : l = 22 → σ 153 = 0) {s : ℕ} (hs : s < 1408) : Ranged (x s) (rgP l s) := by
  unfold rgP
  by_cases h : l = 22 ∧ T0.own l s = 153
  · rw [ite_eq_left h]
    have h62 : 62 ≤ s := by
      by_contra hc
      have := h.2
      rw [h.1] at this
      have e : ∀ s, s < 62 → T0.own 22 s ≠ 153 := by decide +kernel
      exact e s (by omega) this
    rw [H.col s h62, h.2, t0 h.1]
    exact ranged_int rfl (z := 0) (by simp) le_rfl le_rfl
  · rw [ite_eq_right h]; exact column_range D h1 h2 H z S hs

/-- **A feed-forward part in the machine's arithmetic gives the exact stream**, at every position of a run.  `up`: a bound for the gate rows; `y`: the exact stream behind the part. -/
theorem ff_exact (t0 : l = 22 → σ 153 = 0) {up : List (ℕ × ℕ) → ℤ} (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186) (hc : partOK l up = true) {y : Col}
    (hy : ∀ s, y s = x s + rawMlp (ff l) x s) (hnew : ∀ s, s < 1408 → ((rgN l s).k ≤ 100 → In (y s) (rgN l s)) ∧ Short (y s)) {A : Arith} {x' y' : Col}
    (hx : ∀ s, s < 1408 → x' s = x s) (R : FFRun A (ff l) x' y') : ∀ s, s < 1408 → y' s = y s := by
  intro s hs
  rw [hy s]
  exact part_exact hc (fun s hs => column_rangeP D h1 h2 H z S t0 hs) (fun s hs => column_short D h1 h2 H z S hs) (H.cst 0 (by norm_num)) (fun s hs => stepOf_inside l hs)
    (fun nx hn => stream_norm D h1 h2 H z S (fun _ _ => rfl) hn) hup (fun s hs => by rw [← hy s]; exact hnew s hs) (R.congr hx) s hs

end

end Chip
