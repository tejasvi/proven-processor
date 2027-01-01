/-
Chip.FloatPart: a whole feed-forward part in the machine's arithmetic gives the exact stream, when its stored units pass a finite check and the columns stay in their ranges.
-/
import Chip.Ranges

open scoped BigOperators

namespace Chip

/-! ### a lower bound from an upper bound -/

/-- the pattern with the other sign -/
def flip16 (b : ℕ) : ℕ := bif Nat.ble 32768 b then b - 32768 else b + 32768
theorem flip_parts (K b : ℕ) (hK : K = 128 * 256) (h : b < 2 * K) :
    ((bif Nat.ble K b then b - K else b + K) / 128 % 256 = b / 128 % 256) ∧ ((bif Nat.ble K b then b - K else b + K) % 128 = b % 128) ∧
      (Nat.ble K (bif Nat.ble K b then b - K else b + K) = !Nat.ble K b) := by
  cases hb : Nat.ble K b
  · have h1 : ¬K ≤ b := fun hh => by rw [Nat.ble_eq.mpr hh] at hb; simp at hb
    refine ⟨?_, ?_, Nat.ble_eq.mpr (Nat.le_add_left _ _)⟩
    · rw [Bool.cond_false]; omega
    · rw [Bool.cond_false]; omega
  · have h1 : K ≤ b := Nat.le_of_ble_eq_true hb
    refine ⟨?_, ?_, ?_⟩
    · rw [Bool.cond_true]; omega
    · rw [Bool.cond_true]; omega
    · rw [Bool.cond_true]
      cases h2 : Nat.ble K (b - K)
      · rfl
      · have := Nat.le_of_ble_eq_true h2; omega
theorem ival_flip {b : ℕ} (h : b < 65536) : ival (flip16 b) = -ival b := by
  obtain ⟨e1, e2, e3⟩ := flip_parts 32768 b (by norm_num) (by omega)
  unfold flip16 ival
  rw [e1, e2, e3]
  cases Nat.ble 32768 b <;> simp
/-- a row with all signs changed -/
def flipRow (es : List (ℕ × ℕ)) : List (ℕ × ℕ) := es.map fun e => (e.1, flip16 e.2)
theorem rdot_flip (x : Col) (es : List (ℕ × ℕ)) (h : ∀ e ∈ es, e.2 < 65536) : rdot x (flipRow es) = -rdot x es := by
  induction es with
  | nil => simp [flipRow, rdot]
  | cons e es ih =>
    obtain ⟨s, b⟩ := e
    have i := ih fun e he => h e (List.mem_cons_of_mem _ he)
    show val16 (flip16 b) * (x s / 2 ^ 37) + rdot x (flipRow es) = -(val16 b * (x s / 2 ^ 37) + rdot x es)
    rw [i, show val16 (flip16 b) = -val16 b by unfold val16; rw [ival_flip (h _ List.mem_cons_self)]; push_cast; ring]; ring

/-- the pair of units of a counter mark: gates `7 * 128 - 2 ^ m * 1024 y` and `6 * 128 - …`, the same up row with a value -1, 0 or 1 in steps of `2 ^ (j - 186)` -/
def markB (rg : ℕ → Rng) (up : List (ℕ × ℕ) → ℤ) (j : ℕ) (r r' : Raw) : Bool :=
  Nat.beq r.out r'.out && (ival r'.c == -ival r.c) && decide (r.up = r'.up) && (rowB rg (2 ^ j) r.up).1 && decide ((rowB rg (2 ^ j) r.up).2.2.2 ≤ 2 ^ (j + 24)) &&
    (decide ((rowB rg (2 ^ j) r.up).2.2.1 ≤ 2 ^ j) || decide (up r.up ≤ 2 ^ j)) &&
    (decide (-2 ^ j ≤ (rowB rg (2 ^ j) r.up).2.1) || ((r.up.all fun e => Nat.blt e.2 65536) && decide (up (flipRow r.up) ≤ 2 ^ j))) && Nat.ble 66 j && Nat.ble j 200 &&
    match r.gate, r'.gate with
    | [(a, b), (s, w)], [(a', b'), (s', w')] => Nat.beq a 0 && Nat.beq a' 0 && Nat.beq s s' && Nat.beq w w' && !Nat.ble (rg s).k KM && Nat.blt s 1408 && (8 * ival b == 896 * 2 ^ 133) &&
        (8 * ival b' == 768 * 2 ^ 133) && decide (ival w = -2 ^ (Nat.log2 (ival w).natAbs)) && Nat.ble 180 (Nat.log2 (ival w).natAbs)
    | _, _ => false

/-- the steps and the size of what a unit adds to its column: multiples of `2 ^ (J - 312)`, at most `2 ^ B` of them; `m` is the largest size of its product (`sizeB`), and a product that
is always 0 may have any step -/
def termB (B J j : ℕ) (m : ℤ) (r : Raw) : Bool := m == 0 || ((ival r.c * 2 ^ j) % 2 ^ J == 0 && decide (|ival r.c| * m ≤ 2 ^ (J + B + 193)))

def readsB (r : Raw) : Bool := (r.gate ++ r.up).all readsE
theorem readsB_ok {r : Raw} (h : readsB r = true) : ∀ e ∈ r.gate ++ r.up, e.1 < 1408 ∧ e.1 ≠ 217 := fun e he => readsE_ok (List.all_eq_true.mp h e he)

/-- all units of a part: `J s` are the steps of column `s`, `B s` the bits for the size of one term; the up rows may have their steps from the list `js` -/
def listB (rg : ℕ → Rng) (up : List (ℕ × ℕ) → ℤ) (B J : ℕ → ℕ) (js : List ℕ) : List Raw → Bool
  | [] => true
  | r :: rs => readsB r &&
      bif js.any (fun j => unitB rg up j r && termB (B r.out) (J r.out) j (sizeB rg up j r) r) then listB rg up B J js rs else
        match rs with
        | [] => false
        | r' :: rs' => readsB r' && (markB rg up 179 r r' && termB (B r.out) (J r.out + 5) 179 (2 ^ 380) r && listB rg up B J js rs')

/-- the check may be done in pieces -/
theorem listB_append {rg : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {B J : ℕ → ℕ} {js : List ℕ} (n : ℕ) : ∀ (a b : List Raw), a.length = n → listB rg up B J js a = true →
    listB rg up B J js b = true → listB rg up B J js (a ++ b) = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hn ha hb
    match a, ha with
    | [], _ => exact hb
    | r :: rs, ha =>
      show listB rg up B J js (r :: (rs ++ b)) = true
      unfold listB at ha ⊢
      rw [Bool.and_eq_true] at ha ⊢
      refine ⟨ha.1, ?_⟩
      have ha := ha.2
      by_cases h1 : js.any (fun j => unitB rg up j r && termB (B r.out) (J r.out) j (sizeB rg up j r) r) = true
      · rw [h1, Bool.cond_true] at ha ⊢
        exact ih rs.length (by rw [← hn]; simp) rs b rfl ha hb
      · rw [Bool.not_eq_true] at h1
        rw [h1, Bool.cond_false] at ha ⊢
        match rs, ha with
        | r' :: rs', ha =>
          simp only [Bool.and_eq_true] at ha
          show (readsB r' && (markB rg up 179 r r' && termB (B r.out) (J r.out + 5) 179 (2 ^ 380) r && listB rg up B J js (rs' ++ b))) = true
          simp only [Bool.and_eq_true]
          exact ⟨ha.1, ha.2.1, ih rs'.length (by rw [← hn]; simp) rs' b rfl ha.2.2 hb⟩

/-- in every unit that the check has seen -/
theorem listB_reads {rg : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {B J : ℕ → ℕ} {js : List ℕ} (n : ℕ) : ∀ a : List Raw, a.length = n → listB rg up B J js a = true → ∀ r ∈ a, readsB r = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn ha
    match a, ha with
    | [], _ => exact fun r hr => by simp at hr
    | r :: rs, ha =>
      unfold listB at ha
      rw [Bool.and_eq_true] at ha
      obtain ⟨h0, ha⟩ := ha
      by_cases h1 : js.any (fun j => unitB rg up j r && termB (B r.out) (J r.out) j (sizeB rg up j r) r) = true
      · rw [h1, Bool.cond_true] at ha
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h0
        · exact ih rs.length (by rw [← hn]; simp) rs rfl ha q hq
      · rw [Bool.not_eq_true] at h1
        rw [h1, Bool.cond_false] at ha
        match rs, ha with
        | r' :: rs', ha =>
          simp only [Bool.and_eq_true] at ha
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact h0
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact ha.1
            · exact ih rs'.length (by rw [← hn]; simp) rs' rfl ha.2.2 q hq

/-- the list has at most `n` entries -/
def atMost {α : Type} : ℕ → List α → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, _ :: l => atMost n l
theorem atMost_sound {α : Type} (n : ℕ) (l : List α) (h : atMost n l = true) : l.length ≤ n := by
  induction n generalizing l with
  | zero => cases l with
    | nil => simp
    | cons a l => simp [atMost] at h
  | succ n ih => cases l with
    | nil => simp
    | cons a l => rw [List.length_cons]; exact Nat.succ_le_succ (ih l h)

/-- the number of units that write column `s` -/
def cnt (s : ℕ) (units : List Raw) : ℕ := (units.filter fun r => Nat.beq r.out s).length

/-- a small multiple of `2 ^ (J - 312)` -/
def Small (B J : ℕ) (t : ℚ) : Prop := (∃ z : ℤ, t = z * (2 : ℚ) ^ ((J : ℤ) - 312)) ∧ |t| ≤ 2 ^ B * (2 : ℚ) ^ ((J : ℤ) - 312)

theorem small_zero (B J : ℕ) : Small B J 0 := ⟨⟨0, by simp⟩, by simp; positivity⟩

theorem termB_sound {B J j : ℕ} {m : ℤ} {r : Raw} (h : termB B J j m r = true) {z : ℤ} (hz : |z| * 2 ^ (j + 193) ≤ m) : Small B J (val16 r.c * (z * (2 : ℚ) ^ ((j : ℤ) - 179))) := by
  simp only [termB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · have : z = 0 := by
      rw [h] at hz
      have p : (0 : ℤ) < 2 ^ (j + 193) := by positivity
      have : |z| ≤ 0 := by
        by_contra hc
        have := mul_pos (not_le.mp hc) p; omega
      exact abs_nonpos_iff.mp this
    rw [this]; simpa using small_zero B J
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h1
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e0 : val16 r.c * (z * (2 : ℚ) ^ ((j : ℤ) - 179)) = ((ival r.c * 2 ^ j : ℤ) : ℚ) * z / 2 ^ 312 := by
    unfold val16
    rw [zpow_sub₀ two, zpow_natCast]
    have : (2 : ℚ) ^ (179 : ℤ) = 2 ^ 179 := by norm_cast
    rw [this, show (2 : ℚ) ^ 312 = 2 ^ 133 * 2 ^ 179 from pow_add 2 133 179]
    push_cast; field_simp
  have eJ : (2 : ℚ) ^ ((J : ℤ) - 312) = 2 ^ J / 2 ^ 312 := by rw [zpow_sub₀ two, zpow_natCast]; norm_cast
  rw [e0, Small, eJ]
  refine ⟨⟨q * z, by rw [hq]; push_cast; ring⟩, ?_⟩
  rw [abs_div, abs_of_pos (show (0 : ℚ) < 2 ^ 312 by positivity), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : |ival r.c * 2 ^ j * z| ≤ 2 ^ (J + B) := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℤ) < 2 ^ j by positivity)]
    have a := (mul_le_mul_of_nonneg_left hz (abs_nonneg (ival r.c))).trans h2
    have e1 : |ival r.c| * (|z| * 2 ^ (j + 193)) = |ival r.c| * 2 ^ j * |z| * 2 ^ 193 := by rw [pow_add]; ring
    have e2 : (2 : ℤ) ^ (J + B + 193) = 2 ^ (J + B) * 2 ^ 193 := by rw [← pow_add]
    rw [e1, e2] at a
    exact le_of_mul_le_mul_right a (by positivity)
  have h3 : ((|ival r.c * 2 ^ j * z| : ℤ) : ℚ) ≤ ((2 ^ (J + B) : ℤ) : ℚ) := by exact_mod_cast this
  rw [Int.cast_abs] at h3
  push_cast at h3 ⊢
  calc _ ≤ (2 : ℚ) ^ (J + B) := h3
    _ = 2 ^ B * 2 ^ J := by rw [pow_add]; ring

section
variable {A : Arith} {rg : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {x nx : Col} (hn : ∀ s, s < 1408 → nx s = x s / 2 ^ 37) (hx : ∀ s, s < 1408 → Ranged (x s) (rg s)) (h0 : x 0 = 2 ^ 40)
include hn hx h0

omit hn hx h0 in
/-- a stored number is smaller than `2 ^ 262` steps of `2 ^ -133` -/
theorem ival_log (w : ℕ) : Nat.log2 (ival w).natAbs < 262 := by
  have m1 : (ival w).natAbs < 2 ^ 262 := by
    have e : (ival w).natAbs = bif Nat.beq (w / 128 % 256) 0 then w % 128 else (128 + w % 128) * 2 ^ (w / 128 % 256 - 1) := by
      unfold ival
      cases Nat.ble 32768 w
      · rw [Bool.cond_false]; exact Int.natAbs_natCast _
      · rw [Bool.cond_true, Int.natAbs_neg]; exact Int.natAbs_natCast _
    rw [e]
    have a : w % 128 < 128 := Nat.mod_lt _ (by norm_num)
    cases Nat.beq (w / 128 % 256) 0
    · rw [Bool.cond_false]
      have b : w / 128 % 256 < 256 := Nat.mod_lt _ (by norm_num)
      calc (128 + w % 128) * 2 ^ (w / 128 % 256 - 1) ≤ 255 * 2 ^ 254 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ < 2 ^ 8 * 2 ^ 254 := by norm_num
        _ = 2 ^ 262 := by rw [← pow_add]
    · rw [Bool.cond_true]
      calc w % 128 < 2 ^ 7 := a
        _ ≤ 2 ^ 262 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  by_cases h : (ival w).natAbs = 0
  · rw [h]; simp
  · exact (Nat.log2_lt h).mpr m1

/-- the pair of units of a counter mark: both products are small, and their difference is the exact one -/
theorem markB_sound (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186) {j : ℕ} {r r' : Raw} (h : markB rg up j r r' = true) (hc : ∀ e ∈ r.gate ++ r.up, e.1 < 1408) {p p' : ℚ}
    (hp : ∃ g u, RowRule A (termsOf nx r.gate) g ∧ RowRule A (termsOf nx r.up) u ∧ RowRule A [A.silu16 g * u] p)
    (hp' : ∃ g u, RowRule A (termsOf nx r'.gate) g ∧ RowRule A (termsOf nx r'.up) u ∧ RowRule A [A.silu16 g * u] p') :
    r'.out = r.out ∧ val16 r'.c = -val16 r.c ∧ (∃ a b : ℤ, |a| ≤ 256 ∧ |b| ≤ 256 ∧ p = a * (2 : ℚ) ^ ((j : ℤ) - 184) ∧ p' = b * (2 : ℚ) ^ ((j : ℤ) - 184)) ∧
      p - p' = max (rdot x r.gate) 0 * rdot x r.up - max (rdot x r'.gate) 0 * rdot x r'.up ∧
      ((p = 0 ∧ p' = 0) ∨ p - p' = (2 : ℚ) ^ ((j : ℤ) - 179) ∨ p - p' = -(2 : ℚ) ^ ((j : ℤ) - 179)) := by
  unfold markB at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨o, c⟩, same⟩, u1⟩, u2⟩, u3⟩, u4⟩, j1⟩, j2⟩, hm⟩ := h
  have j1 := Nat.le_of_ble_eq_true j1
  have j2 := Nat.le_of_ble_eq_true j2
  obtain ⟨g, u, hg, hu, hp⟩ := hp
  obtain ⟨g', u', hg', hu', hp'⟩ := hp'
  -- the up rows
  have hin : ∀ e ∈ r.up, ∀ y : ℚ, nx e.1 = y / 2 ^ 37 → (rg e.1).k ≤ KM → In y (rg e.1) := by
    intro e he y hy hk
    have h1 := hc e (List.mem_append_right _ he)
    have : y = x e.1 := by
      have := hn e.1 h1; rw [hy] at this
      have p : (2 : ℚ) ^ 37 ≠ 0 := by norm_num
      field_simp at this; exact this
    rw [this]; exact (hx e.1 h1).1 hk
  have rd : ∀ es : List (ℕ × ℕ), (∀ e ∈ es, e.1 < 1408) → (termsOf nx es).sum = rdot x es := by
    intro es hes
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨s, b⟩ := e
      have hc : termsOf nx ((s, b) :: es) = val16 b * nx s :: termsOf nx es := rfl
      rw [hc, List.sum_cons, ih fun e he => hes e (List.mem_cons_of_mem _ he), hn s (hes _ List.mem_cons_self)]; rfl
  obtain ⟨b1, ⟨zu, b2, b3, b4⟩, b5⟩ := rowB_sound r.up hin u1
  have eu := exact_of_steps (j := j) b1 b5 u2 (by omega) (by omega)
  have pj : (0 : ℤ) < 2 ^ j := by positivity
  have rv : rdot x r.up = (2 ^ j * zu : ℤ) / 2 ^ 186 := by rw [← rd r.up fun e he => hc e (List.mem_append_right _ he)]; exact b2
  have cast_le : ∀ a b : ℤ, (a : ℚ) / 2 ^ 186 ≤ (b : ℚ) / 2 ^ 186 → a ≤ b := fun a b h => by
    have := (div_le_div_iff_of_pos_right (show (0 : ℚ) < 2 ^ 186 by norm_num)).mp h
    exact_mod_cast this
  have hi1 : 2 ^ j * zu ≤ 2 ^ j := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at u3
    rcases u3 with h | h
    · exact b4.trans h
    · have := hup r.up
      rw [rv] at this; exact (cast_le _ _ this).trans h
  have lo1 : -2 ^ j ≤ 2 ^ j * zu := by
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at u4
    rcases u4 with h | ⟨h1, h⟩
    · exact h.trans b3
    · have := hup (flipRow r.up)
      rw [rdot_flip x r.up fun e he => by have := List.all_eq_true.mp h1 e he; simpa [Nat.blt_eq] using this, rv, ← neg_div] at this
      have := cast_le (-(2 ^ j * zu)) _ (by push_cast at this ⊢; exact this)
      omega
  have zu1 : |zu| ≤ 1 := by
    rw [abs_le]; constructor
    · have : (2 : ℤ) ^ j * (-1) ≤ 2 ^ j * zu := by linarith
      exact le_of_mul_le_mul_left this pj
    · have : (2 : ℤ) ^ j * zu ≤ 2 ^ j * 1 := by linarith
      exact le_of_mul_le_mul_left this pj
  have two : (2 : ℚ) ≠ 0 := by norm_num
  have e2 : (2 : ℚ) ^ ((j : ℤ) - 186) = 2 ^ j / 2 ^ 186 := by rw [zpow_sub₀ two]; norm_cast
  have su : (termsOf nx r.up).sum = zu * (2 : ℚ) ^ ((j : ℤ) - 186) := by rw [b2, e2]; push_cast; ring
  have sh : Short (termsOf nx r.up).sum := ⟨zu, (j : ℤ) - 186, by omega, by omega, by omega, su⟩
  have eu1 : u = (termsOf nx r.up).sum := hu.short eu sh
  rw [← same] at hu'
  have eu2 : u' = (termsOf nx r.up).sum := hu'.short eu sh
  -- the gates
  split at hm
  · rename_i a b s w a' b' s' w' h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩, q10⟩ := hm
    have q1 := Nat.eq_of_beq_eq_true q1
    have q2 := Nat.eq_of_beq_eq_true q2
    have q3 := Nat.eq_of_beq_eq_true q3
    have q4 := Nat.eq_of_beq_eq_true q4
    have q6 : s < 1408 := by simpa [Nat.blt_eq] using q6
    have q10 := Nat.le_of_ble_eq_true q10
    subst q1; subst q2; subst q3; subst q4
    have hk : ¬(rg s).k ≤ KM := fun hh => by rw [Nat.ble_eq.mpr hh] at q5; simp at q5
    have hy := (hx s q6).2 hk
    obtain ⟨m, hm⟩ : ∃ m, Nat.log2 (ival w).natAbs = m + 180 := ⟨_, (Nat.sub_add_cancel q10).symm⟩
    have m100 : m ≤ 100 := by have := ival_log w; omega
    rw [hm] at q9
    have t2 : val16 w * nx s = -(2 ^ m * 1024 * x s) := by
      rw [hn s q6, val16, q9]; push_cast
      rw [pow_add]; field_simp; norm_num; ring
    have n0 : nx 0 = 8 := by rw [hn 0 (by norm_num), h0]; norm_num
    have c1 : val16 b * nx 0 = 896 := by
      have : (8 * (ival b : ℚ)) = 896 * 2 ^ 133 := by exact_mod_cast q7
      rw [n0, val16, div_mul_eq_mul_div, div_eq_iff (by positivity)]; linarith
    have c2 : val16 b' * nx 0 = 768 := by
      have : (8 * (ival b' : ℚ)) = 768 * 2 ^ 133 := by exact_mod_cast q8
      rw [n0, val16, div_mul_eq_mul_div, div_eq_iff (by positivity)]; linarith
    have T1 : termsOf nx r.gate = [896, -(2 ^ m * 1024 * x s)] := by rw [h1]; simp only [termsOf, List.map_cons, List.map_nil, c1, t2]
    have T2 : termsOf nx r'.gate = [768, -(2 ^ m * 1024 * x s)] := by rw [h2]; simp only [termsOf, List.map_cons, List.map_nil, c2, t2]
    rw [T1] at hg; rw [T2] at hg'
    obtain ⟨A1, B1, k1, k2, k3, k4, k5, k6, k8, k7⟩ := mark_gates hy m m100 hg hg'
    have r1 : rdot x r.gate = 896 - 2 ^ m * 1024 * x s := by
      rw [← rd r.gate fun e he => hc e (List.mem_append_left _ he), T1]; simp; ring
    have r2 : rdot x r'.gate = 768 - 2 ^ m * 1024 * x s := by
      rw [← rd r'.gate fun e he => ?_, T2]; · simp; ring
      rw [h2] at he
      rcases List.mem_cons.mp he with rfl | he
      · norm_num
      · rw [List.mem_singleton.mp he]; exact q6
    have ru : rdot x r.up = zu * (2 : ℚ) ^ ((j : ℤ) - 186) := by rw [← rd r.up fun e he => hc e (List.mem_append_right _ he), su]
    have e4 : (4 : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 186) = 2 ^ ((j : ℤ) - 184) := by
      rw [show (4 : ℚ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ two]; congr 1; ring
    have small : ∀ a : ℤ, 0 ≤ a → a ≤ 224 → |a * zu| ≤ 256 := by
      intro a h0 h1
      rw [abs_mul, abs_of_nonneg h0]
      calc a * |zu| ≤ a * 1 := mul_le_mul_of_nonneg_left zu1 h0
        _ ≤ 256 := by omega
    have v1 : A.silu16 g * u = ((A1 * zu : ℤ) : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 184) := by rw [k1, eu1, su, ← e4]; push_cast; ring
    have v2 : A.silu16 g' * u' = ((B1 * zu : ℤ) : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 184) := by rw [k2, eu2, su, ← e4]; push_cast; ring
    have w1 : p = ((A1 * zu : ℤ) : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 184) := by rw [v1] at hp; exact hp.one ⟨_, _, small A1 k3 k4, by omega, by omega, rfl⟩
    have w2 : p' = ((B1 * zu : ℤ) : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 184) := by rw [v2] at hp'; exact hp'.one ⟨_, _, small B1 k5 k6, by omega, by omega, rfl⟩
    refine ⟨(Nat.eq_of_beq_eq_true o).symm, by unfold val16; rw [c]; push_cast; ring, ⟨A1 * zu, B1 * zu, small A1 k3 k4, small B1 k5 k6, w1, w2⟩, ?_, ?_⟩
    · rw [w1, w2, r1, r2, ← same, ru, ← sub_mul (max _ _) (max _ _), ← k7, ← e4]; push_cast; ring
    · have e5 : (32 : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 184) = 2 ^ ((j : ℤ) - 179) := by
        rw [show (32 : ℚ) = 2 ^ (5 : ℤ) by norm_num, ← zpow_add₀ two]; congr 1; ring
      rcases k8 with ⟨q1, q2⟩ | k8
      · left; rw [w1, w2, q1, q2]; simp
      · have dif : p - p' = zu * (2 : ℚ) ^ ((j : ℤ) - 179) := by
          rw [w1, w2, ← e5]
          have : (A1 : ℚ) - B1 = 32 := by exact_mod_cast k8
          push_cast
          linear_combination (zu : ℚ) * (2 : ℚ) ^ ((j : ℤ) - 184) * this
        have := abs_le.mp zu1
        rcases (by omega : zu = 0 ∨ zu = 1 ∨ zu = -1) with h | h | h
        · left; rw [w1, w2, h]; simp
        · right; left; rw [dif, h]; simp
        · right; right; rw [dif, h]; simp
  · simp at hm

omit hn hx h0 in
theorem cnt_cons (s : ℕ) (r : Raw) (rs : List Raw) : cnt s (r :: rs) = (if r.out = s then 1 else 0) + cnt s rs := by
  unfold cnt
  rw [List.filter_cons]
  by_cases h : r.out = s
  · rw [ite_eq_left (by rw [h]; exact Nat.beq_refl s), ite_eq_left h, List.length_cons]; omega
  · rw [ite_eq_right (fun hb => h (Nat.eq_of_beq_eq_true hb)), ite_eq_right h]; omega

/-- all units of a part: what they add to a column are small numbers, and their sum is the exact one -/
theorem listB_sound (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186) {B J : ℕ → ℕ} {js : List ℕ} (n : ℕ) : ∀ (units : List Raw) (ps : List ℚ), units.length = n → listB rg up B J js units = true → Prods A nx units ps →
    (∀ s, ∀ t ∈ downTerms s units ps, Small (B s) (J s) t) ∧ (∀ s, (downTerms s units ps).sum = rawMlp units x s) ∧
      ∀ s, ((downTerms s units ps).map abs).sum ≤ cnt s units * (2 ^ B s * (2 : ℚ) ^ ((J s : ℤ) - 312)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro units ps hn' h hp
    match units, ps, hp with
    | [], [], _ => exact ⟨fun s t ht => by simp [downTerms] at ht, fun s => by simp [downTerms, rawMlp], fun s => by simp [downTerms, cnt]⟩
    | r :: rs, p :: ps, hp =>
      obtain ⟨hp1, hp2⟩ := hp
      unfold listB at h
      rw [Bool.and_eq_true] at h
      obtain ⟨hcol, h⟩ := h
      have hc : ∀ e ∈ r.gate ++ r.up, e.1 < 1408 := fun e he => (readsB_ok hcol e he).1
      have dt : ∀ (s : ℕ) (r : Raw) (rs : List Raw) (p : ℚ) (ps : List ℚ), downTerms s (r :: rs) (p :: ps) = (if r.out = s then val16 r.c * p else 0) :: downTerms s rs ps := fun _ _ _ _ _ => rfl
      have bq : ∀ (r : Raw) (s : ℕ), (bif Nat.beq r.out s then rawU x r else 0) = if r.out = s then rawU x r else 0 := by
        intro r s
        by_cases hs : r.out = s
        · rw [ite_eq_left hs, hs, show Nat.beq s s = true from Nat.beq_refl s]; rfl
        · rw [ite_eq_right hs]
          cases hb : Nat.beq r.out s
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hs
      -- one more term in the sum of the sizes
      have szs : ∀ (s : ℕ) (r : Raw) (rs : List Raw) (t : ℚ) (ts : List ℚ), (r.out = s → |t| ≤ 2 ^ B s * (2 : ℚ) ^ ((J s : ℤ) - 312)) → (r.out ≠ s → t = 0) →
          (ts.map abs).sum ≤ cnt s rs * (2 ^ B s * (2 : ℚ) ^ ((J s : ℤ) - 312)) → ((t :: ts).map abs).sum ≤ cnt s (r :: rs) * (2 ^ B s * (2 : ℚ) ^ ((J s : ℤ) - 312)) := by
        intro s r rs t ts h1 h2 h3
        rw [cnt_cons, List.map_cons, List.sum_cons]
        by_cases hs : r.out = s
        · rw [ite_eq_left hs]; have := h1 hs; push_cast; linarith
        · rw [ite_eq_right hs, h2 hs, abs_zero, zero_add, zero_add]; exact h3
      by_cases h1 : js.any (fun j => unitB rg up j r && termB (B r.out) (J r.out) j (sizeB rg up j r) r) = true
      · -- one unit
        rw [h1, Bool.cond_true] at h
        have h2 := h
        obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h1
        simp only [Bool.and_eq_true] at hj
        obtain ⟨g, u, hg, hu, hp⟩ := hp1
        obtain ⟨v, z, hz, _, hz'⟩ := unitB_sound hn hup (fun e he => ⟨hc e he, (hx e.1 (hc e he)).1⟩) hj.1 hg hu hp
        obtain ⟨a, b, c⟩ := ih rs.length (by rw [← hn']; simp) rs ps rfl h2 hp2
        refine ⟨fun s t ht => ?_, fun s => ?_, fun s => ?_⟩
        · rw [dt] at ht
          rcases List.mem_cons.mp ht with rfl | ht
          · split_ifs with hs
            · rw [← hs, hz]; exact termB_sound hj.2 hz'
            · exact small_zero _ _
          · exact a s t ht
        · rw [dt, List.sum_cons, b s]
          show _ = (bif Nat.beq r.out s then rawU x r else 0) + rawMlp rs x s
          rw [bq, v]; rfl
        · rw [dt]
          refine szs s r rs _ _ (fun hs => ?_) (fun hs => ite_eq_right hs) (c s)
          rw [ite_eq_left hs, ← hs, hz]; exact (termB_sound hj.2 hz').2
      · -- the pair of a counter mark
        rw [Bool.not_eq_true] at h1
        rw [h1, Bool.cond_false] at h
        match rs, ps, h, hp2 with
        | r' :: rs', p' :: ps', h, hp2 =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨_, ⟨m1, m2⟩, m3⟩ := h
          obtain ⟨o, cc, ⟨a1, b1, ha, hb, e1, e2⟩, dd, _⟩ := markB_sound hn hx h0 hup m1 hc hp1 hp2.1
          obtain ⟨a, b, c⟩ := ih rs'.length (by rw [← hn']; simp) rs' ps' rfl m3 hp2.2
          have sm : ∀ (z : ℤ), |z| ≤ 256 → Small (B r.out) (J r.out) (val16 r.c * (z * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184))) := by
            intro z hz
            obtain ⟨⟨q, hq⟩, hs⟩ := termB_sound m2 (z := z) (by
              rw [show (2 : ℤ) ^ 380 = 256 * 2 ^ (179 + 193) by rw [show (256 : ℤ) = 2 ^ 8 by norm_num, ← pow_add]]
              exact mul_le_mul_of_nonneg_right hz (by positivity))
            have two : (2 : ℚ) ≠ 0 := by norm_num
            have s1 : (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184) = 2 ^ (((179 : ℕ) : ℤ) - 179) / 32 := by norm_num
            have s2 : (2 : ℚ) ^ (((J r.out + 5 : ℕ) : ℤ) - 312) = 2 ^ ((J r.out : ℤ) - 312) * 32 := by
              rw [show (((J r.out + 5 : ℕ) : ℤ) - 312) = ((J r.out : ℤ) - 312) + 5 by push_cast; ring, zpow_add₀ two]; norm_num
            have s3 : val16 r.c * (z * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184)) = val16 r.c * (z * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 179)) / 32 := by rw [s1]; ring
            rw [s2] at hq hs
            rw [s3]
            refine ⟨⟨q, by rw [hq]; ring⟩, ?_⟩
            rw [abs_div, abs_of_pos (show (0 : ℚ) < 32 by norm_num), div_le_iff₀ (by norm_num)]; linarith
          refine ⟨fun s t ht => ?_, fun s => ?_, fun s => ?_⟩
          · rw [dt, dt] at ht
            rcases List.mem_cons.mp ht with rfl | ht
            · split_ifs with hs
              · rw [← hs, e1]; exact sm a1 ha
              · exact small_zero _ _
            · rcases List.mem_cons.mp ht with rfl | ht
              · split_ifs with hs
                · rw [← hs, o, e2, cc]
                  have := sm (-b1) (by rwa [abs_neg])
                  have e : -val16 r.c * (b1 * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184)) = val16 r.c * (((-b1 : ℤ) : ℚ) * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184)) := by push_cast; ring
                  rw [e]; exact this
                · exact small_zero _ _
              · exact a s t ht
          · rw [dt, dt, List.sum_cons, List.sum_cons, b s]
            show _ = (bif Nat.beq r.out s then rawU x r else 0) + ((bif Nat.beq r'.out s then rawU x r' else 0) + rawMlp rs' x s)
            rw [bq, bq, o, cc, ← add_assoc, ← add_assoc]
            congr 1
            by_cases hs : r.out = s
            · simp only [hs, ite_true]
              unfold rawU
              rw [cc]
              have : val16 r.c * (p - p') = val16 r.c * (max (rdot x r.gate) 0 * rdot x r.up - max (rdot x r'.gate) 0 * rdot x r'.up) := by rw [dd]
              linarith
            · simp [hs]
          · rw [dt, dt]
            refine szs s r _ _ _ (fun hs => ?_) (fun hs => ite_eq_right hs) (szs s r' rs' _ _ (fun hs => ?_) (fun hs => ite_eq_right hs) (c s))
            · rw [ite_eq_left hs, ← hs, e1]; exact (sm a1 ha).2
            · rw [ite_eq_left hs, ← hs, o, e2, cc]
              have := sm (-b1) (by rwa [abs_neg])
              have e : -val16 r.c * (b1 * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184)) = val16 r.c * (((-b1 : ℤ) : ℚ) * (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184)) := by push_cast; ring
              rw [e]; exact this.2

end

/-! ### zeros in a row -/

theorem nz_append (a b : List ℚ) : nz (a ++ b) = nz a + nz b := by unfold nz; rw [List.filter_append, List.length_append]
theorem nz_zeros {a : List ℚ} (h : ∀ t ∈ a, t = 0) : nz a = 0 := by
  unfold nz; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro t ht; simp [h t ht]
theorem sum_zeros {a : List ℚ} (h : ∀ t ∈ a, t = 0) : a.sum = 0 ∧ (a.map abs).sum = 0 := by
  induction a with
  | nil => simp
  | cons t a ih =>
    obtain ⟨h1, h2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [List.sum_cons, List.map_cons, List.sum_cons, h1, h2, h t List.mem_cons_self]; simp

/-- products that are 0 do not matter for a row -/
theorem RowRule.trim {A : Arith} {a m b : List ℚ} {d : ℚ} (h : RowRule A (a ++ m ++ b) d) (ha : ∀ t ∈ a, t = 0) (hb : ∀ t ∈ b, t = 0) : RowRule A m d := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a1, a2⟩ := sum_zeros ha
  obtain ⟨b1, b2⟩ := sum_zeros hb
  have e1 : (a ++ m ++ b).sum = m.sum := by rw [List.sum_append, List.sum_append, a1, b1]; ring
  have e2 : ((a ++ m ++ b).map abs).sum = (m.map abs).sum := by rw [List.map_append, List.map_append, List.sum_append, List.sum_append, a2, b2]; ring
  have e3 : nz (a ++ m ++ b) = nz m := by rw [nz_append, nz_append, nz_zeros ha, nz_zeros hb]; omega
  rw [e1, e2, e3] at h2
  refine ⟨fun hm => ?_, h2⟩
  rw [← e1]
  refine h1 ?_
  obtain ⟨e, h4, h5⟩ := hm
  refine ⟨e, fun t ht => ?_, by rw [e2]; exact h5⟩
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact ⟨0, by rw [ha t ht]; simp⟩
    · exact h4 t ht
  · exact ⟨0, by rw [hb t ht]; simp⟩

theorem RowRule.zero_row {A : Arith} {ts : List ℚ} {d : ℚ} (h : RowRule A ts d) (h0 : ∀ t ∈ ts, t = 0) : d = 0 := by
  have := (show RowRule A (ts ++ [] ++ []) d by simpa using h).trim h0 (by simp)
  have e := this.short (exact24_of 0 (by simp) (by simp) (by norm_num) (by norm_num)) (by simpa using short_zero)
  simpa using e

theorem down_append {a b : List Raw} {pa pb : List ℚ} (hl : a.length = pa.length) (s : ℕ) : downTerms s (a ++ b) (pa ++ pb) = downTerms s a pa ++ downTerms s b pb := by
  induction a generalizing pa with
  | nil => cases pa with
    | nil => rfl
    | cons p pa => simp at hl
  | cons r a ih => cases pa with
    | nil => simp at hl
    | cons p pa =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      show (_ :: downTerms s (a ++ b) (pa ++ pb)) = _ :: (downTerms s a pa ++ downTerms s b pb)
      rw [ih hl]

theorem prods_append {A : Arith} {nx : Col} {a b : List Raw} {ps : List ℚ} (h : Prods A nx (a ++ b) ps) :
    ∃ pa pb, ps = pa ++ pb ∧ a.length = pa.length ∧ Prods A nx a pa ∧ Prods A nx b pb := by
  induction a generalizing ps with
  | nil => exact ⟨[], ps, rfl, rfl, trivial, h⟩
  | cons r a ih => cases ps with
    | nil => exact absurd h (by simp [Prods])
    | cons p ps =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨pa, pb, e, l, p1, p2⟩ := ih h2
      exact ⟨p :: pa, pb, by rw [e]; rfl, by simp [l], ⟨h1, p1⟩, p2⟩

theorem down_zero {units : List Raw} {s : ℕ} (h : ∀ r ∈ units, r.out ≠ s) (ps : List ℚ) (x : Col) : (∀ t ∈ downTerms s units ps, t = 0) ∧ rawMlp units x s = 0 := by
  induction units generalizing ps with
  | nil => exact ⟨by simp [downTerms], rfl⟩
  | cons r units ih =>
    have hr := h r List.mem_cons_self
    have i := fun ps => ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) ps
    constructor
    · intro t ht
      cases ps with
      | nil => simp [downTerms] at ht
      | cons p ps =>
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ite_eq_right hr
        · exact (i ps).1 t ht
    · show (bif Nat.beq r.out s then rawU x r else 0) + rawMlp units x s = 0
      rw [(i []).2]
      cases hb : Nat.beq r.out s
      · simp
      · exact absurd (Nat.eq_of_beq_eq_true hb) hr

/-! ### the columns from which a counter is taken away -/

/-- the unit that takes the old value of column `s` away: its gate is 128, its up row the 128th part of the column, its weight -1 -/
def dropB (rg : ℕ → Rng) (s : ℕ) (r : Raw) : Bool :=
  Nat.beq r.out s && (ival r.c == -2 ^ 133) && !Nat.ble (rg s).k KM && Nat.blt s 1408 &&
    match r.gate, r.up with
    | [(a, b)], [(a', b')] => Nat.beq a 0 && Nat.beq a' s && (ival b == 2 ^ 137) && (ival b' == 2 ^ 163)
    | _, _ => false

/-- three units each for the columns `D`: the two units of a mark, with weight 1, and the unit that takes the old value away -/
def tripB (rg : ℕ → Rng) (up : List (ℕ × ℕ) → ℤ) : List ℕ → List Raw → Bool
  | [], [] => true
  | s :: D, r :: r' :: r'' :: rs => Nat.beq r.out s && (ival r.c == 2 ^ 133) && (readsB r && readsB r' && readsB r'') && markB rg up 179 r r' && dropB rg s r'' &&
      (D.all fun q => !Nat.beq q s) && tripB rg up D rs
  | _, _ => false

theorem tripB_reads {rg : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} : ∀ (D : List ℕ) (units : List Raw), tripB rg up D units = true → ∀ r ∈ units, readsB r = true
  | [], [], _ => fun r hr => by simp at hr
  | [], _ :: _, h => by simp [tripB] at h
  | _ :: _, [], h => by simp [tripB] at h
  | _ :: _, [_], h => by simp [tripB] at h
  | _ :: _, [_, _], h => by simp [tripB] at h
  | s :: D, r :: r' :: r'' :: rs, h => by
    simp only [tripB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨_, ⟨h1, h2⟩, h3⟩, _⟩, _⟩, _⟩, h4⟩ := h
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    exacts [h1, h2, h3, tripB_reads D rs h4 q hq]

/-- what a column gets from its three units -/
def Over (x : Col) (s : ℕ) (ts : List ℚ) (m : ℚ) : Prop :=
  Halving (x s) ∧ ∃ a b t1 t2, ts = a ++ [t1, t2, -x s] ++ b ∧ (∀ t ∈ a, t = 0) ∧ (∀ t ∈ b, t = 0) ∧ (∃ z z' : ℤ, t1 = z / 32 ∧ t2 = z' / 32) ∧ |t1| + |t2| ≤ 16 ∧
    ((t1 = 0 ∧ t2 = 0 ∧ m = -x s) ∨ (t1 + t2 = 1 ∧ m = 1 - x s) ∨ m = -1 - x s)

section
variable {A : Arith} {rg : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {x nx : Col} (hn : ∀ s, s < 1408 → nx s = x s / 2 ^ 37) (hx : ∀ s, s < 1408 → Ranged (x s) (rg s)) (h0 : x 0 = 2 ^ 40)
include hn hx h0

theorem dropB_sound {s : ℕ} {r : Raw} (h : dropB rg s r = true) {p : ℚ} (hp : ∃ g u, RowRule A (termsOf nx r.gate) g ∧ RowRule A (termsOf nx r.up) u ∧ RowRule A [A.silu16 g * u] p) :
    r.out = s ∧ val16 r.c * p = -x s ∧ rawU x r = -x s ∧ Halving (x s) := by
  unfold dropB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨o, c⟩, k⟩, s1⟩, hm⟩ := h
  have s1 : s < 1408 := by simpa [Nat.blt_eq] using s1
  have hk : ¬(rg s).k ≤ KM := fun hh => by rw [Nat.ble_eq.mpr hh] at k; simp at k
  have hy := (hx s s1).2 hk
  obtain ⟨g, u, hg, hu, hp⟩ := hp
  split at hm
  · rename_i a b a' b' e1 e2
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hm
    have q1 := Nat.eq_of_beq_eq_true q1
    have q2 := Nat.eq_of_beq_eq_true q2
    subst q1; subst q2
    have n0 : nx 0 = 8 := by rw [hn 0 (by norm_num), h0]; norm_num
    have t1 : termsOf nx r.gate = [128] := by
      rw [e1]; simp only [termsOf, List.map_cons, List.map_nil, n0, val16, q3]; norm_num
    have t2 : termsOf nx r.up = [x a' / 128] := by
      rw [e2]; simp only [termsOf, List.map_cons, List.map_nil, hn a' s1, val16, q4]
      congr 1; push_cast; ring
    have s128 : Short 128 := by simpa using short_int (z := 128) (by norm_num)
    have g1 : g = 128 := by
      rw [t1] at hg
      have := hg.short (exact24_of 7 (by intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨1, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num)) (by simpa using s128)
      simpa using this
    have hv : Short (x a' / 128) ∧ Exact24 [x a' / 128] ∧ Short (x a') := by
      rcases hy with hy | ⟨n, hn80, hy⟩
      · rw [hy]; exact ⟨by simpa using short_zero, exact24_of 0 (by intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨0, by simp⟩) (by simp) (by norm_num) (by norm_num), short_zero⟩
      · have two : (2 : ℚ) ≠ 0 := by norm_num
        have e3 : (1 : ℚ) / 2 ^ n / 128 = 1 * (2 : ℚ) ^ (-(n : ℤ) - 7) := by
          rw [zpow_sub₀ two, zpow_neg, zpow_natCast]; norm_num
        have e4 : (1 : ℚ) / 2 ^ n = 1 * (2 : ℚ) ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast]; ring
        rw [hy]
        refine ⟨⟨1, -(n : ℤ) - 7, by norm_num, by omega, by omega, by rw [e3]; simp⟩, exact24_of (-(n : ℤ) - 7) ?_ ?_ (by omega) (by omega), ⟨1, -(n : ℤ), by norm_num, by omega, by omega, by rw [e4]; simp⟩⟩
        · intro t ht; rw [List.mem_singleton.mp ht]; exact ⟨1, by rw [e3]; simp⟩
        · rw [e3]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have : (0 : ℚ) < 2 ^ (-(n : ℤ) - 7) := by positivity
          rw [one_mul, add_zero, abs_of_pos this]; linarith
    have u1 : u = x a' / 128 := by
      rw [t2] at hu
      have := hu.short hv.2.1 (by simpa using hv.1)
      simpa using this
    have pv : p = x a' := by
      rw [g1, u1, A.silu16_id 128 le_rfl, mul_div_cancel₀ _ (by norm_num)] at hp; exact hp.one hv.2.2
    have vc : val16 r.c = -1 := by unfold val16; rw [c]; push_cast; norm_num
    refine ⟨Nat.eq_of_beq_eq_true o, by rw [vc, pv]; ring, ?_, hy⟩
    unfold rawU
    have r1 : rdot x r.gate = 128 := by
      rw [e1]; simp only [rdot, h0, val16, q3]; norm_num
    have r2 : rdot x r.up = x a' / 128 := by
      rw [e2]; simp only [rdot, val16, q4]; push_cast; ring
    rw [r1, r2, vc, max_eq_left (by norm_num)]; ring
  · simp at hm

set_option maxHeartbeats 4000000 in
theorem tripB_sound (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186) (D : List ℕ) : ∀ (units : List Raw) (ps : List ℚ), tripB rg up D units = true → Prods A nx units ps →
    (∀ r ∈ units, r.out ∈ D) ∧ ∀ s ∈ D, Over x s (downTerms s units ps) (rawMlp units x s) := by
  induction D with
  | nil =>
    intro units ps h hp
    match units, h with
    | [], _ => exact ⟨by simp, by simp⟩
  | cons s D ih =>
    intro units ps h hp
    match units, ps, h, hp with
    | r :: r' :: r'' :: rs, p :: p' :: p'' :: ps, h, hp =>
      obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
      simp only [tripB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
      have h1 := Nat.eq_of_beq_eq_true h1
      have hc : ∀ e ∈ r.gate ++ r.up, e.1 < 1408 := fun e he => (readsB_ok h3.1.1 e he).1
      obtain ⟨o, cc, ⟨a1, b1, ha, hb, e1, e2⟩, dd, dc⟩ := markB_sound hn hx h0 hup h4 hc hp1 hp2
      obtain ⟨o', v1, v2, hv⟩ := dropB_sound hn hx h0 h5 hp3
      obtain ⟨i1, i2⟩ := ih rs ps h7 hp4
      have ne : ∀ q ∈ D, q ≠ s := fun q hq he => by
        have := List.all_eq_true.mp h6 q hq
        rw [he, show Nat.beq s s = true from Nat.beq_refl s] at this; simp at this
      have mem : ∀ q ∈ r :: r' :: r'' :: rs, q.out ∈ s :: D := by
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hq
        · rw [h1]; exact List.mem_cons_self
        · rw [o, h1]; exact List.mem_cons_self
        · rw [o']; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (i1 q hq)
      refine ⟨mem, fun q hq => ?_⟩
      have dt : ∀ q, downTerms q (r :: r' :: r'' :: rs) (p :: p' :: p'' :: ps) = (if r.out = q then val16 r.c * p else 0) :: (if r'.out = q then val16 r'.c * p' else 0) ::
          (if r''.out = q then val16 r''.c * p'' else 0) :: downTerms q rs ps := fun q => rfl
      have mt : ∀ q, rawMlp (r :: r' :: r'' :: rs) x q = (bif Nat.beq r.out q then rawU x r else 0) + ((bif Nat.beq r'.out q then rawU x r' else 0) +
          ((bif Nat.beq r''.out q then rawU x r'' else 0) + rawMlp rs x q)) := fun q => rfl
      rw [dt, mt, o, o', h1]
      rcases List.mem_cons.mp hq with rfl | hq
      · -- the column of these three units
        have z := down_zero (units := rs) (s := q) (fun u hu he => ne _ (i1 u hu) he) ps x
        have c1 : val16 r.c = 1 := by unfold val16; rw [h2]; push_cast; norm_num
        simp only [ite_true, show Nat.beq q q = true from Nat.beq_refl q, Bool.cond_true, z.2, v1, v2, cc, c1]
        refine ⟨hv, [], downTerms q rs ps, 1 * p, -1 * p', by simp, by simp, z.1, ⟨a1, -b1, ?_, ?_⟩, ?_, ?_⟩
        · rw [e1]; norm_num; ring
        · rw [e2]; push_cast; norm_num; ring
        · have a2 : |(a1 : ℚ)| ≤ 256 := by exact_mod_cast ha
          have b2 : |(b1 : ℚ)| ≤ 256 := by exact_mod_cast hb
          rw [e1, e2, show (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 184) = 1 / 32 by norm_num, one_mul, abs_mul, abs_mul, abs_mul]
          norm_num; linarith
        · have dv : rawU x r + rawU x r' = p - p' := by
            unfold rawU; rw [cc, c1, dd]; ring
          have e3 : (2 : ℚ) ^ (((179 : ℕ) : ℤ) - 179) = 1 := by norm_num
          rw [e3] at dc
          have tot : rawU x r + (rawU x r' + (-x q + 0)) = (p - p') - x q := by rw [← dv]; ring
          rw [tot]
          rcases dc with ⟨d1, d2⟩ | d | d
          · left; rw [d1, d2]; simp
          · right; left; exact ⟨by linarith, by rw [d]⟩
          · right; right; rw [d]
      · -- another one
        have hne : s ≠ q := fun he => ne q hq he.symm
        have hb : Nat.beq s q = false := by
          cases hb : Nat.beq s q
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hne
        simp only [ite_eq_right hne, hb, Bool.cond_false, zero_add]
        obtain ⟨j1, a, b, t1, t2, j2, j3, j4, j5⟩ := i2 q hq
        refine ⟨j1, 0 :: 0 :: 0 :: a, b, t1, t2, by rw [j2]; rfl, ?_, j4, j5⟩
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | rfl | ht
        · rfl
        · rfl
        · rfl
        · exact j3 t ht

end

/-! ### a whole part -/

/-- the difference of the new and the old value of a column is a short number: both are whole multiples of a power of one half, and the ranges are close; or the constant is taken away -/
def colB (a b : Rng) : Bool :=
  (Nat.ble a.k KM && Nat.ble b.k 100 && decide (b.hi * 2 ^ (max a.k b.k - b.k) - a.lo * 2 ^ (max a.k b.k - a.k) ≤ 256) &&
      decide (a.hi * 2 ^ (max a.k b.k - a.k) - b.lo * 2 ^ (max a.k b.k - b.k) ≤ 256)) ||
    (Nat.beq a.k 0 && Nat.beq b.k 0 && decide (a.lo = 2 ^ 40) && decide (a.hi = 2 ^ 40) && decide (b.lo = 0) && decide (b.hi = 0))

theorem colB_sound {a b : Rng} (h : colB a b = true) {x y : ℚ} (hx : Ranged x a) (hy : b.k ≤ 100 → In y b) : Short (y - x) := by
  simp only [colB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨k1, k2⟩, k5⟩, k6⟩ | ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩
  · have k1 := Nat.le_of_ble_eq_true k1
    have k2 := Nat.le_of_ble_eq_true k2
    obtain ⟨zo, w1, w2, w3⟩ := hx.1 k1
    obtain ⟨zn, v1, v2, v3⟩ := hy k2
    obtain ⟨K, hK⟩ : ∃ K, K = max a.k b.k := ⟨_, rfl⟩
    rw [← hK] at k5 k6
    have a1 : a.k ≤ K := by rw [hK]; exact le_max_left _ _
    have b1 : b.k ≤ K := by rw [hK]; exact le_max_right _ _
    have two : (2 : ℚ) ≠ 0 := by norm_num
    have scale : ∀ (z : ℤ) (k : ℕ), k ≤ K → (z : ℚ) / 2 ^ k = ((z * 2 ^ (K - k) : ℤ) : ℚ) * (2 : ℚ) ^ (-(K : ℤ)) := by
      intro z k hk
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]; push_cast
      have : (2 : ℚ) ^ K = 2 ^ (K - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    refine ⟨zn * 2 ^ (K - b.k) - zo * 2 ^ (K - a.k), -(K : ℤ), ?_, by unfold KM at k1; omega, by omega, ?_⟩
    · have pw : ∀ k : ℕ, (0 : ℤ) ≤ 2 ^ k := fun k => by positivity
      have u1 := mul_le_mul_of_nonneg_right v3 (pw (K - b.k))
      have u2 := mul_le_mul_of_nonneg_right v2 (pw (K - b.k))
      have u3 := mul_le_mul_of_nonneg_right w3 (pw (K - a.k))
      have u4 := mul_le_mul_of_nonneg_right w2 (pw (K - a.k))
      rw [abs_le]; constructor <;> linarith
    · rw [v1, w1, scale zn _ b1, scale zo _ a1]; push_cast; ring
  · have k1 := Nat.eq_of_beq_eq_true k1
    have k2 := Nat.eq_of_beq_eq_true k2
    obtain ⟨zo, w1, w2, w3⟩ := hx.1 (by rw [k1]; exact Nat.zero_le _)
    obtain ⟨zn, v1, v2, v3⟩ := hy (by rw [k2]; exact Nat.zero_le _)
    have e1 : zo = 2 ^ 40 := by omega
    have e2 : zn = 0 := by omega
    rw [v1, w1, k1, k2, e1, e2]
    exact ⟨-1, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The check of a feed-forward part: `D` are the columns from which a counter is taken away, `i` the place where their units begin; `J` gives the steps of every other
column, `B` the bits for the size of a term: `b` in general, `b'` in the columns `E`, which have fewer units. -/
def partB (rg rg' : ℕ → Rng) (up : List (ℕ × ℕ) → ℤ) (J : ℕ → ℕ) (js : List ℕ) (b b' : ℕ) (E D : List ℕ) (i : ℕ) (units : List Raw) : Bool :=
  let B : ℕ → ℕ := fun s => bif E.any (Nat.beq s) then b' else b
  let a := units.take i
  let t := (units.drop i).take (3 * D.length)
  let c := units.drop (i + 3 * D.length)
  listB rg up B J js a && listB rg up B J js c && ((a ++ c).all fun r => D.all (fun s => !Nat.beq r.out s) && colB (rg r.out) (rg' r.out)) && tripB rg up D t &&
    (D.all fun s => Nat.beq (rg' s).k 0 && decide (0 ≤ (rg' s).lo)) && Nat.ble b 24 && Nat.ble b' 24 && atMost (2 ^ (24 - b)) units &&
    E.all fun s => atMost (2 ^ (24 - b')) (units.filter fun r => Nat.beq r.out s)

theorem short_halving {y : ℚ} (h : Halving y) : Short y := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · exact short_zero
  · exact ⟨1, -(n : ℤ), by norm_num, by omega, by omega, by rw [zpow_neg, zpow_natCast]; simp⟩

/-- no unit of a part that passed the check reads column 217 -/
theorem partB_reads {rg rg' : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {J : ℕ → ℕ} {js D E : List ℕ} {i b₁ b₂ : ℕ} {units : List Raw} (hc : partB rg rg' up J js b₁ b₂ E D i units = true) :
    ∀ r ∈ units, ∀ e ∈ r.gate ++ r.up, e.1 < 1408 ∧ e.1 ≠ 217 := by
  simp only [partB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, _⟩, c4⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  intro r hr
  refine readsB_ok ?_
  have hu : units = units.take i ++ ((units.drop i).take (3 * D.length) ++ units.drop (i + 3 * D.length)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [hu] at hr
  rcases List.mem_append.mp hr with hr | hr
  · exact listB_reads _ _ rfl c1 r hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact tripB_reads D _ c4 r hr
    · exact listB_reads _ _ rfl c2 r hr

/-- **The output rows of a feed-forward part in the machine's arithmetic**, when the normed stream is the exact one.  Every column gets the exact change, when this is a short number; in the columns from which a counter is taken away
it is the sum with the old number that is exact.  And a column that is written passed the check of its two ranges. -/
theorem part_rows {A : Arith} {rg rg' : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {J : ℕ → ℕ} {js D E : List ℕ} {i b₁ b₂ : ℕ} {units : List Raw} {x nx : Col} {ps : List ℚ} {d : Col}
    (hc : partB rg rg' up J js b₁ b₂ E D i units = true) (hx : ∀ s, s < 1408 → Ranged (x s) (rg s)) (h0 : x 0 = 2 ^ 40) (hJ : ∀ s, s < 1408 → 186 ≤ J s ∧ J s ≤ 414) (hn : ∀ s, s < 1408 → nx s = x s / 2 ^ 37)
    (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186) (r2 : Prods A nx units ps) (r3 : ∀ s, s < 1408 → RowRule A (downTerms s units ps) (d s)) : ∀ s, s < 1408 →
    (s ∉ D → Short (rawMlp units x s) → d s = rawMlp units x s) ∧
      (s ∈ D → ((rg' s).k ≤ 100 → In (x s + rawMlp units x s) (rg' s)) → ∀ y, RowRule A [x s, d s] y → y = x s + rawMlp units x s) ∧
      ((∃ r ∈ units, r.out = s) → s ∉ D → colB (rg s) (rg' s) = true) := by
  simp only [partB, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c8⟩, c9⟩, c6⟩, c7⟩ := hc
  have c6 := atMost_sound _ _ c6
  have c8 := Nat.le_of_ble_eq_true c8
  have c9 := Nat.le_of_ble_eq_true c9
  have pw : ∀ b n : ℕ, b ≤ 24 → n ≤ 2 ^ (24 - b) → n * 2 ^ b ≤ 2 ^ 24 := fun b n hb hn => by
    calc n * 2 ^ b ≤ 2 ^ (24 - b) * 2 ^ b := Nat.mul_le_mul_right _ hn
      _ = 2 ^ 24 := by rw [← pow_add]; congr 1; omega
  obtain ⟨B, hB⟩ : ∃ B : ℕ → ℕ, B = fun s => bif E.any (Nat.beq s) then b₂ else b₁ := ⟨_, rfl⟩
  rw [← hB] at c1 c2
  -- the sizes of all terms of a column together
  have total : ∀ s, cnt s units * 2 ^ B s ≤ 2 ^ 24 := by
    intro s
    rw [hB]; dsimp only
    cases he : E.any (Nat.beq s)
    · rw [Bool.cond_false]
      exact pw _ _ c8 ((List.length_filter_le _ _).trans c6)
    · rw [Bool.cond_true]
      obtain ⟨e, h1, h2⟩ := List.any_eq_true.mp he
      have := List.all_eq_true.mp c7 e h1
      rw [Nat.eq_of_beq_eq_true h2]; exact pw _ _ c9 (atMost_sound _ _ this)
  -- the three pieces
  obtain ⟨a, ha⟩ : ∃ a, a = units.take i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (units.drop i).take (3 * D.length) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = units.drop (i + 3 * D.length) := ⟨_, rfl⟩
  rw [← ha] at c1 c3; rw [← hb] at c2 c3; rw [← ht] at c4
  have hu : units = a ++ (t ++ b) := by
    rw [ha, ht, hb, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hlen : ∀ s, cnt s a + cnt s b ≤ cnt s units := by
    intro s
    unfold cnt
    rw [hu, List.filter_append, List.filter_append, List.length_append, List.length_append]; omega
  have total' : ∀ s, (cnt s a + cnt s b) * 2 ^ B s ≤ 2 ^ 24 := fun s => (Nat.mul_le_mul_right _ (hlen s)).trans (total s)
  rw [hu] at r2 r3 ⊢
  obtain ⟨pa, pq, e1, l1, p1, p2⟩ := prods_append r2
  obtain ⟨pt, pb, e2, l2, p3, p4⟩ := prods_append p2
  subst e2; subst e1
  obtain ⟨a1, a2, a3⟩ := listB_sound hn hx h0 hup a.length a pa rfl c1 p1
  obtain ⟨b1, b2, b3⟩ := listB_sound hn hx h0 hup b.length b pb rfl c2 p4
  obtain ⟨t1, t2⟩ := tripB_sound hn hx h0 hup D t pt c4 p3
  intro s hs'
  have rd := r3 s hs'
  rw [down_append l1, down_append l2] at rd
  have rm : rawMlp (a ++ (t ++ b)) x s = rawMlp a x s + (rawMlp t x s + rawMlp b x s) := by rw [rawMlp_append, rawMlp_append]
  have notin : ∀ r ∈ a ++ b, r.out ∉ D := fun r hr hD => by
    have := List.all_eq_true.mp c3 r hr
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp this.1 _ hD
    rw [show Nat.beq r.out r.out = true from Nat.beq_refl _] at this; simp at this
  refine ⟨fun hD shd => ?_, fun hD n1 y r4 => ?_, fun ⟨r, hr, he⟩ hD => ?_⟩
  · -- a column without a counter
    have zt := down_zero (units := t) (s := s) (fun r hr he => hD (by rw [← he]; exact t1 r hr)) pt x
    rw [rm, zt.2, zero_add] at shd ⊢
    by_cases hw : ∃ r ∈ a ++ b, r.out = s
    · obtain ⟨r, hr, he⟩ := hw
      obtain ⟨p, hp⟩ : ∃ p : ℚ, p = (2 : ℚ) ^ ((J s : ℤ) - 312) := ⟨_, rfl⟩
      have pp : 0 < p := by rw [hp]; positivity
      -- the terms are multiples of the steps
      have sm : ∀ q ∈ downTerms s a pa ++ (downTerms s t pt ++ downTerms s b pb), Small (B s) (J s) q := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact a1 s q hq
        · rcases List.mem_append.mp hq with hq | hq
          · rw [zt.1 q hq]; exact small_zero _ _
          · exact b1 s q hq
      have tsum : (downTerms s a pa ++ (downTerms s t pt ++ downTerms s b pb)).sum = rawMlp a x s + rawMlp b x s := by
        rw [List.sum_append, List.sum_append, a2, b2, (sum_zeros zt.1).1]; ring
      have ex : Exact24 (downTerms s a pa ++ (downTerms s t pt ++ downTerms s b pb)) := by
        obtain ⟨j1, j2⟩ := hJ s hs'
        refine exact24_of ((J s : ℤ) - 312) (fun q hq => (sm q hq).1) ?_ (by omega) (by omega)
        rw [← hp]
        have za := a3 s
        have zb := b3 s
        rw [← hp] at za zb
        rw [List.map_append, List.map_append, List.sum_append, List.sum_append, (sum_zeros zt.1).2]
        have hl' : ((cnt s a : ℚ) + cnt s b) * 2 ^ B s ≤ 2 ^ 24 := by exact_mod_cast total' s
        have := mul_le_mul_of_nonneg_right hl' pp.le
        linarith
      have dv := rd.short ex (by rw [tsum]; exact shd)
      rw [dv, tsum]
    · -- nothing is written
      have nw : ∀ r ∈ a ++ b, r.out ≠ s := fun r hr he => hw ⟨r, hr, he⟩
      have za := down_zero (units := a) (s := s) (fun r hr => nw r (List.mem_append_left _ hr)) pa x
      have zb := down_zero (units := b) (s := s) (fun r hr => nw r (List.mem_append_right _ hr)) pb x
      have dv := rd.zero_row fun q hq => by
        rcases List.mem_append.mp hq with hq | hq
        · exact za.1 q hq
        · rcases List.mem_append.mp hq with hq | hq; exacts [zt.1 q hq, zb.1 q hq]
      rw [dv, za.2, zb.2, add_zero]
  · -- a counter is taken away
    have za := down_zero (units := a) (s := s) (fun r hr he => notin r (List.mem_append_left _ hr) (by rw [he]; exact hD)) pa x
    have zb := down_zero (units := b) (s := s) (fun r hr he => notin r (List.mem_append_right _ hr) (by rw [he]; exact hD)) pb x
    obtain ⟨j1, u, v, w1, w2, j2, j3, j4, ⟨z, z', j5, j6⟩, j7, j8⟩ := t2 s hD
    rw [rm, za.2, zb.2, add_zero, zero_add] at n1 ⊢
    rw [j2] at rd
    have rd' : RowRule A [w1, w2, -x s] (d s) := by
      refine (show RowRule A ((downTerms s a pa ++ u) ++ [w1, w2, -x s] ++ (v ++ downTerms s b pb)) (d s) by simpa [List.append_assoc] using rd).trim ?_ ?_
      · intro q hq; rcases List.mem_append.mp hq with hq | hq; exacts [za.1 q hq, j3 q hq]
      · intro q hq; rcases List.mem_append.mp hq with hq | hq; exacts [j4 q hq, zb.1 q hq]
    have rgs := List.all_eq_true.mp c5 s hD
    simp only [Bool.and_eq_true, decide_eq_true_eq] at rgs
    refine mark_over j1 j5 j6 j7 ?_ rd' r4
    rcases j8 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩ | k
    · left; exact ⟨k1, k2, by rw [k3]; ring⟩
    · right; exact ⟨k1, by rw [k2]; ring⟩
    · exfalso
      obtain ⟨q, q1, q2, _⟩ := n1 (by rw [Nat.eq_of_beq_eq_true rgs.1]; exact Nat.zero_le _)
      rw [k, Nat.eq_of_beq_eq_true rgs.1, pow_zero, div_one] at q1
      have : (0 : ℚ) ≤ q := by exact_mod_cast rgs.2.trans q2
      linarith
  · -- the two ranges of a column that is written
    have hr' : r ∈ a ++ b := by
      rcases List.mem_append.mp hr with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_append.mp h with h | h
        · exact absurd (by rw [← he]; exact t1 r h) hD
        · exact List.mem_append_right _ h
    have ck := List.all_eq_true.mp c3 r hr'
    simp only [Bool.and_eq_true] at ck
    have ck := ck.2
    rwa [he] at ck

/-- A feed-forward part in the machine's arithmetic gives the exact stream. -/
theorem part_exact {A : Arith} {rg rg' : ℕ → Rng} {up : List (ℕ × ℕ) → ℤ} {J : ℕ → ℕ} {js D E : List ℕ} {i b₁ b₂ : ℕ} {units : List Raw} {x y : Col}
    (hc : partB rg rg' up J js b₁ b₂ E D i units = true) (hx : ∀ s, s < 1408 → Ranged (x s) (rg s)) (hs : ∀ s, s < 1408 → Short (x s)) (h0 : x 0 = 2 ^ 40)
    (hJ : ∀ s, s < 1408 → 186 ≤ J s ∧ J s ≤ 414) (hnorm : ∀ nx : Col, StreamNorm A x nx → ∀ s, s < 1408 → nx s = x s / 2 ^ 37)
    (hup : ∀ es : List (ℕ × ℕ), rdot x es ≤ (up es : ℚ) / 2 ^ 186) (hnew : ∀ s, s < 1408 → ((rg' s).k ≤ 100 → In (x s + rawMlp units x s) (rg' s)) ∧ Short (x s + rawMlp units x s))
    (R : FFRun A units x y) : ∀ s, s < 1408 → y s = x s + rawMlp units x s := by
  obtain ⟨nx, ps, d, r1, r2, r3, r4⟩ := R
  intro s hs'
  obtain ⟨p1, p2, p3⟩ := part_rows hc hx h0 hJ (hnorm nx r1) hup r2 r3 s hs'
  obtain ⟨n1, n2⟩ := hnew s hs'
  by_cases hD : s ∈ D
  · exact p2 hD n1 _ (r4 s hs')
  -- the change is short
  have shd : Short (rawMlp units x s) := by
    by_cases hw : ∃ r ∈ units, r.out = s
    · have := colB_sound (p3 hw hD) (hx s hs') n1
      rwa [add_sub_cancel_left] at this
    · rw [(down_zero (units := units) (s := s) (fun r hr he => hw ⟨r, hr, he⟩) [] x).2]; exact short_zero
  have q := r4 s hs'
  rw [p1 hD shd] at q
  exact q.pair (hs s hs') shd n2

end Chip
