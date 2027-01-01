/-
Chip.ExitCheck: the stored numbers of the last feed-forward part (part 22, 1,754 units).  The kernel confirms that they are the units of the 21 code
bits, the two units of the marker, and one unit for every other column of the machine, the constant columns among them, that takes its value
away.  So behind the last layer only the code, the marker and the token's own mark are left.
-/
import Chip.Exit
import Chip.Circuit

open scoped BigOperators

namespace Chip

/-! ### comparing units whose coefficients are small powers of two -/

/-- the stored unit `r` is the unit `u`, with its coefficient in units of `2^-(sc + 1)`, written into column `s` -/
def chkS (own : ℕ → ℕ) (s sc : ℕ) (u : U) (r : Raw) : Bool :=
  Nat.beq r.out s && (2 ^ (sc + 1) * ival r.c == u.c * 2 ^ 133) && same (conv own r.up) (smul (2 ^ 163) u.a) &&
    same (conv own r.gate) (smul (2 ^ 177) u.b)

theorem chkS_sound {own : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) {s sc : ℕ} {u : U} {r : Raw} (h : chkS own s sc u r = true) :
    r.out = s ∧ rawU x r = evU σ u / 2 ^ (sc + 1) := by
  simp only [chkS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
  have e1 := ev_same σ _ _ h3
  have e2 := ev_same σ _ _ h4
  rw [ev_smul] at e1 e2
  have hp : (2 : ℚ) ^ (sc + 1) ≠ 0 := by positivity
  have ec : (ival r.c : ℚ) = (u.c : ℚ) * 2 ^ 133 / 2 ^ (sc + 1) := by
    have : ((2 ^ (sc + 1) * ival r.c : ℤ) : ℚ) = ((u.c * 2 ^ 133 : ℤ) : ℚ) := by rw [h2]
    rw [eq_div_iff hp, mul_comm]; exact_mod_cast this
  unfold rawU evU
  rw [rdot_conv H, rdot_conv H, e1, e2, val16, ec]
  have hm : max (((2 ^ 177 : ℤ) : ℚ) * ev σ u.b / 2 ^ 170) 0 = 2 ^ 7 * max (ev σ u.b) 0 := by
    have : ((2 ^ 177 : ℤ) : ℚ) * ev σ u.b / 2 ^ 170 = 2 ^ 7 * ev σ u.b := by push_cast; ring
    rw [this, mul_max_of_nonneg _ _ (by positivity)]; simp
  rw [hm]
  field_simp
  push_cast; ring

/-- compare a list of units with the front of a list of stored units; the rest is returned -/
def eatS (own : ℕ → ℕ) (s sc : ℕ) : List U → List Raw → Option (List Raw)
  | [], rs => some rs
  | _ :: _, [] => none
  | u :: us, r :: rs => bif chkS own s sc u r then eatS own s sc us rs else none

theorem eatS_sound {own : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) (s sc : ℕ) (us : List U) (rs rs' : List Raw)
    (h : eatS own s sc us rs = some rs') (t : ℕ) :
    rawMlp rs x t = (if s = t then evS σ us / 2 ^ (sc + 1) else 0) + rawMlp rs' x t := by
  induction us generalizing rs with
  | nil => simp only [eatS, Option.some.injEq] at h; subst h; simp
  | cons u us ih =>
    cases rs with
    | nil => simp [eatS] at h
    | cons r rs =>
      unfold eatS at h
      cases hc : chkS own s sc u r
      · rw [hc] at h; simp at h
      · rw [hc, Bool.cond_true] at h
        obtain ⟨h1, h2⟩ := chkS_sound H hc
        rw [rawMlp, ih rs h, h2, h1, evS_cons]
        by_cases hst : s = t
        · subst hst
          rw [Nat.beq_refl s, ite_eq_left rfl, ite_eq_left rfl, Bool.cond_true]; ring
        · have : Nat.beq s t = false := by
            cases hb : Nat.beq s t
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hst
          rw [this, ite_eq_right hst, ite_eq_right hst, Bool.cond_false]; ring

/-- the units of the code bits `lo … lo + n - 1`, one after the other -/
def eatCode (own slot : ℕ → ℕ) (lo : ℕ) : ℕ → List Raw → Option (List Raw)
  | 0, rs => some rs
  | n + 1, rs => match eatS own (slot (codeId lo)) 20 (exitU lo) rs with | none => none | some rs' => eatCode own slot (lo + 1) n rs'

theorem eatCode_sound {own slot : ℕ → ℕ} {x : Col} {σ : Val} (H : Holds own x σ) (lo n : ℕ) (rs rs' : List Raw)
    (h : eatCode own slot lo n rs = some rs') (t : ℕ) :
    rawMlp rs x t = ∑ i ∈ Finset.range n, (if slot (codeId (lo + i)) = t then evS σ (exitU (lo + i)) / 2 ^ 21 else 0) + rawMlp rs' x t := by
  induction n generalizing lo rs with
  | zero => simp only [eatCode, Option.some.injEq] at h; subst h; simp
  | succ n ih =>
    unfold eatCode at h
    cases he : eatS own (slot (codeId lo)) 20 (exitU lo) rs with
    | none => rw [he] at h; simp at h
    | some r1 =>
      rw [he] at h
      rw [eatS_sound H _ _ _ _ _ he t, ih (lo + 1) r1 h, Finset.sum_range_succ']
      simp only [add_zero]
      have : ∀ i, lo + 1 + i = lo + (i + 1) := fun i => by ring
      simp only [this]; ring

/-! ### units that take a value away -/

/-- the stored unit takes away what stands in column `s` -/
def chkClr (s : ℕ) (r : Raw) : Bool :=
  Nat.beq r.out s && Nat.beq r.c 49024 &&
    match r.up, r.gate with
    | [(a, b)], [(c, d)] => Nat.beq a s && Nat.beq b 20096 && Nat.beq c 0 && Nat.beq d 16768
    | _, _ => false

theorem chkClr_sound {x : Col} (hx : x 0 = 2 ^ 40) {s : ℕ} {r : Raw} (h : chkClr s r = true) : r.out = s ∧ rawU x r = -x s := by
  obtain ⟨o, c, up, gate⟩ := r
  unfold chkClr at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, ?_⟩
  match up, gate, h3 with
  | [(a, b)], [(k, d)], h3 =>
    simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h3
    have e0 := Nat.eq_of_beq_eq_true h2
    have e1 := Nat.eq_of_beq_eq_true e1
    have e2 := Nat.eq_of_beq_eq_true e2
    have e3 := Nat.eq_of_beq_eq_true e3
    have e4 := Nat.eq_of_beq_eq_true e4
    subst e0 e1 e2 e3 e4
    have v1 : val16 49024 = -1 := by unfold val16; rw [show ival 49024 = -(2 ^ 133) by decide +kernel]; push_cast; norm_num
    have v2 : val16 16768 = 2 ^ 4 := by unfold val16; rw [show ival 16768 = 2 ^ 137 by decide +kernel]; push_cast; norm_num
    have v3 : val16 20096 = 2 ^ 30 := by unfold val16; rw [show ival 20096 = 2 ^ 163 by decide +kernel]; push_cast; norm_num
    unfold rawU
    simp only [rdot, v1, v2, v3, hx]
    rw [max_eq_left (by norm_num)]; ring

/-- one such unit for each of the columns `lo … lo + n - 1`, except those that are kept -/
def eatClr (keep : ℕ → Bool) (lo : ℕ) : ℕ → List Raw → Option (List Raw)
  | 0, rs => some rs
  | n + 1, rs => bif keep lo then eatClr keep (lo + 1) n rs else match rs with
    | [] => none
    | r :: rs => bif chkClr lo r then eatClr keep (lo + 1) n rs else none

theorem eatClr_sound {x : Col} (hx : x 0 = 2 ^ 40) (keep : ℕ → Bool) (lo n : ℕ) (rs rs' : List Raw) (h : eatClr keep lo n rs = some rs') (t : ℕ) :
    rawMlp rs x t = (if lo ≤ t ∧ t < lo + n ∧ keep t = false then -x t else 0) + rawMlp rs' x t := by
  induction n generalizing lo rs with
  | zero => simp only [eatClr, Option.some.injEq] at h; subst h; rw [ite_eq_right (by omega)]; simp
  | succ n ih =>
    unfold eatClr at h
    cases hk : keep lo
    · rw [hk, Bool.cond_false] at h
      cases rs with
      | nil => simp at h
      | cons r rs =>
        simp only at h
        cases hc : chkClr lo r
        · rw [hc] at h; simp at h
        · rw [hc, Bool.cond_true] at h
          obtain ⟨h1, h2⟩ := chkClr_sound hx hc
          rw [rawMlp, ih (lo + 1) rs h, h1, h2]
          by_cases hl : lo = t
          · subst hl
            rw [Nat.beq_refl lo, Bool.cond_true, ite_eq_right (by omega), ite_eq_left ⟨le_rfl, by omega, hk⟩]; ring
          · have : Nat.beq lo t = false := by
              cases hb : Nat.beq lo t
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb) hl
            rw [this, Bool.cond_false, zero_add]; congr 1
            by_cases hc : lo + 1 ≤ t ∧ t < lo + 1 + n ∧ keep t = false
            · rw [ite_eq_left hc, ite_eq_left ⟨by omega, by omega, hc.2.2⟩]
            · rw [ite_eq_right hc, ite_eq_right fun hh => hc ⟨by omega, by omega, hh.2.2⟩]
    · rw [hk, Bool.cond_true] at h
      rw [ih (lo + 1) rs h]; congr 1
      by_cases hc : lo + 1 ≤ t ∧ t < lo + 1 + n ∧ keep t = false
      · rw [ite_eq_left hc, ite_eq_left ⟨by omega, by omega, hc.2.2⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨a, b, c⟩
        have : t ≠ lo := by intro hh; subst hh; rw [hk] at c; simp at c
        exact hc ⟨by omega, by omega, c⟩

/-! ### the last part of the published model -/

/-- the columns that are left behind the last layer of the machine: 21 for the code, one for the token's own mark, one for the marker -/
def keepCol (s : ℕ) : Bool := (Nat.ble 194 s && Nat.ble s 214) || Nat.beq s 216 || Nat.beq s 217

/-- the stored units of the last part are those of the code, those of the marker, and one for every other column in use -/
def chkExit (own slot : ℕ → ℕ) (rs : List Raw) : Bool :=
  match eatCode own slot 0 21 rs with
  | none => false
  | some r1 => match eatS own (slot tauId) 40 exitTauU r1 with
    | none => false
    | some r2 => match eatClr keepCol 63 1265 r2 with
      | none => false
      | some r3 => match eatClr (fun _ => false) 0 62 r3 with
        | some [] => true
        | _ => false

theorem stored22 : chkExit (T0.own 22) T0.slot (ff 22) = true := by decide +kernel
theorem slot_code : ∀ i, i < 21 → T0.slot (codeId i) = 194 + i ∧ T0.own 22 (194 + i) = 4095 := by decide +kernel
theorem slot_tau : T0.slot tauId = 217 ∧ T0.own 22 217 = tauId ∧ T0.own 22 216 = 154 ∧ T0.own 22 62 = 4095 := by decide +kernel
theorem slot_free : ∀ i, i < 80 → T0.own 22 (1328 + i) = 4095 := by decide +kernel

/-- What stands in the machine's columns behind its last layer, from what stood there before the last feed-forward part: the code of the next
token in columns 194 to 214, the token's own mark in 216, the marker in 217, and 0 in every other column, the constant ones included. -/
theorem exit_columns {x y : Col} {σ : Val} (H : Holds (T0.own 22) x σ) (z : σ 4095 = 0) (hy : ∀ s, y s = x s + rawMlp (ff 22) x s) :
    (∀ i, i < 21 → y (194 + i) = evS σ (exitU i) / 2 ^ 21) ∧ y 216 = σ 154 ∧ y 217 = σ tauId + evS σ exitTauU / 2 ^ 41 ∧
      ∀ s, keepCol s = false → y s = 0 := by
  have hx0 : x 0 = 2 ^ 40 := H.cst 0 (by norm_num)
  have h := stored22
  unfold chkExit at h
  cases e1 : eatCode (T0.own 22) T0.slot 0 21 (ff 22) with
  | none => rw [e1] at h; simp at h
  | some r1 =>
    rw [e1] at h; simp only at h
    cases e2 : eatS (T0.own 22) (T0.slot tauId) 40 exitTauU r1 with
    | none => rw [e2] at h; simp at h
    | some r2 =>
      rw [e2] at h; simp only at h
      cases e3 : eatClr keepCol 63 1265 r2 with
      | none => rw [e3] at h; simp at h
      | some r3 =>
        rw [e3] at h; simp only at h
        cases e4 : eatClr (fun _ => false) 0 62 r3 with
        | none => rw [e4] at h; simp at h
        | some r4 =>
          rw [e4] at h
          have c216 : x 216 = σ 154 := (H.col 216 (by norm_num)).trans (congrArg σ slot_tau.2.2.1)
          have c217 : x 217 = σ tauId := (H.col 217 (by norm_num)).trans (congrArg σ slot_tau.2.1)
          have r4nil : r4 = [] := by cases r4 with
            | nil => rfl
            | cons a b => simp at h
          subst r4nil
          have total : ∀ t, rawMlp (ff 22) x t =
              ∑ i ∈ Finset.range 21, (if 194 + i = t then evS σ (exitU i) / 2 ^ 21 else 0) +
                ((if 217 = t then evS σ exitTauU / 2 ^ 41 else 0) + ((if 63 ≤ t ∧ t < 63 + 1265 ∧ keepCol t = false then -x t else 0) +
                  (if 0 ≤ t ∧ t < 0 + 62 ∧ false = false then -x t else 0))) := by
            intro t
            have sc : ∑ i ∈ Finset.range 21, (if T0.slot (codeId (0 + i)) = t then evS σ (exitU (0 + i)) / 2 ^ 21 else 0) =
                ∑ i ∈ Finset.range 21, (if 194 + i = t then evS σ (exitU i) / 2 ^ 21 else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Nat.zero_add, (slot_code i (Finset.mem_range.mp hi)).1]
            rw [eatCode_sound H 0 21 _ _ e1 t, sc, eatS_sound H _ _ _ _ _ e2 t, slot_tau.1, eatClr_sound hx0 _ _ _ _ _ e3 t,
              eatClr_sound hx0 _ _ _ _ _ e4 t, show rawMlp [] x t = 0 from rfl, add_zero]
          refine ⟨fun i hi => ?_, ?_, ?_, fun s hs => ?_⟩
          · have k : keepCol (194 + i) = true := by interval_cases i <;> rfl
            rw [hy, total, H.col _ (by omega), (slot_code i hi).2, z, Finset.sum_eq_single i]
            · rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by rw [k]; simp), ite_eq_right (by omega)]; ring
            · intro j _ hj; rw [ite_eq_right (by omega)]
            · intro hh; exact absurd (Finset.mem_range.mpr hi) hh
          · have k : keepCol 216 = true := rfl
            have none : ∑ i ∈ Finset.range 21, (if 194 + i = 216 then evS σ (exitU i) / 2 ^ 21 else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
            rw [hy 216, total 216, none, c216]
            rw [ite_eq_right (by norm_num), ite_eq_right (by rw [k]; simp), ite_eq_right (by norm_num)]; ring
          · have k : keepCol 217 = true := rfl
            have none : ∑ i ∈ Finset.range 21, (if 194 + i = 217 then evS σ (exitU i) / 2 ^ 21 else 0) = 0 :=
              Finset.sum_eq_zero fun j hj => ite_eq_right (by have := Finset.mem_range.mp hj; omega)
            rw [hy 217, total 217, none, c217]
            rw [ite_eq_left rfl, ite_eq_right (by rw [k]; simp), ite_eq_right (by norm_num)]; ring
          · have n1 : ∀ j, j < 21 → ¬194 + j = s := by
              intro j hj hh; subst hh
              have : keepCol (194 + j) = true := by interval_cases j <;> rfl
              rw [this] at hs; simp at hs
            have n2 : ¬217 = s := by intro hh; subst hh; exact absurd hs (by decide)
            rw [hy, total, Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (n1 j (Finset.mem_range.mp hj))], ite_eq_right n2]
            by_cases a : s < 62
            · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, rfl⟩]; ring
            · rw [ite_eq_right (by omega : ¬(0 ≤ s ∧ s < 0 + 62 ∧ false = false))]
              by_cases b : 63 ≤ s ∧ s < 63 + 1265 ∧ keepCol s = false
              · rw [ite_eq_left b]; ring
              · rw [ite_eq_right b]
                have empty : T0.own 22 s = 4095 := by
                  by_cases c : s = 62
                  · subst c; exact slot_tau.2.2.2
                  · by_cases d : 1408 ≤ s
                    · exact T0_far 22 s d
                    · have : 1328 ≤ s := by
                        by_contra hh; exact b ⟨by omega, by omega, hs⟩
                      have := slot_free (s - 1328) (by omega)
                      rwa [show 1328 + (s - 1328) = s by omega] at this
                rw [H.col _ (by omega), empty, z]; ring

end Chip
