/-
Chip.Corr: a better upper bound for a stored row than the sum of the ranges.  It counts of the operation marks, and of the marks of the token kinds, only the largest, and takes a digit product
together with its high digit, a multiple of a divisor digit together with its carry.
-/
import Chip.Correlated
import Chip.RangeAll

open scoped BigOperators

namespace Chip

/-! ### the bound as a program -/

/-- the largest value of `w * v`, in units of 2^-16: by the range of `v`; a counter lies between 0 and 1 -/
def rangeUp (v : ℕ) (w : ℤ) : ℤ :=
  let r := rgV v
  bif Nat.ble r.k 16 then (bif decide (0 ≤ w) then w * r.hi else w * r.lo) * 2 ^ (16 - r.k) else bif decide (0 ≤ w) then w * 65536 else 0
/-- the same for a sum -/
def plainUp : Form → ℤ
  | [] => 0
  | e :: es => rangeUp e.1 e.2 + plainUp es

/-- of these marks at most one is 1: the largest coefficient, or 0; a mark that comes twice is counted twice -/
def oneUp : Form → ℤ
  | [] => 0
  | e :: es => bif es.any (fun f => Nat.beq f.1 e.1) then max e.2 0 + oneUp es else max e.2 (oneUp es)

/-- take the entry `c * v` out of a sum -/
def takeE (v : ℕ) (c : ℤ) : Form → Option Form
  | [] => none
  | e :: es => bif Nat.beq e.1 v && decide (e.2 = c) then some es else
    match takeE v c es with
    | none => none
    | some r => some (e :: r)
/-- take `c` times all these entries out -/
def takeAll (c : ℤ) : List (ℕ × ℤ) → Form → Option Form
  | [], f => some f
  | t :: ts, f => match takeE t.1 (c * t.2) f with
    | none => none
    | some g => takeAll c ts g

/-- the facts that a high digit or carry `h` belongs to, as its own coefficient and the other terms; each of these sums lies between 0 and 15 -/
def factsAt (h : ℕ) : List (ℤ × List (ℕ × ℤ)) :=
  bif Nat.ble 1482 h && Nat.blt h 1546 then (-16, [(h - 81, 1)]) :: bif Nat.beq h 1489 then [(1, [(1473, 1)])] else []
  else bif Nat.ble 1860 h && Nat.blt h 1972 && Nat.beq (h % 2) 1 then [(-16, [(h - 1, 1)])]
  else bif Nat.beq h 1972 then [(-16, [(1547, 1), (1775, 1), (1776, 2), (1777, 4), (1778, 8)])]
  else bif Nat.ble 1973 h && Nat.blt h 2085 then
    let m : ℤ := ((h - 1973) / 8 + 2 : ℕ)
    let b := (h - 1973) % 8
    [(-16, (bif Nat.beq b 0 then [(1547, m)] else []) ++ [(1775 + 4 * b, m), (1775 + 4 * b + 1, 2 * m), (1775 + 4 * b + 2, 4 * m), (1775 + 4 * b + 3, 8 * m)])]
  else []

/-- the first of these facts whose terms all stand in the sum with one common factor: what it counts, and what is left of the sum -/
def useFact (w : ℤ) (f : Form) : List (ℤ × List (ℕ × ℤ)) → Option (ℤ × Form)
  | [] => none
  | c :: cs => bif decide (w % c.1 = 0) then
      (match takeAll (w / c.1) c.2 f with
        | some g => some (max (15 * (w / c.1)) 0, g)
        | none => useFact w f cs)
    else useFact w f cs

/-- the high digits and carries one after the other, each with its fact, then the rest by its ranges -/
def factUp : Form → Form → ℤ
  | [], f => plainUp f
  | e :: es, f => match useFact e.2 f (factsAt e.1) with
    | some (b, g) => b * 65536 + factUp es g
    | none => rangeUp e.1 e.2 + factUp es f

def isMark (e : ℕ × ℤ) : Bool := Nat.ble 566 e.1 && Nat.blt e.1 625
def isKind (e : ℕ × ℤ) : Bool := Nat.ble 1 e.1 && Nat.blt e.1 21
def isHigh (e : ℕ × ℤ) : Bool := (Nat.ble 1482 e.1 && Nat.blt e.1 1546) || (Nat.ble 1860 e.1 && Nat.blt e.1 1972 && Nat.beq (e.1 % 2) 1) || (Nat.ble 1972 e.1 && Nat.blt e.1 2085)

/-- the bound of a sum of values, in units of 2^-16 -/
def upF (f : Form) : ℤ :=
  let g := f.filter fun e => !isMark e && !isKind e
  oneUp (f.filter isMark) * 65536 + oneUp (f.filter isKind) * 65536 + factUp (g.filter isHigh) (g.filter fun e => !isHigh e)

/-- **The bound of a stored row** of part `l`, in units of 2^-186. -/
def upC (l : ℕ) (es : List (ℕ × ℕ)) : ℤ := upF (conv (T0.own l) es)

/-! ### why it is a bound -/

/-- every column that a stored row of the parts 1 to 22 can read holds one of the 2954 values, or none (4095) -/
def ownOk (l s : ℕ) : Bool := let v := Data.entry (Data.ownT l) s; Nat.blt v 2954 || Nat.beq v 4095
theorem own_check : ((List.range 23).all fun l => (List.range 1408).all (ownOk l)) = true := by decide +kernel

theorem own_placed {l : ℕ} (hl23 : l ≠ 23) (s : ℕ) : T0.own l s < 2954 ∨ T0.own l s = 4095 := by
  show (bif Nat.blt s 1408 then Data.entry (Data.ownT l) s else 4095) < 2954 ∨ (bif Nat.blt s 1408 then Data.entry (Data.ownT l) s else 4095) = 4095
  by_cases hs : s < 1408
  · rw [show Nat.blt s 1408 = true by simpa [Nat.blt_eq] using hs, Bool.cond_true]
    by_cases hl : l < 23
    · have := List.all_eq_true.mp (List.all_eq_true.mp own_check l (List.mem_range.mpr hl)) s (List.mem_range.mpr hs)
      unfold ownOk at this
      simp only [Bool.or_eq_true] at this
      exact this.imp (fun h => by simpa [Nat.blt_eq] using h) Nat.eq_of_beq_eq_true
    · left
      have : Data.ownT l = 0 := by
        unfold Data.ownT
        split <;> first | (exfalso; omega) | rfl
      have e0 : Data.entry 0 s = 0 := by unfold Data.entry; rw [Nat.zero_shiftRight, Nat.zero_mod]
      rw [this, e0]; decide
  · right
    rw [show Nat.blt s 1408 = false by rw [Bool.eq_false_iff]; intro h; exact hs (by simpa [Nat.blt_eq] using h), Bool.cond_false]

/-- the entry names a value that exists, or an empty column -/
def Placed (v : ℕ) : Prop := v < 2954 ∨ v = 4095

/-- the sum that a fact at `h` speaks about -/
def factSum (σ : Val) (h : ℕ) (c : ℤ × List (ℕ × ℤ)) : ℚ := c.1 * σ h + (c.2.map fun t => (t.2 : ℚ) * σ t.1).sum

/-- **What the checks of the stored rows ask of the values at one position**, whatever its token is: every value lies in its range, at most one operation mark is on, and at most one mark of a token's kind, and a number and its high
digit are tied. -/
structure Ready (σ : Val) : Prop where
  range : ∀ v, v < 2954 → Ranged (σ v) (rgV v)
  ops : OneOf σ 566 59
  kinds : OneOf σ 1 20
  tied : ∀ h, ∀ c ∈ factsAt h, 0 ≤ factSum σ h c ∧ factSum σ h c ≤ 15

section
variable {σ : Val} (S : Ready σ) (z : σ 4095 = 0)

include S z in
theorem rangeUp_ok {v : ℕ} (hv : Placed v) (w : ℤ) : (w : ℚ) * σ v * 65536 ≤ (rangeUp v w : ℚ) := by
  rcases hv with hv | rfl
  · obtain ⟨h1, h2⟩ := S.range v hv
    unfold rangeUp
    simp only
    generalize rgV v = r at h1 h2 ⊢
    by_cases hk : r.k ≤ 16
    · obtain ⟨y, hy, a, b⟩ := h1 hk
      rw [show Nat.ble r.k 16 = true from Nat.ble_eq.mpr hk, Bool.cond_true]
      have p : (65536 : ℚ) = 2 ^ (16 - r.k) * 2 ^ r.k := by rw [← pow_add, show 16 - r.k + r.k = 16 by omega]; norm_num
      have e : (w : ℚ) * σ v * 65536 = (w * y : ℤ) * 2 ^ (16 - r.k) := by
        rw [hy, p]; push_cast; field_simp
      rw [e]
      have pos : (0 : ℚ) ≤ 2 ^ (16 - r.k) := by positivity
      by_cases h0 : 0 ≤ w
      · rw [decide_eq_true h0, Bool.cond_true]
        push_cast
        refine mul_le_mul_of_nonneg_right ?_ pos
        exact_mod_cast mul_le_mul_of_nonneg_left b h0
      · rw [decide_eq_false h0, Bool.cond_false]
        push_cast
        refine mul_le_mul_of_nonneg_right ?_ pos
        exact_mod_cast mul_le_mul_of_nonpos_left a (by omega : w ≤ 0)
    · rw [show Nat.ble r.k 16 = false by rw [Bool.eq_false_iff]; intro h; exact hk (Nat.ble_eq.mp h), Bool.cond_false]
      have b01 : 0 ≤ σ v ∧ σ v ≤ 1 := by
        rcases h2 hk with h | ⟨n, _, h⟩
        · rw [h]; norm_num
        · rw [h]; exact ⟨by positivity, by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)⟩
      by_cases h0 : 0 ≤ w
      · rw [decide_eq_true h0, Bool.cond_true]
        have : (0 : ℚ) ≤ w := by exact_mod_cast h0
        push_cast; nlinarith [mul_le_mul_of_nonneg_left b01.2 this]
      · rw [decide_eq_false h0, Bool.cond_false]
        have : (w : ℚ) ≤ 0 := by exact_mod_cast (by omega : w ≤ 0)
        push_cast; nlinarith [mul_nonpos_of_nonpos_of_nonneg this b01.1]
  · rw [z]
    have : rgV 4095 = ⟨0, 0, 0⟩ := by unfold rgV; rw [ite_eq_right (by decide)]
    unfold rangeUp
    simp only [this, mul_zero]
    simp

include S z in
theorem plainUp_ok (f : Form) (hf : ∀ e ∈ f, Placed e.1) : ev σ f * 65536 ≤ (plainUp f : ℚ) := by
  induction f with
  | nil => simp [plainUp]
  | cons e es ih =>
    obtain ⟨v, w⟩ := e
    have a := rangeUp_ok S z (hf _ List.mem_cons_self) w
    have b := ih fun e he => hf e (List.mem_cons_of_mem _ he)
    rw [ev_cons]
    show _ ≤ ((rangeUp v w + plainUp es : ℤ) : ℚ)
    push_cast; linarith

/-- the bound for a group of marks of which at most one is 1 -/
theorem oneUp_ok {t : ℕ} (f : Form) (hf : ∀ e ∈ f, σ e.1 = B (e.1 = t)) : ev σ f ≤ (oneUp f : ℚ) ∧ 0 ≤ oneUp f := by
  induction f with
  | nil => exact ⟨by simp [oneUp], le_refl _⟩
  | cons e es ih =>
    obtain ⟨v, w⟩ := e
    obtain ⟨a, b⟩ := ih fun e he => hf e (List.mem_cons_of_mem _ he)
    have hv : σ v = B (v = t) := hf _ List.mem_cons_self
    rw [ev_cons, hv]
    unfold oneUp
    cases h : es.any fun f => Nat.beq f.1 v
    · simp only [Bool.cond_false]
      refine ⟨?_, le_max_of_le_right b⟩
      by_cases e : v = t
      · have zero : ev σ es = 0 := by
          have hn : ∀ e ∈ es, e.1 ≠ v := fun e he hh => by
            have := List.any_eq_false.mp h e he
            exact this (by rw [hh]; exact Nat.beq_refl v)
          clear a b ih h
          induction es with
          | nil => rfl
          | cons e es ih =>
            obtain ⟨u, c⟩ := e
            rw [ev_cons, hf (u, c) (by simp), B_false (by have := hn (u, c) (by simp); simp only at this ⊢; omega), mul_zero, zero_add]
            exact ih (fun e he => hf e (by simp only [List.mem_cons] at he ⊢; tauto)) fun e he => hn e (List.mem_cons_of_mem _ he)
        rw [B_true e, zero, mul_one, add_zero]
        exact_mod_cast le_max_left _ _
      · rw [B_false e, mul_zero, zero_add]
        exact a.trans (by exact_mod_cast le_max_right _ _)
    · simp only [Bool.cond_true]
      refine ⟨?_, by have := le_max_right w 0; omega⟩
      have : (w : ℚ) * B (v = t) ≤ (max w 0 : ℤ) := by
        by_cases e : v = t
        · rw [B_true e, mul_one]; exact_mod_cast le_max_left _ _
        · rw [B_false e, mul_zero]; exact_mod_cast le_max_right _ _
      push_cast at this ⊢; linarith

theorem takeE_ok {v : ℕ} {c : ℤ} (f : Form) {g : Form} (h : takeE v c f = some g) : ev σ f = c * σ v + ev σ g ∧ ∀ e ∈ g, e ∈ f := by
  induction f generalizing g with
  | nil => simp [takeE] at h
  | cons e es ih =>
    obtain ⟨u, w⟩ := e
    unfold takeE at h
    cases hc : Nat.beq u v && decide (w = c)
    · rw [hc, Bool.cond_false] at h
      cases ht : takeE v c es with
      | none => rw [ht] at h; simp at h
      | some r =>
        rw [ht] at h
        simp only [Option.some.injEq] at h
        obtain ⟨a, b⟩ := ih ht
        rw [← h]
        refine ⟨by rw [ev_cons, ev_cons, a]; ring, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (b e he)
    · rw [hc, Bool.cond_true] at h
      simp only [Option.some.injEq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [← h, ← hc.2, ← Nat.eq_of_beq_eq_true hc.1]
      exact ⟨ev_cons _ _ _ _, fun e he => List.mem_cons_of_mem _ he⟩

theorem takeAll_ok {c : ℤ} (ts : List (ℕ × ℤ)) (f : Form) {g : Form} (h : takeAll c ts f = some g) :
    ev σ f = c * (ts.map fun t => (t.2 : ℚ) * σ t.1).sum + ev σ g ∧ ∀ e ∈ g, e ∈ f := by
  induction ts generalizing f with
  | nil => simp only [takeAll, Option.some.injEq] at h; rw [h]; exact ⟨by simp, fun e he => he⟩
  | cons t ts ih =>
    unfold takeAll at h
    cases ht : takeE t.1 (c * t.2) f with
    | none => rw [ht] at h; simp at h
    | some r =>
      rw [ht] at h
      obtain ⟨a, b⟩ := takeE_ok (σ := σ) f ht
      obtain ⟨a', b'⟩ := ih r h
      refine ⟨?_, fun e he => b e (b' e he)⟩
      rw [a, a', List.map_cons, List.sum_cons]; push_cast; ring

theorem factsAt_ok {w a b d q : M.Word} {k : ℕ} (C : Core σ w a b d q k) (h : ℕ) : ∀ c ∈ factsAt h, 0 ≤ factSum σ h c ∧ factSum σ h c ≤ 15 := by
  intro c hc
  -- a fact of the table, written with its terms in another order
  have use : ∀ (f : Fact), f.Holds σ → f.lo = 0 → f.hi = 15 → factSum σ h c = f.sum σ → 0 ≤ factSum σ h c ∧ factSum σ h c ≤ 15 := by
    intro f hf h0 h1 e
    obtain ⟨x, y⟩ := hf
    rw [h0] at x; rw [h1] at y; rw [e]
    exact ⟨by simpa using x, by simpa using y⟩
  unfold factsAt at hc
  cases h1 : Nat.ble 1482 h && Nat.blt h 1546
  · rw [h1, Bool.cond_false] at hc
    cases h2 : Nat.ble 1860 h && Nat.blt h 1972 && Nat.beq (h % 2) 1
    · rw [h2, Bool.cond_false] at hc
      cases h3 : Nat.beq h 1972
      · rw [h3, Bool.cond_false] at hc
        cases h4 : Nat.ble 1973 h && Nat.blt h 2085
        · rw [h4, Bool.cond_false] at hc; simp at hc
        · rw [h4, Bool.cond_true] at hc
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h4
          simp only [List.mem_singleton] at hc
          subst hc
          have m0 : (h - 1973) % 8 < 8 := Nat.mod_lt _ (by norm_num)
          refine use _ (C.mult_low ((h - 1973) / 8 + 2) ((h - 1973) % 8) (by omega) (by omega) m0 fun x => by omega) rfl rfl ?_
          have hid : himId ((h - 1973) / 8 + 2) ((h - 1973) % 8) = h := by
            unfold himId
            rw [show Nat.beq ((h - 1973) / 8 + 2) 1 = false from beqF (by omega), Bool.cond_false]; omega
          unfold factSum Fact.sum multFact bpId sbId
          rw [hid]
          generalize (h - 1973) % 8 = b0
          generalize (h - 1973) / 8 + 2 = m1
          by_cases b1 : b0 = 0
          · subst b1; simp; ring
          · rw [show Nat.beq b0 0 = false from beqF b1, Bool.cond_false, ite_eq_right b1]; simp [add_assoc]; ring
      · rw [h3, Bool.cond_true] at hc
        have := Nat.eq_of_beq_eq_true h3; subst this
        simp only [List.mem_singleton] at hc
        subst hc
        refine use _ (C.mult_low 1 0 le_rfl (by norm_num) (by norm_num) fun _ => rfl) rfl rfl ?_
        unfold factSum Fact.sum multFact bpId sbId himId
        simp; ring
    · rw [h2, Bool.cond_true] at hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h2
      have odd := Nat.eq_of_beq_eq_true h2.2
      simp only [List.mem_singleton] at hc
      subst hc
      refine use _ (C.part_low ((h - 1860) / 16) ((h - 1860) % 16 / 2) (by omega) (by omega)) rfl rfl ?_
      have e1 : dpId ((h - 1860) / 16) ((h - 1860) % 16 / 2) = h - 1 := by unfold dpId; omega
      have e2 : dhiId ((h - 1860) / 16) ((h - 1860) % 16 / 2) = h := by unfold dhiId; omega
      unfold factSum Fact.sum lowFact
      rw [e1, e2]; simp; ring
  · rw [h1, Bool.cond_true] at hc
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
    rcases List.mem_cons.mp hc with rfl | hd
    · refine use _ (C.prod_low (h - 1482) (by omega)) rfl rfl ?_
      unfold factSum Fact.sum lowFact
      rw [show 1401 + (h - 1482) = h - 81 by omega, show 1482 + (h - 1482) = h by omega]; simp; ring
    · cases h5 : Nat.beq h 1489
      · rw [h5, Bool.cond_false] at hd; simp at hd
      · rw [h5, Bool.cond_true] at hd
        have := Nat.eq_of_beq_eq_true h5; subst this
        obtain rfl := List.mem_singleton.mp hd
        refine use _ C.pair_low rfl rfl ?_
        unfold factSum Fact.sum pairFact
        simp; ring

theorem useFact_ok {h : ℕ} {w : ℤ} {f : Form} (cs : List (ℤ × List (ℕ × ℤ))) (hc : ∀ c ∈ cs, 0 ≤ factSum σ h c ∧ factSum σ h c ≤ 15) {b : ℤ} {g : Form}
    (e : useFact w f cs = some (b, g)) : (w : ℚ) * σ h + ev σ f ≤ b + ev σ g ∧ ∀ e ∈ g, e ∈ f := by
  induction cs with
  | nil => simp [useFact] at e
  | cons c cs ih =>
    have ih := ih fun c hcm => hc c (List.mem_cons_of_mem _ hcm)
    unfold useFact at e
    by_cases hd : w % c.1 = 0
    · rw [decide_eq_true hd, Bool.cond_true] at e
      cases ht : takeAll (w / c.1) c.2 f with
      | none => rw [ht] at e; exact ih e
      | some g' =>
        rw [ht] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        obtain ⟨a, m⟩ := takeAll_ok (σ := σ) c.2 f ht
        rw [e2] at a m
        refine ⟨?_, m⟩
        obtain ⟨l1, l2⟩ := hc c List.mem_cons_self
        have hw : (w : ℚ) = (w / c.1 : ℤ) * c.1 := by
          have := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hd)
          exact_mod_cast this.symm
        rw [a, ← e1]
        have key : (w : ℚ) * σ h + (w / c.1 : ℤ) * (c.2.map fun t => (t.2 : ℚ) * σ t.1).sum = (w / c.1 : ℤ) * factSum σ h c := by
          unfold factSum; rw [mul_add, ← mul_assoc, ← hw]
        have bd : ((w / c.1 : ℤ) : ℚ) * factSum σ h c ≤ ((max (15 * (w / c.1)) 0 : ℤ) : ℚ) := by
          generalize w / c.1 = m0
          by_cases h0 : 0 ≤ m0
          · have p : (0 : ℚ) ≤ m0 := by exact_mod_cast h0
            calc (m0 : ℚ) * factSum σ h c ≤ m0 * 15 := mul_le_mul_of_nonneg_left l2 p
              _ = ((15 * m0 : ℤ) : ℚ) := by push_cast; ring
              _ ≤ _ := by exact_mod_cast le_max_left _ _
          · have p : (m0 : ℚ) ≤ 0 := by exact_mod_cast (by omega : m0 ≤ 0)
            calc (m0 : ℚ) * factSum σ h c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg p l1
              _ ≤ _ := by exact_mod_cast le_max_right _ _
        linarith
    · rw [decide_eq_false hd, Bool.cond_false] at e; exact ih e

include S z in
theorem factUp_ok (es : Form) : ∀ f : Form, (∀ e ∈ es, Placed e.1) → (∀ e ∈ f, Placed e.1) → (ev σ es + ev σ f) * 65536 ≤ (factUp es f : ℚ) := by
  induction es with
  | nil => intro f _ hf; rw [ev_nil, zero_add]; exact plainUp_ok S z f hf
  | cons e es ih =>
    intro f he hf
    obtain ⟨h, c⟩ := e
    have he' := fun e h' => he e (List.mem_cons_of_mem _ h')
    rw [ev_cons]
    unfold factUp
    cases hu : useFact c f (factsAt h) with
    | none =>
      have r := rangeUp_ok S z (he _ List.mem_cons_self) c
      have i := ih f he' hf
      simp only
      push_cast; linarith
    | some bg =>
      obtain ⟨b0, g⟩ := bg
      obtain ⟨u, m⟩ := useFact_ok (factsAt h) (S.tied h) hu
      have i := ih g he' fun e hg => hf e (m e hg)
      simp only
      push_cast; linarith

theorem ev_filter (p : ℕ × ℤ → Bool) (f : Form) : ev σ f = ev σ (f.filter p) + ev σ (f.filter fun e => !p e) := by
  induction f with
  | nil => simp
  | cons e es ih =>
    obtain ⟨v, w⟩ := e
    cases h : p (v, w)
    · rw [List.filter_cons_of_neg (by rw [h]; simp), List.filter_cons_of_pos (by rw [h]; rfl), ev_cons, ev_cons, ih]; ring
    · rw [List.filter_cons_of_pos h, List.filter_cons_of_neg (by rw [h]; simp), ev_cons, ev_cons, ih]; ring

include S z in
theorem upF_ok (f : Form) (hf : ∀ e ∈ f, Placed e.1) : ev σ f * 65536 ≤ (upF f : ℚ) := by
  obtain ⟨u, hu⟩ := S.ops
  obtain ⟨t, ht⟩ := S.kinds
  have sub : ∀ (p : ℕ × ℤ → Bool) (g : Form), (∀ e ∈ g, Placed e.1) → ∀ e ∈ g.filter p, Placed e.1 := fun p g hg e he => hg e (List.mem_of_mem_filter he)
  -- the operation marks
  obtain ⟨a, _⟩ := oneUp_ok (σ := σ) (t := 566 + u) (f.filter isMark) fun e he => by
    have hm := (List.mem_filter.mp he).2
    unfold isMark at hm; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hm
    have := hu (e.1 - 566) (by omega)
    rw [show 566 + (e.1 - 566) = e.1 by omega] at this
    rw [this]; exact B_congr (by omega)
  -- the marks of the token kinds
  obtain ⟨b, _⟩ := oneUp_ok (σ := σ) (t := 1 + t) (f.filter isKind) fun e he => by
    have hm := (List.mem_filter.mp he).2
    unfold isKind at hm; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hm
    have := ht (e.1 - 1) (by omega)
    rw [show 1 + (e.1 - 1) = e.1 by omega] at this
    rw [this]; exact B_congr (by omega)
  have g1 := sub (fun e => !isMark e && !isKind e) f hf
  have c := factUp_ok S z ((f.filter fun e => !isMark e && !isKind e).filter isHigh) ((f.filter fun e => !isMark e && !isKind e).filter fun e => !isHigh e)
    (sub _ _ g1) (sub _ _ g1)
  rw [← ev_filter] at c
  have s1 := ev_filter (σ := σ) isMark f
  have s2 := ev_filter (σ := σ) isKind (f.filter fun e => !isMark e)
  have k1 : (f.filter fun e => !isMark e).filter isKind = f.filter isKind := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    cases h : isKind e
    · simp
    · unfold isKind at h; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      have : isMark e = false := by unfold isMark; rw [show Nat.ble 566 e.1 = false by rw [Bool.eq_false_iff]; intro x; have := Nat.ble_eq.mp x; omega]; rfl
      rw [this]; rfl
  have k2 : (f.filter fun e => !isMark e).filter (fun e => !isKind e) = f.filter fun e => !isMark e && !isKind e := by
    rw [List.filter_filter]; apply List.filter_congr; intro e _; rw [Bool.and_comm]
  rw [k1, k2] at s2
  unfold upF
  simp only
  push_cast
  linarith

include S z in
/-- **The bound is right**: whatever stored row is given, its product with a stream that holds the values of a position of a run is at most this. -/
theorem upC_sound {l : ℕ} (hl : l ≠ 23) {x : Col} (H : Holds (T0.own l) x σ) (es : List (ℕ × ℕ)) : rdot x es ≤ (upC l es : ℚ) / 2 ^ 186 := by
  have hs : ∀ e ∈ conv (T0.own l) es, Placed e.1 := by
    intro e he
    unfold conv at he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    cases h : Nat.blt p.1 62
    · rw [Bool.cond_false]; exact own_placed hl p.1
    · rw [Bool.cond_true]; exact Or.inl (by norm_num)
  have u := upF_ok S z (conv (T0.own l) es) hs
  rw [rdot_conv H es, div_le_div_iff₀ (by positivity) (by positivity)]
  unfold upC
  calc ev σ (conv (T0.own l) es) * 2 ^ 186 = ev σ (conv (T0.own l) es) * 65536 * 2 ^ 170 := by norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right u (by positivity)

end

/-- a position of a run at which the next token of a record is still to come -/
theorem Site.ready {σ : Val} (S : Site σ) : Ready σ := by
  obtain ⟨_, a, b⟩ := S.facts
  refine ⟨site_range S, a, b, fun h => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, C⟩ := S
  exact factsAt_ok C h

end Chip
