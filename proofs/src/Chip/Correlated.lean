/-
Chip.Correlated: facts about several values at once.  In some sums of the multiplier and of the division the range of each value alone is too coarse: a product of two digits is at most 225
and its high digit at most 14, but the product minus 16 times the high digit is at most 15.  These facts are what the check of the sums needs besides the ranges.
-/
import Chip.RangeTwelve

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- a fact about a sum of values: `lo ≤ sum of coefficient * value ≤ hi` -/
structure Fact where
  terms : List (ℕ × ℤ)
  lo : ℤ
  hi : ℤ

/-- the sum that a fact speaks about -/
def Fact.sum (σ : Val) (f : Fact) : ℚ := (f.terms.map fun t => (t.2 : ℚ) * σ t.1).sum
def Fact.Holds (σ : Val) (f : Fact) : Prop := (f.lo : ℚ) ≤ f.sum σ ∧ f.sum σ ≤ f.hi

/-- a product `x` of two digits and its high digit `h`: the low digit is left -/
def lowFact (x h : ℕ) : Fact := ⟨[(x, 1), (h, -16)], 0, 15⟩
/-- `m` times digit `b` of the divisor and its carry: the low digit is left.  Digit 0 of a negative divisor has a one more (value 1547). -/
def multFact (m b : ℕ) : Fact :=
  ⟨(if b = 0 then [(sbId, (m : ℤ))] else []) ++ [(bpId (4 * b), (m : ℤ)), (bpId (4 * b + 1), 2 * m), (bpId (4 * b + 2), 4 * m), (bpId (4 * b + 3), 8 * m), (himId m b, -16)], 0, 15⟩
/-- the correction for a signed factor and the high digit in the same column of the multiplier -/
def pairFact : Fact := ⟨[(1473, 1), (1489, 1)], 0, 15⟩

/-- all of them: 64 products of the multiplier, 56 of the division, 113 multiples of the divisor, and the pair -/
def facts : List Fact :=
  ((List.range 64).map fun i => lowFact (1401 + i) (1482 + i)) ++ ((List.range 56).map fun i => lowFact (dpId (i / 8) (i % 8)) (dhiId (i / 8) (i % 8))) ++
    (multFact 1 0 :: (List.range 112).map fun i => multFact (i / 8 + 2) (i % 8)) ++ [pairFact]

/-- in a group of `n` values from number `a` on at most one is 1 and the others are 0 -/
def OneOf (σ : Val) (a n : ℕ) : Prop := ∃ u, ∀ i, i < n → σ (a + i) = B (i = u)

theorem low_holds {σ : Val} {x h p : ℕ} (hx : σ x = (p : ℚ)) (hh : σ h = ((p / 16 : ℕ) : ℚ)) : (lowFact x h).Holds σ := by
  have e : (lowFact x h).sum σ = ((p % 16 : ℕ) : ℚ) := by
    unfold Fact.sum lowFact
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx, hh]
    have : (p : ℚ) = 16 * ((p / 16 : ℕ) : ℚ) + ((p % 16 : ℕ) : ℚ) := by exact_mod_cast (Nat.div_add_mod p 16).symm
    push_cast at this ⊢; linarith
  have h1 : p % 16 ≤ 15 := by omega
  unfold Fact.Holds
  rw [e]
  exact ⟨by show ((0 : ℤ) : ℚ) ≤ _; push_cast; positivity, by show _ ≤ ((15 : ℤ) : ℚ); rw [show ((15 : ℤ) : ℚ) = ((15 : ℕ) : ℚ) by norm_num]; exact_mod_cast h1⟩

namespace Core
variable {σ : Val} {w a b d q : Word} {k : ℕ} (C : Core σ w a b d q k)
include C

/-- the products of the multiplier -/
theorem prod_low (i : ℕ) (hi : i < 64) : (lowFact (1401 + i) (1482 + i)).Holds σ := by
  have h1 := C.mulU.inp.mp C.e10 (i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
  have h2 := C.mulU.inp.mhi C.e10 C.e12 (i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by norm_num))
  unfold mpId at h1; unfold mhiId at h2
  rw [show 1401 + 8 * (i / 8) + i % 8 = 1401 + i by omega] at h1
  rw [show 1482 + 8 * (i / 8) + i % 8 = 1482 + i by omega] at h2
  exact low_holds h1 h2

/-- the products of the division -/
theorem part_low (i j : ℕ) (hi : i < 7) (hj : j < 8) : (lowFact (dpId i j) (dhiId i j)).Holds σ := low_holds (C.divIn.dp hi hj) (C.divIn.dhi hi hj)

/-- the multiples of the divisor -/
theorem mult_low (m j : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 15) (hj : j < 8) (h : m = 1 → j = 0) : (multFact m j).Holds σ := by
  have hb := C.divIn.bm hj
  have hh := C.divIn.him h1 h2 hj
  have eh : himF m j = dim (himId m j) := by
    unfold himF
    by_cases m1 : m = 1
    · have := h m1; subst m1; subst this; rfl
    · rw [show Nat.beq m 1 = false from beqF m1, Bool.false_and, Bool.cond_false]
  rw [eh, ev_dim] at hh
  have es : (multFact m j).sum σ = m * ev σ (bmF j) - 16 * σ (himId m j) := by
    unfold Fact.sum multFact bmF
    rw [ev_append, show ev σ (nib (d1 bpId) j) = σ (bpId (4 * j)) + 2 * σ (bpId (4 * j + 1)) + 4 * σ (bpId (4 * j + 2)) + 8 * σ (bpId (4 * j + 3)) by
      simp [nib, fromBits, row, d1, ev_append, ev_smul, ev_dim]; ring]
    by_cases h0 : j = 0
    · rw [ite_eq_left h0, beqT h0, Bool.cond_true, ev_dim]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      push_cast; ring
    · rw [ite_eq_right h0, beqF h0, Bool.cond_false]
      simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have : ev σ ([] : Form) = 0 := by simp [ev]
      rw [this]; push_cast; ring
  have e : (multFact m j).sum σ = ((m * bd (M.opOf w) b.toNat j % 16 : ℕ) : ℚ) := by
    rw [es, hb, hh]
    have : ((m * bd (M.opOf w) b.toNat j : ℕ) : ℚ) = 16 * ((m * bd (M.opOf w) b.toNat j / 16 : ℕ) : ℚ) + ((m * bd (M.opOf w) b.toNat j % 16 : ℕ) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod _ 16).symm
    push_cast at this ⊢; linarith
  have h15 : m * bd (M.opOf w) b.toNat j % 16 ≤ 15 := by omega
  unfold Fact.Holds
  rw [e]
  exact ⟨by show ((0 : ℤ) : ℚ) ≤ _; push_cast; positivity, by show _ ≤ ((15 : ℤ) : ℚ); rw [show ((15 : ℤ) : ℚ) = ((15 : ℕ) : ℚ) by norm_num]; exact_mod_cast h15⟩

/-- the pair -/
theorem pair_low : pairFact.Holds σ := by
  have h1 := C.mulU.cb C.e10 0 (by norm_num)
  have h2 := C.mulU.inp.mhi C.e10 C.e12 0 7 (by norm_num) (by norm_num)
  have e1 : mcbId 0 = 1473 := rfl
  have e2 : mhiId 0 7 = 1489 := rfl
  rw [e1] at h1; rw [e2] at h2
  have e : pairFact.sum σ = ((cbN (M.opOf w) a.toNat b.toNat 0 + pr (if M.opOf w ∈ opsDIV then q.toNat else a.toNat) b.toNat 0 7 / 16 : ℕ) : ℚ) := by
    unfold Fact.sum pairFact
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
    push_cast; ring
  have le : cbN (M.opOf w) a.toNat b.toNat 0 + pr (if M.opOf w ∈ opsDIV then q.toNat else a.toNat) b.toNat 0 7 / 16 ≤ 15 := by
    unfold cbN
    split_ifs with hc hd
    · exact absurd hd (by rw [hc.2]; decide)
    · have l1 := dg_lt a.toNat 0
      have l2 := dg_lt b.toNat 7
      have : pr a.toNat b.toNat 0 7 ≤ dg a.toNat 0 * 15 := by unfold pr; exact Nat.mul_le_mul_left _ (by omega)
      omega
    · have := hi_le q.toNat b.toNat 0 7; omega
    · have := hi_le a.toNat b.toNat 0 7; omega
  unfold Fact.Holds
  rw [e]
  exact ⟨by show ((0 : ℤ) : ℚ) ≤ _; push_cast; positivity, by show _ ≤ ((15 : ℤ) : ℚ); rw [show ((15 : ℤ) : ℚ) = ((15 : ℕ) : ℚ) by norm_num]; exact_mod_cast le⟩

/-- **All facts hold** at every position of a run at which the next token of a record is still to come. -/
theorem facts_hold : ∀ f ∈ facts, f.Holds σ := by
  intro f hf
  unfold facts at hf
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hf
  rcases hf with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl | ⟨i, hi, rfl⟩) | rfl
  · exact C.prod_low i hi
  · exact C.part_low _ _ (by omega) (Nat.mod_lt _ (by norm_num))
  · exact C.mult_low 1 0 le_rfl (by norm_num) (by norm_num) fun _ => rfl
  · exact C.mult_low _ _ (by omega) (by omega) (Nat.mod_lt _ (by norm_num)) fun h => by omega
  · exact C.pair_low

/-- at most one operation mark is 1 -/
theorem one_mark : OneOf σ 566 59 := ⟨M.opOf w, C.uop⟩

end Core

/-- a token has one kind: at most one of the values 1 to 20 is 1 -/
theorem Front.one_kind {σ : Val} (F : Front σ) : OneOf σ 1 20 := by
  obtain ⟨t, ht⟩ := F.tok
  refine ⟨t.fam, fun i hi => ?_⟩
  rw [ht _ (by omega)]
  unfold feat
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  exact B_congr ⟨fun h => by omega, fun h => by omega⟩

/-- the facts of both kinds at every position of a run at which the next token of a record is still to come -/
theorem Site.facts {σ : Val} (h : Site σ) : (∀ f ∈ facts, f.Holds σ) ∧ OneOf σ 566 59 ∧ OneOf σ 1 20 := by
  obtain ⟨F, w, a, b, d, q, k, C⟩ := h
  exact ⟨C.facts_hold, C.one_mark, F.one_kind⟩

end Chip
