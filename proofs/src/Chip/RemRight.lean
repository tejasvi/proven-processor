/-
Chip.RemRight: the remainder from the quotient, and the signed quotient, for all values.

When all digits of |Q| = |a| / |b| stand in the quotient register, the machine makes the remainder `a - Q * b` with its multiplier.  The register holds the
size of the quotient; its sign is a separate value.  So the columns of `a + q * b` are chosen when the quotient is negative and those of `a - q * b`
otherwise; the latter get offsets that keep every column positive and that add up to a multiple of `2 ^ 32`.
-/
import Chip.MulRight

open scoped BigOperators

namespace Chip

/-- the signed quotient, from its size and its sign -/
def signedQ (s : Bool) (q : BitVec 32) : BitVec 32 := if s then -q else q

/-! ### the remainder -/

/-- the columns that a remainder adds up -/
def remN (s : Bool) (u a b q k : ℕ) : ℕ := if s then remPN u a b q k else remMN u a b q k

/-- a remainder chooses one of its two kinds of columns in the lower eight places, and nothing above -/
theorem MulU.sel_rem {σ : Val} {u a b q : ℕ} (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14) {s : Bool}
    (hs : σ sigmaId = B (s = true)) (hu : u ∈ [uREM, uREMU]) {k : ℕ} (hk : k < 16) :
    Sel σ 30 (if k < 8 then digSum (remN s u a b q) k else 0) (mulForms k) ∨
      (Idle σ 30 (mulForms k) ∧ (if k < 8 then digSum (remN s u a b q) k else 0) = 0) := by
  have h0 := h.inp.one
  have hb : Bool01 σ (dim sigmaId) := by
    unfold Bool01; rw [ev_dim, hs]; cases s
    · left; exact B_false (by simp)
    · right; exact B_true rfl
  have ent := h.entries E F G hb k hk
  have hm : ev σ mulAny = 0 := by
    have : ∀ v ∈ [uREM, uREMU], v ∉ opsMUL := by decide
    rw [h.evMulAny, B_false (this u hu)]
  have hr : ev σ remc = 1 := by rw [h.evRemc, B_true hu]
  have off : ¬All σ [mulAny] := not_all_single hm
  rcases Nat.lt_or_ge k 8 with h8 | h8
  · left
    rw [ite_eq_left h8]
    rw [mulForms_low h8] at ent ⊢
    have vP : ev σ (subF (remP k) rpcId k) = ((digSum (remPN u a b q) k : ℕ) : ℚ) :=
      ev_sub _ rpcId k (remPN u a b q) (h.ev_remP E F k h8) fun j hj => h.rpc E F G j (by omega)
    have vM : ev σ (subF (remM k) rmcId k) = ((digSum (remMN u a b q) k : ℕ) : ℚ) :=
      ev_sub _ rmcId k (remMN u a b q) (h.ev_remM E F k h8) fun j hj => h.rmc E F G j (by omega)
    refine Sel.tail (ent _ (by simp)).1 off ?_
    cases s
    · have hz : ev σ (dim sigmaId) = 0 := by rw [ev_dim, hs]; exact B_false (by simp)
      refine Sel.tail (ent _ (by simp)).1 (not_all_of σ (f := dim sigmaId) (by simp) (by rw [hz]; norm_num)) ?_
      exact Sel.head (ent _ (by simp)).1 ((all_cons _ _ _).mpr ⟨hr, all_single (by rw [ev_neg σ h0, hz]; norm_num)⟩) vM (Idle.nil _ _)
    · have hz : ev σ (dim sigmaId) = 1 := by rw [ev_dim, hs]; exact B_true rfl
      refine Sel.head (ent _ (by simp)).1 ((all_cons _ _ _).mpr ⟨hr, all_single hz⟩) vP ?_
      exact Idle.cons (ent _ (by simp)).1
        (not_all_of σ (f := neg (dim sigmaId)) (by simp) (by rw [ev_neg σ h0, hz]; norm_num)) (Idle.nil _ _)
  · right
    refine ⟨?_, ite_eq_right (by omega)⟩
    rw [mulForms_high h8] at ent ⊢
    exact Idle.cons (ent _ (by simp)).1 off (Idle.nil _ _)

/-- the offsets of the eight columns add up to a multiple of `2 ^ 32` -/
theorem num_rmOff : num rmOff 8 = 15 * 2 ^ 32 := by simp [num, rmOff, Finset.sum_range_succ]

/-- the columns of `a + q * b` -/
theorem num_remPN {u a b q : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hq : fac u a q < 2 ^ 32) :
    num (remPN u a b q) 8 % 2 ^ 32 = (a + fac u a q * b) % 2 ^ 32 := by
  have e : num (remPN u a b q) 8 = a + num (colN (fac u a q) b) 8 := by
    rw [← num_dg (a := a) (n := 8) ha, ← num_add, num_dg (a := a) (n := 8) ha]; rfl
  rw [e, Nat.add_mod, colN_low_sum hq hb, ← Nat.add_mod]

/-- the columns of `a - q * b`, with their offsets -/
theorem num_remMN {u a b q : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hq : fac u a q < 2 ^ 32) :
    (num (remMN u a b q) 8 + fac u a q * b) % 2 ^ 32 = a % 2 ^ 32 := by
  have e : num (remMN u a b q) 8 + num (colN (fac u a q) b) 8 = 15 * 2 ^ 32 + a := by
    rw [← num_add, ← num_rmOff]
    conv_rhs => rw [← num_dg (a := a) (n := 8) ha, ← num_add]
    apply num_congr
    intro k hk
    have h1 := colN_low (fac u a q) b k hk
    have h2 := (rmOff_big k hk).1
    unfold remMN; omega
  rw [Nat.add_mod, ← colN_low_sum hq hb, ← Nat.add_mod, e, Nat.add_comm, Nat.add_mul_mod_self_right]

/-- REM and REMU: the low word of the multiplier is `a - q * b`, for the signed quotient `q`, whatever number the quotient register holds. -/
theorem rem_bits {σ : Val} {u : ℕ} {a b q : BitVec 32} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14)
    (I : Eqns σ nodes16) (K : Eqns σ nodes18) (hA : Bits σ A 32 a.toNat) (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q.toNat) (hm : Mark σ u)
    (hu : u ∈ [uREM, uREMU]) : Bits σ (d1 mresId) 32 (a - signedQ (negQ u a.toNat b.toNat) q * b).toNat := by
  have h := mulU_of h0 hm hA hB hQ
  set s := negQ u a.toNat b.toNat with hsd
  have hs : σ sigmaId = B (s = true) := sigma_val h0 hm E hA hB b.isLt
  have key := (adder_mixed h0 le_rfl (eqns_mul1 I) (eqns_mul2 K) fun k hk => h.sel_rem E F G hs hu hk).1
  have hf : fac u a.toNat q.toNat = q.toNat := by
    have : ∀ v ∈ [uREM, uREMU], v ∈ opsDIV := by decide
    unfold fac; rw [ite_eq_left (this u hu)]
  have hfl : fac u a.toNat q.toNat < 2 ^ 32 := by rw [hf]; exact q.isLt
  have ha := a.isLt
  have hb := b.isLt
  -- the upper digits are 0, so the lower eight decide the low word
  have e1 : num (fun k => if k < 8 then digSum (remN s u a.toNat b.toNat q.toNat) k else 0) 16 % 2 ^ 32 = num (remN s u a.toNat b.toNat q.toNat) 8 % 2 ^ 32 := by
    have r1 := num_mod (s := fun k => if k < 8 then digSum (remN s u a.toNat b.toNat q.toNat) k else 0) (m := 8) (n := 16) (by norm_num)
    have r2 : num (fun k => if k < 8 then digSum (remN s u a.toNat b.toNat q.toNat) k else 0) 8 = num (digSum (remN s u a.toNat b.toNat q.toNat)) 8 :=
      num_congr fun k hk => ite_eq_left hk
    have r3 := num_digSum_mod (remN s u a.toNat b.toNat q.toNat) 8
    rw [r2] at r1
    rw [show (2 : ℕ) ^ 32 = 16 ^ 8 by norm_num, r1, r3]
  intro i hi
  unfold d1
  rw [ev_dim, key i (by omega)]
  apply B_congr
  rw [testBit_of_mod (n := 32) (b := (a - signedQ s q * b).toNat) _ hi]
  rw [e1, Nat.mod_eq_of_lt (BitVec.isLt _)]
  cases s
  · have r := num_remMN ha hb hfl
    rw [hf, Nat.mod_eq_of_lt ha] at r
    have t : (a - signedQ false q * b).toNat = (a.toNat + (2 ^ 32 - q.toNat * b.toNat % 2 ^ 32)) % 2 ^ 32 := by
      simp only [signedQ, Bool.false_eq_true, ↓reduceIte]
      rw [BitVec.toNat_sub, BitVec.toNat_mul, Nat.add_comm]
    have r' : remN false u a.toNat b.toNat q.toNat = remMN u a.toNat b.toNat q.toNat := by funext k; simp [remN]
    rw [t, r']
    norm_num at r ha ⊢; omega
  · have r := num_remPN ha hb hfl
    rw [hf] at r
    have t : a - signedQ true q * b = a + q * b := by
      simp only [signedQ, ↓reduceIte]; ring
    have r' : remN true u a.toNat b.toNat q.toNat = remPN u a.toNat b.toNat q.toNat := by funext k; simp [remN]
    rw [t, r', r, BitVec.toNat_add, BitVec.toNat_mul]; simp

/-! ### the signed quotient -/

/-- the number `q` with the sign `s`: its bits are flipped above the lowest 1 -/
theorem qs_bits {σ : Val} {q : BitVec 32} {s : Bool} (h0 : σ 0 = 1) (F : Eqns σ nodes12) (hQ : Bits σ quo 32 q.toNat)
    (hs : σ sigmaId = B (s = true)) : Bits σ (d1 qsId) 32 (signedQ s q).toNat := by
  have hE : Eqns σ (cat 32 fun i => [⟨qsId i, tAnd [neg (dim sigmaId), quo i] ++ tAnd ([dim sigmaId, quo i] ++ nots quo 0 i) ++
      tAnd [dim sigmaId, neg (quo i)] ++ tAnd ([dim sigmaId, neg (quo i)] ++ nots quo 0 i) (-1), 0⟩]) :=
    F.of_mem fun x hx => by simp only [nodes12, List.mem_append, hx, true_or, or_true]
  intro i hi
  have h1 := hQ i hi
  have h2 : ev σ (dim sigmaId) = B (s = true) := by rw [ev_dim]; exact hs
  have hz := Says.nots h0 hQ 0 i (by omega)
  have low : q.toNat / 2 ^ 0 % 2 ^ i = 0 ↔ ¬∃ j < i, q.getLsbD j = true := by
    rw [pow_zero, Nat.div_one]
    constructor
    · rintro hh ⟨j, hj, hq⟩
      have := Nat.testBit_mod_two_pow q.toNat i j
      rw [hh, Nat.zero_testBit, decide_eq_true hj, Bool.true_and, BitVec.testBit_toNat, hq] at this
      simp at this
    · intro hh
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < i
      · have : ¬q.getLsbD j = true := fun hq => hh ⟨j, hj, hq⟩
        rw [BitVec.testBit_toNat]; simp [this]
      · simp [hj]
  unfold d1; rw [ev_dim]
  refine (Eqns.cat.mp hE i hi _ (List.mem_singleton.mpr rfl)).val ?_
  rw [evS_append, evS_append, evS_append, ((Says.one h1).cons (Says.ev_not h0 h2)).gate h0, (((Says.one h1).cons h2).append hz).gate h0,
    ((Says.one (Says.ev_not h0 h1)).cons h2).gate h0, (((Says.one (Says.ev_not h0 h1)).cons h2).append hz).gate h0]
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
  cases s
  · have e : signedQ false q = q := by simp [signedQ]
    rw [e]
    cases q.getLsbD i <;> simp [B]
  · have e : (signedQ true q).getLsbD i = (q.getLsbD i ^^ (decide (i < 32) && decide (∃ j < i, q.getLsbD j = true))) := by
      simp only [signedQ, ↓reduceIte]; rw [BitVec.getLsbD_neg]
    rw [e]
    by_cases hl : ∃ j < i, q.getLsbD j = true
    · have hl' : ¬q.toNat / 2 ^ 0 % 2 ^ i = 0 := fun h => low.mp h hl
      simp only [hl, hl', hi, decide_true, Bool.true_and, Bool.xor_true, and_false]
      cases q.getLsbD i <;> simp [B]
    · have hl' : q.toNat / 2 ^ 0 % 2 ^ i = 0 := low.mpr hl
      simp only [hl, hl', hi, decide_true, decide_false, Bool.true_and, Bool.xor_false, and_true]
      cases q.getLsbD i <;> simp [B]

/-- DIV and DIVU: the signed quotient, whatever number the quotient register holds -/
theorem quot_bits {σ : Val} {u : ℕ} {a b q : BitVec 32} (h0 : σ 0 = 1) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (hA : Bits σ A 32 a.toNat)
    (hB : Bits σ Bf 32 b.toNat) (hQ : Bits σ quo 32 q.toNat) (hm : Mark σ u) :
    Bits σ (d1 qsId) 32 (signedQ (negQ u a.toNat b.toNat) q).toNat :=
  qs_bits h0 F hQ (sigma_val h0 hm E hA hB b.isLt)

end Chip
