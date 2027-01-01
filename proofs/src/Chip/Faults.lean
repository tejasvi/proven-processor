/-
Chip.Faults: at every position at most one of the eight fault marks is set, and three forms spell its number.
-/
import Chip.PosIn
import Chip.DigitOps

open scoped BigOperators

namespace Chip

open M (Tok Word)

variable {σ : Val}

/-- the eight fault marks, in the order of their numbers -/
def fid (k : ℕ) : ℕ := [f0Id, f1Id, misldId, misstId, oorldId, oorstId, f6Id, f7Id].getD k 0

/-- if exactly mark `c` is set (`c = 8`: none), the sum of the marks and the number of the fault are right -/
theorem fault_sum {c : ℕ} (hc : c ≤ 8) (hv : ∀ k, k < 8 → σ (fid k) = if k = c then 1 else 0) :
    ev σ anyFault = B (c < 8) ∧ Bits σ causeF 3 (if c < 8 then c else 0) := by
  have v0 : σ f0Id = _ := hv 0 (by norm_num)
  have v1 : σ f1Id = _ := hv 1 (by norm_num)
  have v2 : σ misldId = _ := hv 2 (by norm_num)
  have v3 : σ misstId = _ := hv 3 (by norm_num)
  have v4 : σ oorldId = _ := hv 4 (by norm_num)
  have v5 : σ oorstId = _ := hv 5 (by norm_num)
  have v6 : σ f6Id = _ := hv 6 (by norm_num)
  have v7 : σ f7Id = _ := hv 7 (by norm_num)
  have e : ev σ anyFault = σ f0Id + σ f1Id + σ misldId + σ misstId + σ oorldId + σ oorstId + σ f7Id + σ f6Id := by
    unfold anyFault
    rw [ev_sum_row]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, d1, ev_dim]
    rfl
  have e0 : ev σ (causeF 0) = σ f1Id + σ misstId + σ oorstId + σ f7Id := by
    show ev σ [(f1Id, 1), (misstId, 1), (oorstId, 1), (f7Id, 1)] = _
    simp; ring
  have e1 : ev σ (causeF 1) = σ misldId + σ misstId + σ f6Id + σ f7Id := by
    show ev σ [(misldId, 1), (misstId, 1), (f6Id, 1), (f7Id, 1)] = _
    simp; ring
  have e2 : ev σ (causeF 2) = σ oorldId + σ oorstId + σ f6Id + σ f7Id := by
    show ev σ [(oorldId, 1), (oorstId, 1), (f6Id, 1), (f7Id, 1)] = _
    simp; ring
  rw [v0, v1, v2, v3, v4, v5, v6, v7] at e
  rw [v1, v3, v5, v7] at e0
  rw [v2, v3, v6, v7] at e1
  rw [v4, v5, v6, v7] at e2
  constructor
  · rw [e]; interval_cases c <;> simp [B]
  · intro i hi
    interval_cases i
    · rw [e0]; interval_cases c <;> simp [B, Nat.testBit_eq_decide_div_mod_eq]
    · rw [e1]; interval_cases c <;> simp [B, Nat.testBit_eq_decide_div_mod_eq]
    · rw [e2]; interval_cases c <;> simp [B, Nat.testBit_eq_decide_div_mod_eq]

/-- a load outside of all memories, at an aligned address -/
abbrev OutLoad (u e : ℕ) : Prop := IsLoad u ∧ ¬MisLoad u e ∧ ¬(e < 32768) ∧ ¬(131072 ≤ e ∧ e < 262144) ∧ ¬(32768 ≤ e ∧ e < 34816)
/-- a store outside of the working memory, at an aligned address -/
abbrev OutStore (u e : ℕ) : Prop := IsStore u ∧ ¬MisStore u e ∧ ¬(e < 32768)
/-- a jump to a bad target: `bad` is the decoder's mark for a target that is known before the run, `t` says that a branch is taken -/
abbrev BadJump (u e : ℕ) (bad t : Prop) : Prop :=
  u = uJALR ∧ ¬(e % 4 < 2 ∧ 262144 ≤ e ∧ e < 524288) ∨ u = uJAL ∧ bad ∨ t ∧ bad

/-- fault number `c` occurs, and no other (`c = 8`: none); `q` says that the instruction is an environment call with a number that the processor does not know -/
structure FaultIs (u e : ℕ) (bad t q : Prop) (c : ℕ) : Prop where
  le : c ≤ 8
  c0 : u = uILLEGAL ↔ c = 0
  c1 : u = uEBREAK ↔ c = 1
  c2 : MisLoad u e ↔ c = 2
  c3 : MisStore u e ↔ c = 3
  c4 : OutLoad u e ↔ c = 4
  c5 : OutStore u e ↔ c = 5
  c6 : BadJump u e bad t ↔ c = 6
  c7 : q ↔ c = 7

/-- the marks belong to different operations, or exclude each other -/
theorem one_of_faults (u : ℕ) {P2 P3 P4 P5 P6 P7 : Prop} (f2 : P2 → 23 ≤ u ∧ u ≤ 27) (f3 : P3 → 28 ≤ u ∧ u ≤ 30) (f4 : P4 → (23 ≤ u ∧ u ≤ 27) ∧ ¬P2)
    (f5 : P5 → (28 ≤ u ∧ u ≤ 30) ∧ ¬P3) (f6 : P6 → 31 ≤ u ∧ u ≤ 38) (f7 : P7 → u = 39) :
    ∃ c, c ≤ 8 ∧ (u = 0 ↔ c = 0) ∧ (u = 40 ↔ c = 1) ∧ (P2 ↔ c = 2) ∧ (P3 ↔ c = 3) ∧ (P4 ↔ c = 4) ∧ (P5 ↔ c = 5) ∧ (P6 ↔ c = 6) ∧ (P7 ↔ c = 7) := by
  -- a proposition that fails belongs to no other number
  have no : ∀ {p : Prop} {c k : ℕ}, ¬p → c ≠ k → (p ↔ c = k) := fun h h' => ⟨fun x => absurd x h, fun x => absurd x h'⟩
  have yes : ∀ {p : Prop} {k : ℕ}, p → (p ↔ k = k) := fun h => ⟨fun _ => rfl, fun _ => h⟩
  have nn : ∀ {a b : ℕ}, a ≠ b → (u = a → b ≠ u) := fun h h' hh => h (h'.symm.trans hh.symm)
  by_cases h0 : u = 0
  · exact ⟨0, by norm_num, yes h0, no (by omega) (by norm_num), no (fun h => by have := f2 h; omega) (by norm_num),
      no (fun h => by have := f3 h; omega) (by norm_num), no (fun h => by have := (f4 h).1; omega) (by norm_num),
      no (fun h => by have := (f5 h).1; omega) (by norm_num), no (fun h => by have := f6 h; omega) (by norm_num), no (fun h => by have := f7 h; omega) (by norm_num)⟩
  by_cases h1 : u = 40
  · exact ⟨1, by norm_num, no h0 (by norm_num), yes h1, no (fun h => by have := f2 h; omega) (by norm_num),
      no (fun h => by have := f3 h; omega) (by norm_num), no (fun h => by have := (f4 h).1; omega) (by norm_num),
      no (fun h => by have := (f5 h).1; omega) (by norm_num), no (fun h => by have := f6 h; omega) (by norm_num), no (fun h => by have := f7 h; omega) (by norm_num)⟩
  by_cases h2 : P2
  · have r := f2 h2
    exact ⟨2, by norm_num, no h0 (by norm_num), no h1 (by norm_num), yes h2, no (fun h => by have := f3 h; omega) (by norm_num),
      no (fun h => (f4 h).2 h2) (by norm_num), no (fun h => by have := (f5 h).1; omega) (by norm_num), no (fun h => by have := f6 h; omega) (by norm_num),
      no (fun h => by have := f7 h; omega) (by norm_num)⟩
  by_cases h3 : P3
  · have r := f3 h3
    exact ⟨3, by norm_num, no h0 (by norm_num), no h1 (by norm_num), no h2 (by norm_num), yes h3, no (fun h => by have := (f4 h).1; omega) (by norm_num),
      no (fun h => (f5 h).2 h3) (by norm_num), no (fun h => by have := f6 h; omega) (by norm_num), no (fun h => by have := f7 h; omega) (by norm_num)⟩
  by_cases h4 : P4
  · have r := (f4 h4).1
    exact ⟨4, by norm_num, no h0 (by norm_num), no h1 (by norm_num), no h2 (by norm_num), no h3 (by norm_num), yes h4,
      no (fun h => by have := (f5 h).1; omega) (by norm_num), no (fun h => by have := f6 h; omega) (by norm_num), no (fun h => by have := f7 h; omega) (by norm_num)⟩
  by_cases h5 : P5
  · have r := (f5 h5).1
    exact ⟨5, by norm_num, no h0 (by norm_num), no h1 (by norm_num), no h2 (by norm_num), no h3 (by norm_num), no h4 (by norm_num), yes h5,
      no (fun h => by have := f6 h; omega) (by norm_num), no (fun h => by have := f7 h; omega) (by norm_num)⟩
  by_cases h6 : P6
  · exact ⟨6, by norm_num, no h0 (by norm_num), no h1 (by norm_num), no h2 (by norm_num), no h3 (by norm_num), no h4 (by norm_num), no h5 (by norm_num),
      yes h6, no (fun h => by have := f7 h; have := f6 h6; omega) (by norm_num)⟩
  by_cases h7 : P7
  · exact ⟨7, by norm_num, no h0 (by norm_num), no h1 (by norm_num), no h2 (by norm_num), no h3 (by norm_num), no h4 (by norm_num), no h5 (by norm_num),
      no h6 (by norm_num), yes h7⟩
  · exact ⟨8, by norm_num, no h0 (by norm_num), no h1 (by norm_num), no h2 (by norm_num), no h3 (by norm_num), no h4 (by norm_num), no h5 (by norm_num),
      no h6 (by norm_num), no h7 (by norm_num)⟩

/-- there is at most one fault -/
theorem exists_fault (u e : ℕ) {bad t q : Prop} (ht : t → u ∈ opsBR) (hq : q → u = uECALL) : ∃ c, FaultIs u e bad t q c := by
  have f2 : MisLoad u e → 23 ≤ u ∧ u ≤ 27 := by unfold MisLoad uLH uLHU uLW; omega
  have f3 : MisStore u e → 28 ≤ u ∧ u ≤ 30 := by unfold MisStore uSH uSW; omega
  have f4 : OutLoad u e → (23 ≤ u ∧ u ≤ 27) ∧ ¬MisLoad u e := by
    rintro ⟨h, h', _⟩; refine ⟨?_, h'⟩; clear h' f2 f3; revert h; unfold IsLoad uLB uLH uLW uLBU uLHU; omega
  have f5 : OutStore u e → (28 ≤ u ∧ u ≤ 30) ∧ ¬MisStore u e := by
    rintro ⟨h, h', _⟩; refine ⟨?_, h'⟩; clear h' f2 f3 f4; revert h; unfold IsStore uSB uSH uSW; omega
  have f6 : BadJump u e bad t → 31 ≤ u ∧ u ≤ 38 := by
    clear f2 f3 f4 f5
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · rw [h]; decide
    · rw [h]; decide
    · have := ht h
      clear ht h
      simp only [opsBR, List.mem_cons, List.not_mem_nil, or_false, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU] at this; omega
  obtain ⟨c, h, h0, h1, h2, h3, h4, h5, h6, h7⟩ := one_of_faults u f2 f3 f4 f5 f6 hq
  exact ⟨c, h, h0, h1, h2, h3, h4, h5, h6, h7⟩

namespace PosIn
variable {E : M.Env} {s : M.State} {j : ℕ} (P : PosIn σ E s j)

/-- a branch is taken -/
abbrev Goes (E : M.Env) (s : M.State) : Prop := BranchTaken (oper E s) (opA E s).toNat (opB E s).toNat

/-- an environment call with a number that is neither the one of exit nor the one that prints a character -/
abbrev OddCall (E : M.Env) (s : M.State) : Prop := oper E s = uECALL ∧ (opA E s).toNat ≠ 1 ∧ (opA E s).toNat ≠ 93

include P

theorem goes : σ takenId = B (Goes E s) :=
  taken_regs P.one P.e10 P.e12 P.e14 P.e16 (opA E s).isLt (opB E s).isLt (opC E s).isLt P.hA P.hB P.hC P.mark

omit P in
theorem goes_op (h : Goes E s) : oper E s ∈ opsBR := by
  rcases h with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> rw [h] <;> decide

/-- the eight fault marks at the address `e` -/
theorem fault_marks {e c : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) (hF : FaultIs (oper E s) e (M.badOf (word E s) = true) (Goes E s) (OddCall E s) c) :
    ∀ k, k < 8 → σ (fid k) = if k = c then 1 else 0 := by
  have conv : ∀ {p : Prop} [Decidable p] {k : ℕ}, (p ↔ c = k) → B p = if k = c then 1 else 0 := by
    intro p _ k h
    unfold B
    by_cases hp : p
    · rw [ite_eq_left hp, ite_eq_left (h.mp hp).symm]
    · rw [ite_eq_right hp, ite_eq_right fun hh => hp (h.mpr hh.symm)]
  intro k hk
  interval_cases k
  · rw [← conv hF.c0]; exact f0_val P.one P.e10 P.mark
  · rw [← conv hF.c1]; exact f1_val P.one P.e10 P.mark
  · rw [← conv hF.c2]; exact misld_val P.one P.e14 P.mark he
  · rw [← conv hF.c3]; exact misst_val P.one P.e14 P.mark he
  · rw [← conv hF.c4]; exact oorld_val P.one P.e14 P.e16 P.mark he h32
  · rw [← conv hF.c5]; exact oorst_val P.one P.e14 P.e16 P.mark he h32
  · rw [← conv hF.c6]
    exact f6_val P.one P.e18 P.mark he h32 (bad_word P.one P.e8 P.rom) P.goes fun h => by
      have := goes_op h
      constructor
      · intro hh; rw [hh] at this; revert this; decide
      · intro hh; rw [hh] at this; revert this; decide
  · rw [← conv hF.c7]; exact f7_val P.one P.e10 P.e12 P.mark P.hA (opA E s).isLt

/-- the sum of the marks and the number of the fault -/
theorem fault {e c : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) (hF : FaultIs (oper E s) e (M.badOf (word E s) = true) (Goes E s) (OddCall E s) c) :
    ev σ anyFault = B (c < 8) ∧ Bits σ causeF 3 (if c < 8 then c else 0) := fault_sum hF.le (P.fault_marks he h32 hF)

end PosIn

end Chip
