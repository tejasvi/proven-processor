/-
Chip.Branch: the branch decision and the mark of a bad jump target, stated for the contents of the registers.
-/
import Chip.Loads
import Chip.Compare

namespace Chip

/-- the branch `u` is taken for the register contents `a` and `b` -/
abbrev BranchTaken (u a b : ℕ) : Prop :=
  Taken u (a = b) ((BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = true) (a < b)

/-- an operation that does not compare the two registers is no branch -/
theorem not_taken {u : ℕ} (hu : u ∉ opsSUB) (p q r : Prop) : ¬Taken u p q r := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact hu (by rw [h]; decide)

section
variable {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) (h14 : Eqns σ nodes14) (h16 : Eqns σ nodes16)
  {u a b c : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
  (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ u)
include h0 h10 h12 h14 h16 ha hb hc hA hB hI hm

/-- the branch decision for all contents of the two registers; 0 for every operation that is no branch -/
theorem taken_regs : σ takenId = B (BranchTaken u a b) := by
  by_cases h1 : u ∈ opsSUB
  · obtain ⟨hs, hl, he⟩ := compare_opsSUB h0 h10 h12 h14 ha hb hA hB hI hm h1
    exact taken_val h0 h16 hm he hs hl
  · have m : ∀ x, x % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by norm_num)
    obtain ⟨r, hr, hR⟩ : ∃ r, r < 2 ^ 32 ∧ Bits σ rf 32 r := by
      by_cases a1 : u = uADD
      · subst a1; exact ⟨_, m _, (adder_uADD h0 h10 h12 ha hb hA hB hI hm).1⟩
      by_cases a2 : u ∈ opsADDI
      · exact ⟨_, m _, (adder_opsADDI h0 h10 h12 ha hc hA hB hI hm a2).1⟩
      by_cases a3 : u ∈ opsSUBI
      · exact ⟨_, m _, (adder_opsSUBI h0 h10 h12 ha hc hA hB hI hm a3).1⟩
      · exact ⟨0, by norm_num, (adder_others h0 h10 h12 hA hB hI hm (by
          simp only [List.mem_cons, List.mem_append, not_or]; exact ⟨a1, ⟨a2, h1⟩, a3⟩)).1⟩
    have he := eq_val h0 h14 hr hR
    rw [B_false (not_taken h1 _ _ _)]
    by_cases h2 : u ∈ opsSUBI
    · obtain ⟨hs, hl, _⟩ := compare_opsSUBI h0 h10 h12 h14 ha hc hA hB hI hm h2
      rw [taken_val h0 h16 hm he hs hl, B_false (not_taken h1 _ _ _)]
    · obtain ⟨hs, hl⟩ := compare_others h0 h10 h12 h14 ha hb hc hA hB hI hm (by
        simp only [List.mem_append, not_or]; exact ⟨h1, h2⟩)
      rw [taken_val h0 h16 hm he (q := False) (r := False) (by rw [hs, B_false id]) (by rw [hl, B_false id]), B_false (not_taken h1 _ _ _)]

/-- the mark of a bad jump target.  The decoder marks a jump or branch with a bad target by bit 31 of the constant `c`. -/
theorem f6_regs (h18 : Eqns σ nodes18) {e : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) :
    σ f6Id = B (u = uJALR ∧ ¬(e % 4 < 2 ∧ 262144 ≤ e ∧ e < 524288) ∨ u = uJAL ∧ c.testBit 31 = true ∨
      BranchTaken u a b ∧ c.testBit 31 = true) :=
  f6_val h0 h18 hm he h32 (hI 31 (by norm_num)) (taken_regs h0 h10 h12 h14 h16 ha hb hc hA hB hI hm) fun h =>
    ⟨fun h' => not_taken (by rw [h']; decide) _ _ _ h, fun h' => not_taken (by rw [h']; decide) _ _ _ h⟩

end

end Chip
