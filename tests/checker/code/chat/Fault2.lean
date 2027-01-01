import ChatCalc
namespace Chip
/-- the tokens that count as the report of a fault are the eight of the family, no others -/
theorem fault_tokens (q : ℕ) : FaultTok q ↔ 478212 ≤ q ∧ q < 478220 := by
  have e : ∀ c, idOf ⟨M.fFLT, c⟩ = 478212 + c := fun c => by unfold idOf tokId; show 248320 + (famBase 7 + c) = _; rw [show famBase 7 = 229892 from by decide]; omega
  constructor
  · rintro ⟨c, h, rfl⟩; rw [e]; omega
  · rintro ⟨a, b⟩; exact ⟨q - 478212, by omega, by rw [e]; omega⟩
theorem go_is_none : ¬FaultTok (idOf ⟨M.fGO, 0⟩) := by rw [fault_tokens]; decide
end Chip
#print axioms Chip.fault_tokens
#print axioms Chip.calculator_serves_riscv
