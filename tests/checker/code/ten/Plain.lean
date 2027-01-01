import Step32
import Chip.TenAll
def aluOf : Step32.Alu → Option ℕ
  | .add => some Chip.uADD | .sub => some Chip.uSUB | .sll => some Chip.uSLL | .slt => some Chip.uSLT | .sltu => some Chip.uSLTU
  | .xor => some Chip.uXOR | .srl => some Chip.uSRL | .sra => some Chip.uSRA | .or => some Chip.uOR | .and => some Chip.uAND | _ => none
/-- the plain semantics of proofs/src/Step32.lean gives the same results -/
theorem plain (o : Step32.Alu) (u : ℕ) (h : aluOf o = some u) (a b : BitVec 32) : Step32.alu o a b = Chip.result u a b := by
  cases o <;> simp only [aluOf, Option.some.injEq, reduceCtorEq] at h <;> subst h
  case slt =>
    show (if a.toInt < b.toInt then 1 else 0) = if a.slt b then 1 else 0
    simp [BitVec.slt]
  case sltu =>
    show (if a.toNat < b.toNat then 1 else 0) = if a.ult b then 1 else 0
    simp [BitVec.ult]
  all_goals rfl
#print axioms plain
