import LeanRV32DExecutable.InstsEnd
import Chip.TenAll
open LeanRV32DExecutable LeanRV32DExecutable.Functions

/-- the number under which the machine keeps an official register operation -/
def opOf : rop → ℕ
  | .ADD => Chip.uADD | .SUB => Chip.uSUB | .SLL => Chip.uSLL | .SLT => Chip.uSLT | .SLTU => Chip.uSLTU
  | .XOR => Chip.uXOR | .SRL => Chip.uSRL | .SRA => Chip.uSRA | .OR => Chip.uOR | .AND => Chip.uAND

theorem low5 (b : BitVec 32) : (Sail.BitVec.extractLsb b 4 0 : BitVec 5).toNat = b.toNat % 32 := by
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb'_toNat]

/-- The official instruction reads both registers and writes `Chip.result` of what it has read: the same function as in the theorems about the weights. -/
theorem official_RTYPE (rs2 rs1 rd : regidx) (op : rop) :
    execute_RTYPE rs2 rs1 rd op = (do
      let a ← rX_bits rs1
      let b ← rX_bits rs2
      wX_bits rd (Chip.result (opOf op) a b)
      pure RETIRE_SUCCESS) := by
  cases op
  case ADD => simp [execute_RTYPE, opOf, Chip.result]
  case SUB => simp [execute_RTYPE, opOf, Chip.result, Chip.uADD, Chip.uSUB]
  case AND => simp [execute_RTYPE, opOf, Chip.result, Chip.uADD, Chip.uSUB, Chip.uAND]
  case OR => simp [execute_RTYPE, opOf, Chip.result, Chip.uADD, Chip.uSUB, Chip.uAND, Chip.uOR]
  case XOR => simp [execute_RTYPE, opOf, Chip.result, Chip.uADD, Chip.uSUB, Chip.uAND, Chip.uOR, Chip.uXOR]
  case SLL =>
    have h : ∀ a b : BitVec 32, Sail.shift_bits_left a (Sail.BitVec.extractLsb b 4 0 : BitVec 5) = Chip.result Chip.uSLL a b := by
      intro a b
      show a <<< (Sail.BitVec.extractLsb b 4 0 : BitVec 5) = a <<< (b.toNat % 32)
      rw [← low5 b]; rfl
    simp only [execute_RTYPE, opOf]
    simp only [← h]; rfl
  case SRL =>
    have h : ∀ a b : BitVec 32, Sail.shift_bits_right a (Sail.BitVec.extractLsb b 4 0 : BitVec 5) = Chip.result Chip.uSRL a b := by
      intro a b
      show a >>> (Sail.BitVec.extractLsb b 4 0 : BitVec 5) = a >>> (b.toNat % 32)
      rw [← low5 b]; rfl
    simp only [execute_RTYPE, opOf]
    simp only [← h]; rfl
  case SRA =>
    have h : ∀ a b : BitVec 32, shift_bits_right_arith a (Sail.BitVec.extractLsb b 4 0 : BitVec 5) = Chip.result Chip.uSRA a b := by
      intro a b
      show a.sshiftRight (Sail.BitVec.extractLsb b 4 0 : BitVec 5).toNat = a.sshiftRight (b.toNat % 32)
      rw [← low5 b]
    simp only [execute_RTYPE, opOf]
    simp only [← h]; rfl
  case SLT =>
    have h : ∀ a b : BitVec 32, zero_extend (m := 32) (bool_to_bit (zopz0zI_s a b)) = Chip.result Chip.uSLT a b := by
      intro a b
      show _ = if a.slt b then 1 else 0
      unfold zopz0zI_s BitVec.slt
      by_cases hh : a.toInt < b.toInt <;> simp [hh, bool_to_bit, bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend]
    simp only [execute_RTYPE, opOf]
    simp only [← h]; rfl
  case SLTU =>
    have h : ∀ a b : BitVec 32, zero_extend (m := 32) (bool_to_bit (zopz0zI_u a b)) = Chip.result Chip.uSLTU a b := by
      intro a b
      show _ = if a.ult b then 1 else 0
      unfold zopz0zI_u BitVec.ult
      have e : (Sail.BitVec.toNatInt a <b Sail.BitVec.toNatInt b) = decide (a.toNat < b.toNat) := by
        simp [Sail.BitVec.toNatInt]
      rw [e]
      by_cases hh : a.toNat < b.toNat <;> simp [hh, bool_to_bit, bool_bit_forwards, zero_extend, Sail.BitVec.zeroExtend]
    simp only [execute_RTYPE, opOf]
    simp only [← h]; rfl
#print axioms official_RTYPE
