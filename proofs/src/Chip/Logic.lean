/-
Chip.Logic: the logic unit.  For AND, OR and XOR with a register or with a constant, the 32 values of the logic unit are the bits of the
result; for every other operation they are 0.
-/
import Chip.Says

namespace Chip

/-- the result of the logic unit for operation `u` on the registers `a`, `b` and the constant `c`; 0 for all other operations -/
def logicVal (u a b c : ℕ) : ℕ :=
  if u = uAND then a &&& b else if u = uANDI then a &&& c
  else if u = uOR then a ||| b else if u = uORI then a ||| c
  else if u = uXOR then a ^^^ b else if u = uXORI then a ^^^ c
  else 0

theorem logic_mem {i : ℕ} (hi : i < 32) : (⟨logicId i, logicU i, 0⟩ : Node) ∈ nodes12 := by
  unfold nodes12
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)

/-- the logic unit: bit `i` of its output is bit `i` of the result, for all 2^32 values of both operands -/
theorem logic_bit {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes12) {u a b c : ℕ} (hm : Mark σ u)
    (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) (hc : Bits σ imm 32 c) :
    ∀ i, i < 32 → σ (logicId i) = B ((logicVal u a b c).testBit i = true) := by
  intro i hi
  have A1 := ha i hi
  have B1 := hb i hi
  have C1 := hc i hi
  have A0 := Says.ev_not h0 A1
  have B0 := Says.ev_not h0 B1
  have C0 := Says.ev_not h0 C1
  rw [Says.eqns_get E (logic_mem hi)]
  unfold logicU
  simp only [evS_append]
  rw [Says.gate h0 (.cons A1 (.cons B1 (.one (Says.mark_at hm uAND (by decide))))), Says.gate h0 (.cons A1 (.cons C1 (.one (Says.mark_at hm uANDI (by decide))))),
    Says.gate h0 (.one (Says.mark_at hm uOR (by decide))), Says.gate h0 (.cons A0 (.cons B0 (.one (Says.mark_at hm uOR (by decide))))),
    Says.gate h0 (.one (Says.mark_at hm uORI (by decide))), Says.gate h0 (.cons A0 (.cons C0 (.one (Says.mark_at hm uORI (by decide))))),
    Says.gate h0 (.cons A1 (.cons B0 (.one (Says.mark_at hm uXOR (by decide))))), Says.gate h0 (.cons A0 (.cons B1 (.one (Says.mark_at hm uXOR (by decide))))),
    Says.gate h0 (.cons A1 (.cons C0 (.one (Says.mark_at hm uXORI (by decide))))), Says.gate h0 (.cons A0 (.cons C1 (.one (Says.mark_at hm uXORI (by decide)))))]
  unfold logicVal
  split_ifs with h1 h2 h3 h4 h5 h6 <;> [subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; skip] <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
  · cases a.testBit i <;> cases b.testBit i <;> simp [B, uAND, uANDI, uOR, uORI, uXOR, uXORI]
  · cases a.testBit i <;> cases c.testBit i <;> simp [B, uAND, uANDI, uOR, uORI, uXOR, uXORI]
  · cases a.testBit i <;> cases b.testBit i <;> simp [B, uAND, uANDI, uOR, uORI, uXOR, uXORI]
  · cases a.testBit i <;> cases c.testBit i <;> simp [B, uAND, uANDI, uOR, uORI, uXOR, uXORI]
  · cases a.testBit i <;> cases b.testBit i <;> simp [B, uAND, uANDI, uOR, uORI, uXOR, uXORI]
  · cases a.testBit i <;> cases c.testBit i <;> simp [B, uAND, uANDI, uOR, uORI, uXOR, uXORI]
  · simp [B, h1, h2, h3, h4, h5, h6]

/-- the same as a statement about the whole vector -/
theorem logic_bits {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes12) {u a b c : ℕ} (hm : Mark σ u)
    (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) (hc : Bits σ imm 32 c) : Bits σ (d1 logicId) 32 (logicVal u a b c) := by
  intro i hi
  rw [d1, ev_dim]; exact logic_bit h0 E hm ha hb hc i hi

theorem logicVal_lt {u a b c : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) : logicVal u a b c < 2 ^ 32 := by
  unfold logicVal
  split_ifs
  · exact Nat.and_lt_two_pow _ hb
  · exact Nat.and_lt_two_pow _ hc
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.or_lt_two_pow ha hc
  · exact Nat.xor_lt_two_pow ha hb
  · exact Nat.xor_lt_two_pow ha hc
  · norm_num

end Chip
