/-
Chip.Shift: the shifter.  It works in two steps, first by 0, 4, …, 28 places (bits 2 to 4 of the amount), then by 0 to 3 places (bits 0 and 1).
For every operation, every register content and every constant, its 32 output values are the bits of the shifted number.
-/
import Chip.Says

open scoped BigOperators

namespace Chip

/-! ### the shifted numbers -/

/-- the arithmetic right shift of a 32-bit number `a` by `s ≤ 32` places: the upper `s` bits become copies of bit 31 -/
def sra (a s : ℕ) : ℕ := a / 2 ^ s + (if a < 2 ^ 31 then 0 else 2 ^ 32 - 2 ^ (32 - s))

/-- the output of the shifter for operation `u` on the registers `a`, `b` and the constant `c`; 0 for all other operations -/
def shiftVal (u a b c : ℕ) : ℕ :=
  if u = uSLL then a * 2 ^ (b % 32) % 2 ^ 32
  else if u = uSLLI then a * 2 ^ (c % 32) % 2 ^ 32
  else if u = uSRL then a / 2 ^ (b % 32)
  else if u = uSRLI then a / 2 ^ (c % 32)
  else if u = uSRA then sra a (b % 32)
  else if u = uSRAI then sra a (c % 32)
  else if u = uSH1ADD then a * 2 ^ 1 % 2 ^ 32
  else if u = uSH2ADD then a * 2 ^ 2 % 2 ^ 32
  else if u = uSH3ADD then a * 2 ^ 3 % 2 ^ 32
  else 0

theorem Says.testBit_shl (a s i : ℕ) (hi : i < 32) : (a * 2 ^ s % 2 ^ 32).testBit i = (decide (s ≤ i) && a.testBit (i - s)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow]; simp [hi]

theorem Says.testBit_shr (a s i : ℕ) : (a / 2 ^ s).testBit i = a.testBit (i + s) := Nat.testBit_div_two_pow a i

/-- a 32-bit number has bit 31 exactly when it is at least 2^31 -/
theorem Says.testBit_31 {a : ℕ} (ha : a < 2 ^ 32) : a.testBit 31 = decide (2 ^ 31 ≤ a) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; apply decide_eq_decide.mpr; omega

/-- a number below `2 ^ 32` has no bits from bit 32 on -/
theorem Says.testBit_high {a i : ℕ} (ha : a < 2 ^ 32) (hi : 32 ≤ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hi))

/-- bit `i` of the arithmetic shift is bit `i + s`, or bit 31 if that lies above the top -/
theorem testBit_sra {a s i : ℕ} (ha : a < 2 ^ 32) (hs : s ≤ 32) (hi : i < 32) : (sra a s).testBit i = a.testBit (min (i + s) 31) := by
  unfold sra
  by_cases h : a < 2 ^ 31
  · simp only [h, ite_true, Nat.add_zero, Says.testBit_shr]
    by_cases hh : i + s ≤ 31
    · rw [Nat.min_eq_left hh]
    · rw [Nat.min_eq_right (by omega), Says.testBit_high ha (by omega), Says.testBit_31 ha]; simp; omega
  · have e : 2 ^ 32 - 2 ^ (32 - s) = 2 ^ (32 - s) * (2 ^ s - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add]; congr 2; omega
    have hx : a / 2 ^ s < 2 ^ (32 - s) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rw [show 32 - s + s = 32 by omega]; exact ha
    simp only [h, ite_false]
    rw [e, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
    by_cases hh : i < 32 - s
    · rw [ite_eq_left hh, Says.testBit_shr, Nat.min_eq_left (by omega)]
    · rw [ite_eq_right hh, Nat.testBit_two_pow_sub_one, Nat.min_eq_right (by omega), Says.testBit_31 ha]; simp; omega

theorem sra_lt {a s : ℕ} (ha : a < 2 ^ 32) (hs : s ≤ 32) : sra a s < 2 ^ 32 := by
  have hx : a / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; rw [show 32 - s + s = 32 by omega]; exact ha
  have hy : 2 ^ (32 - s) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold sra
  split_ifs <;> omega

/-- the arithmetic shift is the one of the library of bit vectors -/
theorem sra_bitVec {a s : ℕ} (ha : a < 2 ^ 32) (hs : s ≤ 32) : (BitVec.ofNat 32 a).sshiftRight s = BitVec.ofNat 32 (sra a s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, testBit_sra ha hs hi, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ofNat]
  by_cases h : s + i < 32
  · rw [Nat.min_eq_left (by omega)]; simp [h, hi, Nat.add_comm]
  · rw [Nat.min_eq_right (by omega)]; simp [h, hi]

theorem sra_toNat {a s : ℕ} (ha : a < 2 ^ 32) (hs : s ≤ 32) : ((BitVec.ofNat 32 a).sshiftRight s).toNat = sra a s := by
  rw [sra_bitVec ha hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (sra_lt ha hs)]

/-! ### one step of the shifter -/

/-- one step of the shifter for one operation: among `2 ^ k` gates, one for each value `t` of `k` bits of the amount `s`, the one of the
actual value passes its source bit on; `[]` stands for a source bit that is always 0 -/
theorem Says.evS_pick {σ : Val} (h0 : σ 0 = 1) {u s op : ℕ} (hm : Mark σ u) (hop : op < 59) {sb : ℕ → Form} (hs : Bits σ sb 32 s)
    (lo k : ℕ) (hk : lo + k ≤ 32) (us : ℕ → List U) (P : ℕ → Prop) [DecidablePred P]
    (hus : ∀ t, t < 2 ^ k → (∃ f, us t = tAnd ([uf op, f] ++ litsOf (row sb lo k) t) ∧ ev σ f = B (P t)) ∨ (us t = [] ∧ ¬P t)) :
    evS σ (cat (2 ^ k) us) = 2 * B (u = op ∧ P (s / 2 ^ lo % 2 ^ k)) := by
  rw [evS_cat]
  refine Says.sum_pick (2 ^ k) (s / 2 ^ lo % 2 ^ k) (Nat.mod_lt _ (by positivity)) (fun t => u = op ∧ P t) _ fun t ht => ?_
  rcases hus t ht with ⟨f, e, hf⟩ | ⟨e, hf⟩
  · rw [e, Says.gate h0 (.append (.cons (Says.mark_at hm op hop) (.one hf)) (.spell h0 hs lo k t hk ht))]
    push_cast; rw [one_mul]
  · rw [e, evS_nil, B_false fun h => hf h.1.2, mul_zero]

section steps
variable {σ : Val} (h0 : σ 0 = 1) {u a s op i : ℕ} (hm : Mark σ u) (hop : op < 59) {sb : ℕ → Form} (hs : Bits σ sb 32 s) (hi : i < 32)
include h0 hm hop hs hi

theorem evS_shL1U (ha : Bits σ A 32 a) :
    evS σ (shL1U i op sb) = 2 * B (u = op ∧ 4 * (s / 4 % 8) ≤ i ∧ a.testBit (i - 4 * (s / 4 % 8)) = true) := by
  refine Says.evS_pick h0 hm hop hs 2 3 (by norm_num) _ (fun t => 4 * t ≤ i ∧ a.testBit (i - 4 * t) = true) fun t _ => ?_
  by_cases h : 4 * t ≤ i
  · left; exact ⟨A (i - 4 * t), by simp [h], by rw [ha _ (by omega)]; apply B_congr; simp [h]⟩
  · right; exact ⟨by simp [h], fun hh => h hh.1⟩

omit hi in
theorem evS_shR1U (ha : Bits σ A 32 a) :
    evS σ (shR1U i op sb) = 2 * B (u = op ∧ i + 4 * (s / 4 % 8) < 32 ∧ a.testBit (i + 4 * (s / 4 % 8)) = true) := by
  refine Says.evS_pick h0 hm hop hs 2 3 (by norm_num) _ (fun t => i + 4 * t < 32 ∧ a.testBit (i + 4 * t) = true) fun t _ => ?_
  by_cases h : i + 4 * t < 32
  · left; exact ⟨A (i + 4 * t), by simp [h], by rw [ha _ h]; apply B_congr; simp [h]⟩
  · right; exact ⟨by simp [h], fun hh => h hh.1⟩

omit hi in
theorem evS_shA1U (ha : Bits σ A 32 a) :
    evS σ (shA1U i op sb) = 2 * B (u = op ∧ a.testBit (min (i + 4 * (s / 4 % 8)) 31) = true) := by
  refine Says.evS_pick h0 hm hop hs 2 3 (by norm_num) _ (fun t => a.testBit (min (i + 4 * t) 31) = true) fun t _ => ?_
  left
  by_cases h : i + 4 * t < 32
  · exact ⟨A (i + 4 * t), by simp [h], by rw [ha _ h, Nat.min_eq_left (by omega)]⟩
  · exact ⟨A 31, by simp [h], by rw [ha _ (by norm_num), Nat.min_eq_right (by omega)]⟩

variable {y : ℕ → ℕ} {Y : ℕ}

theorem evS_shUpU (hy : Bits σ (d1 y) 32 Y) :
    evS σ (shUpU y i op sb) = 2 * B (u = op ∧ s % 4 ≤ i ∧ Y.testBit (i - s % 4) = true) := by
  have := Says.evS_pick h0 hm hop hs 0 2 (by norm_num) (fun t => bif Nat.ble t i then tAnd ([uf op, dim (y (i - t))] ++ litsOf (row sb 0 2) t) else [])
    (fun t => t ≤ i ∧ Y.testBit (i - t) = true) fun t _ => ?_
  · simpa [shUpU] using this
  · by_cases h : t ≤ i
    · left; exact ⟨dim (y (i - t)), by simp [h], by rw [show dim (y (i - t)) = d1 y (i - t) from rfl, hy _ (by omega)]; apply B_congr; simp [h]⟩
    · right; exact ⟨by simp [h], fun hh => h hh.1⟩

omit hi in
theorem evS_shDownU (hy : Bits σ (d1 y) 32 Y) :
    evS σ (shDownU y false i op sb) = 2 * B (u = op ∧ i + s % 4 < 32 ∧ Y.testBit (i + s % 4) = true) := by
  have := Says.evS_pick h0 hm hop hs 0 2 (by norm_num) (fun t => bif Nat.blt (i + t) 32 then tAnd ([uf op, dim (y (i + t))] ++ litsOf (row sb 0 2) t)
    else bif false then tAnd ([uf op, dim (y 31)] ++ litsOf (row sb 0 2) t) else [])
    (fun t => i + t < 32 ∧ Y.testBit (i + t) = true) fun t _ => ?_
  · simpa [shDownU] using this
  · by_cases h : i + t < 32
    · left; exact ⟨dim (y (i + t)), by simp [h], by rw [show dim (y (i + t)) = d1 y (i + t) from rfl, hy _ h]; apply B_congr; simp [h]⟩
    · right; exact ⟨by simp [h], fun hh => h hh.1⟩

omit hi in
theorem evS_shDownU_fill (hy : Bits σ (d1 y) 32 Y) :
    evS σ (shDownU y true i op sb) = 2 * B (u = op ∧ Y.testBit (min (i + s % 4) 31) = true) := by
  have := Says.evS_pick h0 hm hop hs 0 2 (by norm_num) (fun t => bif Nat.blt (i + t) 32 then tAnd ([uf op, dim (y (i + t))] ++ litsOf (row sb 0 2) t)
    else bif true then tAnd ([uf op, dim (y 31)] ++ litsOf (row sb 0 2) t) else [])
    (fun t => Y.testBit (min (i + t) 31) = true) fun t _ => ?_
  · simpa [shDownU] using this
  · left
    by_cases h : i + t < 32
    · exact ⟨dim (y (i + t)), by simp [h], by rw [show dim (y (i + t)) = d1 y (i + t) from rfl, hy _ h, Nat.min_eq_left (by omega)]⟩
    · exact ⟨dim (y 31), by simp [h], by rw [show dim (y 31) = d1 y 31 from rfl, hy _ (by norm_num), Nat.min_eq_right (by omega)]⟩

end steps

/-! ### the first step: by multiples of four -/

/-- what the first step makes of the operand of a left shift; the three operations that add a shifted register pass it unchanged -/
def shLVal (u a b c : ℕ) : ℕ :=
  if u = uSLL then a * 2 ^ (4 * (b / 4 % 8)) % 2 ^ 32 else if u = uSLLI then a * 2 ^ (4 * (c / 4 % 8)) % 2 ^ 32
  else if u = uSH1ADD ∨ u = uSH2ADD ∨ u = uSH3ADD then a else 0
/-- … of a right shift that fills with zeros -/
def shRVal (u a b c : ℕ) : ℕ :=
  if u = uSRL then a / 2 ^ (4 * (b / 4 % 8)) else if u = uSRLI then a / 2 ^ (4 * (c / 4 % 8)) else 0
/-- … of a right shift that fills with the sign -/
def shAVal (u a b c : ℕ) : ℕ :=
  if u = uSRA then sra a (4 * (b / 4 % 8)) else if u = uSRAI then sra a (4 * (c / 4 % 8)) else 0

theorem shL_mem {i : ℕ} (hi : i < 32) :
    (⟨shLId i, shL1U i uSLL Bf ++ shL1U i uSLLI imm ++ tAnd [zbaF, A i], 0⟩ : Node) ∈ nodes12 := by
  unfold nodes12
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
theorem shR_mem {i : ℕ} (hi : i < 32) : (⟨shRId i, shR1U i uSRL Bf ++ shR1U i uSRLI imm, 0⟩ : Node) ∈ nodes12 := by
  unfold nodes12
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)
theorem shA_mem {i : ℕ} (hi : i < 32) : (⟨shAId i, shA1U i uSRA Bf ++ shA1U i uSRAI imm, 0⟩ : Node) ∈ nodes12 := by
  unfold nodes12
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)

section first
variable {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes12) {u a b c : ℕ} (hm : Mark σ u)
  (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) (hc : Bits σ imm 32 c)
include h0 E hm ha hb hc

theorem shL_bits : Bits σ (d1 shLId) 32 (shLVal u a b c) := by
  intro i hi
  have hz : ev σ zbaF = B (u = uSH1ADD ∨ u = uSH2ADD ∨ u = uSH3ADD) := by
    unfold zbaF; rw [ev_anyOf hm _ (by decide) (by decide)]; apply B_congr; simp
  rw [d1, ev_dim, Says.eqns_get E (shL_mem hi)]
  simp only [evS_append]
  rw [evS_shL1U h0 hm (by decide) hb hi ha, evS_shL1U h0 hm (by decide) hc hi ha, Says.gate h0 (.cons hz (.one (ha i hi)))]
  unfold shLVal
  split_ifs with h1 h2 h3
  · subst h1; rw [Says.testBit_shl _ _ _ hi]; simp [B, ite_div, uSLL, uSLLI, uSH1ADD, uSH2ADD, uSH3ADD]
  · subst h2; rw [Says.testBit_shl _ _ _ hi]; simp [B, ite_div, uSLL, uSLLI, uSH1ADD, uSH2ADD, uSH3ADD]
  · simp [B, ite_div, h1, h2, h3]
  · simp [B, h1, h2, h3]

theorem shR_bits (ha32 : a < 2 ^ 32) : Bits σ (d1 shRId) 32 (shRVal u a b c) := by
  intro i hi
  have key : ∀ q, (i + q < 32 ∧ a.testBit (i + q) = true) ↔ a.testBit (i + q) = true := by
    intro q
    by_cases h : i + q < 32
    · simp [h]
    · simp [h, Says.testBit_high ha32 (by omega : 32 ≤ i + q)]
  rw [d1, ev_dim, Says.eqns_get E (shR_mem hi)]
  simp only [evS_append]
  rw [evS_shR1U h0 hm (by decide) hb ha, evS_shR1U h0 hm (by decide) hc ha]
  simp only [key]
  unfold shRVal
  split_ifs with h1 h2
  · subst h1; rw [Says.testBit_shr]; simp [B, ite_div, uSRL, uSRLI]
  · subst h2; rw [Says.testBit_shr]; simp [B, ite_div, uSRL, uSRLI]
  · simp [B, h1, h2]

theorem shA_bits (ha32 : a < 2 ^ 32) : Bits σ (d1 shAId) 32 (shAVal u a b c) := by
  intro i hi
  rw [d1, ev_dim, Says.eqns_get E (shA_mem hi)]
  simp only [evS_append]
  rw [evS_shA1U h0 hm (by decide) hb ha, evS_shA1U h0 hm (by decide) hc ha]
  unfold shAVal
  split_ifs with h1 h2
  · subst h1; rw [testBit_sra ha32 (by omega) hi]; simp [B, ite_div, uSRA, uSRAI]
  · subst h2; rw [testBit_sra ha32 (by omega) hi]; simp [B, ite_div, uSRA, uSRAI]
  · simp [B, h1, h2]

end first

/-! ### both steps -/

theorem shift_mem {i : ℕ} (hi : i < 32) :
    (⟨shiftId i, shUpU shLId i uSLL Bf ++ shUpU shLId i uSLLI imm ++ shDownU shRId false i uSRL Bf ++
      shDownU shRId false i uSRLI imm ++ shDownU shAId true i uSRA Bf ++ shDownU shAId true i uSRAI imm ++
      catFrom (fun t => bif Nat.ble t i then tAnd [uf (uSH1ADD + t - 1), dim (shLId (i - t))] else []) 1 3, 0⟩ : Node) ∈ nodes14 := by
  unfold nodes14
  simp only [List.mem_append]
  repeat (first | exact Or.inr ((mem_cat 32).2 ⟨i, hi, List.mem_singleton.2 rfl⟩) | apply Or.inl)

/-- two steps to the left are one step by the sum -/
theorem Says.shl_steps (a q i r : ℕ) (hi : i < 32) (hr : r < 4) :
    (r ≤ i ∧ (a * 2 ^ (4 * q) % 2 ^ 32).testBit (i - r) = true) ↔ (a * 2 ^ (4 * q + r) % 2 ^ 32).testBit i = true := by
  rw [Says.testBit_shl _ _ _ (by omega), Says.testBit_shl _ _ _ hi]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by rwa [show i - (4 * q + r) = i - r - 4 * q by omega]⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, by rwa [show i - r - 4 * q = i - (4 * q + r) by omega]⟩

/-- the amount is four times bits 2 to 4 plus bits 0 and 1 -/
theorem Says.amount (s : ℕ) : s % 32 = 4 * (s / 4 % 8) + s % 4 := by omega

/-- two steps to the right are one step by the sum -/
theorem Says.shr_steps {a : ℕ} (ha : a < 2 ^ 32) (q i r : ℕ) :
    (i + r < 32 ∧ (a / 2 ^ (4 * q)).testBit (i + r) = true) ↔ (a / 2 ^ (4 * q + r)).testBit i = true := by
  rw [Says.testBit_shr, Says.testBit_shr, show i + (4 * q + r) = i + r + 4 * q by omega]
  by_cases h : i + r < 32
  · simp [h]
  · simp [h, Says.testBit_high ha (by omega : 32 ≤ i + r + 4 * q)]

/-- the same with copies of the sign -/
theorem Says.sra_steps {a : ℕ} (ha : a < 2 ^ 32) (q i r : ℕ) (hi : i < 32) (hq : 4 * q + r ≤ 32) :
    (sra a (4 * q)).testBit (min (i + r) 31) = (sra a (4 * q + r)).testBit i := by
  rw [testBit_sra ha (by omega) (by omega), testBit_sra ha hq hi]
  congr 1; omega

section both
variable {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes12) (F : Eqns σ nodes14) {u a b c : ℕ} (hm : Mark σ u)
  (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) (hc : Bits σ imm 32 c) (ha32 : a < 2 ^ 32)
include h0 E F hm ha hb hc ha32

/-- the shifter: bit `i` of its output is bit `i` of the shifted number, for all values of the operand and of the amount -/
theorem shift_bit : ∀ i, i < 32 → σ (shiftId i) = B ((shiftVal u a b c).testBit i = true) := by
  intro i hi
  have L := shL_bits h0 E hm ha hb hc
  have R := shR_bits h0 E hm ha hb hc ha32
  have S := shA_bits h0 E hm ha hb hc ha32
  have hz : evS σ (catFrom (fun t => bif Nat.ble t i then tAnd [uf (uSH1ADD + t - 1), dim (shLId (i - t))] else []) 1 3) =
      2 * (B (u = uSH1ADD ∧ 1 ≤ i ∧ (shLVal u a b c).testBit (i - 1) = true) + B (u = uSH2ADD ∧ 2 ≤ i ∧ (shLVal u a b c).testBit (i - 2) = true) +
        B (u = uSH3ADD ∧ 3 ≤ i ∧ (shLVal u a b c).testBit (i - 3) = true)) := by
    have term : ∀ t op, op < 59 → evS σ (bif Nat.ble t i then tAnd [uf op, dim (shLId (i - t))] else []) =
        2 * B (u = op ∧ t ≤ i ∧ (shLVal u a b c).testBit (i - t) = true) := by
      intro t op hop
      by_cases h : t ≤ i
      · have e : Nat.ble t i = true := by simp [h]
        rw [e, Bool.cond_true, Says.gate h0 (.cons (Says.mark_at hm op hop) (.one (show ev σ (dim (shLId (i - t))) = _ from L (i - t) (by omega))))]
        push_cast; rw [one_mul]; congr 1; apply B_congr; simp [h]
      · have e : Nat.ble t i = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
        rw [e, Bool.cond_false, evS_nil, B_false fun hh => h hh.2.1, mul_zero]
    rw [evS_catFrom]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    have t1 := term 1 uSH1ADD (by decide)
    have t2 := term 2 uSH2ADD (by decide)
    have t3 := term 3 uSH3ADD (by decide)
    rw [show uSH1ADD + 1 - 1 = uSH1ADD from rfl, show uSH1ADD + 2 - 1 = uSH2ADD from rfl, show uSH1ADD + 3 - 1 = uSH3ADD from rfl, t1, t2, t3]
    ring
  rw [Says.eqns_get F (shift_mem hi)]
  simp only [evS_append]
  rw [evS_shUpU h0 hm (by decide) hb hi L, evS_shUpU h0 hm (by decide) hc hi L, evS_shDownU h0 hm (by decide) hb R,
    evS_shDownU h0 hm (by decide) hc R, evS_shDownU_fill h0 hm (by decide) hb S, evS_shDownU_fill h0 hm (by decide) hc S, hz]
  unfold shiftVal
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9
  · subst h1; rw [Says.amount b, ← B_congr (Says.shl_steps a (b / 4 % 8) i (b % 4) hi (by omega))]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shLVal]
  · subst h2; rw [Says.amount c, ← B_congr (Says.shl_steps a (c / 4 % 8) i (c % 4) hi (by omega))]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shLVal]
  · subst h3; rw [Says.amount b, ← B_congr (Says.shr_steps ha32 (b / 4 % 8) i (b % 4))]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shRVal]
  · subst h4; rw [Says.amount c, ← B_congr (Says.shr_steps ha32 (c / 4 % 8) i (c % 4))]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shRVal]
  · subst h5; rw [Says.amount b, ← Says.sra_steps ha32 (b / 4 % 8) i (b % 4) hi (by omega)]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shAVal]
  · subst h6; rw [Says.amount c, ← Says.sra_steps ha32 (c / 4 % 8) i (c % 4) hi (by omega)]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shAVal]
  · subst h7; rw [Says.testBit_shl _ _ _ hi]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shLVal]
  · subst h8; rw [Says.testBit_shl _ _ _ hi]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shLVal]
  · subst h9; rw [Says.testBit_shl _ _ _ hi]
    simp [B, ite_div, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI, uSH1ADD, uSH2ADD, uSH3ADD, shLVal]
  · simp [B, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- the same as a statement about the whole vector -/
theorem shift_bits : Bits σ (d1 shiftId) 32 (shiftVal u a b c) := by
  intro i hi
  rw [d1, ev_dim]; exact shift_bit h0 E F hm ha hb hc ha32 i hi

end both

theorem shiftVal_lt {u a b c : ℕ} (ha : a < 2 ^ 32) : shiftVal u a b c < 2 ^ 32 := by
  have hm : ∀ x, x % 2 ^ 32 < 2 ^ 32 := fun x => Nat.mod_lt _ (by norm_num)
  have hd : ∀ s, a / 2 ^ s < 2 ^ 32 := fun s => lt_of_le_of_lt (Nat.div_le_self _ _) ha
  unfold shiftVal
  split_ifs
  · exact hm _
  · exact hm _
  · exact hd _
  · exact hd _
  · exact sra_lt ha (by omega)
  · exact sra_lt ha (by omega)
  · exact hm _
  · exact hm _
  · exact hm _
  · norm_num

end Chip
