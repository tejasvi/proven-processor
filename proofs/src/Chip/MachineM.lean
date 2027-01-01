/-
Chip.MachineM: the machine on tokens with multiplication, division and shifted additions.  Every other operation is done as in `step`.

A division writes, before its result, the number of the first quotient digit that is not known to be 0 and then one token for each digit, the highest
first.  These tokens change nothing in the state.
-/
import Chip.Records
import Chip.DivAll

namespace Chip.M

def oMUL := 42
def oMULH := 43
def oMULHSU := 44
def oMULHU := 45
def oDIV := 46
def oDIVU := 47
def oREM := 48
def oREMU := 49
def oSH1ADD := 50
def oSH2ADD := 51
def oSH3ADD := 52

/-- the results of the multiplications and of the shifted additions -/
def mulAlu (op : ℕ) (a b : Word) : Option Word :=
  if op = oMUL then some (a * b)
  else if op = oMULH then some (BitVec.ofInt 32 (a.toInt * b.toInt / 2 ^ 32))
  else if op = oMULHSU then some (BitVec.ofInt 32 (a.toInt * b.toNat / 2 ^ 32))
  else if op = oMULHU then some (BitVec.ofInt 32 (a.toNat * b.toNat / 2 ^ 32))
  else if op = oSH1ADD then some ((a <<< 1) + b)
  else if op = oSH2ADD then some ((a <<< 2) + b)
  else if op = oSH3ADD then some ((a <<< 3) + b)
  else none

/-- the results of the divisions: rounding towards 0; a divisor 0 gives -1 and the remainder `a` -/
def divAlu (op : ℕ) (a b : Word) : Option Word :=
  if op = oDIV then some (if b = 0 then BitVec.ofInt 32 (-1) else BitVec.ofInt 32 (a.toInt.tdiv b.toInt))
  else if op = oDIVU then some (if b = 0 then BitVec.ofInt 32 (-1) else BitVec.ofInt 32 (a.toNat / b.toNat))
  else if op = oREM then some (if b = 0 then a else BitVec.ofInt 32 (a.toInt.tmod b.toInt))
  else if op = oREMU then some (if b = 0 then a else BitVec.ofInt 32 (a.toNat % b.toNat))
  else none

/-- the first digit that a division computes -/
def firstDigit (op : ℕ) (a b : Word) : ℕ := startK op a.toNat b.toNat
/-- digit `k` of the quotient of the sizes, counted from the highest of eight -/
def quotDigit (op : ℕ) (a b : Word) (k : ℕ) : ℕ := digAt (absV op a.toNat) (absV op b.toNat) k

/-- the tokens of a division before its result: the number of the first digit, then for each digit its place and its value -/
def digitRec (op : ℕ) (a b : Word) : List Tok :=
  ⟨fQS, firstDigit op a b⟩ :: (List.range (8 - firstDigit op a b)).map fun i =>
    ⟨fQD, 16 * (firstDigit op a b + i) + quotDigit op a b (firstDigit op a b + i)⟩

/-- finish a division with the value `v` -/
def finishDiv (s : State) (op rd : ℕ) (a b v : Word) : Step :=
  if rd = 0 then ⟨[⟨fNT, 0⟩], some s.next⟩ else ⟨digitRec op a b ++ valRec v, some (s.set rd v).next⟩

/-- One step for the base instructions, multiplication, division and shifted additions. -/
def stepM (E : Env) (s : State) : Option Step :=
  if s.n = 63 then step E s else
  let w := E.rom s.pc
  let op := opOf w
  let a := s.get (rs1Of w)
  let b := s.get (rs2Of w)
  match mulAlu op a b with
  | some v => some (finish s (rdOf w) v)
  | none =>
  match divAlu op a b with
  | some v => some (finishDiv s op (rdOf w) a b v)
  | none => step E s

/-- the operations that `stepM` adds -/
def mulOps : List ℕ := [oMUL, oMULH, oMULHSU, oMULHU, oSH1ADD, oSH2ADD, oSH3ADD]
def divOps : List ℕ := [oDIV, oDIVU, oREM, oREMU]

theorem mulAlu_isSome (op : ℕ) (a b : Word) : (∃ v, mulAlu op a b = some v) ↔ op ∈ mulOps := by
  unfold mulAlu
  simp only [mulOps, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, h⟩
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 <;> tauto
  · intro h
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | exact ⟨_, rfl⟩ | (exfalso; tauto)

theorem divAlu_isSome (op : ℕ) (a b : Word) : (∃ v, divAlu op a b = some v) ↔ op ∈ divOps := by
  unfold divAlu
  simp only [divOps, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨v, h⟩
    split_ifs at h with h1 h2 h3 h4 <;> tauto
  · intro h
    split_ifs with h1 h2 h3 h4 <;> first | exact ⟨_, rfl⟩ | (exfalso; tauto)

/-- the results of a division are those of the specification -/
theorem divAlu_spec {op : ℕ} (h : op ∈ divOps) (a b : Word) : divAlu op a b = some (divSpec op a b) := by
  simp only [divOps, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- `step` leaves these operations out -/
theorem step_none {E : Env} {s : State} (hn : s.n ≠ 63) (h : opOf (E.rom s.pc) ∈ mulOps ∨ opOf (E.rom s.pc) ∈ divOps) : step E s = none := by
  unfold step
  rw [ite_eq_right hn]
  simp only [mulOps, divOps, List.mem_cons, List.not_mem_nil, or_false] at h
  dsimp only
  rcases h with (h | h | h | h | h | h | h) | (h | h | h | h) <;> rw [h] <;> rfl

/-- where `step` is defined, `stepM` does the same -/
theorem stepM_step {E : Env} {s : State} {r : Step} (h : step E s = some r) : stepM E s = some r := by
  unfold stepM
  by_cases hn : s.n = 63
  · rw [ite_eq_left hn]; exact h
  · rw [ite_eq_right hn]
    dsimp only
    cases h1 : mulAlu (opOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc))) with
    | some v => rw [step_none hn (Or.inl ((mulAlu_isSome _ _ _).mp ⟨v, h1⟩))] at h; simp at h
    | none =>
      cases h2 : divAlu (opOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc))) with
      | some v => rw [step_none hn (Or.inr ((divAlu_isSome _ _ _).mp ⟨v, h2⟩))] at h; simp at h
      | none => exact h

/-- what `stepM` does: a base step, or one of the new operations -/
theorem stepM_cases {E : Env} {s : State} {r : Step} (h : stepM E s = some r) : step E s = some r ∨
    (s.n ≠ 63 ∧ opOf (E.rom s.pc) ∈ mulOps ∧ ∃ v, mulAlu (opOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc))) = some v ∧
      r = finish s (rdOf (E.rom s.pc)) v) ∨
    (s.n ≠ 63 ∧ opOf (E.rom s.pc) ∈ divOps ∧ r = finishDiv s (opOf (E.rom s.pc)) (rdOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc)))
      (divSpec (opOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc))))) := by
  unfold stepM at h
  by_cases hn : s.n = 63
  · rw [ite_eq_left hn] at h; exact Or.inl h
  · rw [ite_eq_right hn] at h
    dsimp only at h
    cases h1 : mulAlu (opOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc))) with
    | some v =>
      rw [h1] at h; simp only [Option.some.injEq] at h
      exact Or.inr (Or.inl ⟨hn, (mulAlu_isSome _ _ _).mp ⟨v, h1⟩, v, rfl, h.symm⟩)
    | none =>
      rw [h1] at h; simp only at h
      cases h2 : divAlu (opOf (E.rom s.pc)) (s.get (rs1Of (E.rom s.pc))) (s.get (rs2Of (E.rom s.pc))) with
      | some v =>
        have hd := (divAlu_isSome _ _ _).mp ⟨v, h2⟩
        rw [divAlu_spec hd] at h2
        rw [divAlu_spec hd] at h; simp only [Option.some.injEq] at h
        exact Or.inr (Or.inr ⟨hn, hd, h.symm⟩)
      | none => rw [h2] at h; exact Or.inl h

/-! ### the tokens of a division, one by one -/

theorem firstDigit_le (op : ℕ) (a b : Word) : firstDigit op a b ≤ 8 := startK_le _ _ _
theorem quotDigit_lt (op : ℕ) (a b : Word) (k : ℕ) : quotDigit op a b k < 16 := digAt_lt _ _ _

theorem digitRec_length (op : ℕ) (a b : Word) : (digitRec op a b).length = 9 - firstDigit op a b := by
  have := firstDigit_le op a b
  simp [digitRec]; omega

/-- token `j` of the record of a division: the start digit, a digit, or a token of the result -/
theorem div_tok (op : ℕ) (a b v : Word) (j : ℕ) : (digitRec op a b ++ valRec v)[j]? =
    if j = 0 then some ⟨fQS, firstDigit op a b⟩
    else if j ≤ 8 - firstDigit op a b then some ⟨fQD, 16 * (firstDigit op a b + (j - 1)) + quotDigit op a b (firstDigit op a b + (j - 1))⟩
    else (valRec v)[j - (9 - firstDigit op a b)]? := by
  have hk := firstDigit_le op a b
  have hl := digitRec_length op a b
  by_cases h0 : j = 0
  · subst h0; rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right h0]
    by_cases h1 : j ≤ 8 - firstDigit op a b
    · rw [ite_eq_left h1, List.getElem?_append_left (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      unfold digitRec
      rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega)]
      simp
    · rw [ite_eq_right h1, List.getElem?_append_right (by omega), hl]

/-- the tokens of the digits exist -/
theorem digitRec_known (op : ℕ) (a b : Word) : ∀ t ∈ digitRec op a b, Known t := by
  have hk := firstDigit_le op a b
  intro t ht
  unfold digitRec at ht
  simp only [List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | ⟨i, hi, rfl⟩
  · exact known_of (k := 16) (by decide) rfl (by omega)
  · have := quotDigit_lt op a b (firstDigit op a b + i)
    exact known_of (k := 128) (by decide) rfl (by omega)

/-- every token of a step exists -/
theorem stepM_known {E : Env} {s : State} {r : Step} (hr : stepM E s = some r) : ∀ t ∈ r.toks, Known t := by
  have nt : ∀ t ∈ [(⟨fNT, 0⟩ : Tok)], Known t := fun t ht => by rw [List.mem_singleton.mp ht]; decide
  rcases stepM_cases hr with h | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact step_known h
  · unfold finish; split_ifs
    · exact nt
    · exact valRec_known v
  · unfold finishDiv; split_ifs
    · exact nt
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact digitRec_known _ _ _ t h
      · exact valRec_known _ t h

end Chip.M
