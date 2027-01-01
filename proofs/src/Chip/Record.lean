/-
Chip.Record: which token the machine says next.  For each kind of operation and each place in its record, from the marks and numbers of one position.
-/
import Chip.Result

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the kind of an operation -/

/-- the operations whose record is the record of a value -/
def valList : List ℕ := [uADD, uADDI, uSUB, uLUI, uAUIPC, uMISA, uAND, uANDI, uOR, uORI, uXOR, uXORI, uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI,
  uLB, uLH, uLW, uLBU, uLHU, uMUL, uMULH, uMULHSU, uMULHU, uSH1ADD, uSH2ADD, uSH3ADD, uSLT, uSLTI, uSLTU, uSLTIU]

/-- the number of the literal that names the kind of an operation; 0 for an operation without a record of its own -/
def kindOf (u : ℕ) : ℕ :=
  if u ∈ valList then 15 else if u ∈ [uDIV, uDIVU, uREM, uREMU] then 22 else if u ∈ [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU] then 28
  else if u = uJAL then 31 else if u = uJALR then 32 else if u = uSW then 33 else if u ∈ [uSB, uSH] then 36 else if u = uECALL then 37
  else if u = uFENCE then 40 else if u ∈ [uBMAC, uBMSB, uBLD] then 41 else if u = uBSCAN then 44 else if u = uBGET then 49 else if u = uBPRD then 50 else 0

/-- the operations that each of these literals names -/
def kindOps (i : ℕ) : List ℕ :=
  if i = 15 then valList else if i = 22 then [uDIV, uDIVU, uREM, uREMU] else if i = 28 then [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
  else if i = 31 then [uJAL] else if i = 32 then [uJALR] else if i = 33 then [uSW] else if i = 36 then [uSB, uSH] else if i = 37 then [uECALL]
  else if i = 40 then [uFENCE] else if i = 41 then [uBMAC, uBMSB, uBLD] else if i = 44 then [uBSCAN] else if i = 49 then [uBGET] else [uBPRD]

theorem kindOps_ok : ∀ i ∈ kinds, litForms.getD i [] = anyOf (kindOps i) ∧ (kindOps i).Nodup ∧ (∀ v ∈ kindOps i, v < 59) ∧
    ∀ u, u < 59 → (u ∈ kindOps i ↔ i = kindOf u) := by decide +kernel

theorem ev_kind {σ : Val} {u : ℕ} (hM : Mark σ u) (hu : u < 59) : ∀ i ∈ kinds, ev σ (litForms.getD i []) = B (i = kindOf u) := by
  intro i hi
  obtain ⟨e, n, l, m⟩ := kindOps_ok i hi
  rw [e, ev_anyOf hM _ n l]; exact B_congr (m u hu)

/-! ### a position -/

/-- What holds at every position inside a run of the base instructions: during a run the machine writes the next token; `j` tokens of the record were
said; the count of instructions since the last jump is full or not; there is a fault or not; the token itself belongs to no division, prints no byte
and ends no run. -/
structure Spot (σ : Val) (u j : ℕ) (full flt : Bool) : Prop where
  one : σ 0 = 1
  own : σ ownerId = 1
  reads : ExitReads σ
  mark : Mark σ u
  op : u < 59
  j : ∀ m, m < 66 → σ (jtId m) = B (m < j)
  full : σ (cntId 62) = B (full = true)
  flt : ev σ anyFault = B (flt = true)
  next : ev σ digitNext = 0
  tok : ev σ isBYTE = 0 ∧ ev σ isHALT = 0 ∧ ev σ isTCC = 0

variable {σ : Val} {u j : ℕ} {full flt : Bool}

/-- … as what the last part sees, with further facts -/
theorem Spot.sees (h : Spot σ u j full flt) (rd s15 s30 tk far : Option Bool) (h1 : ∀ b, rd = some b → ev σ rdAny = B (b = true))
    (h2 : ∀ b, s15 = some b → σ fits15Id = B (b = true)) (h3 : ∀ b, s30 = some b → σ fits30Id = B (b = true))
    (h4 : ∀ b, tk = some b → σ takenId = B (b = true)) (h5 : ∀ b, far = some b → ev σ (EA 6) = B (b = true)) :
    Sees σ ⟨some (kindOf u), j, full, flt, rd, s15, s30, tk, far⟩ :=
  ⟨h.one, h.j, h.full, h.flt, h.next, fun g hg i hi => by
    simp only [Option.some.injEq] at hg; subst hg; exact ev_kind h.mark h.op i hi, h1, h2, h3, h4, h5, h.tok⟩

theorem no_fact {P : Bool → Prop} : ∀ b, (none : Option Bool) = some b → P b := fun _ h => by simp at h
theorem one_fact {P : Bool → Prop} {c : Bool} (h : P c) : ∀ b, some c = some b → P b := fun b hb => by
  simp only [Option.some.injEq] at hb; rw [← hb]; exact h
theorem zero_bits (σ : Val) : Bits σ (fun j => ([] : List Form).getD j []) 16 0 := by
  intro i _; simp [B]

/-- the count is full: the machine says the target anew -/
theorem Spot.refresh (h : Spot σ u 0 true flt) {w : ℕ} (hw : Bits σ (d1 wId) 16 w) (h16 : w < 65536) : Tells σ ⟨M.fR, w⟩ := by
  have s : Sees σ ⟨none, 0, true, flt, none, none, none, none, none⟩ :=
    ⟨h.one, h.j, h.full, h.flt, h.next, fun g hg => by simp at hg, no_fact, no_fact, no_fact, no_fact, no_fact, h.tok⟩
  have c : ∀ flt, chkPick caseIdx (Seen.K ⟨none, 0, true, flt, none, none, none, none, none⟩) 0 = true := by decide +kernel
  refine s.tells h.own h.reads 0 (c flt) (pay := row (d1 wId) 0 16) rfl ?_
  have := pay_row hw 0 16 (by norm_num)
  rwa [show w / 2 ^ 0 % 2 ^ 16 = w by omega] at this

/-- a record of one token without a payload -/
theorem Spot.plain0 (h : Spot σ u 0 false false) {t : Tok} (rd tk far : Option Bool) (h1 : ∀ b, rd = some b → ev σ rdAny = B (b = true))
    (h4 : ∀ b, tk = some b → σ takenId = B (b = true)) (h5 : ∀ b, far = some b → ev σ (EA 6) = B (b = true)) (k : ℕ)
    (hc : chkPick caseIdx (Seen.K ⟨some (kindOf u), 0, false, false, rd, none, none, tk, far⟩) k = true)
    (hs : (allCases[k]?).map (fun s => (s.fam, s.pay)) = some (t.fam, [])) (h0 : t.pay = 0) : Tells σ t :=
  (h.sees rd none none tk far h1 no_fact no_fact h4 h5).tells h.own h.reads k hc hs (by rw [h0]; exact zero_bits σ)

/-! ### values -/

/-- an operation with a value but without a register to write -/
theorem Spot.noReg (h : Spot σ u 0 false false) (hu : kindOf u = 15) (hr : ev σ rdAny = 0) : Tells σ ⟨M.fNT, 0⟩ := by
  refine h.plain0 (some false) none none (one_fact (by rw [hr]; simp [B])) no_fact no_fact 6 ?_ rfl rfl
  rw [hu]; decide +kernel

/-- the record of a value: one, two or three tokens -/
theorem Spot.value (h : Spot σ u j false false) (hu : kindOf u = 15) (hr : ev σ rdAny = 1) {v : Word} (r : Res σ v.toNat) {t : Tok}
    (ht : (M.valRec v)[j]? = some t) : Tells σ t := by
  have hv := v.isLt
  have rt : ev σ rdAny = B (true = true) := by rw [hr]; simp [B]
  have p0 := pay_row r.val 0 15 (by norm_num)
  have p1 := pay_row r.val 15 15 (by norm_num)
  have p2 := pay_row r.val 30 2 (by norm_num)
  rw [show v.toNat / 2 ^ 0 % 2 ^ 15 = v.toNat % 32768 by omega] at p0
  rw [show v.toNat / 2 ^ 15 % 2 ^ 15 = v.toNat / 32768 % 32768 by omega] at p1
  rw [show v.toNat / 2 ^ 30 % 2 ^ 2 = v.toNat / 1073741824 by omega] at p2
  unfold M.valRec at ht
  by_cases a : (v.setWidth 15).signExtend 32 = v
  · have fa := (fits_iff (by norm_num) (by norm_num) v).mp a
    have e15 : σ fits15Id = B (true = true) := by rw [r.s15, B_true fa]; simp [B]
    rw [ite_eq_left a] at ht
    match j, ht with
    | 0, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      refine (h.sees (some true) (some true) none none none (one_fact rt) (one_fact e15) no_fact no_fact no_fact).tells h.own h.reads 1 ?_
        (pay := row (d1 valId) 0 15) rfl p0
      rw [hu]; decide +kernel
    | j + 1, ht => simp at ht
  · have fa : ¬Fits 14 v.toNat := fun hh => a ((fits_iff (by norm_num) (by norm_num) v).mpr hh)
    have e15 : σ fits15Id = B (false = true) := by rw [r.s15, B_false fa]; simp [B]
    rw [ite_eq_right a] at ht
    by_cases b : (v.setWidth 30).signExtend 32 = v
    · have fb := (fits_iff (by norm_num) (by norm_num) v).mp b
      have e30 : σ fits30Id = B (true = true) := by rw [r.s30, B_true fb]; simp [B]
      rw [ite_eq_left b] at ht
      match j, ht with
      | 0, ht =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
        refine (h.sees (some true) (some false) none none none (one_fact rt) (one_fact e15) no_fact no_fact no_fact).tells h.own h.reads 2 ?_
          (pay := row (d1 valId) 0 15) rfl p0
        rw [hu]; decide +kernel
      | 1, ht =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
        refine (h.sees (some true) none (some true) none none (one_fact rt) no_fact (one_fact e30) no_fact no_fact).tells h.own h.reads 3 ?_
          (pay := row (d1 valId) 15 15) rfl p1
        rw [hu]; decide +kernel
      | j + 2, ht => simp at ht
    · have fb : ¬Fits 29 v.toNat := fun hh => b ((fits_iff (by norm_num) (by norm_num) v).mpr hh)
      have e30 : σ fits30Id = B (false = true) := by rw [r.s30, B_false fb]; simp [B]
      rw [ite_eq_right b] at ht
      match j, ht with
      | 0, ht =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
        refine (h.sees (some true) (some false) none none none (one_fact rt) (one_fact e15) no_fact no_fact no_fact).tells h.own h.reads 2 ?_
          (pay := row (d1 valId) 0 15) rfl p0
        rw [hu]; decide +kernel
      | 1, ht =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
        refine (h.sees (some true) none (some false) none none (one_fact rt) no_fact (one_fact e30) no_fact no_fact).tells h.own h.reads 4 ?_
          (pay := row (d1 valId) 15 15) rfl p1
        rw [hu]; decide +kernel
      | 2, ht =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
        refine (h.sees (some true) none none none none (one_fact rt) no_fact no_fact no_fact no_fact).tells h.own h.reads 5 ?_
          (pay := row (d1 valId) 30 2) rfl p2
        rw [hu]; decide +kernel
      | j + 3, ht => simp at ht

/-! ### jumps, branches, stores, FENCE -/

/-- a payload of 16 bits -/
theorem pay16 {f : ℕ → Form} {m a : ℕ} (h : Bits σ f m a) (hm : 16 ≤ m) (ha : a < 65536) : Bits σ (fun j => (row f 0 16).getD j []) 16 a := by
  have := pay_row h 0 16 (by omega)
  rwa [show a / 2 ^ 0 % 2 ^ 16 = a by omega] at this

/-- a taken branch -/
theorem Spot.taken (h : Spot σ u 0 false false) (hu : kindOf u = 28) (ht : σ takenId = 1) {w : ℕ} (hw : Bits σ (d1 btgtId) 16 w) (h16 : w < 65536) :
    Tells σ ⟨M.fJ, w⟩ := by
  refine (h.sees none none none (some true) none no_fact no_fact no_fact (one_fact (by rw [ht]; simp [B])) no_fact).tells h.own h.reads 15 ?_
    (pay := row (d1 btgtId) 0 16) rfl (pay16 hw le_rfl h16)
  rw [hu]; decide +kernel

/-- a branch that is not taken -/
theorem Spot.notTaken (h : Spot σ u 0 false false) (hu : kindOf u = 28) (ht : σ takenId = 0) : Tells σ ⟨M.fNT, 0⟩ := by
  refine h.plain0 none (some false) none no_fact (one_fact (by rw [ht]; simp [B])) no_fact 16 ?_ rfl rfl
  rw [hu]; decide +kernel

/-- JAL -/
theorem Spot.jal (h : Spot σ uJAL 0 false false) {w : ℕ} (hw : Bits σ jtgt 16 w) (h16 : w < 65536) : Tells σ ⟨M.fJ, w⟩ :=
  (h.sees none none none none none no_fact no_fact no_fact no_fact no_fact).tells h.own h.reads 17 (by decide +kernel)
    (pay := row jtgt 0 16) rfl (pay16 hw le_rfl h16)

/-- JALR to the address `e` in the code memory -/
theorem Spot.jalr (h : Spot σ uJALR 0 false false) {e : ℕ} (he : Bits σ EA 32 e) (h1 : 262144 ≤ e) (h2 : e < 524288) :
    Tells σ ⟨M.fJ, (e - 262144) / 4⟩ := by
  refine (h.sees none none none none none no_fact no_fact no_fact no_fact no_fact).tells h.own h.reads 18 (by decide +kernel)
    (pay := row EA 2 16) rfl ?_
  have := pay_row he 2 16 (by norm_num)
  rwa [show e / 2 ^ 2 % 2 ^ 16 = (e - 262144) / 4 by omega] at this

/-- FENCE does nothing -/
theorem Spot.fence (h : Spot σ uFENCE 0 false false) : Tells σ ⟨M.fNT, 0⟩ :=
  h.plain0 none none none no_fact no_fact no_fact 28 (by decide +kernel) rfl rfl

/-- the environment call that ends the run: the end mark -/
theorem Spot.exit (h : Spot σ uECALL 0 false false) (h1 : σ a7oneId = 0) (h2 : σ a7exitId = 1) : Tells σ ⟨M.fHALT, 0⟩ := by
  have K0 := (h.sees none none none none none no_fact no_fact no_fact no_fact no_fact).knows
  have hK : Knows σ litForms (fun i => if i = 38 then some false else if i = 39 then some true else Seen.K ⟨some (kindOf uECALL), 0, false, false, none, none, none, none, none⟩ i) := by
    intro i b hb
    beta_reduce at hb
    by_cases c1 : i = 38
    · subst c1; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
      show ev σ (dim a7oneId) = _; rw [ev_dim, h1]; simp [B]
    rw [ite_eq_right c1] at hb
    by_cases c2 : i = 39
    · subst c2; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
      show ev σ (dim a7exitId) = _; rw [ev_dim, h2]; simp [B]
    rw [ite_eq_right c2] at hb
    exact K0 i b hb
  exact tells_of h.one h.own h.reads hK 27 (by decide +kernel) (t := ⟨M.fHALT, 0⟩) (pay := []) rfl (zero_bits σ)

/-- a word store: the token carries bit 6 of the address -/
theorem Spot.sw (h : Spot σ uSW 0 false false) {e : ℕ} (he : Bits σ EA 32 e) : Tells σ ⟨if e / 64 % 2 = 0 then M.fST0 else M.fST1, 0⟩ := by
  have b6 : ev σ (EA 6) = B (e / 64 % 2 = 1) := by
    rw [he 6 (by norm_num)]; apply B_congr
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  by_cases hh : e / 64 % 2 = 0
  · rw [ite_eq_left hh]
    exact h.plain0 none none (some false) no_fact no_fact (one_fact (by rw [b6]; simp [B, hh])) 19 (by decide +kernel) rfl rfl
  · rw [ite_eq_right hh]
    exact h.plain0 none none (some true) no_fact no_fact (one_fact (by rw [b6]; simp [B]; omega)) 20 (by decide +kernel) rfl rfl

/-- a byte or halfword store: three pieces of the new word `m`, then a token that carries bit 6 of the address -/
theorem Spot.store (h : Spot σ u j false false) (hu : kindOf u = 36) {e m : ℕ} (he : Bits σ EA 32 e) (hm : Bits σ (d1 mergeId) 32 m) (h32 : m < 2 ^ 32)
    {t : Tok} (ht : ([⟨M.fV, m % 32768⟩, ⟨M.fV, m / 32768 % 32768⟩, ⟨M.fV, m / 1073741824⟩, ⟨if e / 64 % 2 = 0 then M.fSS0 else M.fSS1, 0⟩] : List Tok)[j]? = some t) :
    Tells σ t := by
  have b6 : ev σ (EA 6) = B (e / 64 % 2 = 1) := by
    rw [he 6 (by norm_num)]; apply B_congr
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have p0 := pay_row hm 0 15 (by norm_num)
  have p1 := pay_row hm 15 15 (by norm_num)
  have p2 := pay_row hm 30 2 (by norm_num)
  rw [show m / 2 ^ 0 % 2 ^ 15 = m % 32768 by omega] at p0
  rw [show m / 2 ^ 15 % 2 ^ 15 = m / 32768 % 32768 by omega] at p1
  rw [show m / 2 ^ 30 % 2 ^ 2 = m / 1073741824 by omega] at p2
  have s := h.sees none none none none none no_fact no_fact no_fact no_fact no_fact
  match j, ht with
  | 0, ht =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact s.tells h.own h.reads 21 (by rw [hu]; decide +kernel) (pay := row (d1 mergeId) 0 15) rfl p0
  | 1, ht =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact s.tells h.own h.reads 22 (by rw [hu]; decide +kernel) (pay := row (d1 mergeId) 15 15) rfl p1
  | 2, ht =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact s.tells h.own h.reads 23 (by rw [hu]; decide +kernel) (pay := row (d1 mergeId) 30 2) rfl p2
  | 3, ht =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    by_cases hh : e / 64 % 2 = 0
    · rw [ite_eq_left hh]
      exact (h.sees none none none none (some false) no_fact no_fact no_fact no_fact (one_fact (by rw [b6]; simp [B, hh]))).tells h.own h.reads 24
        (by rw [hu]; decide +kernel) (pay := []) rfl (zero_bits σ)
    · rw [ite_eq_right hh]
      exact (h.sees none none none none (some true) no_fact no_fact no_fact no_fact (one_fact (by rw [b6]; simp [B]; omega))).tells h.own h.reads 25
        (by rw [hu]; decide +kernel) (pay := []) rfl (zero_bits σ)
  | j + 4, ht => simp at ht

/-! ### faults -/

/-- the address of the instruction: the code memory starts at 2^18 -/
theorem pc_bits (h0 : σ 0 = 1) {w : ℕ} (hw : Bits σ (d1 wId) 16 w) (h16 : w < 65536) : Bits σ pcF 32 (262144 + 4 * w) := by
  intro i hi
  unfold pcF
  by_cases h1 : i < 2
  · have b : Nat.blt i 2 = true := by rw [Nat.blt_eq]; exact h1
    rw [b, Bool.cond_true, ev_nil, B_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    interval_cases i <;> omega
  · have b : Nat.blt i 2 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h1
    rw [b, Bool.cond_false]
    by_cases h2 : i < 18
    · have b2 : Nat.blt i 18 = true := by rw [Nat.blt_eq]; exact h2
      rw [b2, Bool.cond_true]
      have := hw (i - 2) (by omega)
      rw [show dim (wId (i - 2)) = d1 wId (i - 2) from rfl, this]
      apply B_congr
      have m : (262144 + 4 * w) % 2 ^ 18 = 2 ^ 2 * w % 2 ^ 18 := by omega
      have := congrArg (fun x => x.testBit i) m
      simp only [Nat.testBit_mod_two_pow, h2, decide_true, Bool.true_and, Nat.testBit_two_pow_mul] at this
      rw [this]; simp; omega
    · have b2 : Nat.blt i 18 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h2
      rw [b2, Bool.cond_false]
      by_cases h3 : i = 18
      · subst h3
        rw [show Nat.beq 18 18 = true from rfl, Bool.cond_true, ev_cst σ h0, B_true]; · norm_num
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega
      · have b3 : Nat.beq i 18 = false := by
          cases hb : Nat.beq i 18
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) h3
        rw [b3, Bool.cond_false, ev_nil, B_false]
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 262144 + 4 * w < 2 ^ 19 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp

/-- the record of a fault: its number, the eight digits of the address of the instruction, the end of the run -/
theorem Spot.fault (h : Spot σ u j false true) (hu : kindOf u ∈ [0, 15, 28, 31, 32, 33, 36, 37]) {c w : ℕ} (hc : Bits σ causeF 3 c) (h8 : c < 8)
    (hw : Bits σ (d1 wId) 16 w) (h16 : w < 65536) {t : Tok} (ht : (M.faultRec c w)[j]? = some t) : Tells σ t := by
  have hj : j < 10 := by
    by_contra hh
    rw [List.getElem?_eq_none (by simp [M.faultRec]; omega)] at ht; simp at ht
  have ck : ∀ g ∈ [0, 15, 28, 31, 32, 33, 36, 37], ∀ j, j < 10 →
      chkPick caseIdx (Seen.K ⟨some g, j, false, true, none, none, none, none, none⟩) (48 + j) = true := by decide +kernel
  have s := h.sees none none none none none no_fact no_fact no_fact no_fact no_fact
  have pb := pc_bits h.one hw h16
  have pc := pay_row hc 0 3 (by norm_num)
  rw [show c / 2 ^ 0 % 2 ^ 3 = c by omega] at pc
  by_cases j0 : j = 0
  · subst j0
    simp only [M.faultRec, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact s.tells h.own h.reads 48 (ck _ hu 0 (by norm_num)) (pay := row causeF 0 3) rfl pc
  · by_cases j9 : j = 9
    · subst j9
      have : t = ⟨M.fHALT, 0⟩ := by
        have e : (M.faultRec c w)[9]? = some ⟨M.fHALT, 0⟩ := rfl
        rw [e] at ht; simpa using ht.symm
      subst this
      exact s.tells h.own h.reads 57 (ck _ hu 9 (by norm_num)) (pay := []) rfl (zero_bits σ)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hk : k < 8 := by omega
      have e : t = ⟨M.fHEX, (262144 + 4 * w) / 16 ^ (7 - k) % 16⟩ := by
        have e : (M.faultRec c w)[k + 1]? = some ⟨M.fHEX, (262144 + 4 * w) / 16 ^ (7 - k) % 16⟩ := by
          unfold M.faultRec; interval_cases k <;> rfl
        rw [e] at ht; simpa using ht.symm
      subst e
      have pk := pay_row pb (4 * (7 - k)) 4 (by omega)
      rw [pow_mul, show (2 : ℕ) ^ 4 = 16 from rfl] at pk
      exact s.tells h.own h.reads (48 + (k + 1)) (ck _ hu (k + 1) hj) (pay := row pcF (4 * (7 - k)) 4) (by interval_cases k <;> rfl) pk

end Chip
