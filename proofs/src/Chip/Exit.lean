/-
Chip.Exit: the last feed-forward part, which says the next token.  A list of cases names the family of the next token and the bits of its payload;
the units write them into 21 code columns, a set bit as 2^-20 and a clear bit as -2^-20.
-/
import Chip.Says

open scoped BigOperators

namespace Chip

/-! ### the numbers of the families of tokens -/

def famV := 0
def famF0 := 1
def famF1 := 2
def famF2 := 3
def famJ := 4
def famR := 5
def famBYTE := 6
def famFLT := 7
def famHEX := 8
def famQS := 9
def famQD := 10
def famBD := 11
def famNT := 12
def famST0 := 13
def famST1 := 14
def famSS0 := 15
def famSS1 := 16
def famHALT := 17
def famGO := 18
def famSC := 19
/-- the family of the text tokens that repeat a printed byte -/
def famQ := 20

/-! ### the literals of the cases -/

/-- the place in the record is `v` -/
def atJ (v : ℕ) : Form := (bif Nat.beq v 0 then cst 1 else dim (jtId (v - 1))) ++ smul (-1) (dim (jtId v))
/-- `v` tokens since the last quotient digit -/
def atV (v : ℕ) : Form := (bif Nat.beq v 0 then cst 1 else dim (vtId (v - 1))) ++ smul (-1) (dim (vtId v))
/-- 63 instructions since the last jump: the target must be said anew -/
def atMax : Form := dim (cntId 62)
/-- some fault mark is set -/
def anyFault : Form := sum (row (d1 fun k => [f0Id, f1Id, misldId, misstId, oorldId, oorstId, f7Id, f6Id].getD k 0) 0 8)
/-- bit `b` of the number of the fault -/
def causeF (b : ℕ) : Form :=
  cat 8 fun k => bif Nat.beq (k / 2 ^ b % 2) 1 then dim ([f0Id, f1Id, misldId, misstId, oorldId, oorstId, f6Id, f7Id].getD k 0) else []
/-- the operation writes a value into a register, by the value record -/
def valOps : Form :=
  addish ++ uf uLUI ++ uf uAUIPC ++ uf uMISA ++ logicops ++ shiftops ++ loadsF ++ uf uMUL ++ mulhs ++ zbaF ++ sltish ++ sltuish
/-- the register to write is not register 0 -/
def rdAny : Form := sum (row (d1 rdId) 1 31)
/-- the next token is a quotient digit -/
def digitNext : Form := sum (row kk 0 8)
/-- bit `b` of the number of the next quotient digit -/
def digitNo (b : ℕ) : Form := cat 8 fun k => bif Nat.beq (k / 2 ^ b % 2) 1 then kk k else []
/-- bit `b` of the next quotient digit: the number of multiples `m` of the divisor that fit, from the 15 signs of the comparison -/
def digitF (b : ℕ) : Form :=
  catFrom (fun m => bif Nat.beq (m / 2 ^ b % 2) ((m - 1) / 2 ^ b % 2) then []
    else smul (bif Nat.beq (m / 2 ^ b % 2) 1 then 1 else -1) (neg (dim (negId m)))) 1 15
/-- a byte or a halfword is stored -/
def storeBH : Form := anyOf [uSB, uSH]
/-- the bits of the address of the instruction -/
def pcF (i : ℕ) : Form := bif Nat.blt i 2 then [] else bif Nat.blt i 18 then dim (wId (i - 2)) else bif Nat.beq i 18 then cst 1 else []
/-- the token is none of the three after which a text token or the start of a run follows -/
def plain : Form := cst 1 ++ smul (-1) isBYTE ++ smul (-1) isHALT ++ smul (-1) isTCC

/-- a case: the literals under which it holds, the family of the next token, and the bits of its payload, lowest first (`[]`: always 0) -/
structure Case where
  lits : List Form
  fam : ℕ
  pay : List Form := []

/-- the cases that hold while a record is written -/
def cases0 : List Case :=
  let ok := neg anyFault
  -- the first token of a record
  let nr := [atJ 0, neg atMax, ok]
  -- the value record behind the digits of a division
  let dv := [divc, neg digitNext, neg (atJ 0)]
  let fits15 := dim fits15Id
  let fits30 := dim fits30Id
  let v0 := row (d1 valId) 0 15
  let v1 := row (d1 valId) 15 15
  let v2 := row (d1 valId) 30 2
  let far := EA 6
  let digitOps (start : List Form) : List Case :=
    [⟨start ++ [bnrow, dim ltnId], famBD, row (d1 bdDigId) 0 4 ++ row (d1 bdCarId) 0 4⟩,
     ⟨start ++ [bnrow, dim eqnId, rdAny], famF0, row pBD 4 4⟩, ⟨start ++ [bnrow, dim eqnId, neg rdAny], famNT, []⟩]
  let more := neg (dim (jtId 62))
  let scanOps (start : List Form) : List Case :=
    ⟨start ++ [uf uBSCAN, dim isdigId, more], famSC, []⟩ ::
    ⟨start ++ [uf uBSCAN, rdAny, neg (dim isdigId)], famF0, row (d1 jbinId) 0 7⟩ :: ⟨start ++ [uf uBSCAN, neg rdAny, neg (dim isdigId)], famNT, []⟩ ::
    ⟨start ++ [uf uBSCAN, rdAny, dim isdigId, neg more], famF0, row (d1 jbinId) 0 7⟩ ::
    ⟨start ++ [uf uBSCAN, neg rdAny, dim isdigId, neg more], famNT, []⟩ :: []
  [⟨[atJ 0, atMax], famR, row (d1 wId) 0 16⟩,
   ⟨nr ++ [valOps, rdAny, fits15], famF0, v0⟩, ⟨nr ++ [valOps, rdAny, neg fits15], famV, v0⟩,
   ⟨[atJ 1, ok, valOps, rdAny, fits30], famF1, v1⟩, ⟨[atJ 1, ok, valOps, rdAny, neg fits30], famV, v1⟩,
   ⟨[atJ 2, ok, valOps, rdAny], famF2, v2⟩, ⟨nr ++ [valOps, neg rdAny], famNT, []⟩,
   ⟨nr ++ [divc, rdAny], famQS, row (d1 k0bId) 0 4⟩, ⟨nr ++ [divc, neg rdAny], famNT, []⟩,
   ⟨[divc, digitNext], famQD, row digitF 0 4 ++ row digitNo 0 3⟩,
   ⟨dv ++ [atV 0, fits15], famF0, v0⟩, ⟨dv ++ [atV 0, neg fits15], famV, v0⟩,
   ⟨dv ++ [atV 1, fits30], famF1, v1⟩, ⟨dv ++ [atV 1, neg fits30], famV, v1⟩, ⟨dv ++ [atV 2], famF2, v2⟩,
   ⟨nr ++ [branches, dim takenId], famJ, row (d1 btgtId) 0 16⟩, ⟨nr ++ [branches, neg (dim takenId)], famNT, []⟩,
   ⟨nr ++ [uf uJAL], famJ, row jtgt 0 16⟩, ⟨nr ++ [uf uJALR], famJ, row EA 2 16⟩,
   ⟨nr ++ [uf uSW, neg far], famST0, []⟩, ⟨nr ++ [uf uSW, far], famST1, []⟩,
   ⟨nr ++ [storeBH], famV, row (d1 mergeId) 0 15⟩, ⟨[atJ 1, ok, storeBH], famV, row (d1 mergeId) 15 15⟩,
   ⟨[atJ 2, ok, storeBH], famV, row (d1 mergeId) 30 2⟩,
   ⟨[atJ 3, ok, storeBH, neg far], famSS0, []⟩, ⟨[atJ 3, ok, storeBH, far], famSS1, []⟩,
   ⟨nr ++ [uf uECALL, dim a7oneId], famBYTE, row Bf 0 9⟩, ⟨nr ++ [uf uECALL, dim a7exitId], famHALT, []⟩,
   ⟨nr ++ [uf uFENCE], famNT, []⟩] ++
  digitOps [atJ 0, neg atMax] ++ digitOps [neg (atJ 0)] ++ scanOps [atJ 0, neg atMax] ++ scanOps [neg (atJ 0)] ++
  [⟨nr ++ [uf uBGET, rdAny], famF0, row (d1 ddigId) 0 4⟩, ⟨nr ++ [uf uBGET, neg rdAny], famNT, []⟩,
   ⟨nr ++ [uf uBPRD], famBYTE, row (d1 ddigId) 0 4 ++ [cst 1, cst 1]⟩,
   ⟨[atJ 0, neg atMax, anyFault], famFLT, row causeF 0 3⟩] ++
  cat 8 (fun k => [⟨[atJ (k + 1), anyFault], famHEX, row pcF (4 * (7 - k)) 4⟩]) ++
  [⟨[atJ 9, anyFault], famHALT, []⟩]

/-- all cases: those of a record, the text token behind a printed byte, the end of the line behind the halt, and the start of a run -/
def allCases : List Case :=
  (cases0.map fun s => ⟨s.lits ++ [plain], s.fam, s.pay⟩) ++
  [⟨[isBYTE], famQ, row pBYTE 0 9⟩, ⟨[isHALT], famQ, [[], cst 1, [], cst 1]⟩, ⟨[isTCC], famGO, []⟩]

/-! ### the units -/

/-- the form that a case puts into code bit `i`: bits 0 to 4 hold the family, bits 5 to 20 the payload; `[]` for a bit that is always 0 -/
def Case.bit (s : Case) (i : ℕ) : Form :=
  bif Nat.blt i 5 then (bif Nat.beq (s.fam / 2 ^ i % 2) 1 then cst 1 else []) else s.pay.getD (i - 5) []

/-- the units of one case for one code bit, in units of 2^-21; a bit of the family needs no literal of its own -/
def caseU (s : Case) (i : ℕ) : List U :=
  match s.bit i with
  | [] => []
  | b => bif Nat.blt i 5 then tAnd (s.lits ++ [dim ownerId]) 2 else tAnd (s.lits ++ [b, dim ownerId]) 2

/-- the units of code bit `i`, in units of 2^-21 -/
def exitU (i : ℕ) : List U := tAnd [dim ownerId] (-1) ++ allCases.foldr (fun s acc => caseU s i ++ acc) []

/-- what the last part adds to the marker that lets the model's own text through, in units of 2^-41 -/
def exitTauU : List U := [⟨2 ^ 41, muF, cst 1⟩] ++ tAnd [dim ownerId, isText] (-1)

/-! ### what they compute -/

/-- every number that a case reads is an integer that is at most 1: then a case whose literals are not all 1 adds nothing -/
def Case.Lits (σ : Val) (s : Case) : Prop := (∀ f ∈ s.lits, Lit (ev σ f)) ∧ ∀ i, i < 16 → Lit (ev σ (s.pay.getD i []))

/-- bit `i` of the code of a token: five bits of its family, then sixteen of its payload -/
def codeBit (fam p i : ℕ) : Bool := if i < 5 then fam.testBit i else p.testBit (i - 5)

theorem Case.ev_bit {σ : Val} (h0 : σ 0 = 1) (s : Case) (i : ℕ) (hi : i < 5) : ev σ (s.bit i) = B (s.fam.testBit i = true) := by
  have b : Nat.blt i 5 = true := by rw [Nat.blt_eq]; exact hi
  have t : s.fam.testBit i = true ↔ s.fam / 2 ^ i % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  unfold Case.bit
  rw [b, Bool.cond_true]
  cases h : Nat.beq (s.fam / 2 ^ i % 2) 1
  · rw [Bool.cond_false, ev_nil, B_false]; intro hh; rw [t] at hh; rw [hh] at h; simp at h
  · rw [Bool.cond_true, ev_cst σ h0, B_true (t.mpr (Nat.eq_of_beq_eq_true h))]; norm_num

/-- the units of one case for one code bit -/
theorem evS_caseU {σ : Val} (h0 : σ 0 = 1) (ho : Lit (σ ownerId)) {s : Case} (hs : s.Lits σ) (i : ℕ) (hi : i < 21) :
    evS σ (caseU s i) = 4 * B (σ ownerId = 1 ∧ All σ s.lits ∧ ev σ (s.bit i) = 1) := by
  unfold caseU
  cases hb : s.bit i with
  | nil => rw [B_false (by simp)]; simp
  | cons p f =>
    simp only
    have own : ev σ (dim ownerId) = σ ownerId := ev_dim σ _
    by_cases h5 : i < 5
    · have b : Nat.blt i 5 = true := by rw [Nat.blt_eq]; exact h5
      have e1 : ev σ (p :: f) = 1 := by
        rw [← hb, Case.ev_bit h0 s i h5, B_eq_one]
        by_contra hh
        have := Case.ev_bit h0 s i h5
        unfold Case.bit at hb
        rw [b, Bool.cond_true] at hb
        cases h : Nat.beq (s.fam / 2 ^ i % 2) 1
        · rw [h] at hb; simp at hb
        · apply hh; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; exact Nat.eq_of_beq_eq_true h
      rw [b, Bool.cond_true, evS_tAnd σ h0 _ _ _ (by
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hs.1 l hl
        · rw [List.mem_singleton.mp hl, own]; exact ho), ev_cst σ h0]
      have : B (All σ (s.lits ++ [dim ownerId])) = B (σ ownerId = 1 ∧ All σ s.lits ∧ ev σ (p :: f) = 1) := B_congr (by
        rw [all_append, all_cons, own]; simp only [all_nil, and_true, e1]; tauto)
      rw [this]; push_cast; ring
    · have b : Nat.blt i 5 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h5
      have hl : Lit (ev σ (p :: f)) := by
        have := hs.2 (i - 5) (by omega)
        unfold Case.bit at hb
        rw [b, Bool.cond_false] at hb
        rwa [hb] at this
      rw [b, Bool.cond_false, evS_tAnd σ h0 _ _ _ (by
        intro l hl'
        rcases List.mem_append.mp hl' with hl' | hl'
        · exact hs.1 l hl'
        · rcases List.mem_cons.mp hl' with rfl | hl'
          · exact hl
          · rw [List.mem_singleton.mp hl', own]; exact ho), ev_cst σ h0]
      have : B (All σ (s.lits ++ [p :: f, dim ownerId])) = B (σ ownerId = 1 ∧ All σ s.lits ∧ ev σ (p :: f) = 1) := B_congr (by
        rw [all_append, all_cons, all_cons, own]; simp only [all_nil, and_true]; tauto)
      rw [this]; push_cast; ring

/-- cases that do not hold add nothing -/
theorem evS_idleCases {σ : Val} (h0 : σ 0 = 1) (ho : Lit (σ ownerId)) (i : ℕ) (hi : i < 21) (L : List Case) (hL : ∀ s ∈ L, s.Lits σ)
    (hn : ∀ s ∈ L, ¬All σ s.lits) : evS σ (L.foldr (fun s acc => caseU s i ++ acc) []) = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.foldr_cons, evS_append, ih (fun t ht => hL t (List.mem_cons_of_mem _ ht)) fun t ht => hn t (List.mem_cons_of_mem _ ht),
      evS_caseU h0 ho (hL s List.mem_cons_self) i hi, B_false fun h => hn s List.mem_cons_self h.2.1]
    ring

theorem evS_cases_append {σ : Val} (i : ℕ) (L M : List Case) : evS σ ((L ++ M).foldr (fun s acc => caseU s i ++ acc) []) =
    evS σ (L.foldr (fun s acc => caseU s i ++ acc) []) + evS σ (M.foldr (fun s acc => caseU s i ++ acc) []) := by
  induction L with
  | nil => simp
  | cons y L ih => simp only [List.cons_append, List.foldr_cons, evS_append, ih]; ring

/-- During a run, when case number `k` holds and no other does, the code columns hold the code of the next token: the family of that case and
the payload `p` that its forms spell, a set bit as 2^-20 and a clear bit as -2^-20. -/
theorem exit_code {σ : Val} (h0 : σ 0 = 1) (ho : σ ownerId = 1) (hL : ∀ s ∈ allCases, s.Lits σ) {k : ℕ} {s : Case} (hk : allCases[k]? = some s)
    (h1 : All σ s.lits) (h2 : ∀ j t, allCases[j]? = some t → j ≠ k → ¬All σ t.lits) {p : ℕ} (hp : Bits σ (fun j => s.pay.getD j []) 16 p) :
    ∀ i, i < 21 → evS σ (exitU i) / 2 ^ 21 = (2 * B (codeBit s.fam p i = true) - 1) / 2 ^ 20 := by
  intro i hi
  have ho' : Lit (σ ownerId) := by rw [ho]; exact Lit.one
  have hlen : k < allCases.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
  have hk' : allCases[k] = s := by rw [List.getElem?_eq_getElem hlen] at hk; exact Option.some.inj hk
  have split : allCases = allCases.take k ++ s :: allCases.drop (k + 1) := by
    rw [← hk', List.getElem_cons_drop hlen, List.take_append_drop]
  have i1 := evS_idleCases h0 ho' i hi (allCases.take k) (fun t ht => hL t (List.mem_of_mem_take ht)) (by
    intro t ht
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem ht
    rw [List.length_take] at hj
    rw [List.getElem_take] at e
    exact h2 j t (by rw [List.getElem?_eq_getElem (by omega), e]) (by omega))
  have i2 := evS_idleCases h0 ho' i hi (allCases.drop (k + 1)) (fun t ht => hL t (List.mem_of_mem_drop ht)) (by
    intro t ht
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem ht
    rw [List.length_drop] at hj
    rw [List.getElem_drop] at e
    exact h2 (k + 1 + j) t (by rw [List.getElem?_eq_getElem (by omega), e]) (by omega))
  have hs := hL s (by rw [← hk']; exact List.getElem_mem hlen)
  have bitv : ev σ (s.bit i) = B (codeBit s.fam p i = true) := by
    by_cases h5 : i < 5
    · rw [Case.ev_bit h0 s i h5]; apply B_congr; simp [codeBit, h5]
    · have b : Nat.blt i 5 = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h5
      unfold Case.bit
      rw [b, Bool.cond_false, hp (i - 5) (by omega)]; apply B_congr; simp [codeBit, h5]
  unfold exitU
  conv_lhs => rw [split]
  rw [evS_append, evS_cases_append, List.foldr_cons, evS_append, i1, i2, evS_caseU h0 ho' hs i hi, bitv,
    Says.gate h0 (.one (show ev σ (dim ownerId) = B True by rw [ev_dim, ho, B_true trivial]))]
  have : B (σ ownerId = 1 ∧ All σ s.lits ∧ B (codeBit s.fam p i = true) = 1) = B (codeBit s.fam p i = true) := B_congr (by
    rw [B_eq_one]; simp [ho, h1])
  rw [this, B_true trivial]; push_cast; ring

/-- outside of a run the machine writes no code -/
theorem exit_off {σ : Val} (h0 : σ 0 = 1) (ho : σ ownerId = 0) (hL : ∀ s ∈ allCases, s.Lits σ) : ∀ i, i < 21 → evS σ (exitU i) = 0 := by
  intro i hi
  have ho' : Lit (σ ownerId) := by rw [ho]; exact Lit.zero
  have : ∀ L : List Case, (∀ s ∈ L, s.Lits σ) → evS σ (L.foldr (fun s acc => caseU s i ++ acc) []) = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons s L ih =>
      intro h
      rw [List.foldr_cons, evS_append, ih fun t ht => h t (List.mem_cons_of_mem _ ht), evS_caseU h0 ho' (h s List.mem_cons_self) i hi, B_false]
      · ring
      · rw [ho]; simp
  unfold exitU
  rw [evS_append, this _ hL, Says.gate h0 (.one (show ev σ (dim ownerId) = B False by rw [ev_dim, ho, B_false id])), B_false id]
  ring

/-- the marker after the last part: 0 for a machine token, and for a text token during a run -/
theorem exit_tau {σ : Val} (h0 : σ 0 = 1) {o t : Prop} [Decidable o] [Decidable t] (ho : σ ownerId = B o) (ht : ev σ isText = B t) :
    evS σ exitTauU / 2 ^ 41 = ev σ muF - B (o ∧ t) / 2 ^ 40 := by
  unfold exitTauU
  rw [evS_append, Says.gate h0 (.cons (show ev σ (dim ownerId) = B o by rw [ev_dim, ho]) (.one ht))]
  simp only [evS_cons, evS_nil, evU, ev_cst σ h0]
  push_cast; norm_num; ring

/-! ### which numbers must be at most 1 -/

/-- the single values that the cases read, each of which must be 0 or 1: marks of the token, its payload, places, the word index, the bits of the
instruction word and of the second register, results of the units, digits -/
def exitBit (v : ℕ) : Bool :=
  Nat.beq v 7 || Nat.beq v 18 || Nat.beq v 157 || (Nat.ble 100 v && Nat.ble v 108) || (Nat.ble 120 v && Nat.ble v 123) || Nat.beq v (cntId 62) ||
  (Nat.ble (jtId 0) v && Nat.ble v (jtId 65)) || (Nat.ble (vtId 0) v && Nat.ble v (vtId 2)) || (Nat.ble (wId 0) v && Nat.ble v (wId 15)) ||
  (Nat.ble s0Id v && Nat.ble v (rbId 3 7)) || (Nat.ble 793 v && Nat.ble v 801) || (Nat.ble (jbinId 0) v && Nat.ble v (jbinId 6)) ||
  Nat.beq v ltnId || Nat.beq v eqnId || (Nat.ble (ddigId 0) v && Nat.ble v (ddigId 3)) || (Nat.ble (k0bId 0) v && Nat.ble v (k0bId 3)) ||
  (Nat.ble (btgtId 0) v && Nat.ble v (btgtId 15)) || (Nat.ble isdigId v && Nat.ble v (bdCarId 3)) || (Nat.ble (mergeId 0) v && Nat.ble v (mergeId 31)) ||
  Nat.beq v a7oneId || Nat.beq v a7exitId || (Nat.ble (valId 0) v && Nat.ble v (valId 31)) || (Nat.ble fits15Id v && Nat.ble v takenId)

/-- What the last part needs from the numbers it reads, also from those that belong to other operations than the present one: a number above 1 could
make a wrong case hold.  Single values are 0 or 1; at most one operation, one target register, one fault and one next digit is marked; the
bits of the next quotient digit are at most 1; the bits of the address are 0 or 1. -/
structure ExitReads (σ : Val) : Prop where
  bit : ∀ v, exitBit v = true → σ v = 0 ∨ σ v = 1
  mark : ∃ u, Mark σ u
  rd : Bool01 σ rdAny
  fault : Bool01 σ anyFault
  cause : ∀ b, b < 3 → Lit (ev σ (causeF b))
  next : Bool01 σ digitNext
  nextNo : ∀ b, b < 3 → Lit (ev σ (digitNo b))
  digit : ∀ b, b < 4 → Lit (ev σ (digitF b))
  ea : ∀ i, 2 ≤ i → i < 18 → Bool01 σ (EA i)

/-- all forms that occur among the literals of the cases -/
def litForms : List Form :=
  row atJ 0 10 ++ [neg (atJ 0), atMax, neg atMax, anyFault, neg anyFault, valOps, rdAny, neg rdAny, dim fits15Id, neg (dim fits15Id), dim fits30Id,
    neg (dim fits30Id), divc, digitNext, neg digitNext, atV 0, atV 1, atV 2, branches, dim takenId, neg (dim takenId), uf uJAL, uf uJALR, uf uSW, EA 6,
    neg (EA 6), storeBH, uf uECALL, dim a7oneId, dim a7exitId, uf uFENCE, bnrow, dim ltnId, dim eqnId, uf uBSCAN, dim isdigId, neg (dim isdigId),
    neg (dim (jtId 62)), neg (neg (dim (jtId 62))), uf uBGET, uf uBPRD, plain, isBYTE, isHALT, isTCC]

/-- a form that may occur in a payload: nothing, the constant 1, a single value that is 0 or 1, or a bit of the address, of a digit or of a fault -/
def payOk (f : Form) : Bool :=
  (match f with | [] => true | [(v, c)] => c == 1 && (Nat.beq v 0 || exitBit v) | _ => false) ||
    decide (f ∈ row EA 2 16 ++ row digitF 0 4 ++ row digitNo 0 3 ++ row causeF 0 3)

theorem lits_in : ∀ s ∈ allCases, ∀ f ∈ s.lits, f ∈ litForms := by decide +kernel
theorem pay_in : ∀ s ∈ allCases, ∀ f ∈ s.pay, payOk f = true := by decide +kernel

theorem Says.of_bit {σ : Val} (h0 : σ 0 = 1) {f : Form} (h : Bool01 σ f) : Lit (ev σ f) ∧ Lit (ev σ (Chip.neg f)) := ⟨h.lit, (h.neg h0).lit⟩

theorem Says.nat_of_bit {σ : Val} {f : Form} (h : Bool01 σ f) : ∃ n : ℕ, ev σ f = n := by
  rcases h with h | h
  · exact ⟨0, by rw [h]; norm_num⟩
  · exact ⟨1, by rw [h]; norm_num⟩

/-- the difference of two numbers that are 0 or 1 is an integer that is at most 1 -/
theorem lit_diff {σ : Val} {f g : Form} (hf : Bool01 σ f) (hg : Bool01 σ g) : Lit (ev σ (f ++ smul (-1) g)) := by
  rw [ev_append, ev_smul]
  rcases hf with a | a <;> rcases hg with b | b <;> rw [a, b]
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨-1, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩

theorem lit_of_mark {σ : Val} {u : ℕ} (h : Mark σ u) (us : List ℕ) (hn : us.Nodup) (hl : ∀ v ∈ us, v < 59) : Lit (ev σ (anyOf us)) :=
  (anyOf_bool h us hn hl).lit

section
variable {σ : Val} (h0 : σ 0 = 1) (R : ExitReads σ)
include h0 R

omit h0 in
theorem ExitReads.one (v : ℕ) (h : exitBit v = true) : Bool01 σ (dim v) := by
  unfold Bool01; rw [ev_dim]; exact R.bit v h

omit R in
theorem ExitReads.cst1 : Bool01 σ (cst 1) := by unfold Bool01; rw [ev_cst σ h0]; right; norm_num

/-- all literals of all cases are numbers that a gate can work with -/
theorem litForms_ok : ∀ f ∈ litForms, Lit (ev σ f) := by
  obtain ⟨u, hu⟩ := R.mark
  have one := R.one
  have b1 := fun v h => (Says.of_bit h0 (one v h)).1
  have b2 := fun v h => (Says.of_bit h0 (one v h)).2
  have aj : ∀ i, i < 10 → Lit (ev σ (atJ i)) := by
    intro i hi
    unfold atJ
    have hs : Bool01 σ (dim (jtId i)) := one _ (by interval_cases i <;> rfl)
    cases h : Nat.beq i 0
    · rw [Bool.cond_false]
      have : i ≠ 0 := by intro hh; subst hh; simp at h
      exact lit_diff (one _ (by interval_cases i <;> first | rfl | exact absurd rfl this)) hs
    · rw [Bool.cond_true]; exact lit_diff (ExitReads.cst1 h0) hs
  have av : ∀ i, i < 3 → Lit (ev σ (atV i)) := by
    intro i hi
    unfold atV
    have hs : Bool01 σ (dim (vtId i)) := one _ (by interval_cases i <;> rfl)
    cases h : Nat.beq i 0
    · rw [Bool.cond_false]
      have : i ≠ 0 := by intro hh; subst hh; simp at h
      exact lit_diff (one _ (by interval_cases i <;> first | rfl | exact absurd rfl this)) hs
    · rw [Bool.cond_true]; exact lit_diff (ExitReads.cst1 h0) hs
  have nj : Lit (ev σ (neg (atJ 0))) := by
    have : ev σ (neg (atJ 0)) = ev σ (dim (jtId 0)) := by
      rw [ev_neg σ h0]; unfold atJ; rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, ev_append, ev_smul, ev_cst σ h0]; push_cast; ring
    rw [this]; exact b1 _ rfl
  have vo : Lit (ev σ valOps) := lit_of_mark hu [uADD, uADDI, uSUB, uLUI, uAUIPC, uMISA, uAND, uANDI, uOR, uORI, uXOR, uXORI, uSLL, uSLLI, uSRL, uSRLI,
    uSRA, uSRAI, uLB, uLH, uLW, uLBU, uLHU, uMUL, uMULH, uMULHSU, uMULHU, uSH1ADD, uSH2ADD, uSH3ADD, uSLT, uSLTI, uSLTU, uSLTIU] (by decide) (by decide)
  have pl : Lit (ev σ plain) := by
    unfold plain isBYTE isHALT isTCC
    rw [ev_append, ev_append, ev_append, ev_smul, ev_smul, ev_smul, ev_cst σ h0]
    obtain ⟨a, ha⟩ := Says.nat_of_bit (one 7 rfl)
    obtain ⟨b, hb⟩ := Says.nat_of_bit (one 18 rfl)
    obtain ⟨c, hc⟩ := Says.nat_of_bit (one 157 rfl)
    rw [ha, hb, hc]
    exact ⟨1 - a - b - c, by push_cast; ring, by omega⟩
  have e6 := Says.of_bit h0 (R.ea 6 (by norm_num) (by norm_num))
  have mk : ∀ v, v < 59 → Lit (ev σ (uf v)) := fun v hv => (hu.bool hv).lit
  unfold litForms
  rw [List.forall_mem_append]
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := (mem_row 10 0).mp hf
    rw [Nat.zero_add]; exact aj i hi
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨nj, b1 _ rfl, b2 _ rfl, (Says.of_bit h0 R.fault).1, (Says.of_bit h0 R.fault).2, vo, (Says.of_bit h0 R.rd).1, (Says.of_bit h0 R.rd).2, b1 _ rfl, b2 _ rfl, b1 _ rfl, b2 _ rfl,
      lit_of_mark hu _ (by decide) (by decide), (Says.of_bit h0 R.next).1, (Says.of_bit h0 R.next).2, av 0 (by norm_num), av 1 (by norm_num), av 2 (by norm_num),
      lit_of_mark hu _ (by decide) (by decide), b1 _ rfl, b2 _ rfl, mk _ (by decide), mk _ (by decide), mk _ (by decide), e6.1, e6.2,
      lit_of_mark hu _ (by decide) (by decide), mk _ (by decide), b1 _ rfl, b1 _ rfl, mk _ (by decide), lit_of_mark hu _ (by decide) (by decide),
      b1 _ rfl, b1 _ rfl, mk _ (by decide), b1 _ rfl, b2 _ rfl, b2 _ rfl, (Says.of_bit h0 ((one (jtId 62) rfl).neg h0)).2, mk _ (by decide), mk _ (by decide), pl,
      b1 7 rfl, b1 18 rfl, b1 157 rfl⟩

/-- every number that a case reads is an integer that is at most 1 -/
theorem exit_lits : ∀ s ∈ allCases, s.Lits σ := by
  intro s hs
  refine ⟨fun f hf => litForms_ok h0 R f (lits_in s hs f hf), fun i _ => ?_⟩
  by_cases h : i < s.pay.length
  · rw [List.getD_eq_getElem _ _ h]
    have hm := List.getElem_mem h
    have := pay_in s hs _ hm
    generalize s.pay[i] = f at this
    unfold payOk at this
    rw [Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with h1 | h1
    · match f, h1 with
      | [], _ => exact Lit.zero
      | [(v, c)], h1 =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h1
        obtain ⟨rfl, h2⟩ := h1
        rcases h2 with h2 | h2
        · rw [Nat.eq_of_beq_eq_true h2]; exact (ExitReads.cst1 h0).lit
        · exact (R.one v h2).lit
    · simp only [List.mem_append, mem_row] at h1
      rcases h1 with ((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
      · exact (R.ea _ (by omega) (by omega)).lit
      · exact R.digit _ (by omega)
      · exact R.nextNo _ (by omega)
      · exact R.cause _ (by omega)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Lit.zero

end

end Chip
