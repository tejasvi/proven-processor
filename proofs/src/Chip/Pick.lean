/-
Chip.Pick: choosing one entry of a list.  Several families of gates add up entries, each behind its own literals, and exactly one entry counts.  The
literals of all entries are numbered; from what is known of some of them the kernel checks that one entry holds and that every other
entry has a literal that is 0.
-/
import Chip.Exit
import Chip.Val
import Chip.Machine

open scoped BigOperators

namespace Chip

/-- by the known truth values `K` of the numbered literals, entry `k` holds and no other entry does -/
def chkPick (idx : List (List ℕ)) (K : ℕ → Option Bool) (k : ℕ) : Bool :=
  (idx.getD k []).all (fun i => K i == some true) && Nat.blt k idx.length &&
    (List.range idx.length).all fun j => Nat.beq j k || (idx.getD j []).any fun i => K i == some false

/-- by the known truth values no entry holds -/
def chkNone (idx : List (List ℕ)) (K : ℕ → Option Bool) : Bool :=
  (List.range idx.length).all fun j => (idx.getD j []).any fun i => K i == some false

/-- the known truth values are those of the literals under `σ` -/
def Knows (σ : Val) (forms : List Form) (K : ℕ → Option Bool) : Prop := ∀ i b, K i = some b → ev σ (forms.getD i []) = B (b = true)

section
variable {σ : Val} {forms : List Form} {K : ℕ → Option Bool} (hK : Knows σ forms K) {L : List (List Form)} {idx : List (List ℕ)}
  (hL : L = idx.map fun l => l.map fun i => forms.getD i [])
include hK hL

theorem not_all_of_any {j : ℕ} {l : List Form} (hj : L[j]? = some l) (h : (idx.getD j []).any (fun i => K i == some false) = true) : ¬All σ l := by
  rw [hL, List.getElem?_map] at hj
  cases hi : idx[j]? with
  | none => rw [hi] at hj; simp at hj
  | some m =>
    rw [hi] at hj
    simp only [Option.map_some, Option.some.injEq] at hj
    rw [List.getD_eq_getElem?_getD, hi, Option.getD_some, List.any_eq_true] at h
    obtain ⟨i, him, hf⟩ := h
    have e := hK i false (by simpa using hf)
    intro hA
    have := hA (forms.getD i []) (by rw [← hj]; exact List.mem_map.mpr ⟨i, him, rfl⟩)
    rw [e] at this; simp [B] at this

/-- the check is right: entry `k` holds, and no other -/
theorem pick_one {k : ℕ} (h : chkPick idx K k = true) :
    ∃ l, L[k]? = some l ∧ All σ l ∧ ∀ j l', L[j]? = some l' → j ≠ k → ¬All σ l' := by
  simp only [chkPick, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hk : k < idx.length := by simpa [Nat.blt_eq] using h2
  have e : L[k]? = some ((idx[k]).map fun i => forms.getD i []) := by rw [hL, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
  refine ⟨_, e, ?_, fun j l' hj hne => ?_⟩
  · intro f hf
    obtain ⟨i, him, rfl⟩ := List.mem_map.mp hf
    rw [List.getD_eq_getElem _ _ hk, List.all_eq_true] at h1
    have := hK i true (by simpa using h1 i him)
    rw [this]; simp [B]
  · have hlen : j < idx.length := by
      by_contra hh
      rw [hL, List.getElem?_eq_none (by rw [List.length_map]; omega)] at hj; simp at hj
    have := List.all_eq_true.mp h3 j (List.mem_range.mpr hlen)
    rw [Bool.or_eq_true] at this
    rcases this with hb | hb
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
    · exact not_all_of_any hK hL hj hb

/-- the check is right: no entry holds -/
theorem pick_none (h : chkNone idx K = true) : ∀ l ∈ L, ¬All σ l := by
  intro l hl
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hl
  have hlen : j < idx.length := by rw [hL, List.length_map] at hj; exact hj
  exact not_all_of_any hK hL (by rw [List.getElem?_eq_getElem hj, e]) (List.all_eq_true.mp h j (List.mem_range.mpr hlen))

end

/-! ### the cases of the next token -/

/-- the literals of the cases, by their numbers in `litForms` -/
def caseIdx : List (List ℕ) :=
  [[0, 11, 51], [0, 12, 14, 15, 16, 18, 51], [0, 12, 14, 15, 16, 19, 51], [1, 14, 15, 16, 20, 51], [1, 14, 15, 16, 21, 51], [2, 14, 15, 16, 51],
   [0, 12, 14, 15, 17, 51], [0, 12, 14, 22, 16, 51], [0, 12, 14, 22, 17, 51], [22, 23, 51], [22, 24, 10, 25, 18, 51], [22, 24, 10, 25, 19, 51],
   [22, 24, 10, 26, 20, 51], [22, 24, 10, 26, 21, 51], [22, 24, 10, 27, 51], [0, 12, 14, 28, 29, 51], [0, 12, 14, 28, 30, 51], [0, 12, 14, 31, 51],
   [0, 12, 14, 32, 51], [0, 12, 14, 33, 35, 51], [0, 12, 14, 33, 34, 51], [0, 12, 14, 36, 51], [1, 14, 36, 51], [2, 14, 36, 51], [3, 14, 36, 35, 51],
   [3, 14, 36, 34, 51], [0, 12, 14, 37, 38, 51], [0, 12, 14, 37, 39, 51], [0, 12, 14, 40, 51], [0, 12, 41, 42, 51], [0, 12, 41, 43, 16, 51],
   [0, 12, 41, 43, 17, 51], [10, 41, 42, 51], [10, 41, 43, 16, 51], [10, 41, 43, 17, 51], [0, 12, 44, 45, 47, 51], [0, 12, 44, 16, 46, 51],
   [0, 12, 44, 17, 46, 51], [0, 12, 44, 16, 45, 48, 51], [0, 12, 44, 17, 45, 48, 51], [10, 44, 45, 47, 51], [10, 44, 16, 46, 51], [10, 44, 17, 46, 51],
   [10, 44, 16, 45, 48, 51], [10, 44, 17, 45, 48, 51], [0, 12, 14, 49, 16, 51], [0, 12, 14, 49, 17, 51], [0, 12, 14, 50, 51], [0, 12, 13, 51],
   [1, 13, 51], [2, 13, 51], [3, 13, 51], [4, 13, 51], [5, 13, 51], [6, 13, 51], [7, 13, 51], [8, 13, 51], [9, 13, 51], [52], [53], [54]]

theorem caseIdx_ok : allCases.map (fun s => s.lits) = caseIdx.map fun l => l.map fun i => litForms.getD i [] := by decide +kernel

/-- the machine says token `t` next: the 21 code columns behind its last layer hold the code of `t`, a set bit as 2^-20 and a clear bit as -2^-20 -/
def Tells (σ : Val) (t : M.Tok) : Prop :=
  ∀ i, i < 21 → evS σ (exitU i) / 2 ^ 21 = (2 * B (codeBit t.fam t.pay i = true) - 1) / 2 ^ 20

/-- the machine says the token of case `k` when what is known singles this case out -/
theorem tells_of {σ : Val} (h0 : σ 0 = 1) (ho : σ ownerId = 1) (R : ExitReads σ) {K : ℕ → Option Bool} (hK : Knows σ litForms K) (k : ℕ)
    (hc : chkPick caseIdx K k = true) {t : M.Tok} {pay : List Form} (hs : (allCases[k]?).map (fun s => (s.fam, s.pay)) = some (t.fam, pay))
    (hp : Bits σ (fun j => pay.getD j []) 16 t.pay) : Tells σ t := by
  obtain ⟨l, h1, h2, h3⟩ := pick_one hK caseIdx_ok hc
  cases hk : allCases[k]? with
  | none => rw [hk] at hs; simp at hs
  | some s =>
    rw [hk] at hs
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    rw [List.getElem?_map, hk] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    obtain ⟨e1, e2⟩ := hs
    have := exit_code h0 ho (exit_lits h0 R) hk (by rw [h1]; exact h2) (fun j t' hj hne => h3 j t'.lits (by rw [List.getElem?_map, hj]; rfl) hne)
      (p := t.pay) (by rw [e2]; exact hp)
    rw [e1] at this
    exact this

/-- the bits of a payload that is a run of `n ≤ 16` bits of a number -/
theorem pay_row {σ : Val} {f : ℕ → Form} {m a : ℕ} (h : Bits σ f m a) (lo n : ℕ) (hm : lo + n ≤ m) :
    Bits σ (fun j => (row f lo n).getD j []) 16 (a / 2 ^ lo % 2 ^ n) := by
  intro i _
  have get : ∀ (n lo i : ℕ), i < n → (row f lo n).getD i [] = f (lo + i) := by
    intro n
    induction n with
    | zero => intro lo i hi; omega
    | succ n ih =>
      intro lo i hi
      cases i with
      | zero => rfl
      | succ i => rw [row, List.getD_cons_succ, ih (lo + 1) i (by omega)]; congr 1; omega
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  show ev σ ((row f lo n).getD i []) = _
  by_cases hi : i < n
  · rw [get n lo i hi, h _ (by omega), Nat.add_comm i lo]; simp [hi]
  · rw [List.getD_eq_default _ _ (by rw [row_length]; omega)]; simp [hi, B]

/-! ### what is known at a position -/

/-- What the last part sees at a position, as far as it is known: the number of the literal that names the kind of the operation, the place in the
record, whether the count is full, whether there is a fault, whether there is a register to write, whether the result fits into 15 and into
30 bits, whether a branch is taken, and address bit 6. -/
structure Seen where
  kind : Option ℕ
  j : ℕ
  full : Bool
  flt : Bool
  rd : Option Bool := none
  s15 : Option Bool := none
  s30 : Option Bool := none
  tk : Option Bool := none
  far : Option Bool := none

/-- the numbers of the literals that name the kinds of operations -/
def kinds : List ℕ := [15, 22, 28, 31, 32, 33, 36, 37, 40, 41, 44, 49, 50]

/-- the truth values of the numbered literals that follow; between the token itself and the next one stands no quotient digit -/
def Seen.K (S : Seen) (i : ℕ) : Option Bool :=
  if i < 10 then some (Nat.beq i S.j) else if i = 10 then some (!Nat.beq S.j 0) else if i = 11 then some S.full else if i = 12 then some (!S.full)
  else if i = 13 then some S.flt else if i = 14 then some (!S.flt) else if i = 16 then S.rd else if i = 17 then S.rd.map not
  else if i = 18 then S.s15 else if i = 19 then S.s15.map not else if i = 20 then S.s30 else if i = 21 then S.s30.map not
  else if i = 23 then some false else if i = 24 then some true else if i = 29 then S.tk else if i = 30 then S.tk.map not
  else if i = 34 then S.far else if i = 35 then S.far.map not else if i = 51 then some true else if i = 52 then some false else if i = 53 then some false
  else if i = 54 then some false else if i ∈ kinds then S.kind.map fun g => Nat.beq i g else none

/-- `σ` agrees with what is known -/
structure Sees (σ : Val) (S : Seen) : Prop where
  one : σ 0 = 1
  j : ∀ m, m < 66 → σ (jtId m) = B (m < S.j)
  full : σ (cntId 62) = B (S.full = true)
  flt : ev σ anyFault = B (S.flt = true)
  next : ev σ digitNext = 0
  kind : ∀ g, S.kind = some g → ∀ i ∈ kinds, ev σ (litForms.getD i []) = B (i = g)
  rd : ∀ b, S.rd = some b → ev σ rdAny = B (b = true)
  s15 : ∀ b, S.s15 = some b → σ fits15Id = B (b = true)
  s30 : ∀ b, S.s30 = some b → σ fits30Id = B (b = true)
  tk : ∀ b, S.tk = some b → σ takenId = B (b = true)
  far : ∀ b, S.far = some b → ev σ (EA 6) = B (b = true)
  tok : ev σ isBYTE = 0 ∧ ev σ isHALT = 0 ∧ ev σ isTCC = 0

theorem B_not_bool (b : Bool) : 1 - B (b = true) = B ((!b) = true) := by cases b <;> simp [B]

theorem ev_atJ {σ : Val} (h0 : σ 0 = 1) {n : ℕ} (h : ∀ m, m < 66 → σ (jtId m) = B (m < n)) (i : ℕ) (hi : i < 66) : ev σ (atJ i) = B (i = n) := by
  unfold atJ
  rw [ev_append, ev_smul, ev_dim, h i hi]
  cases hb : Nat.beq i 0
  · have : i ≠ 0 := by intro hh; subst hh; simp at hb
    rw [Bool.cond_false, ev_dim, h (i - 1) (by omega)]
    by_cases h1 : i = n
    · rw [B_true h1, B_true (by omega), B_false (by omega)]; push_cast; ring
    · by_cases h2 : i < n
      · rw [B_false h1, B_true (by omega), B_true h2]; push_cast; ring
      · rw [B_false h1, B_false (by omega), B_false h2]; push_cast; ring
  · have : i = 0 := Nat.eq_of_beq_eq_true hb
    subst this
    rw [Bool.cond_true, ev_cst σ h0]
    by_cases h1 : 0 = n
    · rw [B_true h1, B_false (by omega)]; push_cast; ring
    · rw [B_false h1, B_true (by omega)]; push_cast; ring

theorem B_beq (i n : ℕ) : B (Nat.beq i n = true) = B (i = n) := B_congr (Nat.beq_eq ▸ Iff.rfl)

theorem Sees.knows {σ : Val} {S : Seen} (h : Sees σ S) : Knows σ litForms S.K := by
  intro i b hb
  have h0 := h.one
  have hj := ev_atJ h0 h.j
  have flip : ∀ (o : Option Bool) (f : Form), (∀ b, o = some b → ev σ f = B (b = true)) → ∀ b, o.map not = some b → ev σ (neg f) = B (b = true) := by
    intro o f hf b hb
    cases o with
    | none => simp at hb
    | some c =>
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      rw [ev_neg σ h0, hf c rfl, B_not_bool]
  have dm : ∀ (o : Option Bool) (d : ℕ), (∀ b, o = some b → σ d = B (b = true)) → ∀ b, o = some b → ev σ (dim d) = B (b = true) := by
    intro o d hf b hb; rw [ev_dim]; exact hf b hb
  unfold Seen.K at hb
  by_cases c0 : i < 10
  · rw [ite_eq_left c0] at hb
    simp only [Option.some.injEq] at hb
    subst hb
    have : litForms.getD i [] = atJ i := by interval_cases i <;> rfl
    rw [this, hj i (by omega), B_beq]
  rw [ite_eq_right c0] at hb
  by_cases c1 : i = 10
  · subst c1; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (neg (atJ 0)) = _
    rw [ev_neg σ h0, hj 0 (by norm_num), ← B_not_bool, B_beq]; congr 1; exact B_congr eq_comm
  rw [ite_eq_right c1] at hb
  by_cases c2 : i = 11
  · subst c2; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (dim (cntId 62)) = _; rw [ev_dim]; exact h.full
  rw [ite_eq_right c2] at hb
  by_cases c3 : i = 12
  · subst c3; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (neg (dim (cntId 62))) = _; rw [ev_neg σ h0, ev_dim, h.full, B_not_bool]
  rw [ite_eq_right c3] at hb
  by_cases c4 : i = 13
  · subst c4; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb; exact h.flt
  rw [ite_eq_right c4] at hb
  by_cases c5 : i = 14
  · subst c5; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (neg anyFault) = _; rw [ev_neg σ h0, h.flt, B_not_bool]
  rw [ite_eq_right c5] at hb
  by_cases c6 : i = 16
  · subst c6; rw [ite_eq_left rfl] at hb; exact h.rd b hb
  rw [ite_eq_right c6] at hb
  by_cases c7 : i = 17
  · subst c7; rw [ite_eq_left rfl] at hb; exact flip _ _ h.rd b hb
  rw [ite_eq_right c7] at hb
  by_cases c8 : i = 18
  · subst c8; rw [ite_eq_left rfl] at hb; exact dm _ _ h.s15 b hb
  rw [ite_eq_right c8] at hb
  by_cases c9 : i = 19
  · subst c9; rw [ite_eq_left rfl] at hb; exact flip _ _ (dm _ _ h.s15) b hb
  rw [ite_eq_right c9] at hb
  by_cases c10 : i = 20
  · subst c10; rw [ite_eq_left rfl] at hb; exact dm _ _ h.s30 b hb
  rw [ite_eq_right c10] at hb
  by_cases c11 : i = 21
  · subst c11; rw [ite_eq_left rfl] at hb; exact flip _ _ (dm _ _ h.s30) b hb
  rw [ite_eq_right c11] at hb
  by_cases c12 : i = 23
  · subst c12; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ digitNext = _; rw [h.next]; simp [B]
  rw [ite_eq_right c12] at hb
  by_cases c13 : i = 24
  · subst c13; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ (neg digitNext) = _; rw [ev_neg σ h0, h.next]; simp [B]
  rw [ite_eq_right c13] at hb
  by_cases c14 : i = 29
  · subst c14; rw [ite_eq_left rfl] at hb; exact dm _ _ h.tk b hb
  rw [ite_eq_right c14] at hb
  by_cases c15 : i = 30
  · subst c15; rw [ite_eq_left rfl] at hb; exact flip _ _ (dm _ _ h.tk) b hb
  rw [ite_eq_right c15] at hb
  by_cases c16 : i = 34
  · subst c16; rw [ite_eq_left rfl] at hb; exact h.far b hb
  rw [ite_eq_right c16] at hb
  by_cases c17 : i = 35
  · subst c17; rw [ite_eq_left rfl] at hb; exact flip _ _ h.far b hb
  rw [ite_eq_right c17] at hb
  by_cases c18 : i = 51
  · subst c18; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ plain = _
    unfold plain
    rw [ev_append, ev_append, ev_append, ev_smul, ev_smul, ev_smul, ev_cst σ h0, h.tok.1, h.tok.2.1, h.tok.2.2]; simp [B]
  rw [ite_eq_right c18] at hb
  by_cases c19 : i = 52
  · subst c19; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ isBYTE = _; rw [h.tok.1]; simp [B]
  rw [ite_eq_right c19] at hb
  by_cases c20 : i = 53
  · subst c20; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ isHALT = _; rw [h.tok.2.1]; simp [B]
  rw [ite_eq_right c20] at hb
  by_cases c21 : i = 54
  · subst c21; rw [ite_eq_left rfl] at hb; simp only [Option.some.injEq] at hb; subst hb
    show ev σ isTCC = _; rw [h.tok.2.2]; simp [B]
  rw [ite_eq_right c21] at hb
  by_cases c22 : i ∈ kinds
  · rw [ite_eq_left c22] at hb
    cases hg : S.kind with
    | none => rw [hg] at hb; simp at hb
    | some g =>
      rw [hg] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      rw [h.kind g hg i c22, B_beq]
  · rw [ite_eq_right c22] at hb; simp at hb

/-- the machine says the token of case `k` when what is seen singles this case out -/
theorem Sees.tells {σ : Val} {S : Seen} (h : Sees σ S) (ho : σ ownerId = 1) (R : ExitReads σ) (k : ℕ) (hc : chkPick caseIdx S.K k = true) {t : M.Tok}
    {pay : List Form} (hs : (allCases[k]?).map (fun s => (s.fam, s.pay)) = some (t.fam, pay)) (hp : Bits σ (fun j => pay.getD j []) 16 t.pay) :
    Tells σ t := tells_of h.one ho R h.knows k hc hs hp

end Chip
