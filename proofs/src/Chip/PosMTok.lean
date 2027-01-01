/-
Chip.PosMTok: at every place of the record of a multiplication, a division or a shifted addition the machine says the token that the machine on tokens
writes there.
-/
import Chip.PosM

open scoped BigOperators

namespace Chip

open M (Tok Word)
open PosIn (word oper opA opB opC)

/-! ### what is known at a place of a division -/

/-- the value that a list of numbered truth values gives to number `i` -/
def look : List (ℕ × Bool) → ℕ → Option Bool
  | [], _ => none
  | p :: l, i => bif Nat.beq p.1 i then some p.2 else look l i

theorem look_mem {l : List (ℕ × Bool)} {i : ℕ} {b : Bool} (h : look l i = some b) : (i, b) ∈ l := by
  induction l with
  | nil => simp [look] at h
  | cons p l ih =>
    unfold look at h
    cases hb : Nat.beq p.1 i
    · rw [hb, Bool.cond_false] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hb, Bool.cond_true] at h
      simp only [Option.some.injEq] at h
      rw [← h, ← Nat.eq_of_beq_eq_true hb]; exact List.mem_cons_self

/-- the truth values of the literals of the last part at place `j ≥ 1` of a division with a register to write: `v` tokens since the last quotient token,
`dg`: a digit follows, `s15` and `s30`: the result fits into 15 and into 30 bits -/
def seenDiv (j v : ℕ) (dg s15 s30 : Bool) : List (ℕ × Bool) :=
  (List.range 10).map (fun i => (i, Nat.beq i j)) ++
  [(10, !Nat.beq 0 j), (11, false), (12, true), (13, false), (14, true), (15, false), (16, true), (17, false), (18, s15), (19, !s15), (20, s30), (21, !s30),
   (22, true), (23, dg), (24, !dg), (25, Nat.beq 0 v), (26, Nat.beq 1 v), (27, Nat.beq 2 v), (28, false), (31, false), (32, false), (33, false), (36, false),
   (37, false), (40, false), (41, false), (44, false), (49, false), (50, false), (51, true), (52, false), (53, false), (54, false)]

/-- the checks: a digit follows -/
theorem chk_digit : ∀ j, j < 12 → 1 ≤ j → ∀ s15 s30, chkPick caseIdx (look (seenDiv j 0 true s15 s30)) 9 = true := by decide +kernel
/-- the first, second and third token of the result behind the digits -/
theorem chk_value : ∀ j, j < 12 → 1 ≤ j → ∀ s15 s30, chkPick caseIdx (look (seenDiv j 0 false s15 s30)) (if s15 then 10 else 11) = true ∧
    chkPick caseIdx (look (seenDiv j 1 false s15 s30)) (if s30 then 12 else 13) = true ∧ chkPick caseIdx (look (seenDiv j 2 false s15 s30)) 14 = true := by
  decide +kernel

/-- the mark "`i` tokens since the last quotient token" -/
theorem ev_atV {σ : Val} (h0 : σ 0 = 1) {n : ℕ} (h : ∀ m, m < 3 → σ (vtId m) = B (m < n)) (i : ℕ) (hi : i < 3) : ev σ (atV i) = B (i = n) := by
  unfold atV
  rw [ev_append, ev_smul, ev_dim, h i hi]
  by_cases hz : i = 0
  · subst hz
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, ev_cst σ h0]
    by_cases h1 : 0 = n
    · rw [B_true h1, B_false (by omega)]; push_cast; ring
    · rw [B_false h1, B_true (by omega)]; push_cast; ring
  · have bz : Nat.beq i 0 = false := by
      cases hb : Nat.beq i 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hz
    rw [bz, Bool.cond_false, ev_dim, h (i - 1) (by omega)]
    by_cases h1 : i = n
    · rw [B_true h1, B_true (by omega), B_false (by omega)]; push_cast; ring
    · by_cases h2 : i < n
      · rw [B_false h1, B_true (by omega), B_true h2]; push_cast; ring
      · rw [B_false h1, B_false (by omega), B_false h2]; push_cast; ring

theorem kind_mul : ∀ u ∈ M.mulOps, kindOf u = 15 := by decide +kernel
theorem kind_div : ∀ u ∈ M.divOps, kindOf u = 22 := by decide +kernel

/-- where a division stands after `j` tokens of its record: nothing said yet; the start digit and `j - 1` digits; or all digits and some tokens of the
result.  `v`: tokens since the last quotient token; `t`: the digit that follows; `q`: the number in the quotient register. -/
def DivAt (op : ℕ) (a b : Word) (j v t q : ℕ) : Prop :=
  let k0 := M.firstDigit op a b
  let Q := quotAt (absV op a.toNat) (absV op b.toNat)
  (j = 0 ∧ 8 ≤ t) ∨ (1 ≤ j ∧ j ≤ 9 - k0 ∧ v = 0 ∧ t = k0 + (j - 1) ∧ q = Q (k0 + (j - 1))) ∨ (9 - k0 < j ∧ v = j - (9 - k0) ∧ 8 ≤ t ∧ q = Q 8)

namespace PosM
variable {σ : Val} {E : M.Env} {s : M.State} {j v t q : ℕ} (P : PosM σ E s j v t q)
include P

/-! ### the numbers that the last part reads -/

/-- there is a register to write unless its number is 0 -/
theorem rd_any : ev σ rdAny = B (M.rdOf (word E s) ≠ 0) := by
  have lt : M.rdOf (word E s) < 32 := slot_lt _ 1
  unfold rdAny
  rw [ev_sum_row]
  have term : ∀ i ∈ Finset.range 31, ev σ (d1 rdId (1 + i)) = B (M.rdOf (word E s) = 1 + i) := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [d1, ev_dim]; exact rd_word P.one P.e8 P.rom (1 + i) (by omega) (by omega)
  rw [Finset.sum_congr rfl term]
  by_cases h : M.rdOf (word E s) = 0
  · rw [B_false (by simpa using h)]
    exact Finset.sum_eq_zero fun i _ => B_false (by omega)
  · rw [B_true h, Finset.sum_eq_single (M.rdOf (word E s) - 1)]
    · exact B_true (by omega)
    · intro i _ hne; exact B_false (by omega)
    · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh

/-- no branch is taken -/
theorem taken0 : σ takenId = 0 := by
  have := taken_regs P.one P.e10 P.e12 P.e14 P.e16 (opA E s).isLt (opB E s).isLt (opC E s).isLt P.hA P.hB P.hC P.mark
  rw [this]
  refine B_false fun h => P.ok.2.2.2.2.2.2.2.1 ?_
  rcases h with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> rw [h] <;> decide

/-- these operations have no fault -/
theorem fault0 : ev σ anyFault = 0 ∧ Bits σ causeF 3 0 := by
  have he := P.adder0.2
  have h32 : (0 : ℕ) < 2 ^ 32 := by norm_num
  have lo := P.ok.2.2.2.2.2.2.2.2.2.2.2
  have marks : ∀ k, k < 8 → σ (fid k) = if k = 8 then 1 else 0 := by
    intro k hk
    rw [ite_eq_right (by omega)]
    interval_cases k
    · refine (f0_val P.one P.e10 P.mark).trans (B_false ?_); rw [show uILLEGAL = 0 from rfl]; omega
    · refine (f1_val P.one P.e10 P.mark).trans (B_false ?_); rw [show uEBREAK = 40 from rfl]; omega
    · exact (misld_val P.one P.e14 P.mark he).trans (B_false fun h => by have := MisLoad.op h; omega)
    · exact (misst_val P.one P.e14 P.mark he).trans (B_false fun h => by have := MisStore.op h; omega)
    · exact (oorld_val P.one P.e14 P.e16 P.mark he h32).trans (B_false fun h => by have := IsLoad.op h.1; omega)
    · exact (oorst_val P.one P.e14 P.e16 P.mark he h32).trans (B_false fun h => by have := IsStore.op h.1; omega)
    · refine (f6_val P.one P.e18 P.mark he h32 (bad_word P.one P.e8 P.rom) (t := False) (by rw [P.taken0, B_false id]) (fun h => absurd h id)).trans (B_false ?_)
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · rw [show uJALR = 38 from rfl] at h; omega
      · rw [show uJAL = 37 from rfl] at h; omega
      · exact h
    · exact (f7_val P.one P.e10 P.e12 P.mark P.hA (opA E s).isLt).trans (B_false fun h => P.ok.2.2.2.2.1 h.1)
  have := fault_sum (c := 8) le_rfl marks
  simpa [B] using this

/-- the bits of the next digit's place -/
theorem no_val (b : ℕ) : ev σ (digitNo b) = B (t < 8 ∧ t.testBit b = true) := P.divIn.place b

theorem next_val : ev σ digitNext = B (t < 8) := P.divIn.has_digit

/-- every number that the last part reads is as it must be -/
theorem reads : ExitReads σ := by
  obtain ⟨hR, hE⟩ := P.adder0
  have hr : (0 : ℕ) < 2 ^ 32 := by norm_num
  obtain ⟨f1, f2⟩ := P.fault0
  obtain ⟨m, _, hM⟩ := exists_bits σ Chip.mem 32 P.mem1
  have hS := spare_bits P.one P.e8 P.rom
  have D := P.divIn
  have base := P.ok
  have rows := rows_bool P.one P.e10 P.hB P.j
  have dd := ddig_bool P.one P.mark P.e10 P.e12 P.hB base.2.2.2.2.2.2.2.2.2.2.1 hS fun r i h1 h2 => P.dig 2 r i (by norm_num) le_rfl h1 h2
  have bd := bd_idle P.one P.mark P.e10 P.e12 P.e16 P.e18 P.hB P.e14 base.2.2.2.2.2.2.2.2.2.1 hS hE hM (inRam_val P.one P.e14 hE hr) P.dig P.carry1
  have isd := isdig_idle P.one P.mark P.e16 base.2.2.2.1 hE hM
  obtain ⟨x, R⟩ := P.some_res
  have hO := boff_word P.one P.e8 P.rom
  have tb := (btgt_idle P.one P.e14 P.e16 P.w hO (by rw [ev_branches P.mark, B_false base.2.2.2.2.2.2.2.1])).1
  have mg := merge_bits P.one P.e16 P.mark hE hM P.regC
  -- single values
  have d : ∀ {v : ℕ}, Bool01 σ (dim v) → σ v = 0 ∨ σ v = 1 := fun h => by unfold Bool01 at h; rwa [ev_dim] at h
  have shift : ∀ {lo hi v : ℕ}, lo ≤ v ∧ v ≤ hi → ∃ i, i ≤ hi - lo ∧ v = lo + i := fun {lo hi v} h =>
    ⟨v - lo, Nat.sub_le_sub_right h.2 lo, (Nat.add_sub_cancel' h.1).symm⟩
  refine ⟨?_, ⟨_, P.mark⟩, bool_of_B P.rd_any, Or.inl f1, fun b hb => f2.lit hb, bool_of_B P.next_val, ?_, ?_, fun i _ hi => hE.bool (by omega)⟩
  · intro v hv
    simp only [exitBit, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rw [Nat.eq_of_beq_eq_true h]; exact d (Or.inl P.tok.1)
    · rw [Nat.eq_of_beq_eq_true h]; exact d (Or.inl P.tok.2.1)
    · rw [Nat.eq_of_beq_eq_true h]; exact d (Or.inl P.tok.2.2)
    · obtain ⟨i, hi, rfl⟩ := shift h; exact d (P.byte1 i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have := d (P.carry1 (4 + i) (by omega) (by omega)); rwa [show 116 + (4 + i) = 120 + i by ring] at this
    · rw [Nat.eq_of_beq_eq_true h]; exact d (bool_of_B (by rw [ev_dim]; exact P.full))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 65 := hi
      exact d (bool_of_B (by rw [ev_dim]; exact P.j i (by omega)))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 2 := hi
      exact d (bool_of_B (by rw [ev_dim]; exact P.v i (by omega)))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 15 := hi
      exact d (P.w.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 24 := hi
      by_cases i0 : i = 0
      · subst i0; exact d P.s0Bit
      · have := d (P.romBits ((i - 1) / 8 + 1) ((i - 1) % 8) (by omega) (by omega) (by omega))
        have e : rbId ((i - 1) / 8 + 1) ((i - 1) % 8) = s0Id + i := by unfold rbId s0Id; omega
        rwa [e] at this
    · obtain ⟨i, hi, rfl⟩ := shift h; exact d (P.hB.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 6 := hi
      exact d (P.jbin i (by omega))
    · rw [Nat.eq_of_beq_eq_true h]; exact d rows.1
    · rw [Nat.eq_of_beq_eq_true h]; exact d rows.2
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 3 := hi
      exact d (dd i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 3 := hi
      exact d (bool_of_B (by rw [ev_dim]; exact D.k0 (bit := i) (by omega)))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 15 := hi
      exact d (tb.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 8 := hi
      left
      interval_cases i
      · exact isd
      · exact (bd 0 (by norm_num)).1
      · exact (bd 1 (by norm_num)).1
      · exact (bd 2 (by norm_num)).1
      · exact (bd 3 (by norm_num)).1
      · exact (bd 0 (by norm_num)).2
      · exact (bd 1 (by norm_num)).2
      · exact (bd 2 (by norm_num)).2
      · exact (bd 3 (by norm_num)).2
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 31 := hi
      exact d (mg.bool' i (by omega))
    · rw [Nat.eq_of_beq_eq_true h]; exact d (bool_of_B (by rw [ev_dim]; exact a7one_val P.one P.e10 P.hA (opA E s).isLt))
    · rw [Nat.eq_of_beq_eq_true h]; exact d (bool_of_B (by rw [ev_dim]; exact a7exit_val P.one P.e10 P.hA (opA E s).isLt))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 31 := hi
      exact d (R.val.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 2 := hi
      interval_cases i
      · exact d (bool_of_B (by rw [ev_dim]; exact R.s15))
      · exact d (bool_of_B (by rw [ev_dim]; exact R.s30))
      · exact Or.inl P.taken0
  · intro b _; rw [P.no_val b]; exact Lit.b _
  · intro b hb
    exact (D.digit_bool hb).lit

/-- what holds at this position for the last part, when no digit follows -/
theorem spot (ht : 8 ≤ t) : Spot σ (oper E s) j (decide (s.n = 63)) false :=
  { one := P.one, own := P.own, reads := P.reads, mark := P.mark, op := P.ok.1, j := P.j
    full := by rw [P.full]; exact B_congr (by simp)
    flt := by rw [P.fault0.1]; simp [B]
    next := by rw [P.next_val, B_false (by omega)]
    tok := P.tok }

/-! ### multiplications and shifted additions -/

/-- the count is full: the target is said anew -/
theorem say_refresh (ht8 : 8 ≤ t) (hn : s.n = 63) {r : M.Step} (hr : M.step E s = some r) {k : Tok} (ht : r.toks[j]? = some k) : Tells σ k := by
  unfold M.step at hr
  rw [ite_eq_left hn] at hr
  simp only [Option.some.injEq] at hr
  subst hr
  have S := P.spot ht8
  rw [show decide (s.n = 63) = true by simp [hn]] at S
  match j, S, ht with
  | 0, S, ht =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact S.refresh P.w (Nat.mod_lt _ (by norm_num))
  | j + 1, S, ht => simp at ht

/-- the tokens of a multiplication or a shifted addition -/
theorem say_mul (ht8 : 8 ≤ t) (hn : s.n ≠ 63) (hu : oper E s ∈ M.mulOps) {x : Word} (hx : M.mulAlu (oper E s) (opA E s) (opB E s) = some x) {k : Tok}
    (ht : (M.finish s (M.rdOf (word E s)) x).toks[j]? = some k) : Tells σ k := by
  have S := P.spot ht8
  rw [show decide (s.n = 63) = false by simp [hn]] at S
  exact S.finish (kind_mul _ hu) P.rd_any (P.res_mul hx) ht

/-! ### divisions -/

/-- what is known at a place behind the start digit -/
theorem knows (hn : s.n ≠ 63) (hu : oper E s ∈ M.divOps) (hrd : M.rdOf (word E s) ≠ 0) {dg s15 s30 : Bool} (hd : ev σ digitNext = B (dg = true))
    (h15 : σ fits15Id = B (s15 = true)) (h30 : σ fits30Id = B (s30 = true)) : Knows σ litForms (look (seenDiv j v dg s15 s30)) := by
  have h0 := P.one
  have k := ev_kind P.mark P.ok.1
  rw [kind_div _ hu] at k
  have hjj := ev_atJ h0 P.j
  have hvv := ev_atV h0 P.v
  have nt : ∀ {f : Form} {c : Bool}, ev σ f = B (c = true) → ev σ (neg f) = B ((!c) = true) := fun h => by rw [ev_neg σ h0, h, B_not_bool]
  have full : ev σ (dim (cntId 62)) = B (false = true) := by rw [ev_dim, P.full]; exact B_congr (by simp [hn])
  have flt : ev σ anyFault = B (false = true) := by rw [P.fault0.1]; simp [B]
  have rd : ev σ rdAny = B (true = true) := by rw [P.rd_any, B_true hrd]; simp [B]
  have f15 : ev σ (dim fits15Id) = B (s15 = true) := by rw [ev_dim]; exact h15
  have f30 : ev σ (dim fits30Id) = B (s30 = true) := by rw [ev_dim]; exact h30
  have kz : ∀ i ∈ kinds, i ≠ 22 → ev σ (litForms.getD i []) = B (false = true) := fun i hi hne => by rw [k i hi, B_false hne]; simp [B]
  have pl : ev σ plain = B (true = true) := by
    unfold plain
    rw [ev_append, ev_append, ev_append, ev_smul, ev_smul, ev_smul, ev_cst σ h0, P.tok.1, P.tok.2.1, P.tok.2.2]; simp [B]
  intro i b hb
  have hm := look_mem hb
  unfold seenDiv at hm
  rw [List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨i', hi', e⟩ := List.mem_map.mp hm
    have hi'' := List.mem_range.mp hi'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have : litForms.getD i' [] = atJ i' := by interval_cases i' <;> rfl
    rw [this, hjj i' (by omega), B_beq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact nt (f := atJ 0) (by rw [hjj 0 (by norm_num), B_beq])
    · exact full
    · exact nt full
    · exact flt
    · exact nt flt
    · exact kz 15 (by decide) (by decide)
    · exact rd
    · exact nt rd
    · exact f15
    · exact nt f15
    · exact f30
    · exact nt f30
    · rw [k 22 (by decide)]; simp [B]
    · exact hd
    · exact nt hd
    · show ev σ (atV 0) = _; rw [hvv 0 (by norm_num), B_beq]
    · show ev σ (atV 1) = _; rw [hvv 1 (by norm_num), B_beq]
    · show ev σ (atV 2) = _; rw [hvv 2 (by norm_num), B_beq]
    · exact kz 28 (by decide) (by decide)
    · exact kz 31 (by decide) (by decide)
    · exact kz 32 (by decide) (by decide)
    · exact kz 33 (by decide) (by decide)
    · exact kz 36 (by decide) (by decide)
    · exact kz 37 (by decide) (by decide)
    · exact kz 40 (by decide) (by decide)
    · exact kz 41 (by decide) (by decide)
    · exact kz 44 (by decide) (by decide)
    · exact kz 49 (by decide) (by decide)
    · exact kz 50 (by decide) (by decide)
    · exact pl
    · show ev σ isBYTE = _; rw [P.tok.1]; simp [B]
    · show ev σ isHALT = _; rw [P.tok.2.1]; simp [B]
    · show ev σ isTCC = _; rw [P.tok.2.2]; simp [B]

/-- the first token of a division: the number of the first digit, or nothing if there is no register to write -/
theorem say_start (hj : j = 0) (ht8 : 8 ≤ t) (hn : s.n ≠ 63) (hu : oper E s ∈ M.divOps) {k : Tok}
    (hk : k = if M.rdOf (word E s) = 0 then ⟨M.fNT, 0⟩ else ⟨M.fQS, M.firstDigit (oper E s) (opA E s) (opB E s)⟩) : Tells σ k := by
  subst hj
  have S := P.spot ht8
  rw [show decide (s.n = 63) = false by simp [hn]] at S
  have k22 := kind_div _ hu
  by_cases hr : M.rdOf (word E s) = 0
  · rw [ite_eq_left hr] at hk; subst hk
    refine S.plain0 (some false) none none (one_fact (by rw [P.rd_any, B_false (by simpa using hr)]; simp [B])) no_fact no_fact 8 ?_ rfl rfl
    rw [k22]; decide +kernel
  · rw [ite_eq_right hr] at hk; subst hk
    refine (S.sees (some true) none none none none (one_fact (by rw [P.rd_any, B_true hr]; simp [B])) no_fact no_fact no_fact no_fact).tells S.own S.reads 7 ?_
      (pay := row (d1 k0bId) 0 4) rfl ?_
    · rw [k22]; decide +kernel
    · have hb : Bits σ (d1 k0bId) 4 (M.firstDigit (oper E s) (opA E s) (opB E s)) := fun i hi => by
        unfold d1; rw [ev_dim]; exact P.divIn.k0 hi
      have := pay_row hb 0 4 (by norm_num)
      have h8 := M.firstDigit_le (oper E s) (opA E s) (opB E s)
      rwa [show M.firstDigit (oper E s) (opA E s) (opB E s) / 2 ^ 0 % 2 ^ 4 = M.firstDigit (oper E s) (opA E s) (opB E s) by omega] at this

/-- a digit token: with the quotient so far in the register, its place and its value -/
theorem say_digit (hn : s.n ≠ 63) (hj : 1 ≤ j) (hj12 : j < 12) (hu : oper E s ∈ M.divOps) (hrd : M.rdOf (word E s) ≠ 0) (hv : v = 0) (ht8 : t < 8)
    (hq : q = quotAt (absV (oper E s) (opA E s).toNat) (absV (oper E s) (opB E s).toNat) t) :
    Tells σ ⟨M.fQD, 16 * t + M.quotDigit (oper E s) (opA E s) (opB E s) t⟩ := by
  subst hv
  obtain ⟨x, R⟩ := P.some_res
  have K := P.knows hn hu hrd (dg := true) (s15 := decide (Fits 14 x)) (s30 := decide (Fits 29 x)) (by rw [P.next_val, B_true ht8]; simp [B])
    (by rw [R.s15]; exact B_congr (by simp)) (by rw [R.s30]; exact B_congr (by simp))
  refine tells_of P.one P.own P.reads K 9 (chk_digit j hj12 hj _ _) (pay := row digitF 0 4 ++ row digitNo 0 3) rfl ?_
  have hd := M.quotDigit_lt (oper E s) (opA E s) (opB E s) t
  have dig : ∀ i, ev σ (digitF i) = B ((M.quotDigit (oper E s) (opA E s) (opB E s) t).testBit i = true) := fun i => P.divIn.digit_step ht8 hq i
  have plc : ∀ i, ev σ (digitNo i) = B (t.testBit i = true) := fun i => by rw [P.no_val i]; exact B_congr (by simp [ht8])
  intro i _
  show ev σ ((row digitF 0 4 ++ row digitNo 0 3).getD i []) = B ((16 * t + M.quotDigit (oper E s) (opA E s) (opB E s) t).testBit i = true)
  rw [show 16 * t = 2 ^ 4 * t by norm_num, Nat.testBit_two_pow_mul_add _ (show M.quotDigit (oper E s) (opA E s) (opB E s) t < 2 ^ 4 by norm_num; exact hd)]
  by_cases h4 : i < 4
  · rw [ite_eq_left h4]
    have : (row digitF 0 4 ++ row digitNo 0 3).getD i [] = digitF i := by interval_cases i <;> rfl
    rw [this]; exact dig i
  · rw [ite_eq_right h4]
    by_cases h7 : i < 7
    · have : (row digitF 0 4 ++ row digitNo 0 3).getD i [] = digitNo (i - 4) := by interval_cases i <;> rfl
      rw [this]; exact plc (i - 4)
    · rw [List.getD_eq_default _ _ (by simp; omega), ev_nil, B_false]
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show t < 2 ^ 3 by norm_num; exact ht8) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp

/-- a token of the result of a division -/
theorem say_value (hn : s.n ≠ 63) (hj : 1 ≤ j) (hj12 : j < 12) (hu : oper E s ∈ M.divOps) (hrd : M.rdOf (word E s) ≠ 0) (ht8 : 8 ≤ t)
    (hq : q = quotAt (absV (oper E s) (opA E s).toNat) (absV (oper E s) (opB E s).toNat) 8) {k : Tok}
    (hk : (M.valRec (divSpec (oper E s) (opA E s) (opB E s)))[v]? = some k) : Tells σ k := by
  have hu' : oper E s ∈ opsDIV := hu
  have R := P.res_div hu' hq
  set x := divSpec (oper E s) (opA E s) (opB E s) with hxd
  have hx := x.isLt
  have K : ∀ s15 s30 : Bool, (Fits 14 x.toNat ↔ s15 = true) → (Fits 29 x.toNat ↔ s30 = true) → Knows σ litForms (look (seenDiv j v false s15 s30)) := fun s15 s30 h1 h2 =>
    P.knows hn hu hrd (dg := false) (by rw [P.next_val, B_false (by omega)]; simp [B]) (by rw [R.s15]; exact B_congr h1) (by rw [R.s30]; exact B_congr h2)
  have p0 := pay_row R.val 0 15 (by norm_num)
  have p1 := pay_row R.val 15 15 (by norm_num)
  have p2 := pay_row R.val 30 2 (by norm_num)
  rw [show x.toNat / 2 ^ 0 % 2 ^ 15 = x.toNat % 32768 by omega] at p0
  rw [show x.toNat / 2 ^ 15 % 2 ^ 15 = x.toNat / 32768 % 32768 by omega] at p1
  rw [show x.toNat / 2 ^ 30 % 2 ^ 2 = x.toNat / 1073741824 by omega] at p2
  have say := fun s15 s30 h1 h2 => tells_of P.one P.own P.reads (K s15 s30 h1 h2)
  have ck := chk_value j hj12 hj
  unfold M.valRec at hk
  by_cases a : (x.setWidth 15).signExtend 32 = x
  · have fa := (fits_iff (by norm_num) (by norm_num) x).mp a
    rw [ite_eq_left a] at hk
    match v, hk, say, ck with
    | 0, hk, say, ck =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
      by_cases b : Fits 29 x.toNat
      · exact say true true (by simp [fa]) (by simp [b]) 10 (ck true true).1 (pay := row (d1 valId) 0 15) rfl p0
      · exact say true false (by simp [fa]) (by simp [b]) 10 (ck true false).1 (pay := row (d1 valId) 0 15) rfl p0
    | v + 1, hk, say, ck => simp at hk
  · have fa : ¬Fits 14 x.toNat := fun hh => a ((fits_iff (by norm_num) (by norm_num) x).mpr hh)
    rw [ite_eq_right a] at hk
    by_cases b : (x.setWidth 30).signExtend 32 = x
    · have fb := (fits_iff (by norm_num) (by norm_num) x).mp b
      rw [ite_eq_left b] at hk
      match v, hk, say, ck with
      | 0, hk, say, ck =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact say false true (by simp [fa]) (by simp [fb]) 11 (ck false true).1 (pay := row (d1 valId) 0 15) rfl p0
      | 1, hk, say, ck =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact say false true (by simp [fa]) (by simp [fb]) 12 (ck false true).2.1 (pay := row (d1 valId) 15 15) rfl p1
      | v + 2, hk, say, ck => simp at hk
    · have fb : ¬Fits 29 x.toNat := fun hh => b ((fits_iff (by norm_num) (by norm_num) x).mpr hh)
      rw [ite_eq_right b] at hk
      match v, hk, say, ck with
      | 0, hk, say, ck =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact say false false (by simp [fa]) (by simp [fb]) 11 (ck false false).1 (pay := row (d1 valId) 0 15) rfl p0
      | 1, hk, say, ck =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact say false false (by simp [fa]) (by simp [fb]) 13 (ck false false).2.1 (pay := row (d1 valId) 15 15) rfl p1
      | 2, hk, say, ck =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        exact say false false (by simp [fa]) (by simp [fb]) 14 (ck false false).2.2 (pay := row (d1 valId) 30 2) rfl p2
      | v + 3, hk, say, ck => simp at hk

/-! ### every place -/

/-- One position of a multiplication, a division or a shifted addition.  Let a run stand at place `j` of the record of one step `stepM`.  For a division with
a register to write, `DivAt` says which digit follows and which number stands in the quotient register; for all other steps no digit follows.  Then the machine
says next the token that the step writes at this place. -/
theorem position {r : M.Step} (hr : M.stepM E s = some r)
    (hT : s.n = 63 ∨ oper E s ∉ M.divOps ∨ M.rdOf (word E s) = 0 → 8 ≤ t)
    (hD : s.n ≠ 63 → oper E s ∈ M.divOps → M.rdOf (word E s) ≠ 0 → DivAt (oper E s) (opA E s) (opB E s) j v t q)
    {k : Tok} (ht : r.toks[j]? = some k) : Tells σ k := by
  have hcases := M.stepM_cases hr
  by_cases hn : s.n = 63
  · rcases hcases with h | h | h
    · exact P.say_refresh (hT (Or.inl hn)) hn h ht
    · exact absurd hn h.1
    · exact absurd hn h.1
  have hops : oper E s ∈ M.mulOps ∨ oper E s ∈ M.divOps := by
    have : ∀ u ∈ mOps, u ∈ M.mulOps ∨ u ∈ M.divOps := by decide
    exact this _ P.op
  rcases hcases with h | ⟨_, hu, x, hx, rfl⟩ | ⟨_, hu, rfl⟩
  · rw [M.step_none hn hops] at h; simp at h
  · have hnd : oper E s ∉ M.divOps := by
      have : ∀ u ∈ M.mulOps, u ∉ M.divOps := by decide
      exact this _ hu
    exact P.say_mul (hT (Or.inr (Or.inl hnd))) hn hu hx ht
  · change (M.finishDiv s (oper E s) (M.rdOf (word E s)) (opA E s) (opB E s) (divSpec (oper E s) (opA E s) (opB E s))).toks[j]? = some k at ht
    unfold M.finishDiv at ht
    by_cases hr0 : M.rdOf (word E s) = 0
    · rw [ite_eq_left hr0] at ht
      have ht8 := hT (Or.inr (Or.inr hr0))
      have hj0 : j = 0 := by
        by_contra hne
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        simp at ht
      refine P.say_start hj0 ht8 hn hu ?_
      rw [hj0] at ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      rw [ite_eq_left hr0]; exact ht.symm
    · rw [ite_eq_right hr0] at ht
      change (M.digitRec (oper E s) (opA E s) (opB E s) ++ M.valRec (divSpec (oper E s) (opA E s) (opB E s)))[j]? = some k at ht
      rw [M.div_tok] at ht
      have h8 := M.firstDigit_le (oper E s) (opA E s) (opB E s)
      have hlen : ∀ x : Word, (M.valRec x).length ≤ 3 := by intro x; unfold M.valRec; split_ifs <;> simp
      rcases hD hn hu hr0 with ⟨h0, ht8⟩ | ⟨h1, h2, hv, h3, hq⟩ | ⟨h1, hv, ht8, hq⟩
      · refine P.say_start h0 ht8 hn hu ?_
        rw [ite_eq_left h0] at ht
        simp only [Option.some.injEq] at ht
        rw [ite_eq_right hr0]; exact ht.symm
      · rw [ite_eq_right (by omega)] at ht
        by_cases hc : j ≤ 8 - M.firstDigit (oper E s) (opA E s) (opB E s)
        · rw [ite_eq_left hc] at ht
          simp only [Option.some.injEq] at ht
          rw [← h3] at ht hq
          rw [← ht]
          exact P.say_digit hn h1 (by omega) hu hr0 hv (by omega) hq
        · rw [ite_eq_right hc] at ht
          have e : j = 9 - M.firstDigit (oper E s) (opA E s) (opB E s) := by omega
          have e8 : M.firstDigit (oper E s) (opA E s) (opB E s) + (j - 1) = 8 := by omega
          rw [show j - (9 - M.firstDigit (oper E s) (opA E s) (opB E s)) = v by omega] at ht
          exact P.say_value hn h1 (by omega) hu hr0 (by omega) (by rw [e8] at hq; exact hq) ht
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hv] at ht
        have hv3 : v < 3 := by
          by_contra hh
          rw [List.getElem?_eq_none (le_trans (hlen _) (by omega))] at ht; simp at ht
        exact P.say_value hn (by omega) (by omega) hu hr0 ht8 hq ht

end PosM

end Chip
