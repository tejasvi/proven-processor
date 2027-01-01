/-
Sha.Numbers: the numbers that a text of the machine's tokens writes, and the text of the hash program.
-/
import Sha.Main
import Chip.Follow

namespace Chip

open M (Tok Word)

/-! ### reading the numbers of a text -/

/-- The numbers that a text of the machine's tokens writes, one after the other.  A number is written in pieces of 15 bits, the lowest first: pieces `V`, kept in `p`, and a last piece, which says how
many there are: `F0` (one piece, 15 bits), `F1` (two, 30 bits) or `F2` (three, 32 bits); a number of 15 or 30 bits is extended by its sign.  Every other token, such as the record of a jump or a store,
writes no number. -/
def readNumbers (p : List ℕ) : List Tok → List Word
  | [] => []
  | t :: ts =>
    if t.fam = M.fV then readNumbers (p ++ [t.pay]) ts
    else if t.fam = M.fF0 then (BitVec.ofNat 15 t.pay).signExtend 32 :: readNumbers [] ts
    else if t.fam = M.fF1 then (BitVec.ofNat 30 (p.getD 0 0 + 2 ^ 15 * t.pay)).signExtend 32 :: readNumbers [] ts
    else if t.fam = M.fF2 then BitVec.ofNat 32 (p.getD 0 0 + 2 ^ 15 * p.getD 1 0 + 2 ^ 30 * t.pay) :: readNumbers [] ts
    else readNumbers [] ts
def numbers (l : List Tok) : List Word := readNumbers [] l

/-- the record of a value writes this value -/
theorem numbers_value (v : Word) (l : List Tok) : numbers (M.valRec v ++ l) = v :: numbers l := by
  have hv := v.isLt
  unfold numbers M.valRec
  split_ifs with h1 h2
  · show (BitVec.ofNat 15 (v.toNat % 32768)).signExtend 32 :: _ = _
    have : BitVec.ofNat 15 (v.toNat % 32768) = v.setWidth 15 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
    rw [this, h1]; rfl
  · show (BitVec.ofNat 30 (v.toNat % 32768 + 2 ^ 15 * (v.toNat / 32768 % 32768))).signExtend 32 :: _ = _
    have : BitVec.ofNat 30 (v.toNat % 32768 + 2 ^ 15 * (v.toNat / 32768 % 32768)) = v.setWidth 30 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]; omega
    rw [this, h2]; rfl
  · show BitVec.ofNat 32 (v.toNat % 32768 + 2 ^ 15 * (v.toNat / 32768 % 32768) + 2 ^ 30 * (v.toNat / 1073741824)) :: _ = _
    have : BitVec.ofNat 32 (v.toNat % 32768 + 2 ^ 15 * (v.toNat / 32768 % 32768) + 2 ^ 30 * (v.toNat / 1073741824)) = v := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    rw [this]; rfl

/-- a text that is empty or ends with a token that is no piece `V`: no number is open at its end -/
def Done (l : List Tok) : Prop := l = [] ∨ ∃ a t, l = a ++ [t] ∧ t.fam ≠ M.fV

theorem read_append (a b : List Tok) : ∀ p, ∃ q, readNumbers p (a ++ b) = readNumbers p a ++ readNumbers q b ∧ ((∃ c t, a = c ++ [t] ∧ t.fam ≠ M.fV) → q = []) ∧ (a = [] → q = p) := by
  induction a with
  | nil => intro p; exact ⟨p, rfl, fun ⟨c, t, h, _⟩ => by simp at h, fun _ => rfl⟩
  | cons x a ih =>
    intro p
    have tail : (∃ c t, x :: a = c ++ [t] ∧ t.fam ≠ M.fV) → a = [] ∧ x.fam ≠ M.fV ∨ ∃ c t, a = c ++ [t] ∧ t.fam ≠ M.fV := by
      rintro ⟨c, t, h, ht⟩
      cases c with
      | nil => simp only [List.nil_append, List.cons.injEq] at h; exact Or.inl ⟨h.2, h.1 ▸ ht⟩
      | cons y c => simp only [List.cons_append, List.cons.injEq] at h; exact Or.inr ⟨c, t, h.2, ht⟩
    -- the pieces that are kept behind the token `x`
    have go : ∀ p', (x.fam ≠ M.fV → p' = []) → ∃ q, readNumbers p' (a ++ b) = readNumbers p' a ++ readNumbers q b ∧ ((∃ c t, x :: a = c ++ [t] ∧ t.fam ≠ M.fV) → q = []) := by
      intro p' hp
      obtain ⟨q, h1, h2, h3⟩ := ih p'
      refine ⟨q, h1, fun h => ?_⟩
      rcases tail h with ⟨h4, h5⟩ | h4
      · rw [h3 h4, hp h5]
      · exact h2 h4
    rw [List.cons_append, readNumbers, readNumbers]
    by_cases h0 : x.fam = M.fV
    · obtain ⟨q, h1, h2⟩ := go (p ++ [x.pay]) fun h => absurd h0 h
      rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨q, h1, h2, by simp⟩
    · obtain ⟨q, h1, h2⟩ := go [] fun _ => rfl
      rw [ite_eq_right h0, ite_eq_right h0]
      by_cases h3 : x.fam = M.fF0
      · rw [ite_eq_left h3, ite_eq_left h3, h1]; exact ⟨q, rfl, h2, by simp⟩
      rw [ite_eq_right h3, ite_eq_right h3]
      by_cases h4 : x.fam = M.fF1
      · rw [ite_eq_left h4, ite_eq_left h4, h1]; exact ⟨q, rfl, h2, by simp⟩
      rw [ite_eq_right h4, ite_eq_right h4]
      by_cases h5 : x.fam = M.fF2
      · rw [ite_eq_left h5, ite_eq_left h5, h1]; exact ⟨q, rfl, h2, by simp⟩
      · rw [ite_eq_right h5, ite_eq_right h5, h1]; exact ⟨q, rfl, h2, by simp⟩

/-- behind a text with no open number the numbers of the next text follow -/
theorem numbers_append {a : List Tok} (h : Done a) (b : List Tok) : numbers (a ++ b) = numbers a ++ numbers b := by
  obtain ⟨q, h1, h2, h3⟩ := read_append a b []
  have : q = [] := by rcases h with h | h; · exact h3 h
                      · exact h2 h
  unfold numbers; rw [h1, this]

theorem Done.append {a b : List Tok} (ha : Done a) (hb : Done b) : Done (a ++ b) := by
  rcases hb with rfl | ⟨c, t, rfl, h⟩
  · rwa [List.append_nil]
  · exact Or.inr ⟨a ++ c, t, by rw [List.append_assoc], h⟩

theorem done_value (v : Word) : Done (M.valRec v) := by
  unfold M.valRec
  split_ifs
  · exact Or.inr ⟨[], _, rfl, by show M.fF0 ≠ M.fV; decide⟩
  · exact Or.inr ⟨[_], _, rfl, by show M.fF1 ≠ M.fV; decide⟩
  · exact Or.inr ⟨[_, _], _, rfl, by show M.fF2 ≠ M.fV; decide⟩
theorem done_one {t : Tok} (h : t.fam ≠ M.fV) : Done [t] := Or.inr ⟨[], t, rfl, h⟩

/-- no record of the machine leaves a number open -/
theorem done_step {E : M.Env} {s : M.State} {r : M.Step} (h : M.stepM E s = some r) : Done r.toks := by
  rcases M.stepM_cases h with h | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases M.step_rec h with
    | refresh _ => exact done_one (by show M.fR ≠ M.fV; decide)
    | value v _ _ _ => exact done_value v
    | silent _ => exact done_one (by show M.fNT ≠ M.fV; decide)
    | goto w _ _ => exact done_one (by show M.fJ ≠ M.fV; decide)
    | call w _ _ => exact done_one (by show M.fJ ≠ M.fV; decide)
    | word _ _ _ => exact done_one (by show (if _ then M.fST0 else M.fST1) ≠ M.fV; split_ifs <;> decide)
    | part m _ _ _ => exact Or.inr ⟨[_, _, _], _, rfl, by show (if _ then M.fSS0 else M.fSS1) ≠ M.fV; split_ifs <;> decide⟩
    | fault c _ => exact Or.inr ⟨_, ⟨M.fHALT, 0⟩, rfl, by show M.fHALT ≠ M.fV; decide⟩
    | halt _ _ => exact done_one (by show M.fHALT ≠ M.fV; decide)
  · unfold M.finish; split_ifs
    · exact done_one (by show M.fNT ≠ M.fV; decide)
    · exact done_value v
  · unfold M.finishDiv; split_ifs
    · exact done_one (by show M.fNT ≠ M.fV; decide)
    · rcases done_value (divSpec (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc)))) with h | ⟨a, t, h, ht⟩
      · exfalso; unfold M.valRec at h; split_ifs at h
      · exact Or.inr ⟨_ ++ a, t, by show _ ++ M.valRec _ = _; rw [h, List.append_assoc], ht⟩

theorem done_said {E : M.Env} {s0 s : M.State} {l : List Tok} (h : Said E s0 l s) : Done l := by
  induction h with
  | start => exact Or.inl rfl
  | step _ _ hr _ ih => exact ih.append (done_step hr)

/-! ### the record of a load -/

theorem code_index {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (ha : s.anchor < 65536) (hn : s.n ≤ 63) (hc : Step32.isCode σ.pc = true) : s.anchor + s.n < 65536 := by
  unfold Step32.isCode at hc
  rw [R.pc] at hc; unfold codeAddr at hc
  simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq] at hc
  omega

/-- a word is loaded into a register other than 0: the record is the record of the loaded value -/
theorem Same.load_record {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hn : s.n ≠ 63) (hc : s.anchor + s.n < 65536) {u : Bool} {rd a : Step32.Reg} {imm : BitVec 12}
    (hw : Step32.decode (σ.load32 σ.pc) = .inst (.load .word u rd a imm)) (hrd : rd ≠ 0) (al : Step32.aligned .word (σ.x a + imm.signExtend 32) = true)
    (hr : (Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32)) = true) :
    M.opOf (E.rom s.pc) ∈ runOps ∧ ∃ r s', M.stepM E s = some r ∧ r.next = some s' ∧ r.toks = M.valRec (σ.load .word u (σ.x a + imm.signExtend 32)) := by
  have w0 := R.word hc hw (inst_not_own hw)
  have n : loadNum .word u < 128 := by cases u <;> decide
  have F := pack_fields n rd.isLt a.isLt (imm_parts imm).1 (imm_parts imm).2
  have w' : E.rom s.pc = pack (loadNum .word u) rd.toNat a.toNat (imm.toNat % 32) (imm.toNat / 32) := w0
  rw [← w'] at F
  have h := step_load hn F (e := σ.x a + imm.signExtend 32) (by rw [imm_of imm F, R.reg a])
  have h1 : (σ.x a + imm.signExtend 32).toNat % Step32.Width.word.bytes = 0 := by simpa [Step32.aligned] using al
  rw [ite_eq_right (not_not.mpr h1), R.read (by rw [hr]; rfl)] at h
  refine ⟨by rw [F.op]; cases u <;> decide, _, _, h, finish_next _ _ _, ?_⟩
  show (M.finish s rd.toNat (M.lane _ _ _ _)).toks = _
  rw [← load_lane σ _ .word u h1]
  unfold M.finish
  rw [ite_eq_right fun e => hrd (by apply BitVec.eq_of_toNat_eq; rw [e]; rfl)]

/-- one such step of the machine, with the refresh of the counter in front when it is due: the numbers of its text are the loaded value -/
theorem Same.one_load {E : M.Env} {s : M.State} {σ σ' : Step32.State} (R : Same E s σ) (ha : s.anchor < 65536) (hn : s.n ≤ 63) (h : Step32.step σ = .next σ') (hc : Step32.isCode σ.pc = true)
    (hin : Step32.isCode σ'.pc = true) {u : Bool} {rd a : Step32.Reg} {imm : BitVec 12} (hw : Step32.decode (σ.load32 σ.pc) = .inst (.load .word u rd a imm)) (hrd : rd ≠ 0)
    (al : Step32.aligned .word (σ.x a + imm.signExtend 32) = true) (hr : (Step32.isRam (σ.x a + imm.signExtend 32) || Step32.isRodata (σ.x a + imm.signExtend 32)) = true) :
    ∃ m s', Said E s m s' ∧ (Same E s' σ' ∧ s'.anchor < 65536 ∧ s'.n ≤ 63) ∧ m.length ≤ 13 ∧ numbers m = [σ.load .word u (σ.x a + imm.signExtend 32)] := by
  have hc' := code_index R ha hn hc
  obtain ⟨m, s', one, sd, K, len⟩ := R.one ha hn h hc hin
  refine ⟨m, s', sd, K, len, ?_⟩
  have val : ∀ v, numbers (M.valRec v) = [v] := fun v => by have := numbers_value v []; rwa [List.append_nil] at this
  cases one with
  | plain h63 h1 h2 =>
    obtain ⟨_, r, _, k1, _, k3⟩ := R.load_record h63 hc' hw hrd al hr
    rw [h1] at k1; simp only [Option.some.injEq] at k1; subst k1
    rw [k3, val]
  | refreshed h63 h1 h2 =>
    have R1 := R.refresh hc'
    have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc'
    obtain ⟨_, r, _, k1, _, k3⟩ := R1.load_record (by show (0 : ℕ) ≠ 63; decide) (by show s.pc + 0 < 65536; omega) hw hrd al hr
    rw [h1] at k1; simp only [Option.some.injEq] at k1; subst k1
    show numbers ([⟨M.fR, s.pc⟩] ++ _) = _
    rw [numbers_append (done_one (by show M.fR ≠ M.fV; decide)), k3, val]; rfl

end Chip

namespace Sha

open Chip
open M (Tok)

/-! ### the text of the hash program -/

/-- the address of `ebreak`, the last word of the program -/
def stopAt : Word := 0x4021c

/-- **The text that the machine writes for a message `m` of at most 55 bytes.**  The machine state `s0` holds the start `σ` of the program.  The text `w` are the records of the 4,733 instructions, then the
fault record of `ebreak`; its last eight numbers are the digest. -/
theorem hash_text {m : List Byte} (hm : m.length ≤ 55) {E : M.Env} {s0 : M.State} {σ : Step32.State} (R : Same E s0 σ) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (h : Starts m σ) :
    ∃ (l : List Tok) (s : M.State), Said E s0 l s ∧ M.opOf (E.rom s.pc) ∈ runOps ∧ M.stepM E s = some ⟨faultToks 1 stopAt, none⟩ ∧ l.length ≤ 13 * 4733 + 1 ∧
      ∃ before, numbers (l ++ faultToks 1 stopAt) = before ++ sha256 m := by
  obtain ⟨t, r0, st, stop, pcs, regs⟩ := hashes hm h
  have code : ∀ k, k ≤ 8 → Step32.isCode (t k).pc = true := fun k hk => by
    rw [(pcs k hk).1]; unfold Step32.isCode; rw [at_toNat (by omega)]; simp; omega
  obtain ⟨l0, s1, A, R1, a1, n1, len⟩ := R.run 4725 ha hn r0 (code 0 (by omega))
  -- the eight loads
  have dig : (sha256 m).length = 8 := by rw [sha256_one hm]; rfl
  have eight : ∀ k, k ≤ 8 → ∃ l s, Said E s0 (l0 ++ l) s ∧ (Same E s (t k) ∧ s.anchor < 65536 ∧ s.n ≤ 63) ∧ l.length ≤ 13 * k ∧ numbers l = (sha256 m).take k ∧ Done l := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], s1, by rw [List.append_nil]; exact A, ⟨R1, a1, n1⟩, by simp, rfl, Or.inl rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, s, B, ⟨K, a2, n2⟩, len2, num, dn⟩ := ih (by omega)
      obtain ⟨pc, F⟩ := pcs k (by omega)
      have e : t k = ⟨(t k).reg, at' (127 + k), (t k).mem⟩ := by rw [← pc]
      obtain ⟨w, hw, hd⟩ := decode_at (loads_at k (by omega))
      have hw : (t k).load32 (t k).pc = w := by rw [pc]; exact F.code _ _ hw
      obtain ⟨n0, _, _⟩ := ra_low (show k < 8 by omega)
      have ad : (t k).x 0 + (BitVec.ofNat 12 (256 + 4 * k)).signExtend 32 = adr (256 + 4 * k) := by
        show (0 : Word) + sx _ = _; rw [offs_at k (by omega)]; exact BitVec.zero_add _
      have t4 : (adr (256 + 4 * k)).toNat = 256 + 4 * k := adr_toNat (by omega)
      have al : Step32.aligned .word ((t k).x 0 + (BitVec.ofNat 12 (256 + 4 * k)).signExtend 32) = true := by
        rw [ad]; show decide ((adr (256 + 4 * k)).toNat % 4 = 0) = true; rw [t4]; exact decide_eq_true (by omega)
      have ram : (Step32.isRam ((t k).x 0 + (BitVec.ofNat 12 (256 + 4 * k)).signExtend 32) || Step32.isRodata ((t k).x 0 + (BitVec.ofNat 12 (256 + 4 * k)).signExtend 32)) = true := by
        rw [ad]; show (decide ((adr (256 + 4 * k)).toNat < 0x8000) || _) = true; rw [t4, decide_eq_true (by omega)]; rfl
      obtain ⟨m', s', B', K', len', num'⟩ := K.one_load a2 n2 (st k (by omega)) (code k (by omega)) (code (k + 1) (by omega)) (by rw [hw]; exact hd) n0 al ram
      -- what is loaded is word `k` of the digest
      have v : (t k).load .word false ((t k).x 0 + (BitVec.ofNat 12 (256 + 4 * k)).signExtend 32) = (sha256 m).getD k 0 := by
        rw [← regs k (by omega) (k + 1) (by omega) (by omega)]
        have s0 := st k (by omega)
        rw [e, step_at F.code (loads_at k (by omega)), exec_can (can_load (n := 256 + 4 * k) (by show (0 : Word) + sx _ = _; rw [offs_at k (by omega)]; exact BitVec.zero_add _) (by omega)
          (Or.inl (by omega)))] at s0
        injection s0 with s0
        rw [← s0]
        show _ = put (t k).reg (ra k) _ (ra k)
        unfold put; rw [ite_eq_right n0, ite_eq_left rfl]; rfl
      refine ⟨l ++ m', s', by rw [← List.append_assoc]; exact B.trans B', K', by rw [List.length_append]; omega, ?_, dn.append (done_said B')⟩
      rw [numbers_append dn, num, num', v, List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨l, s, B, ⟨K, a2, n2⟩, len2, num, dn⟩ := eight 8 le_rfl
  -- the end
  obtain ⟨pc, F⟩ := pcs 8 le_rfl
  have pe : (t 8).pc = stopAt := by rw [pc]; decide
  have word : (t 8).load32 (t 8).pc = 0x00100073 := by rw [pc]; exact F.code 135 _ (by decide +kernel)
  have hs : Stops (t 8) 1 := Or.inl ⟨.breakpoint, stop, by decide, by rw [word]; decide, rfl⟩
  obtain ⟨s2, C, _, op, e⟩ := B.ends K (code_index K a2 n2 (code 8 le_rfl)) hs
  rw [pe] at e
  have no : numbers (refreshOf s ++ faultToks 1 stopAt) = [] := by
    have f : numbers (faultToks 1 stopAt) = [] := by decide
    unfold refreshOf; split_ifs
    · rw [numbers_append (done_one (by show M.fR ≠ M.fV; decide)), f]; rfl
    · exact f
  refine ⟨_, s2, C, op, e, ?_, numbers l0, ?_⟩
  · have := refreshOf_len s
    simp only [List.length_append]; omega
  · rw [List.append_assoc, List.append_assoc, numbers_append (done_said A), numbers_append dn, num, no, List.append_nil, List.take_of_length_le (by omega)]

end Sha
