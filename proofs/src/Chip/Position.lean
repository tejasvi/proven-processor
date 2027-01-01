/-
Chip.Position: one position of a run.  Whatever the instruction, the registers, the memories and the place in the record are, the machine says next
the token that the machine on tokens writes at this place.
-/
import Chip.PosReads

open scoped BigOperators

namespace Chip

open M (Tok Word)

variable {σ : Val}

/-! ### ranges of the operations with faults -/

theorem MisLoad.op {u e : ℕ} (h : MisLoad u e) : 23 ≤ u ∧ u ≤ 27 := by revert h; unfold MisLoad uLH uLHU uLW; omega
theorem MisStore.op {u e : ℕ} (h : MisStore u e) : 28 ≤ u ∧ u ≤ 30 := by revert h; unfold MisStore uSH uSW; omega
theorem IsLoad.op {u : ℕ} (h : IsLoad u) : 23 ≤ u ∧ u ≤ 27 := by revert h; unfold IsLoad uLB uLH uLW uLBU uLHU; omega
theorem IsStore.op {u : ℕ} (h : IsStore u) : 28 ≤ u ∧ u ≤ 30 := by revert h; unfold IsStore uSB uSH uSW; omega
theorem branch_op {u : ℕ} (h : u ∈ opsBR) : 31 ≤ u ∧ u ≤ 36 := by
  simp only [opsBR, List.mem_cons, List.not_mem_nil, or_false, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU] at h; omega
theorem BadJump.op {u e : ℕ} {bad t : Prop} (h : BadJump u e bad t) (ht : t → u ∈ opsBR) : 31 ≤ u ∧ u ≤ 38 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · rw [show uJALR = 38 from rfl] at h; clear ht; omega
  · rw [show uJAL = 37 from rfl] at h; clear ht; omega
  · have := branch_op (ht h); clear h ht; omega

/-- no fault, when none of the eight conditions holds -/
theorem FaultIs.none_of {u e : ℕ} {bad t q : Prop} {c : ℕ} (h : FaultIs u e bad t q c) (h0 : u ≠ uILLEGAL) (h1 : u ≠ uEBREAK) (h2 : ¬MisLoad u e)
    (h3 : ¬MisStore u e) (h4 : ¬OutLoad u e) (h5 : ¬OutStore u e) (h6 : ¬BadJump u e bad t) (h7 : ¬q) : c = 8 := by
  have a0 : c ≠ 0 := fun hh => h0 (h.c0.mpr hh)
  have a1 : c ≠ 1 := fun hh => h1 (h.c1.mpr hh)
  have a2 : c ≠ 2 := fun hh => h2 (h.c2.mpr hh)
  have a3 : c ≠ 3 := fun hh => h3 (h.c3.mpr hh)
  have a4 : c ≠ 4 := fun hh => h4 (h.c4.mpr hh)
  have a5 : c ≠ 5 := fun hh => h5 (h.c5.mpr hh)
  have a6 : c ≠ 6 := fun hh => h6 (h.c6.mpr hh)
  have a7 : c ≠ 7 := fun hh => h7 (h.c7.mpr hh)
  have a8 := h.le
  clear h h0 h1 h2 h3 h4 h5 h6 h7
  omega

/-- an operation that can have no fault: registers, constants, FENCE -/
theorem FaultIs.quiet {u e : ℕ} {bad t q : Prop} {c : ℕ} (h : FaultIs u e bad t q c) (ht : t → u ∈ opsBR) (hq : q → u = uECALL) (hu : (1 ≤ u ∧ u ≤ 22) ∨ u = 41) : c = 8 := by
  refine h.none_of ?_ ?_ (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · rw [show uILLEGAL = 0 from rfl]; clear h ht; omega
  · rw [show uEBREAK = 40 from rfl]; clear h ht; omega
  · have := x.op; clear h ht x; omega
  · have := x.op; clear h ht x; omega
  · have := x.1.op; clear h ht x; omega
  · have := x.1.op; clear h ht x; omega
  · have := x.op ht; clear h ht x; omega
  · have := hq x; rw [show uECALL = 39 from rfl] at this; clear h ht hq x; omega

/-- the tokens of an instruction that writes a value -/
theorem Spot.finish {u j : ℕ} (h : Spot σ u j false false) (hk : kindOf u = 15) {s : M.State} {rd : ℕ} {v : Word} (hr : ev σ rdAny = B (rd ≠ 0))
    (R : Res σ v.toNat) {t : Tok} (ht : (M.finish s rd v).toks[j]? = some t) : Tells σ t := by
  unfold M.finish at ht
  by_cases h0 : rd = 0
  · rw [ite_eq_left h0] at ht
    match j, h, ht with
    | 0, h, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      exact h.noReg hk (by rw [hr, B_false (by simpa using h0)])
    | j + 1, h, ht => simp at ht
  · rw [ite_eq_right h0] at ht
    exact h.value hk (by rw [hr, B_true h0]) R ht

namespace PosIn
variable {E : M.Env} {s : M.State} {j : ℕ} (P : PosIn σ E s j)
include P

/-- a fault: its record -/
theorem stops (hn : s.n ≠ 63) {e c : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) (hF : FaultIs (oper E s) e (M.badOf (word E s) = true) (Goes E s) (OddCall E s) c)
    (h8 : c < 8) (hk : kindOf (oper E s) ∈ [0, 15, 28, 31, 32, 33, 36, 37]) {t : Tok} (ht : (M.stop s c).toks[j]? = some t) : Tells σ t := by
  have S := P.spot he h32 hF
  have b := (P.fault he h32 hF).2
  rw [ite_eq_left h8] at b
  rw [show decide (s.n = 63) = false by simp [hn], show decide (c < 8) = true by simp [h8]] at S
  exact S.fault hk b h8 P.w (Nat.mod_lt _ (by norm_num)) ht

/-- no fault -/
theorem calm (hn : s.n ≠ 63) {e : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) (hF : FaultIs (oper E s) e (M.badOf (word E s) = true) (Goes E s) (OddCall E s) 8) :
    Spot σ (oper E s) j false false := by
  have S := P.spot he h32 hF
  rwa [show decide (s.n = 63) = false by simp [hn], show decide (8 < 8) = false by simp] at S

omit P in
/-- the step of an instruction, with its fields named -/
theorem step_eq (E : M.Env) (s : M.State) (hn : s.n ≠ 63) : M.step E s =
    (match M.alu (oper E s) (opA E s) (opB E s) (opC E s) with
    | some v => some (M.finish s (M.rdOf (word E s)) v)
    | none =>
    match M.cond (oper E s) (opA E s) (opB E s) with
    | some t => some (if t then (if M.badOf (word E s) then M.stop s 6 else ⟨[⟨M.fJ, (s.pc + M.boffOf (word E s)) % 65536⟩],
          some (s.jump ((s.pc + M.boffOf (word E s)) % 65536))⟩) else ⟨[⟨M.fNT, 0⟩], some s.next⟩)
    | none =>
    match M.loadSize (oper E s) with
    | some (k, signed) =>
      some (if (opA E s + opC E s).toNat % k ≠ 0 then M.stop s 2 else match M.readWord E s (opA E s + opC E s).toNat with
        | none => M.stop s 4
        | some m => M.finish s (M.rdOf (word E s)) (M.lane m ((opA E s + opC E s).toNat % 4) k signed))
    | none =>
    match M.storeSize (oper E s) with
    | some k =>
      some (if (opA E s + opC E s).toNat % k ≠ 0 then M.stop s 3 else if 32768 ≤ (opA E s + opC E s).toNat then M.stop s 5 else
        let e := (opA E s + opC E s).toNat
        let m := M.putLane (s.ram (e / 4)) (e % 4) k (s.get (M.rdOf (word E s)))
        let s' : M.State := { s with ram := fun i => if i = e / 4 then m else s.ram i }
        if k = 4 then ⟨[⟨if e / 64 % 2 = 0 then M.fST0 else M.fST1, 0⟩], some s'.next⟩
        else ⟨[⟨M.fV, m.toNat % 32768⟩, ⟨M.fV, m.toNat / 32768 % 32768⟩, ⟨M.fV, m.toNat / 1073741824⟩, ⟨if e / 64 % 2 = 0 then M.fSS0 else M.fSS1, 0⟩],
          some s'.next⟩)
    | none =>
    if oper E s = M.oLUI then some (M.finish s (M.rdOf (word E s)) (BitVec.ofNat 32 (4096 * M.upperOf (word E s))))
    else if oper E s = M.oAUIPC then some (M.finish s (M.rdOf (word E s)) (BitVec.ofNat 32 (4096 * M.upperOf (word E s) + 4 * (s.pc % 1024))))
    else if oper E s = M.oJAL then some (if M.badOf (word E s) then M.stop s 6 else ⟨[⟨M.fJ, M.jtgtOf (word E s)⟩],
      some ((s.set (M.rdOf (word E s)) (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump (M.jtgtOf (word E s)))⟩)
    else if oper E s = M.oJALR then
      some (if 262144 ≤ (opA E s + opC E s).toNat ∧ (opA E s + opC E s).toNat < 524288 ∧ (opA E s + opC E s).toNat % 4 < 2 then
        ⟨[⟨M.fJ, ((opA E s + opC E s).toNat - 262144) / 4⟩],
          some ((s.set (M.rdOf (word E s)) (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump (((opA E s + opC E s).toNat - 262144) / 4))⟩
        else M.stop s 6)
    else if oper E s = M.oFENCE then some ⟨[⟨M.fNT, 0⟩], some s.next⟩
    else if oper E s = 0 then some (M.stop s 0)
    else if oper E s = 40 then some (M.stop s 1)
    else if oper E s = M.oECALL then M.call s (opA E s)
    else none) := by
  unfold M.step
  rw [ite_eq_right hn]
  rfl

/-- the count is full: the target is said anew -/
theorem say_refresh (hn : s.n = 63) {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) : Tells σ t := by
  unfold M.step at hr
  rw [ite_eq_left hn] at hr
  simp only [Option.some.injEq] at hr
  subst hr
  obtain ⟨r, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) r (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  have S := P.spot hE h32 hF
  rw [show decide (s.n = 63) = true by simp [hn]] at S
  match j, P, S, ht with
  | 0, P, S, ht =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
    exact S.refresh P.w (Nat.mod_lt _ (by norm_num))
  | j + 1, P, S, ht => simp at ht

/-- the register and constant operations -/
theorem say_alu (hn : s.n ≠ 63) (hu : oper E s ∈ aluOps) {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨v, hv, R⟩ := res_alu P.e10 P.e12 P.e14 P.e20 P.hA P.hB P.hC P.valIn (P.srcSees hE h32) hu
  rw [step_eq E s hn, hv] at hr
  simp only [Option.some.injEq] at hr
  subst hr
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  have q : ∀ u ∈ aluOps, ((1 ≤ u ∧ u ≤ 22) ∨ u = 41) ∧ kindOf u = 15 := by decide
  have c8 := hF.quiet goes_op (fun h => h.1) (q _ hu).1
  subst c8
  exact (P.calm hn hE h32 hF).finish (q _ hu).2 P.rd_any R ht

/-- LUI, AUIPC and FENCE -/
theorem say_const (hn : s.n ≠ 63) (hu : oper E s = uLUI ∨ oper E s = uAUIPC ∨ oper E s = uFENCE) {r : M.Step} (hr : M.step E s = some r) {t : Tok}
    (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  have R := res_const (pc := s.pc) P.e20 (upper_word P.one P.e8 P.rom) P.w P.valIn (P.srcSees hE h32)
  have c8 := hF.quiet goes_op (fun h => h.1) (by rcases hu with h | h | h <;> rw [h] <;> decide)
  subst c8
  have S := P.calm hn hE h32 hF
  rw [step_eq E s hn] at hr
  rcases hu with h | h | h
  · have hR := R.1 h
    rw [h] at hr S
    have hr : some (M.finish s (M.rdOf (word E s)) (BitVec.ofNat 32 (4096 * M.upperOf (word E s)))) = some r := hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact S.finish (by decide) P.rd_any hR ht
  · have hR := R.2 h
    rw [h] at hr S
    have hr : some (M.finish s (M.rdOf (word E s)) (BitVec.ofNat 32 (4096 * M.upperOf (word E s) + 4 * (s.pc % 1024)))) = some r := hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact S.finish (by decide) P.rd_any hR ht
  · rw [h] at hr S
    have hr : some (⟨[⟨M.fNT, 0⟩], some s.next⟩ : M.Step) = some r := hr
    simp only [Option.some.injEq] at hr
    subst hr
    match j, S, ht with
    | 0, S, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      exact S.fence
    | j + 1, S, ht => simp at ht

/-- instruction words that the machine does not know, and EBREAK -/
theorem say_stop (hn : s.n ≠ 63) (hu : oper E s = uILLEGAL ∨ oper E s = uEBREAK) {r : M.Step} (hr : M.step E s = some r) {t : Tok}
    (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  rw [step_eq E s hn] at hr
  rcases hu with h | h
  · have hc := hF.c0.mp h
    subst hc
    rw [h] at hr
    have hr : some (M.stop s 0) = some r := hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact P.stops hn hE h32 hF (by norm_num) (by rw [h]; decide) ht
  · have hc := hF.c1.mp h
    subst hc
    rw [h] at hr
    have hr : some (M.stop s 1) = some r := hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact P.stops hn hE h32 hF (by norm_num) (by rw [h]; decide) ht

omit P in
/-- the condition of a branch, as the machine on tokens and as the circuit has it -/
theorem cond_eq {u : ℕ} (a b : Word) (hu : u ∈ opsBR) :
    M.alu u a b (opC E s) = none ∧ ∃ t, M.cond u a b = some t ∧ (t = true ↔ BranchTaken u a.toNat b.toNat) := by
  have e1 : BitVec.ofNat 32 a.toNat = a := by simp
  have e2 : BitVec.ofNat 32 b.toNat = b := by simp
  unfold BranchTaken Taken
  rw [e1, e2]
  simp only [opsBR, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, _, rfl, by simp [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU, BitVec.toNat_inj]⟩
  · exact ⟨rfl, _, rfl, by simp [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU, BitVec.toNat_inj]⟩
  · exact ⟨rfl, _, rfl, by simp [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]⟩
  · exact ⟨rfl, _, rfl, by simp [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]⟩
  · exact ⟨rfl, _, rfl, by simp [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU, BitVec.ult_iff_lt, BitVec.lt_def]⟩
  · exact ⟨rfl, _, rfl, by simp [uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU, BitVec.ult]⟩

/-- branches -/
theorem say_branch (hn : s.n ≠ 63) (hu : oper E s ∈ opsBR) {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) :
    Tells σ t := by
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  obtain ⟨c1, g, c2, c3⟩ := cond_eq (E := E) (s := s) (opA E s) (opB E s) hu
  have op := branch_op hu
  have k28 : kindOf (oper E s) = 28 := by
    have : ∀ u ∈ opsBR, kindOf u = 28 := by decide
    exact this _ hu
  rw [step_eq E s hn, c1, c2] at hr
  simp only [Option.some.injEq] at hr
  -- no fault unless the branch is taken and its target is bad
  have quiet : ¬(Goes E s ∧ M.badOf (word E s) = true) → c = 8 := by
    intro hx
    refine hF.none_of ?_ ?_ (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    · rw [show uILLEGAL = 0 from rfl]; clear hF; omega
    · rw [show uEBREAK = 40 from rfl]; clear hF; omega
    · have := x.op; clear hF x; omega
    · have := x.op; clear hF x; omega
    · have := x.1.op; clear hF x; omega
    · have := x.1.op; clear hF x; omega
    · rcases x with ⟨x, _⟩ | ⟨x, _⟩ | x
      · rw [show uJALR = 38 from rfl] at x; clear hF; omega
      · rw [show uJAL = 37 from rfl] at x; clear hF; omega
      · exact hx x
    · have := x.1; rw [show uECALL = 39 from rfl] at this; clear hF x; omega
  cases hg : g with
  | true =>
    have goes : Goes E s := c3.mp hg
    rw [hg] at hr
    simp only [ite_true] at hr
    cases hb : M.badOf (word E s) with
    | true =>
      rw [hb] at hr
      simp only [ite_true] at hr
      subst hr
      have hc := hF.c6.mp (Or.inr (Or.inr ⟨goes, hb⟩))
      subst hc
      exact P.stops hn hE h32 hF (by norm_num) (by rw [k28]; decide) ht
    | false =>
      rw [hb] at hr
      simp only [Bool.false_eq_true, ite_false] at hr
      subst hr
      have c8 := quiet (by rintro ⟨_, x⟩; rw [hb] at x; simp at x)
      subst c8
      have S := P.calm hn hE h32 hF
      have tg := (btgt_active P.one P.e14 P.e16 (Nat.mod_lt _ (by norm_num)) (boffOf_lt _) P.w (boff_word P.one P.e8 P.rom)
        (by rw [ev_branches P.mark, B_true hu])).1
      match j, S, ht with
      | 0, S, ht =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
        exact S.taken k28 (by rw [P.goes, B_true goes]) tg (Nat.mod_lt _ (by norm_num))
      | j + 1, S, ht => simp at ht
  | false =>
    have goes : ¬Goes E s := fun h => by have := c3.mpr h; rw [hg] at this; simp at this
    rw [hg] at hr
    simp only [Bool.false_eq_true, ite_false] at hr
    subst hr
    have c8 := quiet fun h => goes h.1
    subst c8
    have S := P.calm hn hE h32 hF
    match j, S, ht with
    | 0, S, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      exact S.notTaken k28 (by rw [P.goes, B_false goes])
    | j + 1, S, ht => simp at ht

/-! ### loads -/

omit P in
theorem load_eq {u : ℕ} (a b c : Word) (hu : u ∈ [uLB, uLH, uLW, uLBU, uLHU]) :
    M.alu u a b c = none ∧ M.cond u a b = none ∧ ∃ k sg, M.loadSize u = some (k, sg) ∧
      (∀ e, MisLoad u e ↔ e % k ≠ 0) ∧ (∀ e, e % k = 0 → Aligned u e) ∧ IsLoad u ∧ u ∈ opsADDI ∧ kindOf u = 15 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, 1, true, rfl, fun e => by simp [MisLoad, uLB, uLH, uLHU, uLW]; omega, fun e _ => by simp [Aligned, uLB, uLH, uLHU, uLW], by decide,
      by decide, by decide⟩
  · exact ⟨rfl, rfl, 2, true, rfl, fun e => by simp [MisLoad, uLH, uLHU, uLW], fun e h => by simp [Aligned, uLH, uLHU, uLW]; exact h, by decide, by decide,
      by decide⟩
  · exact ⟨rfl, rfl, 4, false, rfl, fun e => by simp [MisLoad, uLH, uLHU, uLW], fun e h => by simp [Aligned, uLH, uLHU, uLW]; exact h, by decide, by decide,
      by decide⟩
  · exact ⟨rfl, rfl, 1, false, rfl, fun e => by simp [MisLoad, uLBU, uLH, uLHU, uLW]; omega, fun e _ => by simp [Aligned, uLBU, uLH, uLHU, uLW], by decide,
      by decide, by decide⟩
  · exact ⟨rfl, rfl, 2, false, rfl, fun e => by simp [MisLoad, uLH, uLHU, uLW], fun e h => by simp [Aligned, uLH, uLHU, uLW]; exact h, by decide, by decide,
      by decide⟩

omit P in
/-- the four bytes of a word -/
theorem byte_sum (w : Word) : M.byte w 0 + 2 ^ 8 * M.byte w 1 + 2 ^ 16 * M.byte w 2 + 2 ^ 24 * M.byte w 3 = w.toNat := by
  have := w.isLt
  unfold M.byte
  norm_num
  omega

/-- the result of a load from an address inside one of the memories -/
theorem res_load {k : ℕ} {sg : Bool} (hu : oper E s ∈ [uLB, uLH, uLW, uLBU, uLHU]) (hs : M.loadSize (oper E s) = some (k, sg))
    (ha : (opA E s + opC E s).toNat % k = 0) (hal : Aligned (oper E s) (opA E s + opC E s).toNat) {m : Word}
    (hm : M.readWord E s (opA E s + opC E s).toNat = some m) : Res σ (M.lane m ((opA E s + opC E s).toNat % 4) k sg).toNat := by
  have add : ∀ u ∈ [uLB, uLH, uLW, uLBU, uLHU], u ∈ opsADDI := by decide
  have hE := P.addr (add _ hu)
  have h32 := (opA E s + opC E s).isLt
  have S := P.srcSees hE h32
  rw [← lane_eq hs ha]
  generalize (opA E s + opC E s).toNat = e at *
  unfold M.readWord at hm
  by_cases a1 : e < 32768
  · rw [ite_eq_left a1] at hm
    simp only [Option.some.injEq] at hm
    subst hm
    rw [show decide (e < 32768) = true by simp [a1], show decide (131072 ≤ e ∧ e < 262144) = false by simp; omega,
      show decide (32768 ≤ e ∧ e < 34816) = false by simp; omega] at S
    exact S.ram_load P.valIn P.e20 hu (loadVal_lt (s.ram (e / 4)).isLt) (ld_bits_in P.one P.e14 P.e16 P.mark hE h32 (P.mem e hE a1) a1)
  · rw [ite_eq_right a1] at hm
    by_cases a2 : 131072 ≤ e ∧ e < 262144
    · rw [ite_eq_left a2] at hm
      simp only [Option.some.injEq] at hm
      subst hm
      rw [show decide (e < 32768) = false by simp; omega, show decide (131072 ≤ e ∧ e < 262144) = true by simp [a2],
        show decide (32768 ≤ e ∧ e < 34816) = false by simp; omega] at S
      have hb := dbit_bits P.one P.e18 (M.byte (E.drom ((e - 131072) / 4))) (P.data e hE a2.1 a2.2) fun k _ => byte_le _ k
      rw [byte_sum] at hb
      exact S.ro_load false P.valIn P.e20 hu hal (E.drom ((e - 131072) / 4)).isLt hb
    · rw [ite_eq_right a2] at hm
      by_cases a3 : 32768 ≤ e ∧ e < 34816
      · rw [ite_eq_left a3] at hm
        simp only [Option.some.injEq] at hm
        subst hm
        rw [show decide (e < 32768) = false by simp; omega, show decide (131072 ≤ e ∧ e < 262144) = false by simp; omega,
          show decide (32768 ≤ e ∧ e < 34816) = true by simp [a3]] at S
        exact S.ro_load true P.valIn P.e20 hu hal (E.text ((e - 32768) / 4)).isLt (P.text e hE a3.1 a3.2)
      · rw [ite_eq_right a3] at hm; simp at hm

omit P in
/-- a load may read exactly in the three memories -/
theorem read_none {e : ℕ} : M.readWord E s e = none ↔ ¬(e < 32768) ∧ ¬(131072 ≤ e ∧ e < 262144) ∧ ¬(32768 ≤ e ∧ e < 34816) := by
  unfold M.readWord
  split_ifs with h1 h2 h3
  · simp [h1]
  · simp only [false_iff]; tauto
  · simp only [false_iff]; tauto
  · simp only [true_iff]; exact ⟨h1, h2, h3⟩

/-- loads -/
theorem say_load (hn : s.n ≠ 63) (hu : oper E s ∈ [uLB, uLH, uLW, uLBU, uLHU]) {r : M.Step} (hr : M.step E s = some r) {t : Tok}
    (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨c1, c2, k, sg, c3, mis, al, isl, add, k15⟩ := load_eq (opA E s) (opB E s) (opC E s) hu
  have hE := P.addr add
  have h32 := (opA E s + opC E s).isLt
  obtain ⟨c, hF⟩ := exists_fault (oper E s) (opA E s + opC E s).toNat (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  have op := isl.op
  rw [step_eq E s hn, c1, c2, c3] at hr
  simp only [Option.some.injEq] at hr
  by_cases ha : (opA E s + opC E s).toNat % k = 0
  · have nm : ¬MisLoad (oper E s) (opA E s + opC E s).toNat := fun h => (mis _).mp h ha
    rw [ite_eq_right (by simpa using ha)] at hr
    cases hm : M.readWord E s (opA E s + opC E s).toNat with
    | none =>
      rw [hm] at hr; simp only at hr; subst hr
      have hc := hF.c4.mp ⟨isl, nm, read_none.mp hm⟩
      subst hc
      exact P.stops hn hE h32 hF (by norm_num) (by rw [k15]; decide) ht
    | some m =>
      rw [hm] at hr; simp only at hr; subst hr
      have c8 : c = 8 := by
        refine hF.none_of ?_ ?_ nm (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
        · rw [show uILLEGAL = 0 from rfl]; clear hF; omega
        · rw [show uEBREAK = 40 from rfl]; clear hF; omega
        · have := x.op; clear hF x; omega
        · rw [read_none.mpr x.2.2] at hm; simp at hm
        · have := x.1.op; clear hF x; omega
        · have := x.op goes_op; clear hF x; omega
        · have := x.1; rw [show uECALL = 39 from rfl] at this; clear hF x; omega
      subst c8
      exact (P.calm hn hE h32 hF).finish k15 P.rd_any (P.res_load hu c3 ha (al _ ha) hm) ht
  · rw [ite_eq_left (by simpa using ha)] at hr
    subst hr
    have hc := hF.c2.mp ((mis _).mpr ha)
    subst hc
    exact P.stops hn hE h32 hF (by norm_num) (by rw [k15]; decide) ht

/-! ### stores -/

omit P in
theorem store_eq {u : ℕ} (a b c : Word) (hu : u ∈ [uSB, uSH, uSW]) :
    M.alu u a b c = none ∧ M.cond u a b = none ∧ M.loadSize u = none ∧ ∃ k, M.storeSize u = some k ∧ (∀ e, MisStore u e ↔ e % k ≠ 0) ∧ IsStore u ∧
      u ∈ opsADDI ∧ (k = 4 ∧ u = uSW ∨ k ≠ 4 ∧ kindOf u = 36) ∧ kindOf u ∈ [0, 15, 28, 31, 32, 33, 36, 37] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨rfl, rfl, rfl, 1, rfl, fun e => by simp [MisStore, uSB, uSH, uSW]; omega, by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, 2, rfl, fun e => by simp [MisStore, uSH, uSW], by decide, by decide, by decide, by decide⟩
  · exact ⟨rfl, rfl, rfl, 4, rfl, fun e => by simp [MisStore, uSH, uSW], by decide, by decide, by decide, by decide⟩

omit P in
/-- the word that a byte or halfword store leaves, spelled as the machine on tokens does -/
theorem put_eq {u e k : ℕ} {m d : Word} (hu : M.storeSize u = some k) (h4 : k ≠ 4) (ha : e % k = 0) :
    mergeVal u e m.toNat d.toNat = (M.putLane m (e % 4) k d).toNat := by
  have p : ∀ l, (256 : ℕ) ^ l = 2 ^ (8 * l) := fun l => by rw [pow_mul]; norm_num
  unfold M.storeSize at hu
  split_ifs at hu with h1 h2 h3 <;> simp only [Option.some.injEq] at hu <;> subst hu
  · subst h1
    show splice m.toNat (8 * (e % 4)) 8 d.toNat = _
    have lt := splice_lt (m := m.toNat) (lo := 8 * (e % 4)) (n := 8) (x := d.toNat) m.isLt (by omega)
    unfold M.putLane
    rw [BitVec.toNat_ofNat, p, p, p, show 8 * (e % 4 + 1) = 8 * (e % 4) + 8 by ring, show 8 * 1 = 8 from rfl]
    exact (Nat.mod_eq_of_lt lt).symm
  · subst h2
    show (if e % 2 = 0 then splice m.toNat (8 * (e % 4)) 16 d.toNat else 0) = _
    rw [ite_eq_left ha]
    have lt := splice_lt (m := m.toNat) (lo := 8 * (e % 4)) (n := 16) (x := d.toNat) m.isLt (by omega)
    unfold M.putLane
    rw [BitVec.toNat_ofNat, p, p, p, show 8 * (e % 4 + 2) = 8 * (e % 4) + 16 by ring, show 8 * 2 = 16 from rfl]
    exact (Nat.mod_eq_of_lt lt).symm
  · exact absurd rfl h4

/-- stores -/
theorem say_store (hn : s.n ≠ 63) (hu : oper E s ∈ [uSB, uSH, uSW]) {r : M.Step} (hr : M.step E s = some r) {t : Tok}
    (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨c1, c2, c3, k, c4, mis, iss, add, kind, kl⟩ := store_eq (opA E s) (opB E s) (opC E s) hu
  have hE := P.addr add
  have h32 := (opA E s + opC E s).isLt
  obtain ⟨c, hF⟩ := exists_fault (oper E s) (opA E s + opC E s).toNat (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  have op := iss.op
  rw [step_eq E s hn, c1, c2, c3, c4] at hr
  simp only [Option.some.injEq] at hr
  by_cases ha : (opA E s + opC E s).toNat % k = 0
  · have nm : ¬MisStore (oper E s) (opA E s + opC E s).toNat := fun h => (mis _).mp h ha
    rw [ite_eq_right (by simpa using ha)] at hr
    by_cases hb : 32768 ≤ (opA E s + opC E s).toNat
    · rw [ite_eq_left hb] at hr
      subst hr
      have hc := hF.c5.mp ⟨iss, nm, by omega⟩
      subst hc
      exact P.stops hn hE h32 hF (by norm_num) kl ht
    · rw [ite_eq_right hb] at hr
      have c8 : c = 8 := by
        refine hF.none_of ?_ ?_ (fun x => ?_) nm (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
        · rw [show uILLEGAL = 0 from rfl]; clear hF; omega
        · rw [show uEBREAK = 40 from rfl]; clear hF; omega
        · have := x.op; clear hF x; omega
        · have := x.1.op; clear hF x; omega
        · exact x.2.2 (by omega)
        · have := x.op goes_op; clear hF x; omega
        · have := x.1; rw [show uECALL = 39 from rfl] at this; clear hF x; omega
      subst c8
      have S := P.calm hn hE h32 hF
      rcases kind with ⟨k4, isw⟩ | ⟨k4, k36⟩
      · rw [ite_eq_left k4] at hr
        subst hr
        rw [isw] at S
        match j, S, ht with
        | 0, S, ht =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
          exact S.sw hE
        | j + 1, S, ht => simp at ht
      · rw [ite_eq_right k4] at hr
        subst hr
        have mb := merge_bits P.one P.e16 P.mark hE (P.mem _ hE (by omega)) P.regC
        rw [put_eq c4 k4 ha] at mb
        exact S.store k36 hE mb (BitVec.isLt _) ht
  · rw [ite_eq_left (by simpa using ha)] at hr
    subst hr
    have hc := hF.c3.mp ((mis _).mpr ha)
    subst hc
    exact P.stops hn hE h32 hF (by norm_num) kl ht

/-! ### jumps -/

/-- JAL -/
theorem say_jal (hn : s.n ≠ 63) (hu : oper E s = uJAL) {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  rw [step_eq E s hn, hu] at hr
  have hr : some (if M.badOf (word E s) then M.stop s 6 else ⟨[⟨M.fJ, M.jtgtOf (word E s)⟩],
      some ((s.set (M.rdOf (word E s)) (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump (M.jtgtOf (word E s)))⟩) = some r := hr
  simp only [Option.some.injEq] at hr
  cases hb : M.badOf (word E s) with
  | true =>
    rw [hb] at hr
    simp only [ite_true] at hr
    subst hr
    have hc := hF.c6.mp (Or.inr (Or.inl ⟨hu, hb⟩))
    subst hc
    exact P.stops hn hE h32 hF (by norm_num) (by rw [hu]; decide) ht
  | false =>
    rw [hb] at hr
    simp only [Bool.false_eq_true, ite_false] at hr
    subst hr
    have ng : ¬Goes E s := fun h => by have := branch_op (goes_op h); rw [hu, show uJAL = 37 from rfl] at this; omega
    have c8 : c = 8 := by
      rw [hu] at hF
      refine hF.none_of (by decide) (by decide) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
      · have := x.op; rw [show uJAL = 37 from rfl] at this; omega
      · have := x.op; rw [show uJAL = 37 from rfl] at this; omega
      · have := x.1.op; rw [show uJAL = 37 from rfl] at this; omega
      · have := x.1.op; rw [show uJAL = 37 from rfl] at this; omega
      · rcases x with ⟨x, _⟩ | ⟨_, x⟩ | ⟨x, _⟩
        · exact absurd x (by decide)
        · rw [hb] at x; simp at x
        · exact ng x
      · exact absurd (hu.symm.trans x.1) (by decide)
    subst c8
    have S := P.calm hn hE h32 hF
    rw [hu] at S
    match j, S, ht with
    | 0, S, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      exact S.jal (jtgt_word P.one P.e8 P.rom) (jtgtOf_lt _)
    | j + 1, S, ht => simp at ht

/-- JALR -/
theorem say_jalr (hn : s.n ≠ 63) (hu : oper E s = uJALR) {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) :
    Tells σ t := by
  have hE := P.addr (by rw [hu]; decide)
  have h32 := (opA E s + opC E s).isLt
  obtain ⟨c, hF⟩ := exists_fault (oper E s) (opA E s + opC E s).toNat (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  rw [step_eq E s hn, hu] at hr
  have hr : some (if 262144 ≤ (opA E s + opC E s).toNat ∧ (opA E s + opC E s).toNat < 524288 ∧ (opA E s + opC E s).toNat % 4 < 2 then
        ⟨[⟨M.fJ, ((opA E s + opC E s).toNat - 262144) / 4⟩],
          some ((s.set (M.rdOf (word E s)) (BitVec.ofNat 32 (262144 + 4 * (s.anchor + s.n + 1)))).jump (((opA E s + opC E s).toNat - 262144) / 4))⟩
        else M.stop s 6) = some r := hr
  simp only [Option.some.injEq] at hr
  by_cases hb : 262144 ≤ (opA E s + opC E s).toNat ∧ (opA E s + opC E s).toNat < 524288 ∧ (opA E s + opC E s).toNat % 4 < 2
  · rw [ite_eq_left hb] at hr
    subst hr
    have ng : ¬Goes E s := fun h => by have := branch_op (goes_op h); rw [hu, show uJALR = 38 from rfl] at this; omega
    have c8 : c = 8 := by
      rw [hu] at hF
      refine hF.none_of (by decide) (by decide) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
      · have := x.op; rw [show uJALR = 38 from rfl] at this; omega
      · have := x.op; rw [show uJALR = 38 from rfl] at this; omega
      · have := x.1.op; rw [show uJALR = 38 from rfl] at this; omega
      · have := x.1.op; rw [show uJALR = 38 from rfl] at this; omega
      · rcases x with ⟨_, x⟩ | ⟨x, _⟩ | ⟨x, _⟩
        · exact x ⟨hb.2.2, hb.1, hb.2.1⟩
        · exact absurd x (by decide)
        · exact ng x
      · exact absurd (hu.symm.trans x.1) (by decide)
    subst c8
    have S := P.calm hn hE h32 hF
    rw [hu] at S
    match j, S, ht with
    | 0, S, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      exact S.jalr hE hb.1 hb.2.1
    | j + 1, S, ht => simp at ht
  · rw [ite_eq_right hb] at hr
    subst hr
    have hc := hF.c6.mp (Or.inl ⟨hu, fun h => hb ⟨h.2.1, h.2.2, h.1⟩⟩)
    subst hc
    exact P.stops hn hE h32 hF (by norm_num) (by rw [hu]; decide) ht

/-! ### environment calls -/

/-- the environment call that ends the run, and a call with a number that the processor does not know -/
theorem say_call (hn : s.n ≠ 63) (hu : oper E s = uECALL) {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) : Tells σ t := by
  obtain ⟨e, h32, _, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) e (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  rw [step_eq E s hn, hu] at hr
  have hr : M.call s (opA E s) = some r := hr
  unfold M.call at hr
  by_cases h93 : opA E s = 93
  · rw [ite_eq_left h93] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    have ng : ¬Goes E s := fun h => by have := branch_op (goes_op h); rw [hu, show uECALL = 39 from rfl] at this; omega
    have c8 : c = 8 := by
      have no : ¬OddCall E s := fun x => x.2.2 (by rw [h93]; rfl)
      refine hF.none_of (by rw [hu]; decide) (by rw [hu]; decide) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) no
      · have := x.op; rw [hu, show uECALL = 39 from rfl] at this; omega
      · have := x.op; rw [hu, show uECALL = 39 from rfl] at this; omega
      · have := x.1.op; rw [hu, show uECALL = 39 from rfl] at this; omega
      · have := x.1.op; rw [hu, show uECALL = 39 from rfl] at this; omega
      · have := x.op goes_op; rw [hu, show uECALL = 39 from rfl] at this; omega
    subst c8
    have S := P.calm hn hE h32 hF
    rw [hu] at S
    match j, P, S, ht with
    | 0, P, S, ht =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
      refine S.exit ?_ ?_
      · rw [a7one_val P.one P.e10 P.hA (opA E s).isLt, h93]; exact B_false (by decide)
      · rw [a7exit_val P.one P.e10 P.hA (opA E s).isLt, h93]; exact B_true (by decide)
    | j + 1, P, S, ht => simp at ht
  · rw [ite_eq_right h93] at hr
    by_cases h1 : opA E s = 1
    · rw [ite_eq_left h1] at hr; simp at hr
    · rw [ite_eq_right h1] at hr
      simp only [Option.some.injEq] at hr
      subst hr
      have hc := hF.c7.mp ⟨hu, fun h => h1 (BitVec.eq_of_toNat_eq h), fun h => h93 (BitVec.eq_of_toNat_eq h)⟩
      subst hc
      exact P.stops hn hE h32 hF (by norm_num) (by rw [hu]; decide) ht

/-! ### every position -/

/-- One position.  Let a run stand at place `j` of the record of one step: the counters, the registers that are read, the instruction word and the
memory reads are those of the state `s` in which the step starts, and the instruction is one of the operations of the base set that the
step covers.  Then the machine says next the token that the step writes at this place: the code columns behind its last layer hold the code of
this token. -/
theorem position {r : M.Step} (hr : M.step E s = some r) {t : Tok} (ht : r.toks[j]? = some t) : Tells σ t := by
  by_cases hn : s.n = 63
  · exact P.say_refresh hn hr ht
  · have split : ∀ u ∈ baseOps, u ∈ aluOps ∨ (u = uLUI ∨ u = uAUIPC ∨ u = uFENCE) ∨ (u = uILLEGAL ∨ u = uEBREAK) ∨ u ∈ opsBR ∨
        u ∈ [uLB, uLH, uLW, uLBU, uLHU] ∨ u ∈ [uSB, uSH, uSW] ∨ u = uJAL ∨ u = uJALR ∨ u = uECALL := by decide
    rcases split _ P.op with h | h | h | h | h | h | h | h | h
    · exact P.say_alu hn h hr ht
    · exact P.say_const hn h hr ht
    · exact P.say_stop hn h hr ht
    · exact P.say_branch hn h hr ht
    · exact P.say_load hn h hr ht
    · exact P.say_store hn h hr ht
    · exact P.say_jal hn h hr ht
    · exact P.say_jalr hn h hr ht
    · exact P.say_call hn h hr ht

end PosIn

end Chip
