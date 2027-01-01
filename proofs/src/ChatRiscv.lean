/-
ChatRiscv: the chat program that comes with the model, against the official RISC-V model.  The language model writes text; when it closes a tool call, the program goes on from where it last stopped, with the text of the call in the
text buffer, step by step as in the official model; what the official program prints is what the user reads; then the language model goes on.
-/
import Official
import Chip.ChatDialog

namespace Chip

open M (Word Tok)
open Link (OState)

/-! ### a chat with the official model -/

/-- who is next in a chat with the official model -/
inductive Side
  /-- the language model writes; the official state `o` waits at the instruction where the next run begins, and `c` was caught of the text -/
  | model (o : OState) (c : Caught)
  /-- the official model runs, and it has executed `k` instructions since the last token of the text -/
  | run (o : OState) (c : Caught) (k : ℕ)

/-- **The environment call that prints**: the word at the program counter is `ecall`, and register a7 holds the number 1. -/
def PrintCall (o : OState) : Prop := WordAt o (pcOf o).toNat 0x00000073#32 ∧ Link.xval o 17 = 1

/-- **A chat with the official RISC-V model**, for one answer of the language model.  `OfficialChat txt o0 c0 v t`: from a beginning where the official state `o0` waits, the text `v` was written, and `t` says who is next.  The text has
three authors: the language model; the program, which prints through its host; and the host, which ends every run with a new line.  Registers and memory last from one tool call to the next.  (The chat program begins every answer with
the same parked state again, so they do not last from one answer to the next.)

What the program gets of a tool call is what the processor in the language model keeps of it (`Caught.add`, `Caught.text`): the first 16 bytes of each token, in a row of its own.  There are 80 rows; of a longer call they hold the first 79
tokens and the last one. -/
inductive OfficialChat (txt : ℕ → ℕ) (o0 : OState) (c0 : Caught) : List ℕ → Side → Prop
  | begin : OfficialChat txt o0 c0 [] (.model o0 c0)
  /-- the language model writes any token of the text … -/
  | word {v : List ℕ} {o : OState} {c : Caught} {q : ℕ} (h : OfficialChat txt o0 c0 v (.model o c)) (text : q < 248320) (other : q ≠ qClose) : OfficialChat txt o0 c0 (v ++ [q]) (.model o (c.add txt q))
  /-- … or the one that closes a tool call: then the host puts the text of the call into the text buffer, and the program runs -/
  | close {v : List ℕ} {o : OState} {c : Caught} (h : OfficialChat txt o0 c0 v (.model o c)) :
      OfficialChat txt o0 c0 (v ++ [qClose]) (.run (putText (c.add txt qClose).text o) (c.add txt qClose) 0)
  /-- one step of the official model -/
  | step {v : List ℕ} {o o' : OState} {c : Caught} {k : ℕ} (h : OfficialChat txt o0 c0 v (.run o c k)) (e : OfficialStep o o') (inside : Step32.isCode (pcOf o') = true) : OfficialChat txt o0 c0 v (.run o' c (k + 1))
  /-- the program prints: the official model raises the exception of the call, the host writes the character that the lowest nine bits of register a0 name, one of the 256 bytes or of four marks, and returns to the next instruction.  (A
  number from 260 to 511 names no character; there the chat program stops with an error.) -/
  | print {v : List ℕ} {o t o' : OState} {c : Caught} {k : ℕ} (h : OfficialChat txt o0 c0 v (.run o c k)) (call : PrintCall o) (e : OfficialStep o t) (back : Returned t o')
      (char : (Link.xval o 10).toNat % 512 < 260) : OfficialChat txt o0 c0 (v ++ [charTok ((Link.xval o 10).toNat % 512)]) (.run o' c 0)
  /-- the run ends, with any other exception or a jump out of the code memory: the host writes a new line, and the next run will begin at the next instruction, with registers and memory as before this one -/
  | stop {v : List ℕ} {o t : OState} {c : Caught} {k : ℕ} (h : OfficialChat txt o0 c0 v (.run o c k)) (other : ¬PrintCall o) (e : OfficialStep o t) (out : Step32.isCode (pcOf t) = false) :
      OfficialChat txt o0 c0 (v ++ [charTok 10]) (.model (resume o) c)

/-- a token of the text, not one of the machine -/
def isWord (q : ℕ) : Bool := Nat.blt q 248320

/-- **The text of a chat as far as position `N`**: its tokens from position 3 on, without the tokens of the machine.  This is what the chat program shows; at the end of an answer it also shows the end mark, which is not computed
any more. -/
def visible (ids : ℕ → ℕ) (N : ℕ) : List ℕ := ((List.range (N - 2)).map fun i => ids (i + 3)).filter isWord

/-- the number of tokens that the machine has written at the end of `w`, behind the last token of the text -/
def trailing (w : List ℕ) : ℕ := (w.reverse.takeWhile fun q => !isWord q).length

/-- **Every token is accounted for**, as far as position `N`.  When the language model is next, the last token is a word of the text: the machine is silent.  When a run is going, and the official model has executed `k` instructions since the
last token of the text, the machine has written at most `13 (k + 1) + 1` tokens since then: the start token, up to 13 for each instruction, and up to 13 for the one where it is. -/
def Side.KeepsPace (ids : ℕ → ℕ) (N : ℕ) : Side → Prop
  | .model _ _ => ids N < 248320
  | .run _ _ k => trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 13 * (k + 1) + 1

/-- **What is asked of the code**: no word of the code memory, executed or not, is one that the theorems leave out.  These are the words of `Own` (the machine's own instructions for long numbers, the instructions on control registers, and the
words with the operation code 0x0F that are neither `fence` nor `fence.i`), and the two words `mret` and `wfi`. -/
def PlainCode (o : OState) : Prop := ∀ i, i < 65536 → ∀ w, WordAt o (262144 + 4 * i) w → ¬Own w ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32

/-- **What is asked of a run**, at every instruction that it reaches: the instruction does not load from the 2 KB behind the text buffer, and it does not stand in the last word of the code memory. -/
def Keeps (o : OState) : Prop := ¬GapLoad (plainOf o) ∧ pcOf o ≠ 0x7FFFC#32

/-- what the proof uses of this at an instruction -/
structure Covered (o : OState) : Prop where
  plain : NoPriv o
  own : ∀ w, WordAt o (pcOf o).toNat w → ¬Own w
  last : pcOf o ≠ 0x7FFFC#32

/-! ### the call that prints, in the machine -/

theorem Same.ecall_op {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536) (ho : ¬Own (σ.load32 σ.pc)) (op : M.opOf (E.rom s.pc) = M.oECALL) :
    Step32.decode (σ.load32 σ.pc) = .inst .ecall := by
  by_contra he
  have := R.op_plain hc ho he
  rw [op] at this; exact absurd this (by decide)

/-- at an environment call the machine looks at the registers a7 and a0 -/
theorem Same.at_ecall {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536) (hd : Step32.decode (σ.load32 σ.pc) = .inst .ecall) :
    Fields (E.rom s.pc) 39 0 17 10 0 := by
  have w : E.rom s.pc = pack 39 0 17 10 0 := R.word hc hd (inst_not_own hd)
  have F := pack_fields (op := 39) (rd := 0) (a := 17) (b := 10) (spare := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [← w] at F

/-- at the call that prints the step of the machine is left open -/
theorem Same.print_open {E : M.Env} {s : M.State} {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536) (hn : s.n ≠ 63) (hd : Step32.decode (σ.load32 σ.pc) = .inst .ecall) (h1 : σ.x 17 = 1) :
    M.stepM E s = none := by
  have F := R.at_ecall hc hd
  have a7 : s.get 17 = 1 := (R.reg 17).symm.trans h1
  unfold M.stepM
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rs1, F.rs2, show M.mulAlu 39 (s.get 17) (s.get 10) = none from rfl, show M.divAlu 39 (s.get 17) (s.get 10) = none from rfl]
  show M.step E s = none
  unfold M.step
  rw [ite_eq_right hn]
  dsimp only
  rw [F.op, F.rs1, F.rs2, a7]
  rfl

section
variable {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536) (F : Covered o)
include h hc F

/-- the machine prints where the official model raises the exception of the call that prints, and the character is the one in register a0 -/
theorem Shows.prints {q : ℕ} (p : Prints E s q) : PrintCall o ∧ q = (Link.xval o 10).toNat % 512 := by
  obtain ⟨P, Q⟩ := h.mid
  have hd := Q.ecall_op hc (F.own _ ((h.word hc).mpr rfl)) p.op
  have G := Q.at_ecall hc hd
  have a7 : s.get 17 = 1 := by have := p.call; rwa [G.rs1] at this
  have a0 : q = (s.get 10).toNat % 512 := by have := p.char; rwa [G.rs2] at this
  exact ⟨⟨(h.word hc).mpr ((decode_rareOk _).2 hd), (h.reg 17).trans a7⟩, by rw [a0, h.reg 10]; rfl⟩

theorem Shows.ecall (c : WordAt o (pcOf o).toNat 0x00000073#32) : Step32.decode ((plainOf o).load32 (plainOf o).pc) = .inst .ecall := by
  rw [(h.word hc).mp c]; decide

/-- … and there the machine has no step of its own -/
theorem Shows.print_open (hn : s.n ≠ 63) (p : PrintCall o) : M.stepM E s = none := by
  obtain ⟨P, Q⟩ := h.mid
  exact Q.print_open hc hn (h.ecall hc F p.1) ((P.x 17).symm.trans p.2)

/-- the official model raises its exception there -/
theorem Shows.print_raised (p : PrintCall o) {t : OState} (e : OfficialStep o t) : Raised o t := by
  obtain ⟨P, Q⟩ := h.mid
  have hs : Step32.step (plainOf o) = .fault .ecall := by
    rw [Q.step_eq hc]; unfold Step32.stepWord
    rw [h.ecall hc F p.1]; rfl
  have a := h.step hc F.plain e
  rw [hs] at a
  have a : Link.Faulted .ecall (plainOf o) t := a
  exact ⟨a.cause, a.epc, a.out, fun r => by rw [a.x, ← P.x], fun x hx => by rw [a.mem x hx, P.mem x hx]⟩

/-- the next instruction stands in the code memory too -/
theorem Shows.resume_inside : Step32.isCode (pcOf (Chip.resume o)) = true := by
  have lt : s.anchor + s.n + 1 < 65536 := by
    by_contra hx
    apply F.last
    rw [h.pc, show s.anchor + s.n = 65535 by omega]; decide
  have e : pcOf (Chip.resume o) = pcOf o + 4 := Link.val_wr_same _ _ _
  rw [e, h.pc, codeAddr_succ]; exact codeAddr_code lt

/-- **One record of the machine, seen from the official model.**  If the step of the machine goes on, the official model makes a step inside the code memory to the same state; if it ends the run, the official model leaves the code memory,
and the instruction is not the call that prints. -/
theorem Shows.record (ha : s.anchor < 65536) (hn : s.n ≤ 63) (h63 : s.n ≠ 63) {r : M.Step} (hr : M.stepM E s = some r) : ∃ o', OfficialStep o o' ∧ ¬PrintCall o ∧
    ((∃ s', r.next = some s' ∧ Step32.isCode (pcOf o') = true ∧ Shows E s' o' ∧ s'.anchor < 65536 ∧ s'.n ≤ 63) ∨ (r.next = none ∧ Step32.isCode (pcOf o') = false)) := by
  obtain ⟨o', e⟩ := h.has_step hc F.plain
  have np : ¬PrintCall o := fun p => by rw [h.print_open hc F h63 p] at hr; simp at hr
  refine ⟨o', e, np, ?_⟩
  cases inn : Step32.isCode (pcOf o') with
  | true =>
    left
    obtain ⟨m, s', one, _, ⟨Sh, a, n⟩, _⟩ := h.one hc ha hn F.plain e inn
    cases one with
    | plain _ hr' hs => rw [hr] at hr'; simp only [Option.some.injEq] at hr'; subst hr'; exact ⟨s', hs, rfl, Sh, a, n⟩
    | refreshed h' _ _ => exact absurd h' h63
  | false =>
    right
    refine ⟨?_, rfl⟩
    have no : refreshOf s = [] := by unfold refreshOf; rw [ite_eq_right h63]
    have back : ∀ {s'' : M.State} {x : List Tok}, Said E s ([] ++ refreshOf s) s'' → Said E s [] s'' ∨ True := fun _ => Or.inr trivial
    by_cases call : WordAt o (pcOf o).toNat 0x00000073#32
    · have ne : Link.xval o 17 ≠ 1 := fun x => np ⟨call, x⟩
      obtain ⟨_, Q⟩ := h.mid
      obtain ⟨P, _⟩ := h.mid
      have hs : Step32.step (plainOf o) = .fault .ecall := by
        rw [Q.step_eq hc]; unfold Step32.stepWord
        rw [h.ecall hc F call]; rfl
      obtain ⟨_, k⟩ := Q.calls hc h63 hs (by rw [← P.x]; exact ne)
      rw [hr] at k; simp only [Option.some.injEq] at k; rw [k]
    · obtain ⟨P, Q⟩ := h.mid
      have a := h.step hc F.plain e
      have ow := F.own _ ((h.word hc).mpr rfl)
      have pcn : (pcOf o).toNat = 262144 + 4 * (s.anchor + s.n) := by rw [h.pc, codeAddr_nat hc.le]
      cases hs : Step32.step (plainOf o) with
      | next σ' =>
        rw [hs] at a
        have a : Link.Rel σ' o' := a
        have pc' : pcOf o' = σ'.pc := a.pc
        have seq : σ'.pc ≠ (plainOf o).pc + 4 := by
          intro eq
          have x : pcOf o' = codeAddr (s.anchor + s.n + 1) := by rw [pc', eq, ← codeAddr_succ, ← h.pc]; rfl
          have lt : s.anchor + s.n + 1 < 65536 := by
            by_contra hx
            apply F.last
            rw [h.pc, show s.anchor + s.n = 65535 by omega]; decide
          rw [x, codeAddr_code lt] at inn; simp at inn
        obtain ⟨_, k⟩ := Q.stops hc h63 (c := 6) (Or.inr ⟨σ', hs, by rw [← pc']; exact inn, seq, rfl⟩)
        rw [hr] at k; simp only [Option.some.injEq] at k; rw [k]
      | fault f =>
        have nf : f ≠ .ecall := by
          rintro rfl
          rw [Q.step_eq hc] at hs
          exact call ((h.word hc).mpr ((decode_rareOk _).2 (fault_ecall hs)))
        obtain ⟨_, k⟩ := Q.stops hc h63 (c := causeOf f) (Or.inl ⟨f, hs, nf, ow, rfl⟩)
        rw [hr] at k; simp only [Option.some.injEq] at k; rw [k]
      | outside => exact absurd hs (h.not_outside hc F.plain)

end

/-! ### the code stays -/

/-- the code memory of the two states holds the same words -/
def SameCode (o o' : OState) : Prop := ∀ a : Word, Step32.isCode a = true → o'.mem.get? a.toNat = o.mem.get? a.toNat

theorem SameCode.word {o o' : OState} (h : SameCode o o') {i : ℕ} (hi : i < 65536) {w : Word} (k : WordAt o' (262144 + 4 * i) w) : WordAt o (262144 + 4 * i) w := fun j hj => by
  have t : (BitVec.ofNat 32 (262144 + 4 * i + j)).toNat = 262144 + 4 * i + j := by rw [BitVec.toNat_ofNat]; omega
  have := h (BitVec.ofNat 32 (262144 + 4 * i + j)) (by unfold Step32.isCode; rw [t]; simp; omega)
  rw [t] at this; rw [← this]; exact k j hj

/-- no instruction of the specification writes into the code memory -/
theorem step_code {σ σ' : Step32.State} (h : Step32.step σ = .next σ') (a : Word) (ha : Step32.isCode a = true) : σ'.mem a = σ.mem a := by
  have set : ∀ (τ : Step32.State) (rd : Step32.Reg) (v : Word), (τ.setX rd v).mem = τ.mem := fun τ rd v => by unfold Step32.State.setX; split_ifs <;> rfl
  have jump : ∀ (τ τ' : Step32.State) (t : Word), Step32.jump τ t = .next τ' → τ'.mem = τ.mem := fun τ τ' t h => by
    unfold Step32.jump at h; split_ifs at h; injection h with h; rw [← h]
  unfold Step32.step at h
  split_ifs at h
  unfold Step32.stepWord at h
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | illegal => rw [hd] at h; simp at h
  | outside => rw [hd] at h; simp at h
  | inst i =>
    rw [hd] at h
    cases i with
    | lui rd imm => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact congrFun (set _ _ _) a
    | auipc rd imm => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact congrFun (set _ _ _) a
    | jal rd o => simp only [Step32.exec] at h; rw [jump _ _ _ h, set]
    | jalr rd r imm => simp only [Step32.exec] at h; rw [jump _ _ _ h, set]
    | branch c r q o =>
      simp only [Step32.exec] at h; split_ifs at h
      · rw [jump _ _ _ h]
      · simp only [Step32.Outcome.next.injEq] at h; subst h; rfl
    | load w u rd r imm => simp only [Step32.exec] at h; split_ifs at h; simp only [Step32.Outcome.next.injEq] at h; subst h; exact congrFun (set _ _ _) a
    | store w r q imm =>
      simp only [Step32.exec] at h; split_ifs at h with h1 h2
      simp only [Step32.Outcome.next.injEq] at h; subst h
      show (if a = _ then _ else if a = _ + 1 ∧ _ then _ else if a = _ + 2 ∧ _ then _ else if a = _ + 3 ∧ _ then _ else σ.mem a) = σ.mem a
      generalize σ.x r + imm.signExtend 32 = e at h2
      have lt : e.toNat < 32768 := by simpa [Step32.isRam] using h2
      have ge : 262144 ≤ a.toNat := by unfold Step32.isCode at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1
      have ne : ∀ k : ℕ, k < 4 → a ≠ e + BitVec.ofNat 32 k := fun k hk c => by
        have := congrArg BitVec.toNat c
        rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
      rw [ite_eq_right (by have := ne 0 (by norm_num); simpa using this), ite_eq_right fun c => ne 1 (by norm_num) c.1, ite_eq_right fun c => ne 2 (by norm_num) c.1, ite_eq_right fun c => ne 3 (by norm_num) c.1]
    | opImm op rd r imm => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact congrFun (set _ _ _) a
    | shiftImm op rd r sh => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact congrFun (set _ _ _) a
    | op op rd r q => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; exact congrFun (set _ _ _) a
    | fence => simp only [Step32.exec, Step32.Outcome.next.injEq] at h; subst h; rfl
    | ecall => simp [Step32.exec] at h
    | ebreak => simp [Step32.exec] at h

theorem isCode_mem {a : Word} (h : Step32.isCode a = true) : Link.isMem a = true := by unfold Link.isMem; rw [h]; simp

/-- so no step of the official model does, as long as it stays in the code memory -/
theorem Shows.code_kept {E : M.Env} {s : M.State} {o o' : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536) (np : NoPriv o) (e : OfficialStep o o') (inside : Step32.isCode (pcOf o') = true) : SameCode o o' := by
  intro a ha
  have k := h.step hc np e
  obtain ⟨P, _⟩ := h.mid
  cases hs : Step32.step (plainOf o) with
  | next σ' =>
    rw [hs] at k
    have k : Link.Rel σ' o' := k
    rw [k.mem a (isCode_mem ha), P.mem a (isCode_mem ha), step_code hs a ha]
  | fault f =>
    rw [hs] at k
    have k : Link.Faulted f (plainOf o) o' := k
    have := k.out
    rw [show Step32.isCode (Link.val o' .PC) = true from inside] at this; simp at this
  | outside => exact absurd hs (h.not_outside hc np)

theorem SameCode.putText (text : ℕ → Word) (o : OState) : SameCode o (Chip.putText text o) := fun a ha => by
  unfold Step32.isCode at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
  unfold Chip.putText; rw [putBytes_mem, ite_eq_right (by omega)]

/-- an instruction that a run reaches is covered, if the code memory still holds the program -/
theorem PlainCode.covered {o0 o : OState} (P : PlainCode o0) (same : SameCode o0 o) {E : M.Env} {s : M.State} (h : Shows E s o) (hc : s.anchor + s.n < 65536) (k : Keeps o) : Covered o := by
  have pc : (pcOf o).toNat = 262144 + 4 * (s.anchor + s.n) := by rw [h.pc, codeAddr_nat hc.le]
  have w : ∀ w, WordAt o (pcOf o).toNat w → ¬Own w ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32 := fun w hw => by
    rw [pc] at hw; exact P _ hc _ (same.word hc hw)
  exact ⟨⟨fun c => (w _ c).2.1 rfl, fun c => (w _ c).2.2 rfl, k.1⟩, fun _ hw => (w _ hw).1, k.2⟩

/-! ### the two chats side by side -/

theorem words_machine (l : List Tok) : (l.map idOf).filter isWord = [] := by
  rw [List.filter_eq_nil_iff]
  intro q hq
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq
  simp [isWord, idOf]
theorem words_one {q : ℕ} (h : q < 248320) : [q].filter isWord = [q] := by simp [isWord, h]

theorem trailing_word {w : List ℕ} {q : ℕ} (h : q < 248320) : trailing (w ++ [q]) = 0 := by
  unfold trailing
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons_of_neg (by simp [isWord, h])]; rfl
theorem trailing_machine (l : List ℕ) : ∀ (w : List ℕ), (∀ q ∈ l, 248320 ≤ q) → trailing (w ++ l) = trailing w + l.length := by
  induction l with
  | nil => intro w _; simp
  | cons q l ih =>
    intro w h
    have hq := h q (by simp)
    have nw : isWord q = false := by
      unfold isWord; rw [← Bool.not_eq_true]; intro h; exact absurd (Nat.blt_eq.mp h) (by omega)
    have one : trailing (w ++ [q]) = trailing w + 1 := by
      unfold trailing
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons_of_pos (by simp [nw]), List.length_cons]
    rw [show w ++ q :: l = w ++ [q] ++ l by simp, ih _ fun p hp => h p (List.mem_cons_of_mem _ hp), one, List.length_cons]; omega
theorem trailing_toks (w : List ℕ) (l : List Tok) : trailing (w ++ l.map idOf) = trailing w + l.length := by
  rw [trailing_machine _ _ fun q hq => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq; unfold idOf; omega, List.length_map]

/-- the official state at this place -/
def Side.state : Side → OState
  | .model o _ => o
  | .run o _ _ => o

theorem pc_putText (text : ℕ → Word) (o : OState) : pcOf (putText text o) = pcOf o := by unfold pcOf Link.val putText; rw [putBytes_regs]

/-- The two chats stand at the same place, the machine and the official model are in the same state, and the official model keeps pace.  `w`: the tokens of the chat with the machine. -/
def SamePlace (E : M.Env) (w : List ℕ) : Turn → Side → Prop
  | .model s c, .model o c' => c' = c ∧ (s.anchor < 65536 ∧ s.n ≤ 63) ∧ ∃ τ, Shows { E with text := τ } s o
  | .start s c, .run o c' k => c' = c ∧ (s.anchor < 65536 ∧ s.n ≤ 63) ∧ Shows (c.env E) s o ∧ k = 0 ∧ trailing w = 0
  | .machine s c, .run o c' k => c' = c ∧ (s.anchor < 65536 ∧ s.n ≤ 63) ∧ Shows (c.env E) s o ∧ trailing w ≤ 13 * k + 1 + (if s.n = 0 then 1 else 0)
  | .char s c q, .run o c' k => c' = c ∧ ∃ s1, s = s1.next ∧ (s1.anchor < 65536 ∧ s1.n ≤ 63) ∧ Prints (c.env E) s1 q ∧ Shows (c.env E) s1 o ∧ trailing w ≤ 13 * k + 3
  | .line s c, .run o c' k => c' = c ∧ ∃ s1 r w1, s = s1.next ∧ (s1.anchor < 65536 ∧ s1.n ≤ 63) ∧ M.stepM (c.env E) s1 = some r ∧ r.next = none ∧ Shows (c.env E) s1 o ∧ w = w1 ++ r.toks.map idOf ∧ trailing w ≤ 13 * k + 14
  | _, _ => False

theorem SamePlace.pace {E : M.Env} {w : List ℕ} {t : Turn} {o : OState} {c : Caught} {k : ℕ} (h : SamePlace E w t (.run o c k)) : trailing w ≤ 13 * (k + 1) + 1 := by
  cases t with
  | model s c' => exact h.elim
  | start s c' => obtain ⟨_, _, _, _, h⟩ := h; omega
  | machine s c' => obtain ⟨_, _, _, h⟩ := h; split_ifs at h <;> omega
  | char s c' q => obtain ⟨_, _, _, _, _, _, h⟩ := h; omega
  | line s c' => obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h; omega

/-- when the language model is next, the last token is a word of the text -/
theorem Dialog.last_word {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {s : M.State} {c : Caught} (D : Dialog txt E s0 c0 w (.model s c)) : w = [] ∨ ∃ w' q, w = w' ++ [q] ∧ q < 248320 := by
  cases D with
  | begin => exact Or.inl rfl
  | word _ text _ => exact Or.inr ⟨_, _, rfl, text⟩
  | line _ => exact Or.inr ⟨_, _, rfl, (echo_charTok (p := 10) (by norm_num)).2.1⟩

/-- the word index has not run over the end of the code memory: the program counter is in the code memory -/
theorem Shows.within {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) (ha : s.anchor < 65536) (hn : s.n ≤ 63) (i : Step32.isCode (pcOf o) = true) : s.anchor + s.n < 65536 := h.inside ha hn i

/-- where the counter of instructions is full, the machine writes one token and stays in its state -/
theorem step_full {E : M.Env} {s : M.State} (h : s.n = 63) : M.stepM E s = some ⟨[⟨M.fR, s.pc⟩], some (s.jump s.pc)⟩ := by
  unfold M.stepM M.step; rw [ite_eq_left h, ite_eq_left h]

/-- **The two chats, turn by turn.**  `going`, `printing` and `ending`: every instruction that the chat with the machine goes through is covered by the theorems.  Then the chat with the official model stands at the same place. -/
theorem Dialog.follows {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} (D : Dialog txt E s0 c0 w t) {τ : ℕ → Word} {o0 : OState} (start : Shows { E with text := τ } s0 o0)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true)
    (going : ∀ (w' : List ℕ) (s : M.State) (c : Caught) (o : OState) (k : ℕ) (r : M.Step) (s' : M.State), w' ++ r.toks.map idOf <+: w → OfficialChat txt o0 c0 (w'.filter isWord) (.run o c k) → Shows (c.env E) s o → s.anchor + s.n < 65536 →
      SameCode o0 o → s.n ≠ 63 → M.stepM (c.env E) s = some r → r.next = some s' → Covered o)
    (printing : ∀ (w' : List ℕ) (s : M.State) (c : Caught) (o : OState) (k q : ℕ), w' ++ [charTok q] <+: w → OfficialChat txt o0 c0 (w'.filter isWord) (.run o c k) → Shows (c.env E) s o → s.anchor + s.n < 65536 →
      SameCode o0 o → Prints (c.env E) s q → Covered o)
    (ending : ∀ (w' : List ℕ) (s : M.State) (c : Caught) (o : OState) (k : ℕ) (r : M.Step), w' ++ r.toks.map idOf ++ [charTok 10] <+: w → OfficialChat txt o0 c0 ((w' ++ r.toks.map idOf).filter isWord) (.run o c k) → Shows (c.env E) s o →
      s.anchor + s.n < 65536 → SameCode o0 o → s.n ≠ 63 → M.stepM (c.env E) s = some r → r.next = none → Covered o) :
    ∃ side, OfficialChat txt o0 c0 (w.filter isWord) side ∧ SamePlace E w t side ∧ Step32.isCode (pcOf side.state) = true ∧ SameCode o0 side.state := by
  have full : ∀ {E : M.Env} {s : M.State} {r : M.Step}, M.stepM E s = some r → r.next = none → s.n ≠ 63 := fun {E s r} hr hnx h => by
    have e0 := step_full (E := E) h
    rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0; simp at hnx
  have up : ∀ {a b c : List ℕ}, c <+: a → c <+: a ++ b := fun h => h.trans (List.prefix_append _ _)
  induction D with
  | begin => exact ⟨.model o0 c0, .begin, ⟨rfl, ⟨ha, hn⟩, τ, start⟩, inside, fun _ _ => rfl⟩
  | @word w s c q _ text other ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | run o c' k => exact B.elim
    | model o c' =>
      obtain ⟨rfl, b, sh⟩ := B
      exact ⟨.model o (c'.add txt q), by rw [List.filter_append, words_one text]; exact O.word text other, ⟨rfl, b, sh⟩, inn, sc⟩
  | @close w s c _ ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | run o c' k => exact B.elim
    | model o c' =>
      obtain ⟨rfl, b, _, sh⟩ := B
      exact ⟨.run (putText (c'.add txt qClose).text o) (c'.add txt qClose) 0, by rw [List.filter_append, words_one (by unfold qClose; norm_num)]; exact O.close, ⟨rfl, b, sh.putText _, rfl, trailing_word (by unfold qClose; norm_num)⟩,
        by show Step32.isCode (pcOf (putText _ o)) = true; rw [pc_putText]; exact inn, fun a ha => (SameCode.putText _ o a ha).trans (sc a ha)⟩
  | @start w s c _ ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, b, sh, rfl, p⟩ := B
      refine ⟨.run o c' 0, ?_, ⟨rfl, b, sh, ?_⟩, inn, sc⟩
      · rw [List.filter_append, show [idOf ⟨M.fGO, 0⟩].filter isWord = [] from words_machine [⟨M.fGO, 0⟩], List.append_nil]; exact O
      · rw [show [idOf ⟨M.fGO, 0⟩] = [(⟨M.fGO, 0⟩ : Tok)].map idOf from rfl, trailing_toks, p]; simp
  | @step w s s' c r _ hr hnx ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, ⟨b1, b2⟩, sh, p⟩ := B
      have hc := sh.within b1 b2 inn
      have tx : (w ++ r.toks.map idOf).filter isWord = w.filter isWord := by rw [List.filter_append, words_machine, List.append_nil]
      by_cases h63 : s.n = 63
      · -- the counter is full: one token, and the state is the same
        have e0 := step_full (E := c'.env E) h63
        rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0
        simp only [Option.some.injEq] at hnx; subst hnx
        obtain ⟨P, Q⟩ := sh.mid
        refine ⟨.run o c' k, by rw [tx]; exact O, ⟨rfl, ⟨Nat.mod_lt _ (by norm_num), Nat.zero_le _⟩, .of P (Q.refresh hc), ?_⟩, inn, sc⟩
        rw [trailing_toks, ite_eq_left (show (s.jump s.pc).n = 0 from rfl)]
        rw [ite_eq_right (by omega)] at p
        simp only [List.length_singleton]; omega
      · have F := going w s c' o k r s' List.prefix_rfl O sh hc sc h63 hr hnx
        obtain ⟨o', e, _, x | ⟨x, _⟩⟩ := sh.record hc F b1 b2 h63 hr
        · obtain ⟨s'', k1, k2, k3, k4, k5⟩ := x
          rw [hnx] at k1; simp only [Option.some.injEq] at k1; subst k1
          refine ⟨.run o' c' (k + 1), by rw [tx]; exact O.step e k2, ⟨rfl, ⟨k4, k5⟩, k3, ?_⟩, k2, fun a ha => (sh.code_kept hc F.plain e k2 a ha).trans (sc a ha)⟩
          have l := stepM_len hr
          rw [trailing_toks]
          have : (if s.n = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · rw [hnx] at x; simp at x
  | @print w s c q _ hp ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, b, sh, p⟩ := B
      refine ⟨.run o c' k, ?_, ⟨rfl, s, rfl, b, hp, sh, ?_⟩, inn, sc⟩
      · rw [List.filter_append, show [idOf ⟨M.fBYTE, q⟩].filter isWord = [] from words_machine [⟨M.fBYTE, q⟩], List.append_nil]; exact O
      · rw [show [idOf ⟨M.fBYTE, q⟩] = [(⟨M.fBYTE, q⟩ : Tok)].map idOf from rfl, trailing_toks]
        have : (if s.n = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        simp only [List.length_singleton]; omega
  | @char w s c q _ hq ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, s1, rfl, ⟨b1, b2⟩, pr, sh, p⟩ := B
      have hc := sh.within b1 b2 inn
      have F := printing w s1 c' o k q List.prefix_rfl O sh hc sc pr
      obtain ⟨pc, rfl⟩ := sh.prints hc F pr
      obtain ⟨t, e⟩ := sh.has_step hc F.plain
      have ra := sh.print_raised hc F pc e
      have n63 := pr.due
      have ch := echo_charTok hq
      refine ⟨.run (resume o) c' 0, ?_, ⟨rfl, ⟨b1, by show s1.n + 1 ≤ 63; omega⟩, sh.resume, ?_⟩, sh.resume_inside hc F, sc⟩
      · rw [List.filter_append, words_one ch.2.1]
        exact O.print pc e (ra.returns sh.good) hq
      · rw [trailing_word ch.2.1]; omega
  | @stop w s c r _ hr hnx ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, b, sh, p⟩ := B
      refine ⟨.run o c' k, ?_, ⟨rfl, s, r, w, rfl, b, hr, hnx, sh, rfl, ?_⟩, inn, sc⟩
      · rw [List.filter_append, words_machine, List.append_nil]; exact O
      · have l := stepM_len hr
        rw [trailing_toks]
        have : (if s.n = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
  | @line w s c _ ih =>
    obtain ⟨side, O, B, inn, sc⟩ := ih (fun w' s c o k r s' h => going w' s c o k r s' (up h)) (fun w' s c o k q h => printing w' s c o k q (up h)) fun w' s c o k r h => ending w' s c o k r (up h)
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, s1, r, w1, rfl, ⟨b1, b2⟩, hr, hnx, sh, rfl, _⟩ := B
      have hc := sh.within b1 b2 inn
      have h63 := full hr hnx
      have F := ending w1 s1 c' o k r List.prefix_rfl O sh hc sc h63 hr hnx
      obtain ⟨o', e, np, ⟨_, x, _⟩ | ⟨_, x⟩⟩ := sh.record hc F b1 b2 h63 hr
      · rw [hnx] at x; simp at x
      · refine ⟨.model (resume o) c', ?_, ⟨rfl, ⟨b1, by show s1.n + 1 ≤ 63; omega⟩, _, sh.resume⟩, sh.resume_inside hc F, sc⟩
        rw [List.filter_append, words_one (echo_charTok (p := 10) (by norm_num)).2.1]
        exact O.stop np e x

/-- **Every chat with the machine is a chat with the official model.**  The machine in the language model and the official model start in the same state, with the program counter in the code memory; the code memory holds no word that the
theorems leave out (`PlainCode`), and no run of this chat does what they leave out (`Keeps`).  Then to the chat with the machine belongs a chat with the official model with the same text: the same words of the language model, the same
printed characters, the same new lines, in the same order; and they stand at the same place. -/
theorem Dialog.official {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} (D : Dialog txt E s0 c0 w t) {τ : ℕ → Word} {o0 : OState} (start : Shows { E with text := τ } s0 o0)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true)
    (code : PlainCode o0) (keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: w.filter isWord → Keeps o) :
    ∃ side, OfficialChat txt o0 c0 (w.filter isWord) side ∧ SamePlace E w t side ∧ Step32.isCode (pcOf side.state) = true ∧ SameCode o0 side.state := by
  have sub : ∀ {a b : List ℕ}, a <+: b → a.filter isWord <+: b.filter isWord := fun h => h.filter _
  refine D.follows start ha hn inside (fun w' s c o k r s' h O sh hc sc _ _ _ => code.covered sc sh hc (keeps _ _ _ _ O (sub ((List.prefix_append _ _).trans h))))
    (fun w' s c o k q h O sh hc sc _ => code.covered sc sh hc (keeps _ _ _ _ O (sub ((List.prefix_append _ _).trans h)))) fun w' s c o k r h O sh hc sc _ _ _ => code.covered sc sh hc (keeps _ _ _ _ O (sub ((List.prefix_append _ _).trans h)))

/-! ### what the user reads -/

section
variable {ids : ℕ → ℕ} {N : ℕ} {w : List ℕ} (same : ∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) (rest : ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q)
include same rest

/-- the tokens of a dialog that holds the run as far as position `N`, and behind it only tokens of the machine -/
theorem front_rest : w = ((List.range (N - 2)).map fun i => ids (i + 3)) ++ w.drop (N - 2) ∧ ∀ q ∈ w.drop (N - 2), 248320 ≤ q := by
  have a : w.take (N - 2) = (List.range (N - 2)).map fun i => ids (i + 3) := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_map]
    by_cases h : i < N - 2
    · rw [ite_eq_left h, same i (by omega), List.getElem?_range h]; rfl
    · rw [ite_eq_right h, List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl
  refine ⟨by rw [← a]; exact (List.take_append_drop (N - 2) w).symm, fun q hq => ?_⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  rw [List.getElem?_drop] at hi
  exact rest (N - 2 + i) q (by omega) hi

theorem visible_of : w.filter isWord = visible ids N := by
  obtain ⟨e, m⟩ := front_rest same rest
  have b : (w.drop (N - 2)).filter isWord = [] := by
    rw [List.filter_eq_nil_iff]; intro q hq; have := m q hq; simp [isWord]; omega
  rw [e, List.filter_append, b, List.append_nil]; rfl

theorem trailing_of : trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ trailing w := by
  obtain ⟨e, m⟩ := front_rest same rest
  conv_rhs => rw [e, trailing_machine _ _ m]
  exact Nat.le_add_right _ _

end

/-- the two chats at the same place: every token up to position `N` is accounted for -/
theorem SamePlace.keeps {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} {side : Side} (D : Dialog txt E s0 c0 w t) (B : SamePlace E w t side) {ids : ℕ → ℕ} {N : ℕ} (h3 : 3 ≤ N) (len : N ≤ w.length + 2)
    (same : ∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) (rest : ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q) : side.KeepsPace ids N := by
  cases side with
  | run o c k => exact (trailing_of same rest).trans B.pace
  | model o c =>
    show ids N < 248320
    cases t with
    | model s c' =>
      rcases D.last_word with rfl | ⟨w', q, rfl, hq⟩
      · simp at len; omega
      · rw [List.length_append, List.length_singleton] at len
        have at' : (w' ++ [q])[w'.length]? = some q := by rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        by_cases e : N = w'.length + 3
        · have := same w'.length (by omega)
          rw [at'] at this; simp only [Option.some.injEq] at this
          rw [e, ← this]; exact hq
        · exact absurd (rest w'.length q (by omega) at') (by omega)
    | start _ _ => exact B.elim
    | machine _ _ => exact B.elim
    | char _ _ _ => exact B.elim
    | line _ _ => exact B.elim

/-- the stored word of an instruction that the theorems cover -/
theorem romWord_op (pc : Word) (d : Step32.Decoded) : M.opOf (romWord pc d) ∈ runOps := by
  have low : ∀ {op rd a b sp : ℕ}, op ∈ runOps → M.opOf (pack op rd a b sp) ∈ runOps := by
    intro op rd a b sp h
    have h128 : op < 128 := by have : ∀ u ∈ runOps, u < 128 := by decide
                               exact this _ h
    have e : M.opOf (pack op rd a b sp) = op := by
      unfold M.opOf M.byte pack
      rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
    rw [e]; exact h
  cases d with
  | illegal => show M.opOf (0 : Word) ∈ runOps; decide
  | outside => show M.opOf (0 : Word) ∈ runOps; decide
  | inst i =>
    cases i with
    | lui rd imm => exact low (by decide)
    | auipc rd imm => exact low (by decide)
    | jal rd o => exact low (by decide)
    | jalr rd a imm => exact low (by decide)
    | branch c a b o => exact low (plainOps_run _ (condNum_plain c))
    | load w u rd a imm => exact low (plainOps_run _ (loadNum_plain w u))
    | store w a b imm => exact low (plainOps_run _ (storeNum_plain w))
    | opImm op rd a imm => exact low (plainOps_run _ (immNum_plain op))
    | shiftImm op rd a sh => exact low (plainOps_run _ (immNum_plain op))
    | op op rd a b => exact low (plainOps_run _ (opNum_plain op))
    | fence => exact low (by decide)
    | ecall => exact low (by decide)
    | ebreak => exact low (by decide)

/-- where no word of the code memory is left out, every stored word is a covered operation -/
theorem PlainCode.stored {o : OState} (P : PlainCode o) {E : M.Env} {s : M.State} (h : Shows E s o) (i : ℕ) (hi : i < 65536) : M.opOf (E.rom i) ∈ runOps := by
  obtain ⟨w, a, b⟩ := h.code i hi
  rw [b (P i hi w a).1]; exact romWord_op _ _

/-- **What the user reads is a chat with the official RISC-V model.**  A chat with the machine holds the tokens of a run as far as position `N`, and behind them only tokens of the machine.  Then the text of the run as far as `N` is the
text of a chat with the official model that starts in the same state; and every token is accounted for. -/
theorem chat_serves {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {ids : ℕ → ℕ} {N : ℕ} (h3 : 3 ≤ N)
    (dialog : ∃ w t, Dialog txt E s0 c0 w t ∧ N ≤ w.length + 2 ∧ (∀ i, i + 3 ≤ N → w[i]? = some (ids (i + 3))) ∧ ∀ i q, N < i + 3 → w[i]? = some q → 248320 ≤ q)
    {τ : ℕ → Word} {o0 : OState} (start : Shows { E with text := τ } s0 o0) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0)
    (keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: visible ids N → Keeps o) : ∃ side, OfficialChat txt o0 c0 (visible ids N) side ∧ side.KeepsPace ids N := by
  obtain ⟨w, t, D, len, same, rest⟩ := dialog
  have e := visible_of same rest
  rw [← e] at keeps ⊢
  obtain ⟨side, O, B, _⟩ := D.official start ha hn inside code keeps
  exact ⟨side, O, B.keeps D h3 len same rest⟩

end Chip

#print axioms Chip.Dialog.official
