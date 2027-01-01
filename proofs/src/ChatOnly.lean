/-
ChatOnly: what the program prints is determined.  Two chats with the official RISC-V model that start in the same state differ first in a word of the language model.
-/
import ChatRiscv

namespace Chip

open M (Word Tok)
open Link (OState)

/-! ### one turn of a chat with the official model -/

/-- one turn: who is next, the token of the text that is written, if any, and who is next behind it.  These are the rules of `OfficialChat`, one by one. -/
inductive ChatTurn (txt : ℕ → ℕ) : Side → Option ℕ → Side → Prop
  | word {o : OState} {c : Caught} {q : ℕ} (text : q < 248320) (other : q ≠ qClose) : ChatTurn txt (.model o c) (some q) (.model o (c.add txt q))
  | close {o : OState} {c : Caught} : ChatTurn txt (.model o c) (some qClose) (.run (putText (c.add txt qClose).text o) (c.add txt qClose) 0)
  | step {o o' : OState} {c : Caught} {k : ℕ} (e : OfficialStep o o') (inside : Step32.isCode (pcOf o') = true) : ChatTurn txt (.run o c k) none (.run o' c (k + 1))
  | print {o t o' : OState} {c : Caught} {k : ℕ} (call : PrintCall o) (e : OfficialStep o t) (back : Returned t o') (char : (Link.xval o 10).toNat % 512 < 260) :
      ChatTurn txt (.run o c k) (some (charTok ((Link.xval o 10).toNat % 512))) (.run o' c 0)
  | stop {o t : OState} {c : Caught} {k : ℕ} (other : ¬PrintCall o) (e : OfficialStep o t) (out : Step32.isCode (pcOf t) = false) : ChatTurn txt (.run o c k) (some (charTok 10)) (.model (resume o) c)

/-- a turn more -/
theorem OfficialChat.turn {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {v : List ℕ} {a b : Side} {e : Option ℕ} (h : OfficialChat txt o0 c0 v a) (g : ChatTurn txt a e b) : OfficialChat txt o0 c0 (v ++ e.toList) b := by
  cases g with
  | word text other => exact h.word text other
  | close => exact h.close
  | step e inside => rw [show (none : Option ℕ).toList = [] from rfl, List.append_nil]; exact h.step e inside
  | print call e back char => exact h.print call e back char
  | stop other e out => exact h.stop other e out

/-- the text of the first `i` turns -/
def textOf (e : ℕ → Option ℕ) (i : ℕ) : List ℕ := (List.range i).flatMap fun j => (e j).toList
theorem textOf_succ (e : ℕ → Option ℕ) (i : ℕ) : textOf e (i + 1) = textOf e i ++ (e i).toList := by unfold textOf; rw [List.range_succ, List.flatMap_append]; simp
theorem textOf_congr {e e' : ℕ → Option ℕ} {i : ℕ} (h : ∀ j, j < i → e j = e' j) : textOf e i = textOf e' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [textOf_succ, textOf_succ, ih fun j hj => h j (by omega), h i (by omega)]
theorem textOf_prefix (e : ℕ → Option ℕ) {i k : ℕ} (h : i ≤ k) : textOf e i <+: textOf e k := by
  induction k with
  | zero => obtain rfl : i = 0 := by omega
            exact List.prefix_rfl
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with c | c
    · rw [textOf_succ]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · obtain rfl : i = k + 1 := by omega
      exact List.prefix_rfl

/-- a chat is a sequence of turns -/
theorem OfficialChat.turns {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {v : List ℕ} {a : Side} (h : OfficialChat txt o0 c0 v a) :
    ∃ (m : ℕ) (s : ℕ → Side) (e : ℕ → Option ℕ), s 0 = .model o0 c0 ∧ s m = a ∧ textOf e m = v ∧ ∀ i, i < m → ChatTurn txt (s i) (e i) (s (i + 1)) := by
  have more : ∀ {v : List ℕ} {a b : Side} {q : Option ℕ}, (∃ (m : ℕ) (s : ℕ → Side) (e : ℕ → Option ℕ), s 0 = .model o0 c0 ∧ s m = a ∧ textOf e m = v ∧ ∀ i, i < m → ChatTurn txt (s i) (e i) (s (i + 1))) → ChatTurn txt a q b →
      ∃ (m : ℕ) (s : ℕ → Side) (e : ℕ → Option ℕ), s 0 = .model o0 c0 ∧ s m = b ∧ textOf e m = v ++ q.toList ∧ ∀ i, i < m → ChatTurn txt (s i) (e i) (s (i + 1)) := by
    rintro v a b q ⟨m, s, e, s0, sm, tm, g⟩ new
    refine ⟨m + 1, fun i => if i = m + 1 then b else s i, fun i => if i = m then q else e i, ?_, ite_eq_left rfl, ?_, fun i hi => ?_⟩
    · beta_reduce; rw [ite_eq_right (by omega)]; exact s0
    · rw [textOf_succ, textOf_congr (e' := e) fun j hj => by rw [ite_eq_right (by omega)], tm, ite_eq_left rfl]
    · beta_reduce
      by_cases h : i = m
      · subst h; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, sm]; exact new
      · rw [ite_eq_right (by omega), ite_eq_right h, ite_eq_right (by omega)]; exact g i (by omega)
  induction h with
  | begin => exact ⟨0, fun _ => .model o0 c0, fun _ => none, rfl, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | word _ text other ih => exact more ih (.word text other)
  | close _ ih => exact more ih .close
  | step _ e inside ih => have := more ih (.step e inside); rwa [show (none : Option ℕ).toList = [] from rfl, List.append_nil] at this
  | print _ call e back char ih => exact more ih (.print call e back char)
  | stop _ other e out ih => exact more ih (.stop other e out)

/-- behind every one of its turns the chat was a chat -/
theorem chat_upto {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {m : ℕ} {s : ℕ → Side} {e : ℕ → Option ℕ} (s0 : s 0 = .model o0 c0) (g : ∀ i, i < m → ChatTurn txt (s i) (e i) (s (i + 1))) : ∀ i, i ≤ m → OfficialChat txt o0 c0 (textOf e i) (s i) := by
  intro i
  induction i with
  | zero => intro _; rw [s0]; exact .begin
  | succ i ih => intro hi; rw [textOf_succ]; exact (ih (by omega)).turn (g i (by omega))

/-! ### the next turn is determined, but for the words of the language model -/

/-- the same place in two chats: the same one is next, the same text was caught, as many instructions were executed since the last token of the text, and the two official states have the same registers, memories and program counter -/
def Alike : Side → Side → Prop
  | .model o c, .model o' c' => c = c' ∧ ∃ σ, Link.Rel σ o ∧ Link.Rel σ o'
  | .run o c k, .run o' c' k' => (c = c' ∧ k = k') ∧ ∃ σ, Link.Rel σ o ∧ Link.Rel σ o'
  | _, _ => False

/-- the host writes the text buffer: the plain state gets the same bytes -/
def textIn (text : ℕ → Word) (σ : Step32.State) : Step32.State :=
  { σ with mem := fun a => if 32768 ≤ a.toNat ∧ a.toNat < 34816 then BitVec.ofNat 8 ((text ((a.toNat - 32768) / 4)).toNat / 256 ^ ((a.toNat - 32768) % 4)) else σ.mem a }

theorem rel_putText {σ : Step32.State} {o : OState} (h : Link.Rel σ o) (text : ℕ → Word) : Link.Rel (textIn text σ) (putText text o) := by
  have v : ∀ r, Link.val (putText text o) r = Link.val o r := fun r => by unfold Link.val putText; rw [putBytes_regs]
  refine ⟨putBytes_good _ h.good, fun r => ?_, (v _).trans h.pc, fun a ha => ?_⟩
  · have : Link.xval (putText text o) r = Link.xval o r := by unfold Link.xval; simp only [v]
    rw [this, h.x r]; rfl
  · unfold putText; rw [putBytes_mem]
    show _ = some (if 32768 ≤ a.toNat ∧ a.toNat < 34816 then _ else σ.mem a)
    by_cases c : 32768 ≤ a.toNat ∧ a.toNat < 34816
    · rw [ite_eq_left (by omega), ite_eq_left c]
    · rw [ite_eq_right (by omega), ite_eq_right c]; exact h.mem a ha

theorem rel_resume {σ : Step32.State} {o : OState} (h : Link.Rel σ o) : Link.Rel σ.advance (resume o) := by
  refine ⟨Link.Good.wr h.good (r := .PC) _ rfl, fun r => ?_, ?_, h.mem⟩
  · show Link.xval (Link.wr o .PC _) r = _; rw [Link.xval_wr _ _ _ _ rfl]; exact h.x r
  · show Link.val (Link.wr o .PC _) .PC = σ.pc + 4
    rw [Link.val_wr_same]; show Link.val o .PC + 4 = _; rw [h.pc]

/-- what one step of the official model does, for a state that shows `σ` -/
theorem step_agrees {σ : Step32.State} {o o' : OState} (h : Link.Rel σ o) (ho : Step32.step σ ≠ .outside) (e : OfficialStep o o') : Link.Agrees σ o' (Step32.step σ) := by
  obtain ⟨o1, tick, n, b, r, e⟩ := e
  have R1 : Link.Rel σ o1 := by
    rcases tick with rfl | tick
    · exact h
    · obtain ⟨o2, t, R2⟩ := Link.tick_rel h
      rw [tick] at t
      injection t with _ t2
      rw [t2]; exact R2
  obtain ⟨o2, e1, a⟩ := Link.official_step R1 n b ho
  rw [e] at e1
  injection e1 with _ e2
  rw [e2]; exact a

/-- two official states that show the same plain state are the same for the plain state of the first -/
theorem rel_first {σ : Step32.State} {o o' : OState} (h : Link.Rel σ o) (h' : Link.Rel σ o') : Link.Rel (plainOf o) o ∧ Link.Rel (plainOf o) o' := by
  have x : ∀ r, (plainOf o).x r = σ.x r := fun r => by
    have : (plainOf o).x r = Link.xval o r := by
      unfold Step32.State.x
      by_cases h0 : r = 0
      · rw [ite_eq_left h0, h0]; rfl
      · rw [ite_eq_right h0]; rfl
    rw [this]; exact h.x r
  have m : ∀ a : Word, Link.isMem a = true → (plainOf o).mem a = σ.mem a := fun a ha => by show (o.mem.get? a.toNat).getD 0 = _; rw [h.mem a ha]; rfl
  have p : (plainOf o).pc = σ.pc := h.pc
  exact ⟨⟨h.good, fun r => by rw [x]; exact h.x r, by rw [p]; exact h.pc, fun a ha => by rw [m a ha]; exact h.mem a ha⟩,
    ⟨h'.good, fun r => by rw [x]; exact h'.x r, by rw [p]; exact h'.pc, fun a ha => by rw [m a ha]; exact h'.mem a ha⟩⟩

/-- the words of the two states at the program counter are the same -/
theorem same_call {σ : Step32.State} {o o' : OState} (h : Link.Rel σ o) (h' : Link.Rel σ o') (inside : Step32.isCode σ.pc = true) (al : σ.pc.toNat % 4 = 0) : PrintCall o ↔ PrintCall o' := by
  have ins := inside
  unfold Step32.isCode at ins
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ins
  have m : ∀ j, j < 4 → Link.isMem (BitVec.ofNat 32 (σ.pc.toNat + j)) = true := fun j hj => by
    apply isCode_mem; unfold Step32.isCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  have w : ∀ x, WordAt o (pcOf o).toNat x ↔ WordAt o' (pcOf o').toNat x := fun x => by
    rw [show pcOf o = σ.pc from h.pc, show pcOf o' = σ.pc from h'.pc, wordAt_load h.mem m (by omega), wordAt_load h'.mem m (by omega)]
  unfold PrintCall
  rw [w, h.x, h'.x]

/-- what is known of the official state while a run goes: the program counter is a word address of the code memory, and the next instruction is not left out -/
structure Regular (o : OState) : Prop where
  inside : Step32.isCode (pcOf o) = true
  word : (pcOf o).toNat % 4 = 0
  known : Step32.step (plainOf o) ≠ .outside

/-- behind a call that the host has served the registers and the memory are the same, and the program counter stands at the next instruction -/
theorem rel_returned {σ : Step32.State} {t o' : OState} (f : Link.Faulted .ecall σ t) (b : Returned t o') : Link.Rel σ.advance o' := by
  refine ⟨b.good, fun r => ?_, ?_, fun a ha => ?_⟩
  · rw [b.reg, f.x]; rfl
  · show pcOf o' = σ.pc + 4; rw [b.pc, f.epc]
  · rw [b.mem a ha, f.mem a ha]; rfl

/-- **The next turn is determined**, unless the language model writes: from the same place the same token follows, or none, and the same place. -/
theorem ChatTurn.alone {txt : ℕ → ℕ} {a b a' b' : Side} {e e' : Option ℕ} (h : Alike a b) (reg : ∀ o c k, a = .run o c k → Regular o) (g : ChatTurn txt a e a') (g' : ChatTurn txt b e' b') :
    (e = e' ∧ Alike a' b') ∨ ∃ o c q q', a = .model o c ∧ e = some q ∧ e' = some q' ∧ q ≠ q' := by
  cases a with
  | model o c =>
    cases b with
    | run _ _ _ => exact h.elim
    | model o2 c2 =>
      obtain ⟨rfl, σ, r, r2⟩ := h
      cases g with
      | @word _ _ q _ other =>
        cases g' with
        | @word _ _ q' _ other' =>
          by_cases k : q = q'
          · subst k; exact Or.inl ⟨rfl, rfl, σ, r, r2⟩
          · exact Or.inr ⟨_, _, q, q', rfl, rfl, rfl, k⟩
        | close => exact Or.inr ⟨_, _, q, qClose, rfl, rfl, rfl, other⟩
      | close =>
        cases g' with
        | @word _ _ q' _ other' => exact Or.inr ⟨_, _, qClose, q', rfl, rfl, rfl, fun e => other' e.symm⟩
        | close => exact Or.inl ⟨rfl, ⟨rfl, rfl⟩, _, rel_putText r _, rel_putText r2 _⟩
  | run o c k =>
    cases b with
    | model _ _ => exact h.elim
    | run o2 c2 k2 =>
      obtain ⟨⟨rfl, rfl⟩, σ, r, r2⟩ := h
      obtain ⟨r, r2⟩ := rel_first r r2
      have R := reg o c k rfl
      have call := same_call r r2 R.inside R.word
      have a10 : Link.xval o2 10 = Link.xval o 10 := by rw [r2.x]; exact (r.x 10).symm
      have out : ∀ {t : OState} {f : Step32.Fault}, Link.Faulted f (plainOf o) t → Step32.isCode (pcOf t) = false := fun k => k.out
      left
      -- at the call that prints the specification raises the exception of the call
      have raises : PrintCall o → Step32.step (plainOf o) = .fault .ecall := fun p => by
        have ins := R.inside
        unfold Step32.isCode at ins
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ins
        have m : ∀ j, j < 4 → Link.isMem (BitVec.ofNat 32 ((pcOf o).toNat + j)) = true := fun j hj => by
          have al := R.word
          apply isCode_mem; unfold Step32.isCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
        have w := (wordAt_load r.mem m (by omega)).mp p.1
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
        unfold Step32.step
        rw [ite_eq_right (not_not.mpr (show (plainOf o).pc.toNat % 4 = 0 from R.word)), ite_eq_right (by rw [show Step32.isCode (plainOf o).pc = true from R.inside]; simp)]
        unfold Step32.stepWord
        rw [show (plainOf o).load32 (plainOf o).pc = 0x00000073#32 from w, show Step32.decode 0x00000073#32 = .inst .ecall from by decide]; rfl
      cases g with
      | @step _ o' _ _ s ins =>
        have k := step_agrees r R.known s
        cases g' with
        | @step _ o2' _ _ s2 ins2 =>
          have k2 := step_agrees r2 R.known s2
          cases hs : Step32.step (plainOf o) with
          | next σ' => rw [hs] at k k2; exact ⟨rfl, ⟨rfl, rfl⟩, σ', k, k2⟩
          | fault f => rw [hs] at k; rw [out k] at ins; simp at ins
          | outside => exact absurd hs R.known
        | print p s2 _ _ => rw [raises (call.mpr p)] at k; rw [out k] at ins; simp at ins
        | stop _ s2 out2 =>
          have k2 := step_agrees r2 R.known s2
          cases hs : Step32.step (plainOf o) with
          | next σ' =>
            rw [hs] at k k2
            rw [show pcOf _ = σ'.pc from k2.pc, ← show pcOf o' = σ'.pc from k.pc, ins] at out2; simp at out2
          | fault f => rw [hs] at k; rw [out k] at ins; simp at ins
          | outside => exact absurd hs R.known
      | @print _ t o' _ _ p s back char =>
        have k := step_agrees r R.known s
        have f := raises p
        rw [f] at k
        cases g' with
        | @step _ o2' _ _ s2 ins2 =>
          have k2 := step_agrees r2 R.known s2
          rw [f] at k2; rw [out k2] at ins2; simp at ins2
        | @print _ t2 o2' _ _ p2 s2 back2 _ =>
          have k2 := step_agrees r2 R.known s2
          rw [f] at k2
          exact ⟨by rw [a10], ⟨rfl, rfl⟩, _, rel_returned k back, rel_returned k2 back2⟩
        | stop no _ _ => exact absurd (call.mp p) no
      | @stop _ t _ _ no s out1 =>
        have k := step_agrees r R.known s
        cases g' with
        | @step _ o2' _ _ s2 ins2 =>
          have k2 := step_agrees r2 R.known s2
          cases hs : Step32.step (plainOf o) with
          | next σ' =>
            rw [hs] at k k2
            rw [show pcOf t = σ'.pc from k.pc, ← show pcOf o2' = σ'.pc from k2.pc, ins2] at out1; simp at out1
          | fault f => rw [hs] at k2; rw [out k2] at ins2; simp at ins2
          | outside => exact absurd hs R.known
        | print p _ _ _ => exact absurd (call.mpr p) no
        | stop _ _ _ => exact ⟨rfl, rfl, _, rel_resume r, rel_resume r2⟩

/-- **Two chats with the official model that start in the same state differ first in a word of the language model.**  So what the program prints, and where its runs end, is determined by what the language model writes.  (`reg`: at every
instruction that a run of the first chat reaches the program counter is a word address of the code memory, and the instruction is not left out.) -/
theorem chats_differ {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {σ : Step32.State} (start : Link.Rel σ o0) {v1 v2 : List ℕ} {a1 a2 : Side} (h1 : OfficialChat txt o0 c0 v1 a1) (h2 : OfficialChat txt o0 c0 v2 a2)
    (reg : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: v1 → Regular o) :
    v1 <+: v2 ∨ v2 <+: v1 ∨ ∃ v o c q1 q2, OfficialChat txt o0 c0 v (.model o c) ∧ q1 ≠ q2 ∧ v ++ [q1] <+: v1 ∧ v ++ [q2] <+: v2 := by
  obtain ⟨m1, s1, e1, b1, rfl, rfl, g1⟩ := h1.turns
  obtain ⟨m2, s2, e2, b2, rfl, rfl, g2⟩ := h2.turns
  -- as long as the turns are the same, the places are
  have same : ∀ i, i ≤ m1 → i ≤ m2 → (∀ j, j < i → e1 j = e2 j) → Alike (s1 i) (s2 i) := by
    intro i
    induction i with
    | zero => intro _ _ _; rw [b1, b2]; exact ⟨rfl, σ, start, start⟩
    | succ i ih =>
      intro l1 l2 eq
      have A := ih (by omega) (by omega) fun j hj => eq j (by omega)
      rcases (g1 i (by omega)).alone A (fun o c k h => reg _ o c k (h ▸ chat_upto b1 g1 i (by omega)) (textOf_prefix e1 (by omega))) (g2 i (by omega)) with ⟨_, k⟩ | ⟨_, _, q, q', _, k1, k2, ne⟩
      · exact k
      · exact absurd (by have := eq i (by omega); rw [k1, k2] at this; exact Option.some.inj this) ne
  by_cases all : ∀ j, j < min m1 m2 → e1 j = e2 j
  · rcases Nat.le_total m1 m2 with le | le
    · left
      rw [textOf_congr fun j hj => all j (by omega)]; exact textOf_prefix e2 le
    · right; left
      rw [← textOf_congr (e := e1) (e' := e2) fun j hj => all j (by omega)]; exact textOf_prefix e1 le
  · push Not at all
    have ex : ∃ j, j < min m1 m2 ∧ e1 j ≠ e2 j := all
    classical
    obtain ⟨hj, ne⟩ := Nat.find_spec ex
    have before : ∀ i, i < Nat.find ex → e1 i = e2 i := fun i hi => by
      by_contra c
      exact Nat.find_min ex hi ⟨by omega, c⟩
    generalize Nat.find ex = j at hj ne before
    have A := same j (by omega) (by omega) before
    rcases (g1 j (by omega)).alone A (fun o c k h => reg _ o c k (h ▸ chat_upto b1 g1 j (by omega)) (textOf_prefix e1 (by omega))) (g2 j (by omega)) with ⟨k, _⟩ | ⟨o, c, q, q', k0, k1, k2, nq⟩
    · exact absurd k ne
    · right; right
      refine ⟨textOf e1 j, o, c, q, q', k0 ▸ chat_upto b1 g1 j (by omega), nq, ?_, ?_⟩
      · have := textOf_prefix e1 (show j + 1 ≤ m1 by omega)
        rwa [textOf_succ, k1] at this
      · have := textOf_prefix e2 (show j + 1 ≤ m2 by omega)
        rw [textOf_succ, k2, ← textOf_congr before] at this; exact this

/-! ### the chat of a run of the language model is the only one with its words -/

/-- the counter of instructions set to 0: the same state -/
theorem Shows.fresh {E : M.Env} {s : M.State} {o : OState} (h : Shows E s o) (hc : s.anchor + s.n < 65536) : Shows E (s.jump s.pc) o := by
  obtain ⟨P, Q⟩ := h.mid
  exact .of P (Q.refresh hc)

/-- in every chat whose text is a beginning of `V` the official states are states of the machine, and the code memory holds the program -/
theorem OfficialChat.shown {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {v : List ℕ} {side : Side} (h : OfficialChat txt o0 c0 v side) {V : List ℕ} (hv : v <+: V) {E : M.Env} {s0 : M.State} (start : Shows E s0 o0) (ha : s0.anchor < 65536)
    (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: V → Keeps o) :
    ∃ (E' : M.Env) (s : M.State), Shows E' s side.state ∧ s.anchor < 65536 ∧ s.n ≤ 63 ∧ Step32.isCode (pcOf side.state) = true ∧ SameCode o0 side.state := by
  induction h with
  | begin => exact ⟨E, s0, start, ha, hn, inside, fun _ _ => rfl⟩
  | word _ _ _ ih => exact ih ((List.prefix_append _ _).trans hv)
  | @close v o c _ ih =>
    obtain ⟨E', s, sh, a, n, i, sc⟩ := ih ((List.prefix_append _ _).trans hv)
    exact ⟨_, s, sh.putText _, a, n, by show Step32.isCode (pcOf (putText _ o)) = true; rw [pc_putText]; exact i, fun a ha => (SameCode.putText _ o a ha).trans (sc a ha)⟩
  | @step v o o' c k h' e ins ih =>
    obtain ⟨E', s, sh, a, n, i, sc⟩ := ih hv
    have hc := sh.within a n i
    have F := code.covered sc sh hc (keeps _ _ _ _ h' hv)
    obtain ⟨_, s', _, _, ⟨sh', a', n'⟩, _⟩ := sh.one hc a n F.plain e ins
    exact ⟨E', s', sh', a', n', ins, fun a ha => (sh.code_kept hc F.plain e ins a ha).trans (sc a ha)⟩
  | @print v o t o' c k h' p e back _ ih =>
    have hv' := (List.prefix_append _ _).trans hv
    obtain ⟨E', s, sh, a, n, i, sc⟩ := ih hv'
    have hc := sh.within a n i
    have F := code.covered sc sh hc (keeps _ _ _ _ h' hv')
    have ra := sh.print_raised hc F p e
    have e4 : pcOf (resume o) = pcOf o + 4 := Link.val_wr_same _ _ _
    have pc : pcOf o' = pcOf (resume o) := by rw [back.pc, ra.epc]; exact e4.symm
    refine ⟨E', _, (sh.fresh hc).returned ra back, Nat.mod_lt _ (by norm_num), by show 0 + 1 ≤ 63; norm_num, ?_, fun a ha => ?_⟩
    · show Step32.isCode (pcOf o') = true; rw [pc]; exact sh.resume_inside hc F
    · show o'.mem.get? a.toNat = _; rw [back.mem a (isCode_mem ha), ra.mem a (isCode_mem ha)]; exact sc a ha
  | @stop v o t c k h' _ e _ ih =>
    have hv' := (List.prefix_append _ _).trans hv
    obtain ⟨E', s, sh, a, n, i, sc⟩ := ih hv'
    have hc := sh.within a n i
    have F := code.covered sc sh hc (keeps _ _ _ _ h' hv')
    exact ⟨E', _, (sh.fresh hc).resume, Nat.mod_lt _ (by norm_num), by show 0 + 1 ≤ 63; norm_num, sh.resume_inside hc F, sc⟩

/-- **The text is determined by the words of the language model.**  Let `V` be the text of a chat with the official model whose code and runs are as the theorem `chat_serves` asks, for example what a run of the language model shows.  Any
other chat with the official model that starts in the same state has the same text, as far as both go, or it differs first in a word of the language model. -/
theorem chat_only {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {V : List ℕ} {side : Side} (h : OfficialChat txt o0 c0 V side) {E : M.Env} {s0 : M.State} (start : Shows E s0 o0) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
    (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → v <+: V → Keeps o) {v' : List ℕ} {side' : Side} (h' : OfficialChat txt o0 c0 v' side') :
    V <+: v' ∨ v' <+: V ∨ ∃ v o c q q', OfficialChat txt o0 c0 v (.model o c) ∧ q ≠ q' ∧ v ++ [q] <+: V ∧ v ++ [q'] <+: v' := by
  refine chats_differ start.mid.1 h h' fun v o c k hc hv => ?_
  obtain ⟨E', s, sh, a, n, i, sc⟩ := hc.shown hv start ha hn inside code keeps
  have hi := sh.within a n i
  have F := code.covered sc sh hi (keeps _ _ _ _ hc hv)
  have p : pcOf o = codeAddr (s.anchor + s.n) := sh.pc
  exact ⟨i, by rw [p, codeAddr_nat hi.le]; omega, sh.not_outside hi F.plain⟩

end Chip

#print axioms Chip.chats_differ
#print axioms Chip.chat_only
