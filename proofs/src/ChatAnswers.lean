/-
ChatAnswers: how to prove what a program answers in the chat.  For the program one says at which places of a run something is known of the state, and how it gets from one such place to the next.  Then every chat with the official model has
the text that the program owes: behind every closed tool call the answer to the text of this call.  And no run of the program does what the closing theorems leave out.
-/
import ChatClean

namespace Chip

open M (Word Tok)
open Link (OState)

/-! ### the text of a chat in which every call is answered -/

/-- what was caught behind the words `u` of the language model -/
def caughtAfter (txt : ℕ → ℕ) (c : Caught) (u : List ℕ) : Caught := u.foldl (fun c q => c.add txt q) c

/-- a word of the language model; and behind the one that closes a tool call the characters that the program answers to the text of the call, and a new line -/
def reply (txt : ℕ → ℕ) (answer : (ℕ → Word) → List ℕ) (c : Caught) (q : ℕ) : List ℕ := if q = qClose then qClose :: (answer (c.add txt qClose).text).map charTok ++ [charTok 10] else [q]

/-- **The text of a chat**: the words `u` of the language model, and behind each one that closes a tool call the answer to this call -/
def chatText (txt : ℕ → ℕ) (answer : (ℕ → Word) → List ℕ) : Caught → List ℕ → List ℕ
  | _, [] => []
  | c, q :: u => reply txt answer c q ++ chatText txt answer (c.add txt q) u

section
variable {txt : ℕ → ℕ} {answer : (ℕ → Word) → List ℕ}

theorem caughtAfter_snoc (c : Caught) (u : List ℕ) (q : ℕ) : caughtAfter txt c (u ++ [q]) = (caughtAfter txt c u).add txt q := by unfold caughtAfter; rw [List.foldl_append]; rfl

theorem chatText_append (v : List ℕ) : ∀ (u : List ℕ) (c : Caught), chatText txt answer c (u ++ v) = chatText txt answer c u ++ chatText txt answer (caughtAfter txt c u) v := by
  intro u
  induction u with
  | nil => intro c; rfl
  | cons q u ih => intro c; show reply txt answer c q ++ chatText txt answer (c.add txt q) (u ++ v) = _; rw [ih, ← List.append_assoc]; rfl

theorem chatText_word (c : Caught) (u : List ℕ) {q : ℕ} (h : q ≠ qClose) : chatText txt answer c (u ++ [q]) = chatText txt answer c u ++ [q] := by
  rw [chatText_append]; show _ ++ (reply txt answer _ q ++ []) = _; rw [List.append_nil]; unfold reply; rw [ite_eq_right h]
theorem chatText_close (c : Caught) (u : List ℕ) :
    chatText txt answer c (u ++ [qClose]) = chatText txt answer c u ++ [qClose] ++ (answer ((caughtAfter txt c u).add txt qClose).text).map charTok ++ [charTok 10] := by
  rw [chatText_append]; show _ ++ (reply txt answer _ qClose ++ []) = _; rw [List.append_nil]; unfold reply; rw [ite_eq_left rfl]; simp

end

/-! ### a program, place by place -/

/-- from the state `σ` the program comes to a place `P` in plain steps, and then at most `r` instructions of the run are left, those steps counted -/
def Comes (P : ℕ → Step32.State → Prop) (r : ℕ) (σ : Step32.State) : Prop := ∃ n σ' r', Step32.run n σ = some σ' ∧ P r' σ' ∧ r' + n ≤ r

/-- **What one has to show of a program.**  `rest σ`: in the state `σ` the program waits for a call.  `place T p r σ`: in a run on the text `T` the program has printed the characters `p`, it is in the state `σ`, and at most `r` instructions are
left.  Then the program answers `answer T` to the text `T`, with at most `most` instructions. -/
structure Answers (rest : Step32.State → Prop) (place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop) (answer : (ℕ → Word) → List ℕ) (most : ℕ) : Prop where
  /-- a run begins -/
  begins : ∀ T σ, rest σ → Comes (place T []) most (textIn T σ)
  /-- from every place it goes on to another place, or it prints a character, or it makes the exit call, and then the whole answer was printed -/
  goes : ∀ T p r σ, place T p r σ → (∃ n σ' r', Step32.run (n + 1) σ = some σ' ∧ place T p r' σ' ∧ r' + (n + 1) ≤ r) ∨
    (Step32.step σ = .fault .ecall ∧ 1 ≤ r ∧ ((σ.x 17 = 1 ∧ (σ.x 10).toNat % 512 < 260 ∧ Comes (place T (p ++ [(σ.x 10).toNat % 512])) (r - 1) σ.advance) ∨ (σ.x 17 = 93 ∧ p = answer T ∧ rest σ.advance)))

theorem run_succ {n : ℕ} {σ σ' : Step32.State} (h : Step32.run (n + 1) σ = some σ') : ∃ σ1, Step32.step σ = .next σ1 ∧ Step32.run n σ1 = some σ' := by
  unfold Step32.run at h
  cases hs : Step32.step σ with
  | next s1 => rw [hs] at h; exact ⟨s1, rfl, h⟩
  | fault f => rw [hs] at h; simp at h
  | outside => rw [hs] at h; simp at h

/-- a step that is made, or the exception of a call, stands at a word of the code memory -/
theorem step_inside {σ : Step32.State} (h : (∃ σ', Step32.step σ = .next σ') ∨ Step32.step σ = .fault .ecall) : Step32.isCode σ.pc = true ∧ σ.pc.toNat % 4 = 0 ∧ Step32.step σ = Step32.stepWord (σ.load32 σ.pc) σ := by
  unfold Step32.step at h ⊢
  by_cases h1 : σ.pc.toNat % 4 ≠ 0
  · rw [ite_eq_left h1] at h; simp at h
  rw [ite_eq_right h1] at h ⊢
  by_cases h2 : (!Step32.isCode σ.pc) = true
  · rw [ite_eq_left h2] at h; simp at h
  rw [ite_eq_right h2]
  exact ⟨by simpa using h2, not_not.mp h1, rfl⟩

section
variable {rest : Step32.State → Prop} {place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop} {answer : (ℕ → Word) → List ℕ} {most : ℕ} (A : Answers rest place answer most)
include A

/-- every state of a run makes a plain step, or stands at a call -/
theorem Answers.next {T : ℕ → Word} {p : List ℕ} {r : ℕ} {σ : Step32.State} (h : Comes (place T p) r σ) : (∃ σ1, Step32.step σ = .next σ1 ∧ 1 ≤ r ∧ Comes (place T p) (r - 1) σ1) ∨
    (Step32.step σ = .fault .ecall ∧ 1 ≤ r ∧ ((σ.x 17 = 1 ∧ (σ.x 10).toNat % 512 < 260 ∧ Comes (place T (p ++ [(σ.x 10).toNat % 512])) (r - 1) σ.advance) ∨ (σ.x 17 = 93 ∧ p = answer T ∧ rest σ.advance))) := by
  obtain ⟨n, σ', r', hr, hp, le⟩ := h
  cases n with
  | zero =>
    simp only [Step32.run, Option.some.injEq] at hr; subst hr
    rcases A.goes T p r' σ hp with ⟨n, σ2, r2, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨σ1, a, b⟩ := run_succ h1
      exact Or.inl ⟨σ1, a, by omega, n, σ2, r2, b, h2, by omega⟩
    · refine Or.inr ⟨h1, by omega, h3.imp (fun ⟨a, b, m, σ2, r2, c, d, e⟩ => ⟨a, b, m, σ2, r2, c, d, by omega⟩) id⟩
  | succ n =>
    obtain ⟨σ1, a, b⟩ := run_succ hr
    exact Or.inl ⟨σ1, a, by omega, n, σ', r', b, hp, by omega⟩

/-- what holds at every turn of a chat with this program; `u`: the words of the language model so far -/
def ProgSide (txt : ℕ → ℕ) (c0 : Caught) (o0 : OState) (rest : Step32.State → Prop) (place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop) (answer : (ℕ → Word) → List ℕ) (most : ℕ) (v : List ℕ) : Side → Prop
  | .model o c => ∃ σ u, Link.Rel σ o ∧ SameCode o0 o ∧ rest σ ∧ v = chatText txt answer c0 u ∧ c = caughtAfter txt c0 u
  | .run o c k => ∃ σ u p r, Link.Rel σ o ∧ SameCode o0 o ∧ Comes (place c.text p) r σ ∧ k + r ≤ most ∧ v = chatText txt answer c0 u ++ [qClose] ++ p.map charTok ∧ c = (caughtAfter txt c0 u).add txt qClose

omit A in
/-- the official state stands at a call exactly where the plain one raises the exception -/
theorem call_word {σ : Step32.State} {o : OState} (R : Link.Rel σ o) (h : (∃ σ', Step32.step σ = .next σ') ∨ Step32.step σ = .fault .ecall) : WordAt o (pcOf o).toNat 0x00000073#32 ↔ Step32.step σ = .fault .ecall := by
  obtain ⟨a, b, e⟩ := step_inside h
  have ins := a
  unfold Step32.isCode at ins
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ins
  have m : ∀ j, j < 4 → Link.isMem (BitVec.ofNat 32 (σ.pc.toNat + j)) = true := fun j hj => by
    apply isCode_mem; unfold Step32.isCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [show pcOf o = σ.pc from R.pc, wordAt_load R.mem m (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq, e]
  exact ⟨fun h => by rw [h]; rfl, fun h => (decode_rareOk _).2 (fault_ecall h)⟩

/-- in a run nothing is done that the theorems leave out -/
theorem Answers.keeps {o0 o : OState} {σ : Step32.State} (R : Link.Rel σ o) (sc : SameCode o0 o) (last : LastEmpty o0) {T : ℕ → Word} {p : List ℕ} {r : ℕ} (h : Comes (place T p) r σ) : Keeps o ∧ Printable o := by
  have N := A.next h
  have N' : (∃ σ', Step32.step σ = .next σ') ∨ Step32.step σ = .fault .ecall := N.imp (fun ⟨σ1, a, _⟩ => ⟨σ1, a⟩) fun h => h.1
  obtain ⟨a, b, e⟩ := step_inside N'
  have ins := a
  unfold Step32.isCode at ins
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ins
  have m : ∀ j, j < 4 → Link.isMem (BitVec.ofNat 32 (σ.pc.toNat + j)) = true := fun j hj => by
    apply isCode_mem; unfold Step32.isCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  have R1 := (rel_first R R).1
  have pc : (plainOf o).pc = σ.pc := R.pc
  have w1 : WordAt o σ.pc.toNat (σ.load32 σ.pc) := by rw [wordAt_load R.mem m (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have w2 : (plainOf o).load32 (plainOf o).pc = σ.load32 σ.pc := by
    have := (wordAt_load R1.mem m (by omega)).mp w1
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [pc]; exact this
  refine ⟨⟨?_, fun c => ?_⟩, fun call => ?_⟩
  · -- no load from the gap
    rintro ⟨w, u, rd, q, imm, hd, g⟩
    rw [w2] at hd
    have x : (plainOf o).x q = σ.x q := (R1.x q).symm.trans (R.x q)
    rw [x] at g
    have st : Step32.step σ = Step32.exec (.load w u rd q imm) σ := by rw [e]; unfold Step32.stepWord; rw [hd]
    have no := gap_none g
    rw [st] at N'
    simp only [Step32.exec, no, g, Bool.false_eq_true, ite_false, ite_true] at N'
    cases al : Step32.aligned w (σ.x q + imm.signExtend 32) <;> rw [al] at N' <;> simp at N'
  · -- not the last word
    have c : σ.pc = 0x7FFFC#32 := R.pc.symm.trans c
    have w3 : WordAt o0 0x7FFFC (σ.load32 σ.pc) := by
      have := sc.word (i := 65535) (by norm_num) (w := σ.load32 σ.pc) (by rw [show 262144 + 4 * 65535 = σ.pc.toNat by rw [c]; rfl]; exact w1)
      exact this
    have := last _ w3
    rw [e] at N'; unfold Step32.stepWord at N'; rw [this] at N'
    rcases N' with ⟨_, h⟩ | h <;> simp at h
  · -- what is printed has a token
    have f := (call_word R N').mp call.1
    rcases N with ⟨_, h, _⟩ | ⟨_, _, ⟨_, h, _⟩ | ⟨h, _⟩⟩
    · rw [f] at h; simp at h
    · rw [R.x]; exact h
    · exact absurd ((h.symm.trans (R.x 17).symm).trans call.2) (by decide)

/-- **Every chat with this program has the text that the program owes.** -/
theorem Answers.side {txt : ℕ → ℕ} {o0 : OState} {c0 : Caught} {σ0 : Step32.State} (R0 : Link.Rel σ0 o0) (start : rest σ0) {v : List ℕ} {side : Side} (h : OfficialChat txt o0 c0 v side) :
    ProgSide txt c0 o0 rest place answer most v side := by
  have step_same : ∀ {o o' : OState} {σ σ1 : Step32.State}, Link.Rel σ o → Step32.step σ = .next σ1 → Link.Rel σ1 o' → SameCode o0 o → SameCode o0 o' := fun R s R' sc a ha => by
    rw [R'.mem a (isCode_mem ha), step_code s a ha, ← R.mem a (isCode_mem ha)]; exact sc a ha
  induction h with
  | begin => exact ⟨σ0, [], R0, fun _ _ => rfl, start, rfl, rfl⟩
  | @word v o c q _ _ other ih =>
    obtain ⟨σ, u, R, sc, rs, rfl, rfl⟩ := ih
    exact ⟨σ, u ++ [q], R, sc, rs, (chatText_word _ _ other).symm, (caughtAfter_snoc _ _ _).symm⟩
  | @close v o c _ ih =>
    obtain ⟨σ, u, R, sc, rs, rfl, rfl⟩ := ih
    exact ⟨textIn _ σ, u, [], most, rel_putText R _, fun a ha => (SameCode.putText _ o a ha).trans (sc a ha), A.begins _ σ rs, by omega, by simp, rfl⟩
  | @step v o o' c k _ e ins ih =>
    obtain ⟨σ, u, p, r, R, sc, cm, le, rfl, hc⟩ := ih
    rcases A.next cm with ⟨σ1, s, r1, cm'⟩ | ⟨s, _⟩
    · have R' : Link.Rel σ1 o' := by have := step_agrees R (by rw [s]; simp) e; rwa [s] at this
      exact ⟨σ1, u, p, r - 1, R', step_same R s R' sc, cm', by omega, rfl, hc⟩
    · have F : Link.Faulted .ecall σ o' := by have := step_agrees R (by rw [s]; simp) e; rwa [s] at this
      have := F.out
      rw [show Step32.isCode (Link.val o' .PC) = true from ins] at this; simp at this
  | @print v o t o' c k _ call e back _ ih =>
    obtain ⟨σ, u, p, r, R, sc, cm, le, rfl, hc⟩ := ih
    have N := A.next cm
    have s := (call_word R (N.imp (fun ⟨σ1, a, _⟩ => ⟨σ1, a⟩) fun h => h.1)).mp call.1
    have F : Link.Faulted .ecall σ t := by have := step_agrees R (by rw [s]; simp) e; rwa [s] at this
    have R' : Link.Rel σ.advance o' := rel_returned F back
    rcases N with ⟨_, h, _⟩ | ⟨_, r1, ⟨_, _, cm'⟩ | ⟨h, _⟩⟩
    · rw [s] at h; simp at h
    · refine ⟨σ.advance, u, p ++ [(σ.x 10).toNat % 512], r - 1, R', fun a ha => ?_, cm', by omega, by rw [R.x]; simp, hc⟩
      rw [back.mem a (isCode_mem ha), F.mem a (isCode_mem ha), ← R.mem a (isCode_mem ha)]; exact sc a ha
    · exact absurd ((h.symm.trans (R.x 17).symm).trans call.2) (by decide)
  | @stop v o t c k _ other e out ih =>
    obtain ⟨σ, u, p, r, R, sc, cm, le, rfl, rfl⟩ := ih
    rcases A.next cm with ⟨σ1, s, _, cm'⟩ | ⟨s, _, ⟨h, _⟩ | ⟨_, rfl, rs⟩⟩
    · -- a plain step stays in the code memory
      have R' : Link.Rel σ1 t := by have := step_agrees R (by rw [s]; simp) e; rwa [s] at this
      have i1 := (step_inside ((A.next cm').imp (fun ⟨σ2, a, _⟩ => ⟨σ2, a⟩) fun h => h.1)).1
      rw [show pcOf t = σ1.pc from R'.pc, i1] at out; simp at out
    · exact absurd ⟨(call_word R (Or.inr s)).mpr s, (R.x 17).trans h⟩ other
    · refine ⟨σ.advance, u ++ [qClose], rel_resume R, ?_, rs, (chatText_close _ _).symm, (caughtAfter_snoc _ _ _).symm⟩
      exact sc

/-- what was printed in a run is the beginning of the answer -/
theorem Answers.beginning {T : ℕ → Word} : ∀ (r : ℕ) {p : List ℕ} {σ : Step32.State}, Comes (place T p) r σ → p <+: answer T := by
  intro r
  induction r with
  | zero => intro p σ h; rcases A.next h with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;> omega
  | succ r ih =>
    intro p σ h
    rcases A.next h with ⟨_, _, _, h⟩ | ⟨_, _, ⟨_, _, h⟩ | ⟨_, rfl, _⟩⟩
    · exact ih h
    · exact (List.prefix_append _ _).trans (ih h)
    · exact List.prefix_rfl

omit A in
/-- what the machine writes at one instruction: the record of a fault, or no token that reports one -/
theorem step_reports {E : M.Env} {s : M.State} {r : M.Step} (h : M.stepM E s = some r) : (∃ c, c < 8 ∧ r = M.stop s c) ∨ ∀ t ∈ r.toks, t.fam ≠ M.fFLT := by
  have k : ∀ f p : ℕ, f ≠ M.fFLT → (⟨f, p⟩ : Tok).fam ≠ M.fFLT := fun _ _ h => h
  have val : ∀ v : Word, ∀ t ∈ M.valRec v, t.fam ≠ M.fFLT := fun v t ht => by
    unfold M.valRec at ht
    split_ifs at ht
    · rw [List.mem_singleton.mp ht]; exact k _ _ (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> exact k _ _ (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl | rfl <;> exact k _ _ (by decide)
  have dig : ∀ (op : ℕ) (a b : Word), ∀ t ∈ M.digitRec op a b, t.fam ≠ M.fFLT := fun op a b t ht => by
    unfold M.digitRec at ht
    simp only [List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨i, _, rfl⟩ <;> exact k _ _ (by decide)
  have one : ∀ f p : ℕ, f ≠ M.fFLT → ∀ t ∈ [(⟨f, p⟩ : Tok)], t.fam ≠ M.fFLT := fun f p h t ht => by rw [List.mem_singleton.mp ht]; exact h
  have nt := one M.fNT 0 (by decide)
  rcases M.stepM_cases h with h | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases M.step_rec h with
    | refresh h => exact Or.inr (one _ _ (by decide))
    | value v h hw hr => exact Or.inr (val v)
    | silent h => exact Or.inr nt
    | goto w h hb => exact Or.inr (one _ _ (by decide))
    | call w h hb => exact Or.inr (one _ _ (by decide))
    | word h ho he => exact Or.inr (one _ _ (by split_ifs <;> decide))
    | part m h ho he =>
      refine Or.inr fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact k _ _ (by decide)
      · exact k _ _ (by decide)
      · exact k _ _ (by decide)
      · show (if _ then _ else _) ≠ _; split_ifs <;> decide
    | fault c lt => exact Or.inl ⟨c, lt, rfl⟩
    | halt h ho => exact Or.inr (one _ _ (by decide))
  · right; unfold M.finish; split_ifs
    · exact nt
    · exact val v
  · right; unfold M.finishDiv; split_ifs
    · exact nt
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact dig _ _ _ t h
      · exact val _ t h

omit A in
theorem not_fault_word {q : ℕ} (h : q < 248320) : ¬FaultTok q := fun ⟨c, _, e⟩ => by rw [e] at h; unfold idOf at h; omega
omit A in
theorem not_fault_tok {t : Tok} (k : Known t) (h : t.fam ≠ M.fFLT) : ¬FaultTok (idOf t) := fun ⟨c, lt, e⟩ => by
  have kf : Known ⟨M.fFLT, c⟩ := ⟨show M.fFLT < 20 by decide, lt⟩
  have := tokId_inj k kf (by unfold idOf at e; omega)
  rw [this] at h; exact h rfl

/-- **A chat with this program has no fault.**  The machine never reports one. -/
theorem Answers.faultless {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} (D : Dialog txt E s0 c0 w t) {τ : ℕ → Word} {o0 : OState} (start : Shows { E with text := τ } s0 o0)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0) {σ0 : Step32.State} (R0 : Link.Rel σ0 o0) (waits : rest σ0) : ∀ q ∈ w, ¬FaultTok q := by
  have keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → Keeps o := fun v o c k h => by
    obtain ⟨σ, _, _, r, R, sc, cm, _⟩ := A.side R0 waits h
    exact (A.keeps R sc last cm).1
  have snoc : ∀ {w l : List ℕ}, (∀ q ∈ w, ¬FaultTok q) → (∀ q ∈ l, ¬FaultTok q) → ∀ q ∈ w ++ l, ¬FaultTok q := fun h1 h2 q hq => (List.mem_append.mp hq).elim (h1 q) (h2 q)
  have single : ∀ {q : ℕ}, ¬FaultTok q → ∀ p ∈ [q], ¬FaultTok p := fun h p hp => by rw [List.mem_singleton.mp hp]; exact h
  have toks : ∀ {E : M.Env} {s : M.State} {r : M.Step}, M.stepM E s = some r → (∀ t ∈ r.toks, t.fam ≠ M.fFLT) → ∀ q ∈ r.toks.map idOf, ¬FaultTok q := fun hr h q hq => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact not_fault_tok (M.stepM_known hr t ht) (h t ht)
  induction D with
  | begin => intro q hq; simp at hq
  | word _ text _ ih => exact snoc ih (single (not_fault_word text))
  | close _ ih => exact snoc ih (single (not_fault_word (by decide)))
  | start _ ih => exact snoc ih (single (not_fault_tok (by decide) (by decide)))
  | step _ hr hnx ih =>
    refine snoc ih (toks hr ?_)
    rcases step_reports hr with ⟨c, _, rfl⟩ | h
    · simp [M.stop] at hnx
    · exact h
  | print _ hp ih => exact snoc ih (single (not_fault_tok ⟨show M.fBYTE < 20 by decide, hp.lt⟩ (show M.fBYTE ≠ M.fFLT by decide)))
  | char _ hq ih => exact snoc ih (single (not_fault_word (echo_charTok hq).2.1))
  | @stop w s c r h hr hnx ih =>
    refine snoc ih (toks hr ?_)
    obtain ⟨side, O, B, inn, sc⟩ := h.official start ha hn inside code fun v o c k h _ => keeps v o c k h
    cases side with
    | model o c' => exact B.elim
    | run o c' k =>
      obtain ⟨rfl, ⟨b1, b2⟩, sh, _⟩ := B
      obtain ⟨σ, _, _, _, R, _, cm, _⟩ := A.side R0 waits O
      have hc := sh.within b1 b2 inn
      have F := code.covered sc sh hc (keeps _ _ _ _ O)
      have h63 : s.n ≠ 63 := fun h => by
        have e0 : M.stepM (Caught.env c' E) s = some ⟨[⟨M.fR, s.pc⟩], some (s.jump s.pc)⟩ := by unfold M.stepM M.step; rw [ite_eq_left h, ite_eq_left h]
        rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0; simp at hnx
      obtain ⟨o', e, np, ⟨_, k, _⟩ | ⟨_, out⟩⟩ := sh.record hc F b1 b2 h63 hr
      · rw [hnx] at k; simp at k
      rcases A.next cm with ⟨σ1, st, _, cm'⟩ | ⟨st, _, ⟨h, _⟩ | ⟨h, _⟩⟩
      · have R' : Link.Rel σ1 o' := by have := step_agrees R (by rw [st]; simp) e; rwa [st] at this
        have i1 := (step_inside ((A.next cm').imp (fun ⟨σ2, a, _⟩ => ⟨σ2, a⟩) fun h => h.1)).1
        rw [show pcOf o' = σ1.pc from R'.pc, i1] at out; simp at out
      · exact absurd ⟨(call_word R (Or.inr st)).mpr st, (R.x 17).trans h⟩ np
      · -- the exit call: the record is its end mark
        obtain ⟨P, Q⟩ := sh.mid
        have a7 : (plainOf o).x 17 = 93 := (P.x 17).symm.trans ((R.x 17).trans h)
        have hs : Step32.step (plainOf o) = .fault .ecall := by
          rw [Q.step_eq hc]; unfold Step32.stepWord
          rw [sh.ecall hc F ((call_word R (Or.inr st)).mpr st)]; rfl
        obtain ⟨_, k⟩ := Q.calls hc h63 hs (by rw [a7]; decide)
        rw [hr] at k; simp only [Option.some.injEq] at k
        rw [k, a7]
        intro t ht
        have ht : t ∈ served 93 (plainOf o).pc := ht
        unfold served at ht; rw [ite_eq_left rfl, List.mem_singleton] at ht
        rw [ht]; decide
  | line _ ih => exact snoc ih (single (not_fault_word (echo_charTok (p := 10) (by norm_num)).2.1))

/-- **The text that the user reads**, for a program of which the places are known.  The chat program runs as a library computes it, with the program in its states, and at the beginning the program waits.  The first token of the
language model does not close a tool call.  Then, as far as any position `N`, the user reads the text in which every call is answered, and the language model is next; or the last call is just being answered, its answer
stands there as far as it goes, and since the last token of the text the processor has written at most `13 (most + 1) + 1` tokens. -/
theorem Answers.chat {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught}
    (loaded : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0)
    {σ0 : Step32.State} (R0 : Link.Rel σ0 o0) (waits : rest σ0) :
    ∃ u, (visible ids N = chatText txt answer c0 u ∧ ids N < 248320) ∨
      (chatText txt answer c0 u ++ [qClose] <+: visible ids N ∧ visible ids N <+: chatText txt answer c0 (u ++ [qClose]) ∧ trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 13 * (most + 1) + 1) := by
  obtain ⟨side, O, pace⟩ := chat_serves_riscv run open3 loaded shut h3 start inside code fun v o c k h _ => by
    obtain ⟨σ, _, _, r, R, sc, cm, _⟩ := A.side R0 waits h
    exact (A.keeps R sc last cm).1
  have S := A.side R0 waits O
  cases side with
  | model o c => obtain ⟨_, u, _, _, _, e, _⟩ := S; exact ⟨u, Or.inl ⟨e, pace⟩⟩
  | run o c k =>
    obtain ⟨σ, u, p, r, _, _, cm, le, e, rfl⟩ := S
    obtain ⟨t, ht⟩ := A.beginning r cm
    have pace : trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 13 * (k + 1) + 1 := pace
    refine ⟨u, Or.inr ⟨⟨p.map charTok, by rw [e]⟩, ⟨t.map charTok ++ [charTok 10], ?_⟩, by omega⟩⟩
    rw [e, chatText_close, ← ht, List.map_append]; simp

/-- **No fault.**  In a run as in `Answers.chat` no token up to position `N` reports a fault. -/
theorem Answers.no_fault {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught}
    (loaded : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0)
    {σ0 : Step32.State} (R0 : Link.Rel σ0 o0) (waits : rest σ0) : ∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n) := fun n h1 h2 => by
  obtain ⟨w, t, D, len, same, _⟩ := run.dialog (step_exact L.arith txt) open3 loaded shut h3 (.of_words fun i hi => Or.inr (code.stored start i hi))
  have b : s0.anchor < 65536 ∧ s0.n ≤ 63 := by obtain ⟨_, W, _⟩ := loaded; exact ⟨W.anchor, W.count⟩
  have := same (n - 3) (by omega)
  rw [show n - 3 + 3 = n by omega] at this
  exact A.faultless D (τ := E.text) start b.1 b.2 inside code last R0 waits _ (List.mem_of_getElem? this)

end

/-! ### programs as data -/

/-- **The code memory holds the program** `p`: its words from address 0x40000 on, and zeros behind them -/
def HoldsCode (p : List Word) (o : OState) : Prop := ∀ i, i < 65536 → WordAt o (262144 + 4 * i) (p.getD i 0)

/-- what the closing theorems ask of each word of a program -/
def plainWords (p : List Word) : Bool := p.all fun w => decide (¬Own w ∧ w ≠ 0x30200073#32 ∧ w ≠ 0x10500073#32)

section
variable {p : List Word} {o : OState} (H : HoldsCode p o) {σ : Step32.State} (rel : Link.Rel σ o)
include H rel

theorem HoldsCode.load {i : ℕ} (hi : i < 65536) : σ.load32 (BitVec.ofNat 32 (262144 + 4 * i)) = p.getD i 0 := (wordAt_load rel.mem (fun j hj => mem_code hi hj) (by omega)).mp (H i hi)
theorem HoldsCode.word {i : ℕ} (hi : i < 65536) {w : Word} (a : WordAt o (262144 + 4 * i) w) : w = p.getD i 0 := by
  rw [← H.load rel hi]; exact ((wordAt_load rel.mem (fun j hj => mem_code hi hj) (by omega)).mp a).symm
theorem HoldsCode.plain (ok : plainWords p = true) : PlainCode o := fun i hi w a => by
  rw [H.word rel hi a]
  by_cases h : i < p.length
  · exact of_decide_eq_true (List.all_eq_true.mp ok (p.getD i 0) (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]; decide
theorem HoldsCode.last (short : p.length < 65536) : LastEmpty o := fun w a => by
  rw [H.word rel (i := 65535) (by norm_num) a, List.getD_eq_default _ _ (by omega)]; decide

end

/-- the start of a machine that waits at word `i` of the program `p`: all registers are 0, and all memories but for the program -/
def startState (p : List Word) (i : ℕ) : Step32.State :=
  ⟨fun _ => 0, codeAddr i, fun a => if 262144 ≤ a.toNat ∧ a.toNat < 524288 then BitVec.ofNat 8 ((p.getD ((a.toNat - 262144) / 4) 0).toNat / 256 ^ ((a.toNat - 262144) % 4)) else 0⟩

theorem startState_load (p : List Word) (i : ℕ) {k : ℕ} (hk : k < 65536) : (startState p i).load32 (BitVec.ofNat 32 (262144 + 4 * k)) = p.getD k 0 := by
  have t : ∀ j, j < 4 → (BitVec.ofNat 32 (262144 + 4 * k) + BitVec.ofNat 32 j).toNat = 262144 + 4 * k + j := fun j hj => by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have m : ∀ j, j < 4 → ((startState p i).mem (BitVec.ofNat 32 (262144 + 4 * k) + BitVec.ofNat 32 j)).toNat = (p.getD k 0).toNat / 256 ^ j % 256 := fun j hj => by
    show (if 262144 ≤ _ ∧ _ then _ else _ : BitVec 8).toNat = _
    rw [t j hj, ite_eq_left (by omega), show (262144 + 4 * k + j - 262144) / 4 = k by omega, show (262144 + 4 * k + j - 262144) % 4 = j by omega, BitVec.toNat_ofNat]
  apply BitVec.eq_of_toNat_eq
  have m0 := m 0 (by norm_num)
  have m1 : ((startState p i).mem (BitVec.ofNat 32 (262144 + 4 * k) + 1)).toNat = _ := m 1 (by norm_num)
  have m2 : ((startState p i).mem (BitVec.ofNat 32 (262144 + 4 * k) + 2)).toNat = _ := m 2 (by norm_num)
  have m3 : ((startState p i).mem (BitVec.ofNat 32 (262144 + 4 * k) + 3)).toNat = _ := m 3 (by norm_num)
  rw [show BitVec.ofNat 32 (262144 + 4 * k) + BitVec.ofNat 32 0 = BitVec.ofNat 32 (262144 + 4 * k) by simp] at m0
  rw [load32_nat, m0, m1, m2, m3]
  have := (p.getD k 0).isLt
  norm_num; omega
theorem startState_holds {p : List Word} {i : ℕ} {o : OState} (r : Link.Rel (startState p i) o) : HoldsCode p o := fun k hk => by
  rw [wordAt_load r.mem (fun j hj => mem_code hk hj) (by omega)]; exact startState_load p i hk

/-- **For every library, every vocabulary and everything that the language model wants to say there is such a chat.**  `own`: the numbers of the vocabulary in the original columns; `say n`: the word that the language model writes at position
`n`, if it is its turn.  The official model starts up with the program in its
memory (`o0`); then there are states of the chat program that hold the same program, and an endless sequence of tokens that is a run of the chat program up to every position `N`.  All conditions
of the closing theorems are met, no fault stands among the tokens, and the user reads the text in which every call is answered. -/
theorem Answers.exists {rest : Step32.State → Prop} {place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop} {answer : (ℕ → Word) → List ℕ} {most : ℕ} (A : Answers rest place answer most) {p : List Word} {i : ℕ}
    (ok : plainWords p = true) (short : p.length < 65536) (hi : i < 65536) (waits : rest (startState p i)) (L : Lib) (txt say : ℕ → ℕ) (own : ℕ → ℕ → ℚ) (small : ∀ i k, |own i k| ≤ 2 ^ 16) (hsay : ∀ n, say n < 248320) (say3 : say 3 ≠ qClose) :
    ∃ (o0 : OState) (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States), (Shows E s0 o0 ∧ pcOf o0 = codeAddr i ∧ HoldsCode p o0 ∧ PlainCode o0 ∧ LastEmpty o0) ∧ ChatStarts E s0 Caught.nothing F ∧ ids 3 = say 3 ∧
      WithVocabulary L txt own ids x c F ∧ ∀ N, 3 ≤ N → ChatRuns L txt N ids x c F ∧ (∀ n, 3 ≤ n → n < N → Quiet (x n 23) → ids (n + 1) = say (n + 1)) ∧ (∀ n, 3 ≤ n → n ≤ N → ¬FaultTok (ids n)) ∧
        ∃ u, (visible ids N = chatText txt answer Caught.nothing u ∧ ids N < 248320) ∨
          (chatText txt answer Caught.nothing u ++ [qClose] <+: visible ids N ∧ visible ids N <+: chatText txt answer Caught.nothing (u ++ [qClose]) ∧ trailing ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ 13 * (most + 1) + 1) := by
  have good : goodTarget (startState p i).pc = true := by
    show goodTarget (codeAddr i) = true
    unfold goodTarget; rw [codeAddr_code hi, codeAddr_nat hi.le, show (262144 + 4 * i) % 4 = 0 by omega]; rfl
  obtain ⟨o0, e, E, s0, ids, x, c, F, sh, inn, St, first, V, K⟩ := chat_run_exists L txt say own small hsay say3 (startState p i) good Link.blank_full Link.blank_out
  obtain ⟨o1, e1, b⟩ := Link.boot_good Link.blank_full Link.blank_out
  have : o0 = o1 := by rw [e] at e1; injection e1
  subst this
  have R0 : Link.Rel (startState p i) (Link.load (startState p i) o0) := Link.load_rel _ b.good
  have H := startState_holds R0
  have pl := H.plain R0 ok
  have la := H.last R0 short
  refine ⟨_, E, s0, ids, x, c, F, ⟨sh, R0.pc, H, pl, la⟩, St, first, V, fun N h3 => ?_⟩
  obtain ⟨R, words⟩ := K pl N fun v o c k h _ => by
    obtain ⟨σ, _, _, r, R, sc, cm, _⟩ := A.side R0 waits h
    exact A.keeps R sc la cm
  exact ⟨R, words, A.no_fault R (by rw [first]; exact say3) St rfl h3 sh inn pl la R0 waits, A.chat R (by rw [first]; exact say3) St rfl h3 sh inn pl la R0 waits⟩

end Chip
