/-
ChatTotal: how long a whole answer can take.  The tokens of the processor are counted from the closed tool call on.  Each instruction has a price, the most tokens that its record can have (`Adder.price`); one more token comes after every 63
instructions.  So a program of which the places know what the rest of the run can cost (`Priced`) has a bound for the tokens of every call, and this bound may depend on the text of the call.
-/
import ChatAnswers
import Adder.Path

namespace Chip

open M (Word Tok)
open Link (OState)
open Adder (price price_pos toll tolls Walk)

/-! ### the tokens since the closed call -/

/-- **The number of tokens that the processor has written since the last tool call was closed** in `w` -/
def sinceCall (w : List ℕ) : ℕ := (w.reverse.takeWhile fun q => q != qClose).countP fun q => !isWord q

theorem since_word {w : List ℕ} {q : ℕ} (h : q < 248320) (ne : q ≠ qClose) : sinceCall (w ++ [q]) = sinceCall w := by
  unfold sinceCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons_of_pos (by simpa using ne), List.countP_cons_of_neg (by simp [isWord, h])]
theorem since_close (w : List ℕ) : sinceCall (w ++ [qClose]) = 0 := by
  unfold sinceCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons_of_neg (by simp)]; rfl
theorem since_machine (l : List ℕ) : ∀ (w : List ℕ), (∀ q ∈ l, 248320 ≤ q) → sinceCall (w ++ l) = sinceCall w + l.length := by
  induction l with
  | nil => intro w _; simp
  | cons q l ih =>
    intro w h
    have hq := h q (by simp)
    have nw : isWord q = false := by
      unfold isWord; rw [← Bool.not_eq_true]; intro h; exact absurd (Nat.blt_eq.mp h) (by omega)
    have one : sinceCall (w ++ [q]) = sinceCall w + 1 := by
      unfold sinceCall
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons_of_pos (by simp [qClose]; omega), List.countP_cons_of_pos (by simp [nw])]
    rw [show w ++ q :: l = w ++ [q] ++ l by simp, ih _ fun p hp => h p (List.mem_cons_of_mem _ hp), one, List.length_cons]; omega
theorem since_toks (w : List ℕ) (l : List Tok) : sinceCall (w ++ l.map idOf) = sinceCall w + l.length := by
  rw [since_machine _ _ fun q hq => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq; unfold idOf; omega, List.length_map]

/-- behind a call that is not followed by another one, they are the tokens of the processor -/
theorem count_tail (w l : List ℕ) (h : ∀ q ∈ l, q ≠ qClose) : sinceCall (w ++ qClose :: l) = l.countP fun q => !isWord q := by
  unfold sinceCall
  rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos fun q hq => by simpa using h q (List.mem_reverse.mp hq), List.singleton_append, List.takeWhile_cons_of_neg (by simp), List.append_nil, List.countP_reverse]

/-! ### the price of a record -/

/-- the price by the number of the operation -/
def opPrice (op : ℕ) : ℕ := if op ∈ M.divOps then 12 else if op = M.oSB ∨ op = M.oSH then 4 else if op ∈ M.noValues then 1 else 3

theorem opPrice_inst (pc : Word) (i : Step32.Inst) : opPrice (M.opOf (romWord pc (.inst i))) ≤ price i := by
  have low : ∀ {op rd a b sp : ℕ}, op < 128 → M.opOf (pack op rd a b sp) = op := by
    intro op rd a b sp h
    unfold M.opOf M.byte pack
    rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega
  cases i with
  | lui rd imm => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice M.oLUI ≤ 3)
  | auipc rd imm => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice M.oAUIPC ≤ 3)
  | jal rd o => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice M.oJAL ≤ 1)
  | jalr rd a imm => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice M.oJALR ≤ 1)
  | branch c a b o => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by cases c <;> decide)]; exact (show ∀ c, opPrice (condNum c) ≤ 1 by intro c; cases c <;> decide) c
  | load w u rd a imm => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by cases w <;> cases u <;> decide)]; exact (show ∀ w u, opPrice (loadNum w u) ≤ 3 by intro w u; cases w <;> cases u <;> decide) w u
  | store w a b imm =>
    show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by cases w <;> decide)]
    cases w
    · exact (by decide : opPrice (storeNum .byte) ≤ 4)
    · exact (by decide : opPrice (storeNum .half) ≤ 4)
    · exact (by decide : opPrice (storeNum .word) ≤ 1)
  | opImm op rd a imm => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by cases op <;> decide)]; exact (show ∀ op, opPrice (immNum op) ≤ 3 by intro op; cases op <;> decide) op
  | shiftImm op rd a sh => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by cases op <;> decide)]; exact (show ∀ op, opPrice (immNum op) ≤ 3 by intro op; cases op <;> decide) op
  | op op rd a b =>
    show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by cases op <;> decide)]
    exact ((show ∀ op, opPrice (opNum op) ≤ price (.op op 0 0 0) by intro op; cases op <;> decide) op).trans (by cases op <;> exact le_rfl)
  | fence => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice M.oFENCE ≤ 3)
  | ecall => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice 39 ≤ 3)
  | ebreak => show opPrice (M.opOf (pack _ _ _ _ _)) ≤ _; rw [low (by decide)]; exact (by decide : opPrice 40 ≤ 3)

/-- **The record of an instruction keeps to its price**, if the run goes on behind it -/
theorem op_price {E : M.Env} {s s' : M.State} {r : M.Step} (h : M.stepM E s = some r) (hs : r.next = some s') (h63 : s.n ≠ 63) : r.toks.length ≤ opPrice (M.opOf (E.rom s.pc)) ∧ s'.n ≤ s.n + 1 := by
  have v3 : ∀ x : Word, (M.valRec x).length ≤ 3 := fun x => by unfold M.valRec; split_ifs <;> simp
  have one : ∀ op, 1 ≤ opPrice op := fun op => by unfold opPrice; split_ifs <;> norm_num
  have three : ∀ op, op ∉ M.noValues → 3 ≤ opPrice op := fun op h => by unfold opPrice; rw [ite_eq_right h]; split_ifs <;> norm_num
  have l12 := stepM_len h
  rcases M.stepM_cases h with h | ⟨_, mu, v, _, rfl⟩ | ⟨_, di, rfl⟩
  · have K := M.step_rec h
    cases K with
    | refresh k => exact absurd k h63
    | value v _ hw _ => simp only [Option.some.injEq] at hs; subst hs; exact ⟨(v3 v).trans (three _ hw), le_rfl⟩
    | silent _ => simp only [Option.some.injEq] at hs; subst hs; exact ⟨one _, le_rfl⟩
    | goto w hw hb => simp only [Option.some.injEq] at hs; subst hs; exact ⟨one _, Nat.zero_le _⟩
    | call w hw hb => simp only [Option.some.injEq] at hs; subst hs; exact ⟨one _, Nat.zero_le _⟩
    | word _ _ _ => simp only [Option.some.injEq] at hs; subst hs; exact ⟨one _, le_rfl⟩
    | part m _ ho _ =>
      simp only [Option.some.injEq] at hs; subst hs
      refine ⟨?_, le_rfl⟩
      show 4 ≤ _
      unfold opPrice; rw [ite_eq_left ho]; split_ifs <;> norm_num
    | fault c h => simp at hs
    | halt h _ => simp at hs
  · rw [finish_next] at hs; simp only [Option.some.injEq] at hs; subst hs
    have no : ∀ u ∈ M.mulOps, u ∉ M.noValues := by decide
    refine ⟨?_, by unfold putReg; split_ifs <;> exact le_rfl⟩
    unfold M.finish; split_ifs
    · exact one _
    · exact (v3 v).trans (three _ (no _ mu))
  · rw [finishDiv_next] at hs; simp only [Option.some.injEq] at hs; subst hs
    refine ⟨?_, by unfold putReg; split_ifs <;> exact le_rfl⟩
    rw [show opPrice (M.opOf (E.rom s.pc)) = 12 from ite_eq_left di]; exact l12

/-- the word at the program counter is the same for two states of the plain specification that show the same official state -/
theorem same_word_at {σ : Step32.State} {o : OState} (R : Link.Rel σ o) (ins : Step32.isCode σ.pc = true) (al : σ.pc.toNat % 4 = 0) : (plainOf o).load32 (plainOf o).pc = σ.load32 σ.pc := by
  unfold Step32.isCode at ins
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ins
  have m : ∀ j, j < 4 → Link.isMem (BitVec.ofNat 32 (σ.pc.toNat + j)) = true := fun j hj => by
    apply isCode_mem; unfold Step32.isCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  have R1 := (rel_first R R).1
  have pc : (plainOf o).pc = σ.pc := R.pc
  have w1 : WordAt o σ.pc.toNat (σ.load32 σ.pc) := by rw [wordAt_load R.mem m (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := (wordAt_load R1.mem m (by omega)).mp w1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  rw [pc]; exact this

/-- a step that is made is an instruction, and it has its price -/
theorem step_toll {σ σ1 : Step32.State} (h : Step32.step σ = .next σ1) : ∃ i, Step32.decode (σ.load32 σ.pc) = .inst i ∧ toll σ = price i := by
  have e := (step_inside (Or.inl ⟨σ1, h⟩)).2.2
  rw [h] at e
  unfold Step32.stepWord at e
  unfold toll
  cases hd : Step32.decode (σ.load32 σ.pc) with
  | illegal => rw [hd] at e; simp at e
  | outside => rw [hd] at e; simp at e
  | inst i => exact ⟨i, rfl, rfl⟩

/-! ### a program of which the places know what the rest costs -/

/-- from the state `σ` the program comes to a place `P`, and then the rest of the run costs at most `r` tokens, those up to the place counted -/
def Pays (P : ℕ → Step32.State → Prop) (r : ℕ) (σ : Step32.State) : Prop := ∃ n c σ' r', Walk n c σ σ' ∧ P r' σ' ∧ r' + c ≤ r

/-- **What one has to show for a bound in tokens.**  As `Answers`; but `place T p r σ` says that the rest of the run costs at most `r` tokens, and the bound `most T` may depend on the text `T`. -/
structure Priced (rest : Step32.State → Prop) (place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop) (answer : (ℕ → Word) → List ℕ) (most : (ℕ → Word) → ℕ) : Prop where
  begins : ∀ T σ, rest σ → Pays (place T []) (most T) (textIn T σ)
  goes : ∀ T p r σ, place T p r σ → (∃ n c σ' r', Walk (n + 1) c σ σ' ∧ place T p r' σ' ∧ r' + c ≤ r) ∨
    (Step32.step σ = .fault .ecall ∧ 1 ≤ r ∧ ((σ.x 17 = 1 ∧ (σ.x 10).toNat % 512 < 260 ∧ Pays (place T (p ++ [(σ.x 10).toNat % 512])) (r - 1) σ.advance) ∨ (σ.x 17 = 93 ∧ p = answer T ∧ rest σ.advance)))

/-- a run costs at least one token for each instruction -/
theorem le_tolls : ∀ (n : ℕ) {σ σ' : Step32.State}, Step32.run n σ = some σ' → n ≤ tolls n σ := by
  intro n
  induction n with
  | zero => intro _ _ _; exact Nat.zero_le _
  | succ n ih =>
    intro σ σ' h
    obtain ⟨σ1, a, b⟩ := run_succ h
    obtain ⟨i, _, e⟩ := step_toll a
    have := ih b
    have := price_pos i
    show n + 1 ≤ toll σ + _
    rw [a, e]; show n + 1 ≤ price i + tolls n σ1; omega
theorem walk_count {n c : ℕ} {σ σ' : Step32.State} (h : Walk n c σ σ') : n ≤ c := (le_tolls n h.run).trans h.pays

theorem Pays.comes {P : ℕ → Step32.State → Prop} {r : ℕ} {σ : Step32.State} (h : Pays P r σ) : Comes P r σ := by
  obtain ⟨n, c, σ', r', g, p, le⟩ := h
  have := walk_count g
  exact ⟨n, σ', r', g.run, p, by omega⟩

section
variable {rest : Step32.State → Prop} {place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop} {answer : (ℕ → Word) → List ℕ} {most : (ℕ → Word) → ℕ} (A : Priced rest place answer most)
include A

/-- such a program answers as `Answers` says, with any bound for all texts -/
theorem Priced.answers {top : ℕ} (h : ∀ T, most T ≤ top) : Answers rest place answer top where
  begins T σ hs := by
    obtain ⟨n, σ', r', a, b, c⟩ := (A.begins T σ hs).comes
    exact ⟨n, σ', r', a, b, c.trans (h T)⟩
  goes T p r σ hp := by
    rcases A.goes T p r σ hp with ⟨n, c, σ', r', g, q, le⟩ | ⟨a, b, d⟩
    · have := walk_count g
      exact Or.inl ⟨n, σ', r', g.run, q, by omega⟩
    · exact Or.inr ⟨a, b, d.imp (fun ⟨x, y, z⟩ => ⟨x, y, z.comes⟩) id⟩

/-- every state of a run makes a plain step and pays for it, or stands at a call -/
theorem Priced.next {T : ℕ → Word} {p : List ℕ} {r : ℕ} {σ : Step32.State} (h : Pays (place T p) r σ) : (∃ σ1, Step32.step σ = .next σ1 ∧ toll σ ≤ r ∧ Pays (place T p) (r - toll σ) σ1) ∨
    (Step32.step σ = .fault .ecall ∧ 1 ≤ r ∧ ((σ.x 17 = 1 ∧ (σ.x 10).toNat % 512 < 260 ∧ Pays (place T (p ++ [(σ.x 10).toNat % 512])) (r - 1) σ.advance) ∨ (σ.x 17 = 93 ∧ p = answer T ∧ rest σ.advance))) := by
  have cut : ∀ {n c : ℕ} {σ σ' : Step32.State}, Walk (n + 1) c σ σ' → ∃ σ1, Step32.step σ = .next σ1 ∧ toll σ ≤ c ∧ Walk n (c - toll σ) σ1 σ' := fun {n c σ σ'} g => by
    obtain ⟨σ1, a, b⟩ := run_succ g.run
    have k : toll σ + (match Step32.step σ with | .next σ1 => tolls n σ1 | _ => 0) ≤ c := g.pays
    rw [a] at k
    have k : toll σ + tolls n σ1 ≤ c := k
    exact ⟨σ1, a, by omega, b, by omega⟩
  obtain ⟨n, c, σ', r', g, hp, le⟩ := h
  cases n with
  | zero =>
    have hr := g.run
    simp only [Step32.run, Option.some.injEq] at hr; subst hr
    rcases A.goes T p r' σ hp with ⟨n, c2, σ2, r2, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨σ1, a, b, d⟩ := cut h1
      exact Or.inl ⟨σ1, a, by omega, n, _, σ2, r2, d, h2, by omega⟩
    · refine Or.inr ⟨h1, by omega, h3.imp (fun ⟨a, b, m, c2, σ2, r2, d, e, f⟩ => ⟨a, b, m, c2, σ2, r2, d, e, by omega⟩) id⟩
  | succ n =>
    obtain ⟨σ1, a, b, d⟩ := cut g
    exact Or.inl ⟨σ1, a, by omega, n, _, σ', r', d, hp, by omega⟩

/-! ### a run, with what it has paid -/

omit A in
/-- A run of the program is going: the machine is in the state `s`, the official model shows the same state, the program stands at one of its places, and the instructions since the call was closed cost `K`. -/
def Paying (place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop) (most : (ℕ → Word) → ℕ) (E : M.Env) (o0 : OState) (s : M.State) (c : Caught) (K : ℕ) : Prop :=
  ∃ (o : OState) (σ : Step32.State) (p : List ℕ) (r : ℕ), Shows (c.env E) s o ∧ (s.anchor < 65536 ∧ s.n ≤ 63) ∧ Step32.isCode (pcOf o) = true ∧ SameCode o0 o ∧ Link.Rel σ o ∧ Pays (place c.text p) r σ ∧ K + r ≤ most c.text

/-- **The tokens that were written**, against the price of the instructions.  `F`: how often the count of instructions was full, which costs a token each time. -/
def Tally (place : (ℕ → Word) → List ℕ → ℕ → Step32.State → Prop) (most : (ℕ → Word) → ℕ) (E : M.Env) (o0 : OState) (w : List ℕ) : Turn → Prop
  | .model _ _ => True
  | .start s c => Paying place most E o0 s c 0 ∧ sinceCall w = 0
  | .machine s c => ∃ K F, Paying place most E o0 s c K ∧ sinceCall w ≤ K + F + 1 ∧ 63 * F + s.n ≤ K + 63
  | .char s c q => ∃ s1 K F, s = s1.next ∧ Paying place most E o0 s1 c K ∧ Prints (c.env E) s1 q ∧ sinceCall w ≤ K + F + 2 ∧ 63 * F + s1.n ≤ K + 63
  | .line _ c => ∃ s1 K F, Paying place most E o0 s1 c K ∧ sinceCall w ≤ K + F + 13 ∧ 63 * F ≤ K + 63

/-- while a run is going, at least one more token is to come -/
theorem Priced.room {E : M.Env} {o0 : OState} {s : M.State} {c : Caught} {K : ℕ} (G : Paying place most E o0 s c K) : K + 1 ≤ most c.text := by
  obtain ⟨_, σ, p, r, _, _, _, _, _, cm, le⟩ := G
  rcases A.next cm with ⟨σ1, a, h, _⟩ | ⟨_, h, _⟩
  · obtain ⟨i, _, e⟩ := step_toll a
    have := price_pos i
    omega
  · omega

/-- the text buffer at a turn -/
def Turn.text : Turn → ℕ → Word
  | .model _ c => c.text
  | .start _ c => c.text
  | .machine _ c => c.text
  | .char _ c _ => c.text
  | .line _ c => c.text

/-- so the tokens of a run have a bound -/
theorem Priced.bounded {E : M.Env} {o0 : OState} {w : List ℕ} {t : Turn} (h : Tally place most E o0 w t) (run : ∀ s c, t ≠ .model s c) : sinceCall w ≤ most t.text + most t.text / 63 + 14 := by
  cases t with
  | model s c => exact absurd rfl (run s c)
  | start s c => obtain ⟨_, h⟩ := h; omega
  | machine s c => obtain ⟨K, F, G, h, f⟩ := h; have := A.room G; show _ ≤ most c.text + most c.text / 63 + 14; omega
  | char s c q => obtain ⟨_, K, F, _, G, _, h, f⟩ := h; have := A.room G; show _ ≤ most c.text + most c.text / 63 + 14; omega
  | line s c => obtain ⟨_, K, F, G, h, f⟩ := h; have := A.room G; show _ ≤ most c.text + most c.text / 63 + 14; omega

/-- **Every chat with this program, with its count.** -/
theorem Priced.counted {txt : ℕ → ℕ} {E : M.Env} {s0 : M.State} {c0 : Caught} {w : List ℕ} {t : Turn} (D : Dialog txt E s0 c0 w t) {τ : ℕ → Word} {o0 : OState} (start : Shows { E with text := τ } s0 o0)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0) {σ0 : Step32.State} (R0 : Link.Rel σ0 o0) (waits : rest σ0) {top : ℕ} (le_top : ∀ T, most T ≤ top) :
    Tally place most E o0 w t := by
  have B := A.answers le_top
  have keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → Keeps o := fun v o c k h => by
    obtain ⟨σ, _, _, r, R, sc, cm, _⟩ := B.side R0 waits h
    exact (B.keeps R sc last cm).1
  induction D with
  | begin => exact trivial
  | word _ _ _ _ => exact trivial
  | line _ _ => exact trivial
  | @close w s c h _ =>
    -- a run begins
    obtain ⟨side, O, S, inn, sc⟩ := h.official start ha hn inside code fun v o c k h _ => keeps v o c k h
    cases side with
    | run o c' k => exact S.elim
    | model o c' =>
      obtain ⟨rfl, b, _, sh⟩ := S
      obtain ⟨σ, _, R, _, rs, _, _⟩ := B.side R0 waits O
      refine ⟨⟨putText (c'.add txt qClose).text o, textIn (c'.add txt qClose).text σ, [], _, sh.putText _, b, ?_, fun a ha => (SameCode.putText _ o a ha).trans (sc a ha), rel_putText R _, A.begins _ σ rs, by omega⟩, since_close w⟩
      rw [pc_putText]; exact inn
  | @start w s c _ ih =>
    obtain ⟨G, z⟩ := ih
    have b2 : s.n ≤ 63 := by obtain ⟨_, _, _, _, _, b, _⟩ := G; exact b.2
    refine ⟨0, 0, G, ?_, by omega⟩
    rw [show [idOf ⟨M.fGO, 0⟩] = [(⟨M.fGO, 0⟩ : Tok)].map idOf from rfl, since_toks, z]; simp
  | @step w s s' c r _ hr hnx ih =>
    obtain ⟨K, F, ⟨o, σ, p, q, sh, ⟨b1, b2⟩, inn, sc, R, cm, le⟩, z, f⟩ := ih
    have hc := sh.within b1 b2 inn
    by_cases h63 : s.n = 63
    · -- the counter is full: one token, and the state is the same
      have e0 := step_full (E := c.env E) h63
      rw [hr] at e0; simp only [Option.some.injEq] at e0; subst e0
      simp only [Option.some.injEq] at hnx; subst hnx
      obtain ⟨P, Q⟩ := sh.mid
      refine ⟨K, F + 1, ⟨o, σ, p, q, .of P (Q.refresh hc), ⟨Nat.mod_lt _ (by norm_num), Nat.zero_le _⟩, inn, sc, R, cm, le⟩, ?_, ?_⟩
      · rw [since_toks]; simp only [List.length_singleton]; omega
      · show 63 * (F + 1) + 0 ≤ _; omega
    · have C : Covered o := code.covered sc sh hc (B.keeps R sc last cm.comes).1
      obtain ⟨o', e, _, x | ⟨x, _⟩⟩ := sh.record hc C b1 b2 h63 hr
      · obtain ⟨s'', k1, k2, k3, k4, k5⟩ := x
        rw [hnx] at k1; simp only [Option.some.injEq] at k1; subst k1
        rcases A.next cm with ⟨σ1, st, r1, cm'⟩ | ⟨st, _⟩
        · have R' : Link.Rel σ1 o' := by have := step_agrees R (by rw [st]; simp) e; rwa [st] at this
          -- the record keeps to the price of the instruction
          obtain ⟨i, hd, tl⟩ := step_toll st
          obtain ⟨_, Q⟩ := sh.mid
          obtain ⟨ic, al, _⟩ := step_inside (Or.inl ⟨σ1, st⟩)
          have hd' : Step32.decode ((plainOf o).load32 (plainOf o).pc) = .inst i := by rw [same_word_at R ic al]; exact hd
          obtain ⟨l, n1⟩ := op_price hr hnx h63
          rw [Q.word hc hd' (inst_not_own hd')] at l
          have l := l.trans (opPrice_inst _ i)
          have := price_pos i
          refine ⟨K + toll σ, F, ⟨o', σ1, p, q - toll σ, k3, ⟨k4, k5⟩, k2, fun a ha => (sh.code_kept hc C.plain e k2 a ha).trans (sc a ha), R', cm', by omega⟩, ?_, by omega⟩
          rw [since_toks]; omega
        · have T : Link.Faulted .ecall σ o' := by have := step_agrees R (by rw [st]; simp) e; rwa [st] at this
          have := T.out
          rw [show Step32.isCode (Link.val o' .PC) = true from k2] at this; simp at this
      · rw [hnx] at x; simp at x
  | @print w s c q _ hp ih =>
    obtain ⟨K, F, G, z, f⟩ := ih
    refine ⟨s, K, F, rfl, G, hp, ?_, f⟩
    rw [show [idOf ⟨M.fBYTE, q⟩] = [(⟨M.fBYTE, q⟩ : Tok)].map idOf from rfl, since_toks]
    simp only [List.length_singleton]; omega
  | @char w s c q _ hq ih =>
    obtain ⟨s1, K, F, rfl, ⟨o, σ, p, r, sh, ⟨b1, b2⟩, inn, sc, R, cm, le⟩, pr, z, f⟩ := ih
    have hc := sh.within b1 b2 inn
    have C : Covered o := code.covered sc sh hc (B.keeps R sc last cm.comes).1
    obtain ⟨pc, _⟩ := sh.prints hc C pr
    have N := A.next cm
    have st := (call_word R (N.imp (fun ⟨σ1, a, _⟩ => ⟨σ1, a⟩) fun h => h.1)).mp pc.1
    have n63 := pr.due
    have ch := echo_charTok hq
    rcases N with ⟨_, h, _⟩ | ⟨_, r1, ⟨_, _, cm'⟩ | ⟨h, _⟩⟩
    · rw [st] at h; simp at h
    · refine ⟨K + 1, F, ⟨resume o, σ.advance, _, r - 1, sh.resume, ⟨b1, by show s1.n + 1 ≤ 63; omega⟩, sh.resume_inside hc C, sc, rel_resume R, cm', by omega⟩, ?_, by show 63 * F + (s1.n + 1) ≤ _; omega⟩
      rw [since_word ch.2.1 ch.2.2.2]; omega
    · exact absurd ((h.symm.trans (R.x 17).symm).trans pc.2) (by decide)
  | @stop w s c r _ hr _ ih =>
    obtain ⟨K, F, G, z, f⟩ := ih
    have l := stepM_len hr
    refine ⟨s, K, F, G, ?_, by omega⟩
    rw [since_toks]; omega

/-- **The text that the user reads, and how long a whole answer can take.**  As `Answers.chat`; the tokens of the processor are counted here from the closed tool call on, and the bound knows the text of this call. -/
theorem Priced.chat {L : Lib} {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States} (run : ChatRuns L txt N ids x c F) (open3 : ids 3 ≠ qClose) {E : M.Env} {s0 : M.State} {c0 : Caught}
    (loaded : ChatStarts E s0 c0 F) (shut : c0.on = false) (h3 : 3 ≤ N) {o0 : OState} (start : Shows E s0 o0) (inside : Step32.isCode (pcOf o0) = true) (code : PlainCode o0) (last : LastEmpty o0)
    {σ0 : Step32.State} (R0 : Link.Rel σ0 o0) (waits : rest σ0) {top : ℕ} (le_top : ∀ T, most T ≤ top) :
    ∃ u, visible ids N = chatText txt answer c0 u ∨ ∃ T, T = ((caughtAfter txt c0 u).add txt qClose).text ∧
      chatText txt answer c0 u ++ [qClose] <+: visible ids N ∧ visible ids N <+: chatText txt answer c0 (u ++ [qClose]) ∧ sinceCall ((List.range (N - 2)).map fun i => ids (i + 3)) ≤ most T + most T / 63 + 14 := by
  have B := A.answers le_top
  have keeps : ∀ v o c k, OfficialChat txt o0 c0 v (.run o c k) → Keeps o := fun v o c k h => by
    obtain ⟨σ, _, _, r, R, sc, cm, _⟩ := B.side R0 waits h
    exact (B.keeps R sc last cm).1
  have b : s0.anchor < 65536 ∧ s0.n ≤ 63 := by obtain ⟨_, W, _⟩ := loaded; exact ⟨W.anchor, W.count⟩
  obtain ⟨w, t, D, len, same, behind⟩ := run.dialog (step_exact L.arith txt) open3 loaded shut h3 (.of_words fun i hi => Or.inr (code.stored start i hi))
  obtain ⟨side, O, S', _⟩ := D.official (τ := E.text) start b.1 b.2 inside code fun v o c k h _ => keeps v o c k h
  rw [visible_of same behind] at O
  have S := B.side R0 waits O
  cases side with
  | model o c => obtain ⟨_, u, _, _, _, e, _⟩ := S; exact ⟨u, Or.inl e⟩
  | run o c k =>
    obtain ⟨σ, u, p, r, _, _, cm, le, e, rfl⟩ := S
    obtain ⟨z, hz⟩ := B.beginning r cm
    refine ⟨u, Or.inr ⟨_, rfl, ⟨p.map charTok, by rw [e]⟩, ⟨z.map charTok ++ [charTok 10], ?_⟩, ?_⟩⟩
    · rw [e, chatText_close, ← hz, List.map_append]; simp
    · -- the tokens up to position `N` are at most those of the whole record
      have tx : t.text = ((caughtAfter txt c0 u).add txt qClose).text := by
        cases t with
        | model _ _ => exact S'.elim
        | start _ _ => rw [S'.1]; rfl
        | machine _ _ => rw [S'.1]; rfl
        | char _ _ _ => rw [S'.1]; rfl
        | line _ _ => rw [S'.1]; rfl
      have total := A.bounded (t := t) (A.counted D (τ := E.text) start b.1 b.2 inside code last R0 waits le_top) fun s c e => by subst e; exact S'.elim
      rw [tx] at total
      obtain ⟨e1, m⟩ := front_rest same behind
      rw [e1, since_machine _ _ m] at total
      omega
end

end Chip
