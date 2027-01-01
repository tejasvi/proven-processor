/-
Riscv: the published language model runs RISC-V programs as the official RISC-V model does.
-/
import Official
import Chip.Main
import Chip.Exist
import Chip.Conversation

namespace Chip

open M (Word Tok)
open Link (OState)

/-! ### a run of the language model of any length -/

section
variable {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (greedy : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
  {E : M.Env} {s0 : M.State} (loaded : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s)
include greedy go loaded ha hn h

/-- the language model says the records token by token, as far as the run goes: a record may also be cut off by the end of the run -/
theorem says_upto (m : ℕ) (t : Tok) (hm : l[m]? = some t) (hN : 4 + m ≤ N) : ids (4 + m) = idOf t := by
  have hl : m < l.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
  exact (forced greedy loaded go ha (w := l) (fun tok σ S' T L' G => (run_right T L' (G (3 + l.length)) ha hn h le_rfl).1) (4 + m) (by omega) hN (by omega)).2 m t hm le_rfl

/-- the same with the record of the next step, also when this step ends the run -/
theorem says_next_upto (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (m : ℕ) (t : Tok) (hm : (l ++ r.toks)[m]? = some t) (hN : 4 + m ≤ N) :
    ids (4 + m) = idOf t := by
  have hl : m < (l ++ r.toks).length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
  exact (forced greedy loaded go ha (w := l ++ r.toks) (fun tok σ S' T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by simp; omega)) (4 + m) (by omega) hN
    (by omega)).2 m t hm le_rfl

end

/-! ### the theorems -/

/-- **The language model runs every program as the official RISC-V model does.**

*The language model* is taken as published, in exact arithmetic, with greedy generation up to any position `N`, as long as the program runs (`Greedily`).  The start token stands at position 3.  Its states are loaded with a program,
memories and registers (`Loaded E s0`), and the official state `o 0` has the same program, memories and registers (`Shows E s0`).

*The official model* makes `k` steps `o 0, …, o k`.  Its program counter is in the code memory at each of these states, none of the executed words is `mret` or `wfi`, and
none loads from the 2 KB behind the text buffer (`NoPriv`).  Nothing more is asked of the program.

*Then* there are the records of these `k` instructions (`Records`: `l i` are the tokens for the first `i` instructions, `s i` is the state of the machine behind them; there is only one such sequence), and
- behind every instruction the machine is in the same state as the official model: the same registers, the same memory, the same program counter (`Shows`);
- an instruction takes at most 13 tokens;
- from position 4 on the language model says exactly the tokens of these records, one after the other, as far as its run goes;
- behind every instruction whose record lies inside the run, the states of the language model hold the registers, the memory and the program counter of the machine (`Holding`), so those of the official
  model. -/
theorem model_runs_riscv {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States}
    (greedy : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
    {E : M.Env} {s0 : M.State} (loaded : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
    {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i)) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧
      (∀ i, i ≤ k → Shows E (s i) (o i) ∧ Said E s0 (l i) (s i) ∧ (l i).length ≤ 13 * i) ∧
      (∀ m t, (l k)[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      (∀ i, i ≤ k → 3 + (l i).length ≤ N → Holding S (3 + (l i).length) (s i)) := by
  obtain ⟨l, s, R, H⟩ := start.records ha hn k steps inside plain
  refine ⟨l, s, R, fun i hi => ⟨(H i hi).1.1, (H i hi).2⟩, says_upto greedy go loaded ha hn (H k le_rfl).2.1, fun i hi hN => ?_⟩
  exact (model_runs_program greedy go loaded ha hn (H i hi).2.1 hN).2

/-- **… and it ends as the official model does.**  After these `k` steps the next step of the official model, from `o k` to `o'`, takes the program counter out of the code memory: it raises an exception,
or it jumps out.  (Left out: `ecall`, the words of `Own`, running past the last word, and what `NoPriv` leaves out.)

Then behind the records of the `k` instructions, with the same states as in the theorem before, the language model says the fault record: the cause number `c`, the eight hexadecimal digits of the address
of the instruction, the end mark (`faultToks`); a refresh stands before it when the counter of instructions is full (`refreshOf`).  The number `c` tells why the run ended (`EndsWith`): for an exception it
is the machine's number for the code that the official model leaves in `mcause`, and the address is the one that it leaves in `mepc`; it is 6 for a step without an exception to an address outside the code
memory. -/
theorem model_ends_riscv {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States}
    (greedy : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
    {E : M.Env} {s0 : M.State} (loaded : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
    {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i ≤ k → NoPriv (o i))
    {o' : OState} (last : OfficialStep (o k) o') (out : Step32.isCode (pcOf o') = false) (seq : pcOf o' ≠ pcOf (o k) + 4)
    (own : ∀ w, WordAt (o k) (pcOf (o k)).toNat w → ¬Own w ∧ w ≠ 0x00000073#32) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State) (c : ℕ), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧ EndsWith (o k) o' c ∧
      ∀ m t, (l k ++ refreshOf (s k) ++ faultToks c (pcOf (o k)))[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t := by
  obtain ⟨l, s, R, H⟩ := start.records ha hn k steps inside fun i hi => plain i hi.le
  obtain ⟨⟨R', a', n'⟩, A, _⟩ := H k le_rfl
  obtain ⟨s', c, C, A', _, op, e⟩ := R'.ends A (R'.inside a' n' (inside k le_rfl)) (plain k le_rfl) last out seq own
  exact ⟨l, s, c, R, fun i hi => (H i hi).1.1, C, says_next_upto greedy go loaded ha hn A' op e⟩

/-- **Nothing of this is empty.**  Take any program with any memories, any registers and any first address in the code memory (`σ`).  The official model starts up (from any register contents
whose trap vector lies outside the code memory), and the program is written into its state.  Then there are the loaded states of the language model for the same program, and from them a
greedy run of any length, as long as the program runs.  One thing is asked of the memory: the rows 0 and 81 to 127 of the text buffer are 0, as the host keeps them (`RowsEmpty`). -/
theorem riscv_run_exists {txt : ℕ → ℕ} (W : Tail txt) (σ : Step32.State) (pc : goodTarget σ.pc = true) (rows : RowsEmpty σ) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧
      ∃ (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States), Shows E s0 (Link.load σ o0) ∧ s0.anchor < 65536 ∧ s0.n ≤ 63 ∧ Loaded E s0 S ∧
        ids 3 = idOf ⟨M.fGO, 0⟩ ∧ ∀ N, Greedily W N ids x S := by
  obtain ⟨o0, e, h⟩ := shows_start σ pc full out
  obtain ⟨_, a, n⟩ := same_host pc
  obtain ⟨ids, x, S, R, go, L⟩ := greedy_exists W (hostEnv σ) (hostState σ) rows
  exact ⟨o0, e, _, _, ids, x, S, h, a, n, L, go, R⟩

/-! ### every call of a conversation -/

/-- **Any call in a conversation.**  The theorem `model_runs_riscv` for a start token at any position: in a conversation with the language model (`Talk`) the machine waits behind position `p` (`Waiting`:
its states are loaded and no tool call is open), the start token stands at position `p + 1`, and generation is greedy from there up to position `e`.  Then the tokens from position `p + 2` on are the
records of the instructions that the official model executes, as far as position `e`, and the states hold what the official model holds. -/
theorem call_runs_riscv {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (talk : Talk txt N ids x S) {p e : ℕ} (h2 : 2 ≤ p) (hpe : p < e) (heN : e ≤ N)
    {E : M.Env} {s0 : M.State} (waiting : Waiting E s0 S p) (go : ids (p + 1) = idOf ⟨M.fGO, 0⟩) (greedy : ∀ n, p + 1 ≤ n → n < e → Picks W (x n 23) (ids (n + 1)))
    {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i)) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧
      (∀ i, i ≤ k → Shows E (s i) (o i) ∧ Said E s0 (l i) (s i) ∧ (l i).length ≤ 13 * i) ∧
      (∀ m t, (l k)[m]? = some t → p + 2 + m ≤ e → ids (p + 2 + m) = idOf t) ∧
      (∀ i, i ≤ k → p + 1 + (l i).length ≤ e → Holding S (p + 1 + (l i).length) (s i)) := by
  have R := (talk.mono heN).run_from h2 (by omega) greedy
  obtain ⟨l, s, A, B, C, D⟩ := model_runs_riscv R (by rw [show 3 + (p - 2) = p + 1 by omega]; exact go) waiting.loaded waiting.anchor waiting.count start steps inside plain
  refine ⟨l, s, A, B, fun m t hm hN => ?_, fun i hi hN => ?_⟩
  · have := C m t hm (by omega)
    rwa [show 4 + m + (p - 2) = p + 2 + m by omega] at this
  · have H := D i hi (by omega)
    have e1 : ∀ l' j w, shiftS p S l' j w (3 + (l i).length) = S l' j w (p + 1 + (l i).length) := fun l' j w => by
      unfold shiftS; rw [show 3 + (l i).length + p - 2 = p + 1 + (l i).length by omega]
    exact
      { registers := fun q hq => by have := H.registers q hq; rwa [e1] at this
        memory1 := fun h hh y hy r hr => by have := H.memory1 h hh y hy r hr; rwa [e1] at this
        memory2 := fun h hh y hy r hr => by have := H.memory2 h hh y hy r hr; rwa [e1] at this
        anchor := ⟨H.anchor.1, fun c => by have := H.anchor.2 c; rwa [e1] at this⟩
        count := ⟨H.count.1, by have := H.count.2; rwa [e1] at this⟩ }

/-- **The end of a call, and the next one.**  The theorem `model_ends_riscv` for a start token at any position, and what follows.  After `k` steps the next step of the official model, from `o k` to `o'`,
takes the program counter out of the code memory.  Then the tokens from position `p + 2` on are the records of the `k` instructions and the fault record `w`, as far as position `e` up to which generation
is greedy.

If the whole fault record is said (`e` is its last position), and then text follows up to position `q`, in which no tool call has more than 80 tokens and none is open at its end, then the machine waits
again behind position `q`: in a state `s'` that is the same as the official state `o k` resumed at the next instruction, when the host has put the same text into its text buffer (`putText`).  So both theorems
hold for the next call, and for every later one. -/
theorem call_ends_riscv {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (talk : Talk txt N ids x S) {p e : ℕ} (h2 : 2 ≤ p) (hpe : p < e) (heN : e ≤ N)
    {E : M.Env} {s0 : M.State} (waiting : Waiting E s0 S p) (go : ids (p + 1) = idOf ⟨M.fGO, 0⟩) (greedy : ∀ n, p + 1 ≤ n → n < e → Picks W (x n 23) (ids (n + 1)))
    {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i ≤ k → NoPriv (o i))
    {o' : OState} (last : OfficialStep (o k) o') (out : Step32.isCode (pcOf o') = false) (seq : pcOf o' ≠ pcOf (o k) + 4)
    (own : ∀ w, WordAt (o k) (pcOf (o k)).toNat w → ¬Own w ∧ w ≠ 0x00000073#32) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State) (c : ℕ) (w : List Tok), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧ EndsWith (o k) o' c ∧
      w = l k ++ refreshOf (s k) ++ faultToks c (pcOf (o k)) ∧ (∀ m t, w[m]? = some t → p + 2 + m ≤ e → ids (p + 2 + m) = idOf t) ∧
      ∀ q, e = p + 1 + w.length → e ≤ q → q ≤ N → (∀ n, e < n → n ≤ q → ids n < 248320) → ShortCalls ids e q → Closed S q →
        ∃ (text : ℕ → Word) (s' : M.State), Waiting { E with text := text } s' S q ∧ Shows { E with text := text } s' (putText text (resume (o k))) := by
  have R := (talk.mono heN).run_from h2 (by omega) greedy
  have go' : ids (3 + (p - 2)) = idOf ⟨M.fGO, 0⟩ := by rw [show 3 + (p - 2) = p + 1 by omega]; exact go
  obtain ⟨l, s, A, H⟩ := start.records waiting.anchor waiting.count k steps inside fun i hi => plain i hi.le
  obtain ⟨⟨R', a', n'⟩, B, _⟩ := H k le_rfl
  obtain ⟨s', c, C, B', Sh, op, step⟩ := R'.ends B (R'.inside a' n' (inside k le_rfl)) (plain k le_rfl) last out seq own
  refine ⟨l, s, c, _, A, fun i hi => (H i hi).1.1, C, rfl, fun m t hm hN => ?_, fun q he heq hq text calls shut => ?_⟩
  · have := says_next_upto R go' waiting.loaded waiting.anchor waiting.count B' op step m t hm (by omega)
    beta_reduce at this
    rwa [show 4 + m + (p - 2) = p + 2 + m by omega] at this
  · obtain ⟨t, K⟩ := talk.next_call h2 waiting go B' op step rfl (e := e) he greedy heq hq text calls shut
    exact ⟨t, s'.next, K, Sh.resume.putText t⟩

/-! ### environment calls -/

/-- **… and it serves the environment calls.**  After these `k` steps the word at the program counter is `ecall`, and register a7, which holds the number of the call, is not 1 (the call that prints a
character).  The official model raises its exception there, with the cause 11 in `mcause` and the address of the instruction in `mepc` (`Raised`), and says nothing more: a system has to serve the call.

Then the language model serves it itself.  Behind the records of the `k` instructions, with the same states as in the theorems before, it says what `served` says: for the number 93, exit, the end mark
alone, and the exit code stays in register a0; for every other number the fault record with the number 7 and the address of the instruction.  A refresh stands before it when the counter of instructions is
full (`refreshOf`). -/
theorem model_serves_riscv {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States}
    (greedy : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
    {E : M.Env} {s0 : M.State} (loaded : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
    {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i))
    (call : WordAt (o k) (pcOf (o k)).toNat 0x00000073#32) (number : Link.xval (o k) 17 ≠ 1) {o' : OState} (last : OfficialStep (o k) o') :
    Raised (o k) o' ∧ ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧
      ∀ m t, (l k ++ refreshOf (s k) ++ served (Link.xval (o k) 17) (pcOf (o k)))[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t := by
  obtain ⟨l, s, R, H⟩ := start.records ha hn k steps inside plain
  obtain ⟨⟨R', a', n'⟩, A, _⟩ := H k le_rfl
  obtain ⟨C, s', A', _, op, e⟩ := R'.calls A (R'.inside a' n' (inside k le_rfl)) call number last
  exact ⟨C, l, s, R, fun i hi => (H i hi).1.1, says_next_upto greedy go loaded ha hn A' op e⟩

/-- **The same for any call in a conversation, and what follows.**  The start token stands at any position `p + 1`, as in `call_ends_riscv`.  The tokens from position `p + 2` on are the records of the `k`
instructions and then, at the `ecall`, what `served` says (together: `w`), as far as position `e` up to which generation is greedy.

If all of it is said (`e` is its last position), and then text follows up to position `q`, in which no tool call has more than 80 tokens and none is open at its end, then the machine waits again behind
position `q`: in a state `s'` that is the same as every official state `o''` in which a host returns from this environment call to the next instruction (`Returned`), when it has put the same text into the text
buffer (`putText`).  So a program that ends with exit leaves its registers and its memory to the next call, and all these theorems hold for it. -/
theorem call_serves_riscv {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (talk : Talk txt N ids x S) {p e : ℕ} (h2 : 2 ≤ p) (hpe : p < e) (heN : e ≤ N)
    {E : M.Env} {s0 : M.State} (waiting : Waiting E s0 S p) (go : ids (p + 1) = idOf ⟨M.fGO, 0⟩) (greedy : ∀ n, p + 1 ≤ n → n < e → Picks W (x n 23) (ids (n + 1)))
    {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i))
    (call : WordAt (o k) (pcOf (o k)).toNat 0x00000073#32) (number : Link.xval (o k) 17 ≠ 1) {o' : OState} (last : OfficialStep (o k) o') :
    Raised (o k) o' ∧ ∃ (l : ℕ → List Tok) (s : ℕ → M.State) (w : List Tok), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧
      w = l k ++ refreshOf (s k) ++ served (Link.xval (o k) 17) (pcOf (o k)) ∧ (∀ m t, w[m]? = some t → p + 2 + m ≤ e → ids (p + 2 + m) = idOf t) ∧
      ∀ q, e = p + 1 + w.length → e ≤ q → q ≤ N → (∀ n, e < n → n ≤ q → ids n < 248320) → ShortCalls ids e q → Closed S q →
        ∃ (text : ℕ → Word) (s' : M.State), Waiting { E with text := text } s' S q ∧ ∀ o'', Returned o' o'' → Shows { E with text := text } s' (putText text o'') := by
  have R := (talk.mono heN).run_from h2 (by omega) greedy
  have go' : ids (3 + (p - 2)) = idOf ⟨M.fGO, 0⟩ := by rw [show 3 + (p - 2) = p + 1 by omega]; exact go
  obtain ⟨l, s, A, H⟩ := start.records waiting.anchor waiting.count k steps inside plain
  obtain ⟨⟨R', a', n'⟩, B, _⟩ := H k le_rfl
  obtain ⟨C, s', B', Sh, op, step⟩ := R'.calls B (R'.inside a' n' (inside k le_rfl)) call number last
  refine ⟨C, l, s, _, A, fun i hi => (H i hi).1.1, rfl, fun m t hm hN => ?_, fun q he heq hq text calls shut => ?_⟩
  · have := says_next_upto R go' waiting.loaded waiting.anchor waiting.count B' op step m t hm (by omega)
    beta_reduce at this
    rwa [show 4 + m + (p - 2) = p + 2 + m by omega] at this
  · obtain ⟨t, K⟩ := talk.next_call h2 waiting go B' op step rfl (e := e) he greedy heq hq text calls shut
    exact ⟨t, s'.next, K, fun _ b => (Sh.returned C b).putText t⟩

end Chip

#print axioms Chip.model_runs_riscv
#print axioms Chip.model_ends_riscv
#print axioms Chip.riscv_run_exists
#print axioms Chip.call_runs_riscv
#print axioms Chip.call_ends_riscv
#print axioms Chip.model_serves_riscv
#print axioms Chip.call_serves_riscv
