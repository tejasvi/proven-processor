/-
RiscvFloat: the published language model, as it runs, runs RISC-V programs as the official RISC-V model does.  Here every number of the model is rounded, by the rules of Chip.Arith,
Chip.FloatHead and Chip.Sampler, and the next token may be drawn at random.
-/
import Riscv
import Chip.FloatMain
import Chip.FloatHold
import Chip.FloatStart
import Chip.FloatExist

namespace Chip

open M (Word Tok)
open Link (OState)

/-- **The states of the running model at the start**: there are exact states that hold a program, memories and registers (`Loaded`), and the model's states behind position 2 are these, number by number,
up to the small error that a counter may have collected while it was halved (`Kept`).  The states that the loader writes are such states (`published_run_exists`). -/
def StartsFrom (E : M.Env) (s0 : M.State) (F : States) : Prop :=
  ∃ S0 : States, Loaded E s0 S0 ∧ ∀ l, l < 22 → l % 2 = 1 → ∀ j w, Kept l j w (S0 l j w 2) (F l j w 2)

/-- The states of the running model after position `n` hold the machine state `s`: there are exact states that hold it (`Holding`), and the model's states are these, number by number, up to the small
error that a counter may have collected while it was halved (`Kept`).  `HoldsRun.bits` and `HoldsRun.count` below say what this means for the registers, the data memory and the program counter. -/
def HoldsRun (F : States) (n : ℕ) (s : M.State) : Prop :=
  ∃ S : States, Holding S n s ∧ ∀ l, l < 22 → l % 2 = 1 → ∀ j w, Kept l j w (S l j w n) (F l j w n)

/-- **The tables of bits are exact.**  They hold, among others, the registers, the data memory and the target of the last jump. -/
theorem HoldsRun.bits {F : States} {n : ℕ} {s : M.State} (h : HoldsRun F n s) :
    ∃ S : States, Holding S n s ∧ ∀ l j w, BitTable l j w → ∀ r c, r < 128 → c < 128 → F l j w n r c = S l j w n r c := by
  obtain ⟨S, H, K⟩ := h
  refine ⟨S, H, fun l j w hb => ?_⟩
  obtain ⟨_, _, _, l1, l2⟩ := bitTable_live hb
  exact kept_bits hb (K l l1 l2 j w)

/-- the head that counts the instructions since the last jump has its value head in the file -/
theorem live_count : Live 1 1 0 := by
  refine ⟨by norm_num, ?_⟩
  have h : (match (hd 1)[1]? with | some h => !(kind (10 + 0) h).isEmpty | none => false) = true := by decide +kernel
  split at h
  · rename_i g hg
    exact ⟨g, hg, fun e => by rw [e] at h; simp at h⟩
  · cases h

/-- **The number of instructions since the last jump**, the other half of the program counter, is kept by halving.  Where the machine has made `s.n` of them, the state holds `128 / 2 ^ s.n`, up to
`s.n` errors of one part in `2 ^ 19`. -/
theorem HoldsRun.count {F : States} {n : ℕ} {s : M.State} (h : HoldsRun F n s) :
    |F 1 1 0 n 0 2 - 128 * (1 / 2) ^ s.n| ≤ s.n / 2 ^ 19 * (128 * (1 / 2) ^ s.n) := by
  obtain ⟨S, H, K⟩ := h
  have k := K 1 (by norm_num) (by norm_num) 1 0 live_count
  rw [ite_eq_left (by decide)] at k
  have e : S 1 1 0 n 0 2 = 128 * (1 / 2) ^ s.n := by rw [H.count.2 2, ite_eq_left rfl]
  have pos : (0 : ℚ) < (1 / 2) ^ s.n := by positivity
  rcases k.row0 with ⟨h0, _⟩ | ⟨m, _, hS, _, h2⟩
  · rw [h0 2] at e; linarith
  · have e' := hS 2
    rw [ite_eq_left rfl, e] at e'
    have hm : s.n = m := pow_right_injective₀ (a := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by show (1 / 2 : ℚ) ^ s.n = (1 / 2) ^ m; linarith)
    rw [e, ← hm] at h2; exact h2

/-- every record has a token -/
theorem stepM_pos {E : M.Env} {s : M.State} {r : M.Step} (hr : M.stepM E s = some r) : 1 ≤ r.toks.length := by
  rcases M.stepM_cases hr with hb | ⟨_, _, v, _, rfl⟩ | ⟨_, _, rfl⟩
  · have K := M.step_rec hb
    cases K <;> simp [M.faultRec]
    exact (valRec_len _).1
  · unfold M.finish; split_ifs <;> simp
    exact (valRec_len _).1
  · unfold M.finishDiv; split_ifs <;> simp [M.digitRec]
theorem OneStep.pos {E : M.Env} {s s' : M.State} {m : List Tok} (h : OneStep E s m s') : 1 ≤ m.length := by
  cases h with
  | plain _ hr _ => exact stepM_pos hr
  | refreshed _ hr _ => simp

/-- the tokens grow with every instruction -/
theorem Records.grows {E : M.Env} {s0 : M.State} {k : ℕ} {l : ℕ → List Tok} {s : ℕ → M.State} (h : Records E s0 k l s) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    (l i).length < (l j).length := by
  induction j, hij using Nat.le_induction with
  | base =>
    obtain ⟨m, a, b⟩ := h.next i (by omega)
    rw [b, List.length_append]
    have := a.pos
    omega
  | succ j hj' ih =>
    obtain ⟨m, a, b⟩ := h.next j (by omega)
    have := ih (by omega)
    rw [b, List.length_append]; omega

section
variable {A : Arith} {txt : ℕ → ℕ} {W : TailQ txt} {Sm : Sampler} (sampler : SamplerRules Sm 478656 60) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States}
  (run : Runs A W Sm N ids x c F) {xe : ℕ → ℕ → Col} (before : Before3 txt ids xe c) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
  {E : M.Env} {s0 : M.State} (loaded : StartsFrom E s0 F) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
include sampler run before go loaded ha hn

/-- the running model says what every exact run says, and where a record ends inside the run, its states hold the machine state -/
theorem run_says {w : List Tok} (hw : MustSay E s0 w) :
    (∀ m t, w[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      ∀ l s, Said E s0 l s → l.length < w.length → 3 + l.length < N → HoldsRun F (3 + l.length) s := by
  by_cases h3 : N < 3
  · exact ⟨fun m t _ h => absurd h (by omega), fun l s _ _ h => absurd h (by omega)⟩
  obtain ⟨S0, L, hK⟩ := loaded
  obtain ⟨tk, W', X, S, G, L', good⟩ := float_says sampler run before (att_ok A) L hK go ha hw (q := min N (3 + w.length)) (by omega) (min_le_left _ _) (min_le_right _ _)
  refine ⟨fun m t hm h => tk m t hm ?_, fun l s h h1 h2 => ?_⟩
  · have : m < w.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hm; simp at hm
    omega
  · exact ⟨S, (model_runs_program G go L' ha hn h (by omega)).2, (good (3 + l.length) (by omega) (by omega)).1.states⟩

/-- **The published language model runs every program as the official RISC-V model does**, in the machine's own arithmetic.

*The language model* is the published file as it runs, one token at a time, up to any position `N`, as long as the program runs (`Runs`): every sum, product, norm, every write to and read from a state is rounded, by rules that
are stated in `Arith`, `RowRule`, `NormRule`, `StateRule` and `ReadRule`; the next token is drawn from the scores by any sampler that follows the rules `SamplerRules`, at any temperature up to 60, or is
one with the greatest score.  The start token stands at position 3; the convolutions remember the exact numbers of the three positions before it (`Before3`).  The states hold a program,
memories and registers (`StartsFrom E s0`), and the official state `o 0` has the same program, memories and registers (`Shows E s0`).

*The official model* makes `k` steps `o 0, …, o k`.  Its program counter is in the code memory at each of these states, none of the executed words is `mret` or `wfi`, and
none loads from the 2 KB behind the text buffer (`NoPriv`).  Nothing more is asked of the program.

*Then* there are the records of these `k` instructions (`Records`), and
- behind every instruction the machine is in the same state as the official model: the same registers, the same memory, the same program counter (`Shows`);
- from position 4 on the language model says exactly the tokens of these records, one after the other, as far as its run goes;
- behind every instruction that is followed by another one and whose record lies inside the run, the states of the language model hold the registers, the memory and the program counter of the
  machine (`HoldsRun`), so those of the official model: registers, memory and the target of the last jump number by number, without an error; the number of instructions since that jump, which is kept
  by halving, up to one part in `2 ^ 19` for each halving. -/
theorem published_model_runs_riscv {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i)) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧
      (∀ i, i ≤ k → Shows E (s i) (o i) ∧ Said E s0 (l i) (s i) ∧ (l i).length ≤ 13 * i) ∧
      (∀ m t, (l k)[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      (∀ i, i < k → 3 + (l i).length < N → HoldsRun F (3 + (l i).length) (s i)) := by
  obtain ⟨l, s, R, H⟩ := start.records ha hn k steps inside plain
  obtain ⟨a, b⟩ := run_says sampler run before go loaded ha hn (mustSay_run ha hn (H k le_rfl).2.1)
  exact ⟨l, s, R, fun i hi => ⟨(H i hi).1.1, (H i hi).2⟩, a, fun i hi h => b (l i) (s i) (H i hi.le).2.1 (R.grows hi le_rfl) h⟩

/-- **… and it ends as the official model does.**  The conditions and the meaning are those of `model_ends_riscv`: the next step of the official model, from `o k` to `o'`, raises an exception or jumps out
of the code memory; then behind the records of the `k` instructions the language model says the fault record with the cause number `c` and the address of the instruction. -/
theorem published_model_ends_riscv {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i ≤ k → NoPriv (o i))
    {o' : OState} (last : OfficialStep (o k) o') (out : Step32.isCode (pcOf o') = false) (seq : pcOf o' ≠ pcOf (o k) + 4)
    (own : ∀ w, WordAt (o k) (pcOf (o k)).toNat w → ¬Own w ∧ w ≠ 0x00000073#32) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State) (c : ℕ), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧ EndsWith (o k) o' c ∧
      (∀ m t, (l k ++ refreshOf (s k) ++ faultToks c (pcOf (o k)))[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      ∀ i, i ≤ k → 3 + (l i).length < N → HoldsRun F (3 + (l i).length) (s i) := by
  obtain ⟨l, s, R, H⟩ := start.records ha hn k steps inside fun i hi => plain i hi.le
  obtain ⟨⟨R', a', n'⟩, A', _⟩ := H k le_rfl
  obtain ⟨s', c, C, A'', _, op, e⟩ := R'.ends A' (R'.inside a' n' (inside k le_rfl)) (plain k le_rfl) last out seq own
  obtain ⟨a, b⟩ := run_says sampler run before go loaded ha hn (mustSay_next ha hn A'' op e)
  refine ⟨l, s, c, R, fun i hi => (H i hi).1.1, C, a, fun i hi h => b (l i) (s i) (H i hi).2.1 ?_ h⟩
  have h1 : (l i).length ≤ (l k).length := by
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact (R.grows hlt le_rfl).le
    · rw [show i = k by omega]
  have h2 : 0 < (faultToks c (pcOf (o k))).length := by rw [faultToks_len]; norm_num
  rw [List.length_append, List.length_append]
  show _ < _ + _ + (faultToks c (pcOf (o k))).length
  omega

/-- **… and it serves the environment calls.**  The conditions and the meaning are those of `model_serves_riscv`: after the `k` steps the word at the program counter is `ecall`, and the number of the call,
which stands in register a7, is not 1 (the call that prints a character).  There the official model raises its exception, with the cause 11 in `mcause` and the address of the instruction in `mepc`
(`Raised`), and says nothing more: a system has to serve the call.

The running model serves it itself.  Behind the records of the `k` instructions it says what `served` says: for the number 93, exit, the end mark alone, and the exit code stays in register a0; for every
other number the fault record with the number 7 and the address of the instruction.  Its states hold the registers, the memory and the program counter behind every instruction, also in front of the call,
as far as its run goes on behind it. -/
theorem published_model_serves_riscv {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i))
    (call : WordAt (o k) (pcOf (o k)).toNat 0x00000073#32) (number : Link.xval (o k) 17 ≠ 1) {o' : OState} (last : OfficialStep (o k) o') :
    Raised (o k) o' ∧ ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧
      (∀ m t, (l k ++ refreshOf (s k) ++ served (Link.xval (o k) 17) (pcOf (o k)))[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      ∀ i, i ≤ k → 3 + (l i).length < N → HoldsRun F (3 + (l i).length) (s i) := by
  obtain ⟨l, s, R, H⟩ := start.records ha hn k steps inside plain
  obtain ⟨⟨R', a', n'⟩, A', _⟩ := H k le_rfl
  obtain ⟨C, s', A'', _, op, e⟩ := R'.calls A' (R'.inside a' n' (inside k le_rfl)) call number last
  obtain ⟨a, b⟩ := run_says sampler run before go loaded ha hn (mustSay_next ha hn A'' op e)
  refine ⟨C, l, s, R, fun i hi => (H i hi).1.1, a, fun i hi h => b (l i) (s i) (H i hi).2.1 ?_ h⟩
  have h1 : (l i).length ≤ (l k).length := by
    rcases Nat.lt_or_ge i k with hlt | hge
    · exact (R.grows hlt le_rfl).le
    · rw [show i = k by omega]
  have h2 := (served_len (Link.xval (o k) 17) (pcOf (o k))).1
  rw [List.length_append, List.length_append]
  show _ < _ + _ + (served (Link.xval (o k) 17) (pcOf (o k))).length
  omega

end

/-- **Nothing of this is empty.**  Take any program with any memories, any registers and any first address in the code memory (`σ`).  The official model starts up (from any register contents whose
trap vector lies outside the code memory), and the program is written into its state.  Then all hypotheses of the theorems hold at the same time: with true rounding to 16 bits
(`model`), 32 original layers, a sampler that follows its rules, states that hold the same program, memories and registers, and a run of any length, as long as the program runs.  One thing is asked of the memory: the rows 0 and 81 to
127 of the text buffer are 0, as the host keeps them (`RowsEmpty`). -/
theorem published_run_exists (txt : ℕ → ℕ) (σ : Step32.State) (pc : goodTarget σ.pc = true) (rows : RowsEmpty σ) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧
      ∃ (E : M.Env) (s0 : M.State) (W : TailQ txt) (Sm : Sampler) (ids : ℕ → ℕ) (x xe : ℕ → ℕ → Col) (c : Cache) (F : States), Shows E s0 (Link.load σ o0) ∧ s0.anchor < 65536 ∧ s0.n ≤ 63 ∧
        W.layers.length = 32 ∧ SamplerRules Sm 478656 60 ∧ (∀ N, Runs model W Sm N ids x c F) ∧ Before3 txt ids xe c ∧ ids 3 = idOf ⟨M.fGO, 0⟩ ∧ StartsFrom E s0 F := by
  obtain ⟨o0, e, h⟩ := shows_start σ pc full out
  obtain ⟨_, a, n⟩ := same_host pc
  obtain ⟨W, hW⟩ := tailQ_exists txt
  have Wr := written_exists (hostEnv σ) (hostState σ) rows
  obtain ⟨ids, x, c, F, h1, h2, h3, h4, _, f⟩ := runs_exist model W (lineSampler 478656) (before3_nothing txt fun _ => 0) Wr.loaded
  exact ⟨o0, e, _, _, W, lineSampler 478656, ids, x, _, c, F, h, a, n, hW, lineSampler_rules 478656 60, h1, h3, h2, _, Wr.loaded,
    Wr.loaded.kept Wr.start n fun l j w r c _ _ => by rw [f]⟩

end Chip

#print axioms Chip.published_model_runs_riscv
#print axioms Chip.published_model_ends_riscv
#print axioms Chip.published_run_exists
#print axioms Chip.published_model_serves_riscv
