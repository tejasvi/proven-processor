/-
LibRiscv: the closing theorems for a library.  The theorems of RiscvFloat rest on seven rules about sums, norms, writes to and reads from a state and the choice of the token; here stands what a library computes, one line for each
line of the published code (`LibRuns`, in Chip.LibRun), and every theorem follows.
-/
import ShaModel
import Chip.LibSeq
import Chip.LibSampler

namespace Chip

open M (Word Tok)
open Link (OState)

section
variable {L : Lib} {txt : ℕ → ℕ} {W : TailQ txt} {Sm : Sampler} (sampler : LibSampler 478656 60 Sm) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States}
  (run : LibRuns L W Sm N ids x c F) {xe : ℕ → ℕ → Col} (before : Before3 txt ids xe c) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
  {E : M.Env} {s0 : M.State} (loaded : StartsFrom E s0 F) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
include sampler run before go loaded ha hn

/-- **The published language model, computed by a library in 32 bits, runs every program as the official RISC-V model does.**  The conditions and the meaning are those of `published_model_runs_riscv`; but in the place of its
rules for the arithmetic stands `LibRuns`: what the library computes, line by line of the published code, with additions in 32 bits in any order, rounding to 16 bits, the limits of both formats, and the functions of `Lib`.
That the numbers stay inside these limits is proven, not assumed. -/
theorem library_runs_riscv {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i)) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧
      (∀ i, i ≤ k → Shows E (s i) (o i) ∧ Said E s0 (l i) (s i) ∧ (l i).length ≤ 13 * i) ∧
      (∀ m t, (l k)[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      (∀ i, i < k → 3 + (l i).length < N → HoldsRun F (3 + (l i).length) (s i)) :=
  published_model_runs_riscv sampler.rules run.rule before go loaded ha hn start steps inside plain

/-- … and it ends as the official model does (`published_model_ends_riscv`) -/
theorem library_ends_riscv {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i ≤ k → NoPriv (o i))
    {o' : OState} (last : OfficialStep (o k) o') (out : Step32.isCode (pcOf o') = false) (seq : pcOf o' ≠ pcOf (o k) + 4)
    (own : ∀ w, WordAt (o k) (pcOf (o k)).toNat w → ¬Own w ∧ w ≠ 0x00000073#32) :
    ∃ (l : ℕ → List Tok) (s : ℕ → M.State) (c : ℕ), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧ EndsWith (o k) o' c ∧
      (∀ m t, (l k ++ refreshOf (s k) ++ faultToks c (pcOf (o k)))[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      ∀ i, i ≤ k → 3 + (l i).length < N → HoldsRun F (3 + (l i).length) (s i) :=
  published_model_ends_riscv sampler.rules run.rule before go loaded ha hn start steps inside plain last out seq own

/-- … and it serves the environment calls (`published_model_serves_riscv`) -/
theorem library_serves_riscv {o : ℕ → OState} (start : Shows E s0 (o 0)) {k : ℕ} (steps : ∀ i, i < k → OfficialStep (o i) (o (i + 1)))
    (inside : ∀ i, i ≤ k → Step32.isCode (pcOf (o i)) = true) (plain : ∀ i, i < k → NoPriv (o i))
    (call : WordAt (o k) (pcOf (o k)).toNat 0x00000073#32) (number : Link.xval (o k) 17 ≠ 1) {o' : OState} (last : OfficialStep (o k) o') :
    Raised (o k) o' ∧ ∃ (l : ℕ → List Tok) (s : ℕ → M.State), Records E s0 k l s ∧ (∀ i, i ≤ k → Shows E (s i) (o i)) ∧
      (∀ m t, (l k ++ refreshOf (s k) ++ served (Link.xval (o k) 17) (pcOf (o k)))[m]? = some t → 4 + m ≤ N → ids (4 + m) = idOf t) ∧
      ∀ i, i ≤ k → 3 + (l i).length < N → HoldsRun F (3 + (l i).length) (s i) :=
  published_model_serves_riscv sampler.rules run.rule before go loaded ha hn start steps inside plain call number last

/-- **SHA-256**: with the program of `Sha.Program` the last eight numbers that the model writes are the digest of the message (`published_model_hashes`) -/
theorem library_hashes {o : OState} (start : Shows E s0 o) {m : List (BitVec 8)} (hm : m.length ≤ 55) (program : Sha.Starts m (plainOf o)) :
    ∃ w : List Tok, (∀ i t, w[i]? = some t → 4 + i ≤ N → ids (4 + i) = idOf t) ∧ w.length ≤ 61540 ∧ (∃ records, w = records ++ faultToks 1 Sha.stopAt) ∧
      ∃ earlier, numbers w = earlier ++ Sha.sha256 m :=
  published_model_hashes sampler.rules run.rule before go loaded ha hn start hm program

end

/-- **Nothing of this is empty.**  Take any program with any memories, any registers and any first address in the code memory (`σ`), and any library.  The official model starts up, and the program is written into its state.  Then all
hypotheses of the theorems hold at the same time: 32 original layers, a sampler that a library can compute, states that hold the same program, memories and registers, and a run of the library of any length, as long as
the program runs.
One thing is asked of the memory: the rows 0 and 81 to 127 of the text buffer are 0, as the host keeps them (`RowsEmpty`).
The run that the proof builds is one that a plain processor makes: every sum goes from left to right, one product after the other, and every addition is rounded to the nearest 32-bit number, ties to even (`sumLeft`); so is every
single product, quotient and difference (`lim32`; a result above the range of the format would become 0).  A library with the functions of `Lib` exists too (`lib_exists`); the one in the proof has simple functions, `max y 0` for the SiLU and steps for the others. -/
theorem library_run_exists (L : Lib) (txt : ℕ → ℕ) (σ : Step32.State) (pc : goodTarget σ.pc = true) (rows : RowsEmpty σ) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧
      ∃ (E : M.Env) (s0 : M.State) (W : TailQ txt) (Sm : Sampler) (ids : ℕ → ℕ) (x xe : ℕ → ℕ → Col) (c : Cache) (F : States), Shows E s0 (Link.load σ o0) ∧ s0.anchor < 65536 ∧ s0.n ≤ 63 ∧
        W.layers.length = 32 ∧ LibSampler 478656 60 Sm ∧ (∀ N, LibRuns L W Sm N ids x c F) ∧ Before3 txt ids xe c ∧ ids 3 = idOf ⟨M.fGO, 0⟩ ∧ StartsFrom E s0 F := by
  obtain ⟨o0, e, h⟩ := shows_start σ pc full out
  obtain ⟨_, a, n⟩ := same_host pc
  obtain ⟨W, hW⟩ := tailQ_exists txt
  obtain ⟨Sm, hSm⟩ := libSampler_exists (V := 478656) (by norm_num) 60
  have Wr := written_exists (hostEnv σ) (hostState σ) rows
  obtain ⟨ids, x, c, F, h1, h2, old⟩ := libSeq_exists L W Sm (idOf ⟨M.fGO, 0⟩) (fun _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 0) (loadS (hostEnv σ) (hostState σ))
    fun n _ l j w r c _ _ => loadS_finite _ _ l j w n r c
  have B3 := (before3_nothing txt fun _ => 0).congr (ids' := ids) (c' := c) fun n hn => ⟨(old n hn).1, (old n hn).2.2.1⟩
  exact ⟨o0, e, _, _, W, Sm, ids, x, _, c, F, h, a, n, hW, hSm, h1, B3, h2, _, Wr.loaded,
    Wr.loaded.kept Wr.start n fun l j w r c _ _ => by rw [(old 2 (by norm_num)).2.2.2 l j w]⟩

end Chip

#print axioms Chip.library_runs_riscv
#print axioms Chip.library_ends_riscv
#print axioms Chip.library_serves_riscv
#print axioms Chip.library_hashes
#print axioms Chip.library_run_exists
