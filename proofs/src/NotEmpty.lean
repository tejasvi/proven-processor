/-
NotEmpty: partners for the closing theorems.  Each of them says that all hypotheses of a closing theorem can hold together; where the partner does not stand beside its theorem, it stands here.
-/
import LibRiscv
import Riscv
import Chip.FloatMemory

namespace Chip

open M (Word Tok)
open Link (OState)

/-- **SHA-256, as a library computes it** (`library_hashes`): for every library and every message of at most 55 bytes all conditions hold at the same time.  The official model starts up, the program and the message are written into its state,
and there is a run of the library of any length, as long as the program runs, from states that hold the same. -/
theorem library_hash_exists (L : Lib) (txt : ℕ → ℕ) (m : List (BitVec 8)) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧ Sha.Starts m (plainOf (Link.load (startFor m) o0)) ∧
      ∃ (E : M.Env) (s0 : M.State) (W : TailQ txt) (Sm : Sampler) (ids : ℕ → ℕ) (x xe : ℕ → ℕ → Col) (c : Cache) (F : States), Shows E s0 (Link.load (startFor m) o0) ∧ s0.anchor < 65536 ∧
        s0.n ≤ 63 ∧ W.layers.length = 32 ∧ LibSampler 478656 60 Sm ∧ (∀ N, LibRuns L W Sm N ids x c F) ∧ Before3 txt ids xe c ∧ ids 3 = idOf ⟨M.fGO, 0⟩ ∧ StartsFrom E s0 F := by
  obtain ⟨o0, e, rest⟩ := library_run_exists L txt (startFor m) (by show goodTarget 0x40000 = true; decide) (startFor_rows m) full out
  obtain ⟨o1, e1, b⟩ := Link.boot_good full out
  have : o0 = o1 := by rw [e] at e1; injection e1
  subst this
  exact ⟨o0, e, starts_plainOf (Link.load_rel _ b.good) (startFor_starts m), rest⟩

/-- **A call in a conversation, in exact arithmetic** (`call_runs_riscv`, `call_ends_riscv`, `call_serves_riscv`): for every program, memory and registers there is a conversation in which the machine waits behind position 2, the start token
stands at position 3, and generation is greedy behind it; and it is as long as any run of the program. -/
theorem call_run_exists {txt : ℕ → ℕ} (W : Tail txt) (σ : Step32.State) (pc : goodTarget σ.pc = true) (rows : RowsEmpty σ) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧
      ∃ (E : M.Env) (s0 : M.State) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States), Shows E s0 (Link.load σ o0) ∧ Waiting E s0 S 2 ∧ ids (2 + 1) = idOf ⟨M.fGO, 0⟩ ∧ (∀ n, 2 + 1 ≤ n → Picks W (x n 23) (ids (n + 1))) ∧
        ∀ l s, Said E s0 l s → Talk txt (3 + l.length) ids x S := by
  classical
  obtain ⟨o0, e, h⟩ := shows_start σ pc full out
  obtain ⟨_, a, n⟩ := same_host pc
  refine ⟨o0, e, hostEnv σ, hostState σ, ?_⟩
  have rowsE : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → (hostEnv σ).text i = 0 := rows
  generalize hostEnv σ = E at *
  generalize hostState σ = s0 at *
  have hW := picks_exists W
  let pick : ℕ → (ℕ → Col) → ℕ := fun n y => if n = 3 then idOf ⟨M.fGO, 0⟩ else (hW (y 23)).choose
  have R0 : NetTo 2 (fun n => rowCol txt ((fun _ => 0) n)) (fun _ _ _ => 0) (loadS E s0) := ⟨fun n _ => Or.inl fun l s => rfl, fun n h3 h2 => by omega⟩
  obtain ⟨ids, x, S, N', old, new⟩ := run_on (rowCol txt) pick (N := 2) le_rfl R0
  have silent : ∀ n, n < 3 → Silent x n := fun n hn l s => by rw [(old n (by omega)).2.1]
  have L : Loaded E s0 S := (loaded_exists E s0 rowsE).congr fun l j w => (old 2 le_rfl).2.2 l j w
  have go : ids 3 = idOf ⟨M.fGO, 0⟩ := by rw [new 2 le_rfl]; rfl
  have picks : ∀ n, 3 ≤ n → Picks W (x n 23) (ids (n + 1)) := fun n h3 => by
    rw [new n (by omega)]
    show Picks W (x n 23) (if n + 1 = 3 then _ else (hW (x n 23)).choose)
    rw [ite_eq_right (by omega)]; exact (hW (x n 23)).choose_spec
  have G : ∀ N, Greedily W N ids x S := fun N => ⟨⟨N'.before, fun n h3 _ => N'.at' n h3⟩, fun n hn hs => absurd (silent n hn) hs, fun n h3 _ => picks n h3⟩
  refine ⟨ids, x, S, h, ⟨?_, ?_, a, n⟩, go, picks, fun l s sd => ⟨(G _).net, fun n hn hs => ?_⟩⟩
  · rw [show shiftS 2 S = S from by funext l j w m; unfold shiftS; rw [Nat.add_sub_cancel]]; exact L
  · left; intro c; rw [(old 2 le_rfl).2.2]; simp [loadS]
  · by_cases h3 : n < 3
    · exact absurd (silent n h3) (hs h3)
    · have lt : ∀ t, Known t → idOf t < 478644 := fun t k => by have := tokId_lt k; unfold idOf; omega
      by_cases h4 : n = 3
      · rw [h4, go]; exact lt _ (by decide)
      · have hm : n - 4 < l.length := by omega
        have := says_upto (G (3 + l.length)) go L a ‹_› sd (n - 4) _ (List.getElem?_eq_getElem hm) (by omega)
        rw [show 4 + (n - 4) = n by omega] at this
        rw [this]; exact lt _ (sd.known _ (List.getElem_mem hm))

/-- **The states of the original recurrent layers** (`Remembers.kept`): for every arithmetic that follows the rules, all original layers and every stream there are single operations in 32 bits and stored numbers for which the states, whatever
they hold, go along a run of any length. -/
theorem remembers_exists (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) (N : ℕ) (y : ℕ → Col) (S : ℕ → ℕ → St) : ∃ (B : Arith32) (Ms : ℕ → MemQ), Remembers A B W Ms N y fun i h _ => S i h := by
  let B : Arith32 := ⟨fun _ => True, fun y => y, fun _ _ => rfl, fun _ _ h => h, trivial, trivial, fun _ => 0, fun _ _ => rfl, fun _ => 1, rfl⟩
  let M : MemQ := ⟨fun _ k => if k = 2776 then -65 / 4 else 0, fun _ => 0, fun _ => 1, fun _ k => if k = 2776 then -65 / 4 else 0⟩
  have row : ∀ s, s < 1408 → (if 2560 + s = 2776 then (-65 / 4 : ℚ) else 0) = if s = 216 then -65 / 4 else 0 := fun s _ => by
    by_cases h : s = 216
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have all : ∀ (Ls : List (LayerQ × Bool)) (i : ℕ) (x : ℕ → ℚ), AllKeep A B (fun _ => M) S S i Ls x := by
    intro Ls
    induction Ls with
    | nil => exact fun _ _ => trivial
    | cons l Ls ih =>
      intro i x
      obtain ⟨L, r⟩ := l
      obtain ⟨V, z, _, g⟩ := goes_exists (A := A) L (if r = true then A.silu else A.sigm) x fun _ => 0
      refine ⟨V, z, g, fun _ h _ => ⟨_, _, fun _ => 0, fun _ => 0, fun _ => 0, row_exists A _, row_exists A _, fun r c _ _ => ?_⟩, ih (i + 1) z⟩
      show S i h r c = S i h r c * 1 + 0 * ((0 - 0) * _)
      ring
  exact ⟨B, fun _ => M, ⟨fun _ _ => ⟨fun h _ s hs => row s hs, fun h _ s hs => row s hs, fun _ _ => by show (0 : ℚ) ≤ 20; norm_num⟩, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => rfl, fun n _ _ => all _ _ _⟩⟩

end Chip

#print axioms Chip.library_hash_exists
#print axioms Chip.remembers_exists
#print axioms Chip.call_run_exists
