/-
Chip.Later: a start token at any position of one conversation.  Nothing in the model depends on the number of a position, so a run may begin behind any position at which the states are loaded states;
and behind the end of a run they are.
-/
import Chip.Main
import Chip.AgainRun

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### positions counted from a later one -/

section
variable (x : ℕ → ℕ → Col) (d : ℕ)

theorem chan_shift {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (r : RRow) : chan (fun m => x (m + d) l) n r = chan (fun m => x m l) (n + d) r := by
  unfold chan
  beta_reduce
  rw [show n - 1 + d = n + d - 1 by omega, show n - 2 + d = n + d - 2 by omega, show n - 3 + d = n + d - 3 by omega]
theorem onR_shift {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (rs : List RRow) : onR (fun m => x (m + d) l) n rs = onR (fun m => x m l) (n + d) rs := by
  unfold onR; congr 1; apply List.filter_congr; intro r _; rw [chan_shift x d hn]
theorem newR_shift {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (rs : List RRow) (c : ℕ) : newR (fun m => x (m + d) l) n rs c = newR (fun m => x m l) (n + d) rs c := by
  unfold newR; split
  · rfl
  · rw [chan_shift x d hn]
theorem stepR_shift {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (g : List RRow) (w : ℕ) (S : St) : stepR (fun m => x (m + d) l) n g w S = stepR (fun m => x m l) (n + d) g w S := by
  funext r c; unfold stepR; rw [onR_shift x d hn, newR_shift x d hn]
theorem addR_shift {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (g : List RRow) (w : ℕ) (S : St) (s : ℕ) : addR (fun m => x (m + d) l) n g w S s = addR (fun m => x m l) (n + d) g w S s := by
  unfold addR; rw [onR_shift x d hn]
theorem attR_shift {n : ℕ} (hn : 3 ≤ n) (l : ℕ) (hs : List (List RRow)) (S : ℕ → ℕ → St) (s : ℕ) : attR (fun m => x (m + d) l) n hs S s = attR (fun m => x m l) (n + d) hs S s := by
  unfold attR; simp only [addR_shift x d hn]

theorem At.shift {row : Col} {S : States} {n : ℕ} (hn : 3 ≤ n) (h : At row x S (n + d)) : At row (fun m => x (m + d)) (fun l j w m => S l j w (m + d)) n where
  emb := h.emb
  ff := h.ff
  att l h1 h2 s := by rw [h.att l h1 h2 s, attR_shift x d hn]
  state l j g hg w hw hk := by
    rw [h.state l j g hg w hw hk, stepR_shift x d hn, show n - 1 + d = n + d - 1 by omega]

end

theorem At.early {row : Col} {x : ℕ → ℕ → Col} {S : States} {n : ℕ} (h : At row x S n) : Early row (x n) :=
  ⟨h.emb, h.ff, fun l hl e s hs => by rw [h.att l hl e s, attR_none _ _ _ hs, add_zero]⟩

theorem shiftS_eq {p : ℕ} (hp : 2 ≤ p) (S : States) : shiftS p S = fun l j w m => S l j w (m + (p - 2)) := by
  funext l j w m; unfold shiftS; rw [show m + p - 2 = m + (p - 2) by omega]

/-! ### a conversation -/

/-- A conversation with the language model in exact arithmetic up to position `N`: `ids n` is the number of the token at position `n`, of the text or of the machine, `x n` the streams there, `S` the
states.  Every token exists.  Which token follows is not said here. -/
structure Talk (txt : ℕ → ℕ) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States) : Prop where
  net : NetTo N (fun n => rowCol txt (ids n)) x S
  exist : ∀ n, n ≤ N → (n < 3 → ¬Silent x n) → ids n < 478644

/-- **A run may begin at any position of a conversation**: from position `p + 1` on, with greedy generation behind it, the conversation is a run of the language model whose positions are counted
from `p`: `p` is called position 2 now, and the start token stands at position 3. -/
theorem Talk.run_from {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (T : Talk txt N ids x S) {p : ℕ} (h2 : 2 ≤ p) (hp : p ≤ N)
    (next : ∀ n, p + 1 ≤ n → n < N → Picks W (x n 23) (ids (n + 1))) :
    Greedily W (N - (p - 2)) (fun n => ids (n + (p - 2))) (fun n => x (n + (p - 2))) (shiftS p S) := by
  rw [shiftS_eq h2]
  refine ⟨⟨fun n hn => ?_, fun n h3 hn => (T.net.at' (n + (p - 2)) (by omega) (by omega)).shift x (p - 2) h3⟩, fun n hn hs => ?_, fun n h3 hn => ?_⟩
  · by_cases h : n + (p - 2) < 3
    · exact T.net.before _ h
    · exact Or.inr (T.net.at' (n + (p - 2)) (by omega) (by omega)).early
  · exact T.exist _ (by omega) fun _ => hs
  · have := next (n + (p - 2)) (by omega) (by omega)
    rwa [show n + (p - 2) + 1 = n + 1 + (p - 2) by omega] at this

/-! ### the states behind a run -/

section
variable {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
  {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s)
  (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N)
include R go L ha hn h hop hr hN

/-- at every instruction that a run of the language model reaches, its states are loaded states for the machine state that has been reached -/
theorem model_loaded_there : Loaded E s (shiftS (3 + l.length) S) := by
  have len : 3 + l.length ≤ 3 + (l ++ r.toks).length := by rw [List.length_append]; omega
  have F := forced R L go ha (w := l ++ r.toks) (fun tok σ S' T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by simp; omega))
    (3 + (l ++ r.toks).length) (by omega) hN le_rfl
  obtain ⟨tok, σ, S', T, L', G, _, old, _, _⟩ := endless R L go ha (p := 3 + (l ++ r.toks).length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
  have K := loaded_there T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr le_rfl
  exact K.congr fun l' j w => by rw [shiftS_two, shiftS_two]; exact ((old (3 + l.length) (by omega) len).2.2 l' j w).symm

/-- behind the end of a run of the language model its states are loaded states again: for the same registers and the same memory, and for the instruction behind the one that ended the run -/
theorem model_loaded_behind (stop : r.next = none) : Loaded E s.next (shiftS (3 + (l ++ r.toks).length) S) ∧ s.next.anchor < 65536 ∧ s.next.n ≤ 63 := by
  have F := forced R L go ha (w := l ++ r.toks) (fun tok σ S' T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by simp; omega))
    (3 + (l ++ r.toks).length) (by omega) hN le_rfl
  obtain ⟨tok, σ, S', T, L', G, _, old, _, _⟩ := endless R L go ha (p := 3 + (l ++ r.toks).length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
  obtain ⟨K, b1, b2⟩ := loaded_behind T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr le_rfl stop
  exact ⟨K.congr fun l' j w => by rw [shiftS_two, shiftS_two]; exact ((old _ (by omega) le_rfl).2.2 l' j w).symm, b1, b2⟩

end

end Chip
