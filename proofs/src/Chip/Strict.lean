/-
Chip.Strict: the strict form of the main theorem.  A greedy run takes a row with the greatest score.  Here it is shown that at every position where the machine has a token to say this
row is the only one: for all numbers that the 32 original layers may read from their states, the row of this token scores strictly higher than each of the other 478,655 rows.
-/
import Chip.Picks

open scoped BigOperators

namespace Chip

open M (Tok)

/-! ### the one next token -/

/-- Row `r` is the one next token of the whole model when the machine columns behind the eleventh layer are `y` and the original columns are 0: for all numbers that the 32 original
layers may read from their states, and for the factor that the last norm then has, the score of row `r` is strictly greater than that of each of the other 478,655 rows. -/
def Next {txt : ℕ → ℕ} (W : Tail txt) (y : Col) (r : ℕ) : Prop :=
  r < 478656 ∧ ∀ (w : Stream) (n : ℝ), PassAll W.layers (behind y) w → NormOf w n → ∀ r', r' < 478656 → r' ≠ r → score W.out n w r' < score W.out n w r

/-- the one next token has the greatest score … -/
theorem Next.picks {txt : ℕ → ℕ} {W : Tail txt} {y : Col} {r : ℕ} (h : Next W y r) : Picks W y r := by
  obtain ⟨_, _, w, n, hw, hn, _⟩ := picks_exists W y
  refine ⟨h.1, w, n, hw, hn, fun r' h2 => ?_⟩
  by_cases e : r' = r
  · rw [e]
  · exact (h.2 w n hw hn r' h2 e).le

/-- … and no other row can have it -/
theorem Next.only {txt : ℕ → ℕ} {W : Tail txt} {y : Col} {r r' : ℕ} (h : Next W y r) (h' : Picks W y r') : r' = r := by
  obtain ⟨h1, w, n, hw, hn, hm⟩ := h'
  by_contra e
  exact absurd (hm r h.1) (not_le.mpr (h.2 w n hw hn r' h1 e))

theorem Next.unique {txt : ℕ → ℕ} {W : Tail txt} {y : Col} {r r' : ℕ} (h : Next W y r) (h' : Next W y r') : r' = r := h.only h'.picks

/-- At a machine token `t₀` let the last part of the eleven layers tell a token `t` that exists.  Then the row of `t` is the one next token of the whole model. -/
theorem next_of_tells {txt : ℕ → ℕ} (W : Tail txt) {t₀ t : Tok} (h₀ : Known t₀) {y : ℕ → Col} (E : Early (rowCol txt (idOf t₀)) y) {b : Bool}
    (ho : sig T0 y 1 ownerId = B (b = true)) (T : Tells (sig T0 y 1) t) (ht : Known t) : Next W (y 23) (idOf t) := by
  refine ⟨by have := tokId_lt ht; unfold idOf; omega, fun w n hp hn r hr hne => ?_⟩
  have := (position_next data_ok h₀ E ho T ht W.stored W.muted hp hn).2 r hr hne
  have h3 : 0 < n := hn.1
  unfold idOf
  linarith

/-! ### every token of the records -/

section
variable {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
  (go : ids 3 = idOf ⟨M.fGO, 0⟩) (ha : s0.anchor < 65536)
include R L go ha

/-- if every endless run from the loaded states says the tokens `w`, then each of them is the one next token at its place in this run -/
theorem forced_next {w : List Tok} (hw : ∀ (tok : ℕ → Tok) (σ : Vals) (S' : States), Trace tok σ S' → Loaded E s0 S' → (∀ M, Greedy tok σ M) →
      ∀ i t, w[i]? = some t → tok (4 + i) = t) (hN : 3 + w.length ≤ N) : ∀ i t, w[i]? = some t → Next W (x (3 + i) 23) (idOf t) := by
  intro i t ht
  have hi : i < w.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
  have F := forced R L go ha hw (3 + i) (by omega) (by omega) (by omega)
  -- a token that is different, for the case that nothing is told
  obtain ⟨d, hd, hne⟩ : ∃ d : Tok, Known d ∧ d ≠ t := by
    by_cases h : t = ⟨M.fNT, 0⟩
    · exact ⟨⟨M.fHALT, 0⟩, by decide, by rw [h]; decide⟩
    · exact ⟨⟨M.fNT, 0⟩, by decide, fun h' => h h'.symm⟩
  obtain ⟨tok, σ, S', T, L', G, kn, old, ⟨b, hb⟩, told⟩ := endless R L go ha (p := 3 + i) (by omega) (by omega) F.1 d hd
  have e := hw tok σ S' T L' G i t ht
  rw [show 4 + i = 3 + i + 1 by omega] at e
  rw [e] at told
  rcases told with ⟨k, tl⟩ | h
  · obtain ⟨o1, o2, _⟩ := old (3 + i) (by omega) le_rfl
    rw [o2] at tl hb
    have E' : Early (rowCol txt (idOf (tok (3 + i)))) (x (3 + i)) := by
      rw [← o1]
      have A := R.net.at' (3 + i) (by omega) (by omega)
      exact ⟨A.emb, A.ff, fun l hl e s hs => by rw [A.att l hl e s, attR_none _ _ _ hs, add_zero]⟩
    exact next_of_tells W (kn (3 + i) (by omega)) E' hb tl k
  · exact absurd h.symm hne

end

/-- The strict form of `model_runs_program`: at every position where the records of the machine have a token, its row scores strictly higher than each of the other 478,655 rows of
the vocabulary, whatever the 32 original layers read from their states. -/
theorem model_next {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S)
    (go : ids 3 = idOf ⟨M.fGO, 0⟩) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State}
    (h : Said E s0 l s) (hN : 3 + l.length ≤ N) : ∀ i t, l[i]? = some t → Next W (x (3 + i) 23) (idOf t) :=
  forced_next R L go ha (fun _ _ _ T L' G => (run_right T L' (G (3 + l.length)) ha hn h le_rfl).1) hN

/-- The strict form of `model_says_next`, with the record of the next step, also when this step ends the run with a fault. -/
theorem model_next_step {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S)
    (go : ids 3 = idOf ⟨M.fGO, 0⟩) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State}
    (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N) :
    ∀ i t, (l ++ r.toks)[i]? = some t → Next W (x (3 + i) 23) (idOf t) :=
  forced_next R L go ha (fun _ _ _ T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by simp; omega)) hN

end Chip
