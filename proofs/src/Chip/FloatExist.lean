/-
Chip.FloatExist: the hypotheses of the theorem about rounded runs can be met.  For every arithmetic that follows the rules, every loaded start, all original layers and every sampler there is a
run of any length; and there is an arithmetic that follows the rules, so that all hypotheses hold at the same time, for every program, every memory and all registers.
-/
import Chip.FloatSeq
import Chip.FloatMain
import Chip.ArithModel
import Chip.Written

open scoped BigOperators

namespace Chip

open M (Tok Word)

theorem rdot_nothing (es : List (ℕ × ℕ)) : rdot (fun _ => 0) es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => obtain ⟨s, b⟩ := e; show val16 b * (0 / 2 ^ 37) + rdot (fun _ => 0) es = 0; rw [ih]; simp

/-- before the start token there may be nothing at all: empty positions, and nothing is remembered -/
theorem before3_nothing (txt ids : ℕ → ℕ) : Before3 txt ids (fun _ _ _ => 0) (fun _ _ _ _ => 0) where
  before _ _ := Or.inl fun _ _ => rfl
  pre _ _ h := absurd (fun _ _ => rfl) h
  rows _ _ _ _ _ _ _ _ r _ := ⟨(rdot_nothing r.es).symm, short_zero⟩

/-- what holds before the start token depends only on the three positions there -/
theorem Before3.congr {txt ids ids' : ℕ → ℕ} {x : ℕ → ℕ → Col} {c c' : Cache} (h : Before3 txt ids x c) (e : ∀ n, n < 3 → ids' n = ids n ∧ c' n = c n) : Before3 txt ids' x c' where
  before n hn := by rw [(e n hn).1]; exact h.before n hn
  pre n hn hs := by rw [(e n hn).1]; exact h.pre n hn hs
  rows n hn := by rw [(e n hn).2]; exact h.rows n hn

/-- **From every loaded start there is a rounded run of any length.**  Let `A` be any arithmetic that follows the rules, `W` the original layers and the output side, `Sm` any sampler; let the
states behind position 2 be loaded with the machine state `s`, and let anything stand at the three positions before the start token.  Then there is a run that begins with the start token
and goes on without an end, from these states and with these remembered numbers. -/
theorem runs_exist (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) (Sm : Sampler) {ids0 : ℕ → ℕ} {xe : ℕ → ℕ → Col} {c0 : Cache} (B3 : Before3 txt ids0 xe c0) {E : M.Env} {s : M.State} {F0 : States}
    (L : Loaded E s F0) : ∃ (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (F : States), (∀ N, Runs A W Sm N ids x c F) ∧ ids 3 = idOf ⟨M.fGO, 0⟩ ∧ Before3 txt ids xe c ∧ Loaded E s F ∧
      (∀ n, n < 3 → ids n = ids0 n ∧ c n = c0 n) ∧ ∀ l j w, F l j w 2 = F0 l j w 2 := by
  obtain ⟨ids, x, c, F, h1, h2, go, old⟩ := rounded_exists A W Sm (idOf ⟨M.fGO, 0⟩) ids0 xe c0 F0
  have e : ∀ n, n < 3 → ids n = ids0 n ∧ c n = c0 n := fun n hn => ⟨(old n hn).1, (old n hn).2.2.1⟩
  have f : ∀ l j w, F l j w 2 = F0 l j w 2 := (old 2 (by norm_num)).2.2.2
  exact ⟨ids, x, c, F, fun N => ⟨fun n hn _ => h1 n hn, fun n hn _ => h2 n hn⟩, go, B3.congr e, L.congr f, e, f⟩

/-- **All hypotheses of the theorem about rounded runs hold at the same time**, for every program, every memory and all registers: with true rounding to 16 bits, 32 original layers, a sampler that
follows its rules, states that hold the machine, and a run of any length from the start token on. -/
theorem rounded_run_exists (txt : ℕ → ℕ) (E : M.Env) (s : M.State) (ht : ∀ i, i < 512 → (i < 4 ∨ 324 ≤ i) → E.text i = 0) :
    ∃ (W : TailQ txt) (Sm : Sampler) (ids : ℕ → ℕ) (x xe : ℕ → ℕ → Col) (c : Cache) (F : States), W.layers.length = 32 ∧ SamplerRules Sm 478656 60 ∧ (∀ N, Runs model W Sm N ids x c F) ∧
      ids 3 = idOf ⟨M.fGO, 0⟩ ∧ Before3 txt ids xe c ∧ Loaded E s F := by
  obtain ⟨W, hW⟩ := tailQ_exists txt
  obtain ⟨ids, x, c, F, h1, h2, h3, h4, _⟩ := runs_exist model W (lineSampler 478656) (before3_nothing txt fun _ => 0) (loaded_exists E s ht)
  exact ⟨W, lineSampler 478656, ids, x, _, c, F, hW, lineSampler_rules 478656 60, h1, h2, h3, h4⟩

end Chip
