/-
Chip.Follow: the model runs the program as the plain RISC-V specification does, for any number of instructions.
-/
import Chip.SameFault
import Chip.Runs

namespace Chip

open M (Word Tok)

theorem plainOps_run : ∀ u ∈ plainOps, u ∈ runOps := by decide

/-! ### the records, instruction by instruction -/

/-- One instruction of the machine, from the state `s` to the state `s'`; its tokens are the record of the step.  When the counter of instructions is full (63), a refresh comes first: one token that
names the word index of the instruction again, and then the record of the instruction. -/
inductive OneStep (E : M.Env) (s : M.State) : List Tok → M.State → Prop
  | plain {r : M.Step} {s' : M.State} (h : s.n ≠ 63) (hr : M.stepM E s = some r) (hs : r.next = some s') : OneStep E s r.toks s'
  | refreshed {r : M.Step} {s' : M.State} (h : s.n = 63) (hr : M.stepM E (s.jump s.pc) = some r) (hs : r.next = some s') : OneStep E s (⟨M.fR, s.pc⟩ :: r.toks) s'

/-- the tokens and the next state are determined by the state -/
theorem OneStep.unique {E : M.Env} {s s1 s2 : M.State} {m1 m2 : List Tok} (h1 : OneStep E s m1 s1) (h2 : OneStep E s m2 s2) : m1 = m2 ∧ s1 = s2 := by
  cases h1 with
  | plain h hr hs =>
    cases h2 with
    | plain h' hr' hs' =>
      rw [hr] at hr'; simp only [Option.some.injEq] at hr'; subst hr'
      rw [hs] at hs'; exact ⟨rfl, by simpa using hs'⟩
    | refreshed h' _ _ => exact absurd h' h
  | refreshed h hr hs =>
    cases h2 with
    | plain h' _ _ => exact absurd h h'
    | refreshed h' hr' hs' =>
      rw [hr] at hr'; simp only [Option.some.injEq] at hr'; subst hr'
      rw [hs] at hs'; exact ⟨rfl, by simpa using hs'⟩

/-- **The records of the first `k` instructions** from the state `s0`: `l i` are the tokens that the machine writes for the first `i` instructions, and `s i` is its state behind them.  Before the first
instruction there is no token; every instruction adds its record. -/
structure Records (E : M.Env) (s0 : M.State) (k : ℕ) (l : ℕ → List Tok) (s : ℕ → M.State) : Prop where
  tokens0 : l 0 = []
  state0 : s 0 = s0
  next : ∀ i, i < k → ∃ m, OneStep E (s i) m (s (i + 1)) ∧ l (i + 1) = l i ++ m

/-- there is only one such sequence of records and states -/
theorem Records.unique {E : M.Env} {s0 : M.State} {k : ℕ} {l l' : ℕ → List Tok} {s s' : ℕ → M.State} (h : Records E s0 k l s) (h' : Records E s0 k l' s') :
    ∀ i, i ≤ k → l i = l' i ∧ s i = s' i := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨by rw [h.tokens0, h'.tokens0], by rw [h.state0, h'.state0]⟩
  | succ i ih =>
    intro hi
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨m, c, d⟩ := h.next i (by omega)
    obtain ⟨m', c', d'⟩ := h'.next i (by omega)
    rw [← b] at c'
    obtain ⟨e, f⟩ := c.unique c'
    exact ⟨by rw [d, d', a, e], f⟩

theorem Said.trans {E : M.Env} {a b c : M.State} {l m : List Tok} (h : Said E a l b) (k : Said E b m c) : Said E a (l ++ m) c := by
  induction k with
  | start => rw [List.append_nil]; exact h
  | step k hop hr hn ih => rw [← List.append_assoc]; exact ih.step hop hr hn

/-- records exist as long as every instruction has one; `P i` is what is known of the state behind the first `i` instructions -/
theorem records_of {E : M.Env} {s0 : M.State} {P : ℕ → M.State → Prop} (h0 : P 0 s0) : ∀ k, (∀ i, i < k → ∀ s, P i s → ∃ m s', OneStep E s m s' ∧ Said E s m s' ∧ P (i + 1) s' ∧ m.length ≤ 13) →
    ∃ l s, Records E s0 k l s ∧ ∀ i, i ≤ k → P i (s i) ∧ Said E s0 (l i) (s i) ∧ (l i).length ≤ 13 * i := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => [], fun _ => s0, ⟨rfl, rfl, fun i hi => absurd hi (by omega)⟩, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact ⟨h0, .start, by simp⟩
  | succ k ih =>
    intro step
    obtain ⟨l, s, R, H⟩ := ih fun i hi => step i (by omega)
    obtain ⟨p, sd, len⟩ := H k le_rfl
    obtain ⟨m, s', o, sd', p', len'⟩ := step k (by omega) (s k) p
    refine ⟨fun i => if i ≤ k then l i else l k ++ m, fun i => if i ≤ k then s i else s', ⟨?_, ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [ite_eq_left (Nat.zero_le _)]; exact R.tokens0
    · rw [ite_eq_left (Nat.zero_le _)]; exact R.state0
    · by_cases hk : i < k
      · rw [ite_eq_left hk.le, ite_eq_left (show i + 1 ≤ k by omega), ite_eq_left hk.le, ite_eq_left (show i + 1 ≤ k by omega)]
        exact R.next i hk
      · obtain rfl : i = k := by omega
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left le_rfl, ite_eq_right (by omega)]
        exact ⟨m, o, rfl⟩
    · beta_reduce
      by_cases hk : i ≤ k
      · rw [ite_eq_left hk, ite_eq_left hk]; exact H i hk
      · obtain rfl : i = k + 1 := by omega
        rw [ite_eq_right hk, ite_eq_right hk]
        exact ⟨p', sd.trans sd', by rw [List.length_append]; omega⟩

/-- One instruction of the specification that goes on: the machine makes the same step. -/
theorem Same.one {E : M.Env} {s : M.State} {σ σ' : Step32.State} (R : Same E s σ) (ha : s.anchor < 65536) (hn : s.n ≤ 63)
    (h : Step32.step σ = .next σ') (hc : Step32.isCode σ.pc = true) (hin : Step32.isCode σ'.pc = true) :
    ∃ m s', OneStep E s m s' ∧ Said E s m s' ∧ (Same E s' σ' ∧ s'.anchor < 65536 ∧ s'.n ≤ 63) ∧ m.length ≤ 13 := by
  have hc' : s.anchor + s.n < 65536 := by
    unfold Step32.isCode at hc
    rw [R.pc] at hc; unfold codeAddr at hc
    simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  by_cases h63 : s.n = 63
  · -- the refresh, then the instruction
    have R1 := R.refresh hc'
    have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc'
    obtain ⟨op, r, s', h1, h2, R'⟩ := R1.goes (by show s.pc + 0 < 65536; omega) (by show (0 : ℕ) ≠ 63; decide) h hin
    have pc1 : (s.jump s.pc).pc = s.pc := by show (s.pc + 0) % 65536 = s.pc; omega
    rw [pc1] at op
    have e0 : M.stepM E s = some ⟨[⟨M.fR, s.pc⟩], some (s.jump s.pc)⟩ := by
      unfold M.stepM M.step; rw [ite_eq_left h63, ite_eq_left h63]
    have S1 : Said E s ([] ++ [⟨M.fR, s.pc⟩]) (s.jump s.pc) := Said.start.step (plainOps_run _ op) e0 rfl
    have S2 := S1.step (by rw [pc1]; exact plainOps_run _ op) h1 h2
    obtain ⟨b1, b2⟩ := stepM_bounds h1 h2 (by show s.pc < 65536; omega) (by show (0 : ℕ) ≤ 63; decide)
    refine ⟨⟨M.fR, s.pc⟩ :: r.toks, s', .refreshed h63 h1 h2, S2, ⟨R', b1, b2⟩, ?_⟩
    have := stepM_len h1
    simp only [List.length_cons]; omega
  · obtain ⟨op, r, s', h1, h2, R'⟩ := R.goes hc' h63 h hin
    obtain ⟨b1, b2⟩ := stepM_bounds h1 h2 ha hn
    have := stepM_len h1
    exact ⟨r.toks, s', .plain h63 h1 h2, Said.start.step (plainOps_run _ op) h1 h2, ⟨R', b1, b2⟩, by omega⟩

/-- the same without the shape of the records -/
theorem Same.follow {E : M.Env} {s : M.State} {σ σ' : Step32.State} (R : Same E s σ) (ha : s.anchor < 65536) (hn : s.n ≤ 63)
    (h : Step32.step σ = .next σ') (hc : Step32.isCode σ.pc = true) (hin : Step32.isCode σ'.pc = true) :
    ∃ l s', Said E s l s' ∧ Same E s' σ' ∧ s'.anchor < 65536 ∧ s'.n ≤ 63 ∧ l.length ≤ 13 := by
  obtain ⟨m, s', _, sd, ⟨a, b, c⟩, len⟩ := R.one ha hn h hc hin
  exact ⟨m, s', sd, a, b, c, len⟩

/-- in a run of the specification every step but the last starts inside the code memory -/
theorem run_code {k : ℕ} {σ σ' : Step32.State} (h : Step32.run (k + 1) σ = some σ') : Step32.isCode σ.pc = true := by
  unfold Step32.run Step32.step at h
  by_contra hc
  by_cases h4 : σ.pc.toNat % 4 ≠ 0
  · rw [ite_eq_left h4] at h; simp at h
  · rw [ite_eq_right h4, ite_eq_left (by simp at hc; simp [hc])] at h; simp at h

/-- Any number of instructions: if the specification makes `k` steps from `σ` to `σ'` and the program counter is then still in the code memory, the machine writes records
that end in the same state. -/
theorem Same.run {E : M.Env} {σ' : Step32.State} : ∀ (k : ℕ) {s : M.State} {σ : Step32.State}, Same E s σ → s.anchor < 65536 → s.n ≤ 63 →
    Step32.run k σ = some σ' → Step32.isCode σ'.pc = true →
    ∃ l s', Said E s l s' ∧ Same E s' σ' ∧ s'.anchor < 65536 ∧ s'.n ≤ 63 ∧ l.length ≤ 13 * k := by
  intro k
  induction k with
  | zero =>
    intro s σ R ha hn h hin
    simp only [Step32.run, Option.some.injEq] at h
    subst h
    exact ⟨[], s, .start, R, ha, hn, by simp⟩
  | succ k ih =>
    intro s σ R ha hn h hin
    have hc := run_code h
    unfold Step32.run at h
    cases h1 : Step32.step σ with
    | fault f => rw [h1] at h; simp at h
    | outside => rw [h1] at h; simp at h
    | next σ1 =>
      rw [h1] at h
      simp only at h
      have hc1 : Step32.isCode σ1.pc = true := by
        cases k with
        | zero => simp only [Step32.run, Option.some.injEq] at h; rw [h]; exact hin
        | succ k => exact run_code h
      obtain ⟨l, s1, A, R1, a1, n1, len1⟩ := R.follow ha hn h1 hc hc1
      obtain ⟨m, s2, B, R2, a2, n2, len2⟩ := ih R1 a1 n1 h hin
      exact ⟨l ++ m, s2, A.trans B, R2, a2, n2, by rw [List.length_append]; omega⟩

/-- The model runs the program of the specification.  The states of the model are loaded with the machine state `s0`, the machine state `s0` is the state `σ` of the
specification, and the model writes greedily up to position `N`.  If the specification makes `k` steps from `σ` to `σ'`, the program counter is then in the code memory and `N` is
large enough for `k` records, then the tokens from position 4 on are the records of these `k` instructions, and behind them the states of the model hold `σ'`. -/
theorem model_runs {tok : ℕ → Tok} {v : Vals} {S : States} (T : Trace tok v S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok v N)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {σ σ' : Step32.State} (R : Same E s0 σ) {k : ℕ} (hN : 3 + 13 * k ≤ N) (h : Step32.run k σ = some σ')
    (hin : Step32.isCode σ'.pc = true) :
    ∃ l s, Said E s0 l s ∧ (∀ i t, l[i]? = some t → tok (4 + i) = t) ∧ Inv E tok v S (3 + l.length) s 0 ∧ Same E s σ' := by
  obtain ⟨l, s, A, R', _, _, len⟩ := R.run k ha hn h hin
  obtain ⟨K, I⟩ := run_right T L G ha hn A (by omega)
  exact ⟨l, s, A, K, I, R'⟩

/-- what comes before the record of the instruction: nothing, or the refresh when the counter of instructions is full -/
def refreshOf (s : M.State) : List Tok := if s.n = 63 then [⟨M.fR, s.pc⟩] else []
theorem refreshOf_len (s : M.State) : (refreshOf s).length ≤ 1 := by unfold refreshOf; split_ifs <;> simp

/-- The end of a run on tokens: if the specification stops at the state that has been reached, the next record of the machine is the fault record (behind a refresh, if one is due), and the machine makes
no step after it.  The refresh does not change the state that is shown. -/
theorem Said.ends {E : M.Env} {s0 s : M.State} {l : List Tok} (A : Said E s0 l s) {σ : Step32.State} (R : Same E s σ) (hc : s.anchor + s.n < 65536) {c : ℕ} (hs : Stops σ c) :
    ∃ s', Said E s0 (l ++ refreshOf s) s' ∧ Same E s' σ ∧ M.opOf (E.rom s'.pc) ∈ runOps ∧ M.stepM E s' = some ⟨faultToks c σ.pc, none⟩ := by
  have p : s.pc = s.anchor + s.n := Nat.mod_eq_of_lt hc
  by_cases h63 : s.n = 63
  · obtain ⟨op, e⟩ := (R.refresh hc).stops (by show s.pc + 0 < 65536; omega) (by show (0 : ℕ) ≠ 63; decide) hs
    have pc1 : (s.jump s.pc).pc = s.pc := by show (s.pc + 0) % 65536 = s.pc; omega
    have e0 : M.stepM E s = some ⟨[⟨M.fR, s.pc⟩], some (s.jump s.pc)⟩ := by
      unfold M.stepM M.step; rw [ite_eq_left h63, ite_eq_left h63]
    refine ⟨_, ?_, R.refresh hc, plainOps_run _ op, e⟩
    unfold refreshOf; rw [ite_eq_left h63]
    exact A.step (by rw [pc1] at op; exact plainOps_run _ op) e0 rfl
  · obtain ⟨op, e⟩ := R.stops hc h63 hs
    refine ⟨s, ?_, R, plainOps_run _ op, e⟩
    unfold refreshOf; rw [ite_eq_right h63, List.append_nil]; exact A

/-- the fault record has ten tokens -/
theorem faultToks_len (c : ℕ) (pc : Word) : (faultToks c pc).length = 10 := by simp [faultToks]

/-- … and the end: if the run of the specification then stops with a fault or jumps out of the code memory, the model writes the fault record behind the records of the `k`
instructions (behind a refresh of the counter, if one is due). -/
theorem model_stops {tok : ℕ → Tok} {v : Vals} {S : States} (T : Trace tok v S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok v N)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {σ σ' : Step32.State} (R : Same E s0 σ) {k : ℕ} (hN : 16 + 13 * k ≤ N) (h : Step32.run k σ = some σ')
    (hin : Step32.isCode σ'.pc = true) {c : ℕ} (hs : Stops σ' c) :
    ∃ l s, Said E s0 l s ∧ ∀ i t, (l ++ faultToks c σ'.pc)[i]? = some t → tok (4 + i) = t := by
  obtain ⟨l, s, A, R', a', n', len⟩ := R.run k ha hn h hin
  have hc : s.anchor + s.n < 65536 := by
    unfold Step32.isCode at hin
    rw [R'.pc] at hin; unfold codeAddr at hin
    simp only [BitVec.toNat_ofNat, Bool.and_eq_true, decide_eq_true_eq] at hin
    omega
  obtain ⟨s2, A', _, op, e⟩ := A.ends R' hc hs
  have := refreshOf_len s
  exact ⟨_, s2, A', run_next T L G ha hn A' op e (by simp only [faultToks_len, List.length_append]; omega)⟩

end Chip
