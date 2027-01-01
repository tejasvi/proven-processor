/-
Chip.Main: the main theorem in exact arithmetic, about the numbers of the tokens that the published language model says.

The model is taken as a whole: its vocabulary rows, the eleven layers of the machine with their stored numbers, the 32 original layers behind them, the last norm and
the output head.  Generation is greedy: the next token is a row with the greatest score.
-/
import Chip.Next
import Chip.Published
import Chip.Extend
import Chip.Runs

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the model behind the machine's layers -/

/-- The 32 original layers and the output side.  Of the original layers only this is used: each has two functions, one that shuts its reading part (0 for every
number up to -512; the SiLU and the sigmoid of the exact arithmetic do this) and one for its feed-forward part, and stored numbers of which those in the machine columns are
known (`Muted`).  Of the output side: the gains of the last norm in the machine columns and the machine columns of the rows (`Stored`). -/
structure Tail (txt : ℕ → ℕ) where
  layers : List (Layer × (ℝ → ℝ) × (ℝ → ℝ))
  muted : ∀ l ∈ layers, Muted l.1 ∧ Shuts l.2.1
  out : Out
  stored : Stored txt out

/-- Row `r` has the greatest score when the machine columns behind the eleventh layer are `y` and the original columns are 0: there are numbers that the original
layers may read from their states, and the factor of the last norm, with which no row scores higher. -/
def Picks {txt : ℕ → ℕ} (W : Tail txt) (y : Col) (r : ℕ) : Prop :=
  r < 478656 ∧ ∃ (w : Stream) (n : ℝ), PassAll W.layers (behind y) w ∧ NormOf w n ∧ ∀ r', r' < 478656 → score W.out n w r' ≤ score W.out n w r

/-- A greedy run of the model in exact arithmetic up to position `N`.  `ids n` is the number of the token at position `n`.  The three positions before the start token hold any
tokens or none; what was there before is only seen through the loaded states. -/
structure Greedily {txt : ℕ → ℕ} (W : Tail txt) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (S : States) : Prop where
  net : NetTo N (fun n => rowCol txt (ids n)) x S
  pre : ∀ n, n < 3 → ¬Silent x n → ids n < 478644
  next : ∀ n, 3 ≤ n → n < N → Picks W (x n 23) (ids (n + 1))

/-- the number of a machine token in the vocabulary -/
def idOf (t : Tok) : ℕ := 248320 + tokId t

/-! ### small facts -/

theorem NetTo.mono {N M : ℕ} {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (h : NetTo N row x S) (hM : M ≤ N) : NetTo M row x S :=
  ⟨h.before, fun n h3 hn => h.at' n h3 (by omega)⟩

/-- `Loaded` speaks only of the states after position 2 -/
theorem Loaded.congr {E : M.Env} {s : M.State} {S S' : States} (h : ∀ l j w, S' l j w 2 = S l j w 2) (L : Loaded E s S) : Loaded E s S' where
  arm := by simpa only [h] using L.arm
  cap := by simpa only [h] using L.cap
  dig := by simpa only [h] using L.dig
  text := by simpa only [h] using L.text
  text0 := L.text0
  pc := by simpa only [h] using L.pc
  cnt0 := by simpa only [h] using L.cnt0
  cnt1 := by simpa only [h] using L.cnt1
  rom := by simpa only [h] using L.rom
  reg := by simpa only [h] using L.reg
  quo := by
    obtain ⟨g, a, b⟩ := L.quo
    exact ⟨g, a, fun d hd c => by rw [h]; exact b d hd c⟩
  drom := by simpa only [h] using L.drom
  ram1 := by simpa only [h] using L.ram1
  ram2 := by simpa only [h] using L.ram2
  clean l j x hb := by rw [h]; exact L.clean l j x hb

theorem known_pay {t : Tok} (h : Known t) : t.pay < 65536 := by
  have := h.2
  have m : ∀ f, f < 20 → famSize f ≤ 65536 := by decide
  exact lt_of_lt_of_le this (m _ h.1)

/-- in a run of existing tokens the mark "the machine writes the next token" is 0 or 1 at every position -/
theorem owner_bit {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536)
    (hk : ∀ n, 3 ≤ n → Known (tok n)) (n : ℕ) (hn : 3 ≤ n) : ∃ b : Bool, σ n ownerId = B (b = true) := by
  have key : ∀ n, 3 ≤ n → ∃ c : Ctl, c.anchor < 65536 ∧ Ctrl σ S n c ∧ FrontVals (σ n) c ∧ ((tok n).fam = M.fHALT → c.run = false) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hg : (tok 3).fam = M.fGO := by rw [T.go]
      have hC : Ctrl σ S (3 - 1) ⟨s0.anchor, s0.n, 0, 0, true⟩ :=
        ⟨L.pc, L.cnt0, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), fun h => absurd h (by norm_num), L.arm⟩
      obtain ⟨a, b⟩ := ctrl_step T le_rfl hC (by simpa using ha) (fun _ => hg)
      refine ⟨_, ?_, a, b, fun h => ?_⟩
      · rw [next_go _ hg]; exact ha
      · rw [hg] at h; exact absurd h (by decide)
    | succ n hn ih =>
      obtain ⟨c, h1, h2, _, _⟩ := ih
      obtain ⟨a, b⟩ := ctrl_step T (n := n + 1) (by omega) h2 (by simpa using h1) (fun e => absurd e (by omega))
      refine ⟨_, ?_, a, b, fun h => ?_⟩
      · unfold Ctl.next
        dsimp only
        split_ifs
        · exact known_pay (hk (n + 1) (by omega))
        · exact h1
      · unfold Ctl.next
        dsimp only
        rw [h]; simp [M.fHALT, M.fGO]
  obtain ⟨c, _, _, F, hh⟩ := key n hn
  have e := owner_val (T.one hn) (T.ff n hn 2) (r := c.run = true) (h := (tok n).fam = M.fHALT) (t := False) F.run
    (by rw [show isHALT = dim (17 + 1) from rfl, T.fam hn 17 (by norm_num)]; rfl) (by rw [T.tcc0 hn]; simp [B]) (fun h => by rw [hh h.2] at h; simp at h) (by simp)
  exact ⟨decide (c.run = true ∨ (tok n).fam = M.fHALT ∨ False), by rw [e]; exact B_congr (by simp)⟩

/-- if the code columns tell an existing token at a position of the run, this token is the next one -/
theorem next_is {txt : ℕ → ℕ} {W : Tail txt} {t₀ t : Tok} (h₀ : Known t₀) {y : ℕ → Col} (E : Early (rowCol txt (idOf t₀)) y) {b : Bool}
    (ho : sig T0 y 1 ownerId = B (b = true)) (T : Tells (sig T0 y 1) t) (ht : Known t) {r : ℕ} (hr : Picks W (y 23) r) : r = idOf t := by
  obtain ⟨h1, w, n, hp, hn, hm⟩ := hr
  by_contra hne
  have := (position_next data_ok h₀ E ho T ht W.stored W.muted hp hn).2 r h1 hne
  have h2 := hm (idOf t) (by have := tokId_lt ht; unfold idOf; omega)
  have h3 : 0 < n := hn.1
  unfold idOf at h2
  linarith

/-! ### the tokens of a run are the records of the machine -/

section
variable {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S)
  (go : ids 3 = idOf ⟨M.fGO, 0⟩) (ha : s0.anchor < 65536)
include R L go ha

/-- A run whose tokens up to position `p` belong to the machine is the front of an endless one with the same tokens, streams and states, which says every token that is
told, and the token `d` where none is told. -/
theorem endless_net {p : ℕ} (h3 : 3 ≤ p) (hp : p ≤ N) (hk : ∀ n, 3 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) (d : Tok) (hd : Known d) :
    ∃ (tok : ℕ → Tok) (ids' : ℕ → ℕ) (x' : ℕ → ℕ → Col) (S' : States), Net (fun n => rowCol txt (ids' n)) x' S' ∧ (∀ n, 3 ≤ n → RowBase (rowCol txt (ids' n))) ∧
      (∀ n, n < 3 → ¬Silent x' n → RowBase (rowCol txt (ids' n)) ∧ Before fun v => if v = 0 then 1 else rowCol txt (ids' n) (T0.slot v)) ∧
      (∀ n, n ≤ p → ids' n = ids n ∧ x' n = x n ∧ ∀ l j w, S' l j w n = S l j w n) ∧
      Trace tok (sigN x') S' ∧ Loaded E s0 S' ∧ (∀ M, Greedy tok (sigN x') M) ∧ (∀ n, 3 ≤ n → Known (tok n) ∧ ids' n = idOf (tok n)) ∧
      (∃ b : Bool, sigN x' p ownerId = B (b = true)) ∧ ((Known (tok (p + 1)) ∧ Tells (sigN x' p) (tok (p + 1))) ∨ tok (p + 1) = d) := by
  classical
  let pick : ℕ → (ℕ → Col) → ℕ := fun _ y => if h : ∃ u, Known u ∧ Tells (sig T0 y 1) u then idOf h.choose else idOf d
  obtain ⟨ids', x', S', N', old, new⟩ := run_on (rowCol txt) pick (N := p) (by omega) (R.net.mono hp)
  have hk' : ∀ n, 3 ≤ n → ∃ t, Known t ∧ ids' n = idOf t := by
    intro n hn
    by_cases h : n ≤ p
    · rw [(old n h).1]; exact hk n hn h
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [new m (by omega)]
      show ∃ t, Known t ∧ (if h : ∃ u, Known u ∧ Tells (sig T0 (x' m) 1) u then idOf h.choose else idOf d) = idOf t
      split_ifs with hh
      · exact ⟨_, hh.choose_spec.1, rfl⟩
      · exact ⟨d, hd, rfl⟩
  let tok : ℕ → Tok := fun n => tokOf (ids' n - 248320)
  have tk : ∀ n, 3 ≤ n → Known (tok n) ∧ ids' n = idOf (tok n) := by
    intro n hn
    obtain ⟨t, h1, h2⟩ := hk' n hn
    have : tok n = t := by
      show tokOf (ids' n - 248320) = t
      rw [h2]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId h1]
    rw [this]; exact ⟨h1, h2⟩
  have hrow : ∀ n, 3 ≤ n → RowBase (rowCol txt (ids' n)) := fun n hn => by
    obtain ⟨h1, h2⟩ := tk n hn
    exact rowBase_vrow txt (by have := tokId_lt h1; rw [h2]; unfold idOf; omega)
  have hbef : ∀ n, n < 3 → ¬Silent x' n → RowBase (rowCol txt (ids' n)) ∧ Before fun v => if v = 0 then 1 else rowCol txt (ids' n) (T0.slot v) := by
    intro n hn hs
    refine row_early txt ?_
    rw [(old n (by omega)).1]
    refine R.pre n hn fun h => hs fun l s => ?_
    rw [(old n (by omega)).2.1]; exact h l s
  have go' : tok 3 = ⟨M.fGO, 0⟩ := by
    show tokOf (ids' 3 - 248320) = _
    rw [(old 3 h3).1, go]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId (by decide)]
  have T : Trace tok (sigN x') S' := net_trace data_ok N' hrow hbef go' fun n hn v hv h0 => by
    rw [(tk n hn).2]; exact row_tok txt (tk n hn).1 (by omega) hv
  have L' : Loaded E s0 S' := L.congr fun l j w => (old 2 (by omega)).2.2 l j w
  have sg : ∀ n, 3 ≤ n → sigN x' n = sig T0 (x' n) 1 := fun n hn => sigN_at N' hrow hn
  have own := owner_bit T L' ha fun n hn => (tk n hn).1
  -- what is told is the next token
  have G : ∀ M, Greedy tok (sigN x') M := by
    intro M n hn _ t ht hT
    have hT' : Tells (sig T0 (x' n) 1) t := by rw [← sg n hn]; exact hT
    have goal : ids' (n + 1) = idOf t := by
      by_cases h : n < p
      · obtain ⟨b, hb⟩ := own n hn
        rw [sg n hn] at hb
        have E' : Early (rowCol txt (idOf (tok n))) (x' n) := by
          have := net_early N' hn
          rwa [(tk n hn).2] at this
        have := R.next n hn (by omega)
        rw [← (old n (by omega)).2.1, ← (old (n + 1) (by omega)).1] at this
        exact next_is (tk n hn).1 E' hb hT' ht this
      · rw [new n (by omega)]
        show (if h : ∃ u, Known u ∧ Tells (sig T0 (x' n) 1) u then idOf h.choose else idOf d) = idOf t
        have ex : ∃ u, Known u ∧ Tells (sig T0 (x' n) 1) u := ⟨t, ht, hT'⟩
        rw [dite_eq_left ex, tells_unique ex.choose_spec.2 hT' ex.choose_spec.1 ht]
    show tokOf (ids' (n + 1) - 248320) = t
    rw [goal]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId ht]
  refine ⟨tok, ids', x', S', N', hrow, hbef, old, T, L', G, tk, own p h3, ?_⟩
  · -- the token behind position `p`
    have e : ids' (p + 1) = if h : ∃ u, Known u ∧ Tells (sig T0 (x' p) 1) u then idOf h.choose else idOf d := new p le_rfl
    by_cases ex : ∃ u, Known u ∧ Tells (sig T0 (x' p) 1) u
    · left
      rw [dite_eq_left ex] at e
      have : tok (p + 1) = ex.choose := by
        show tokOf (ids' (p + 1) - 248320) = _
        rw [e]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId ex.choose_spec.1]
      rw [this, sg p h3]; exact ex.choose_spec
    · right
      rw [dite_eq_right ex] at e
      show tokOf (ids' (p + 1) - 248320) = d
      rw [e]; unfold idOf; rw [Nat.add_sub_cancel_left, tokOf_tokId hd]

theorem endless {p : ℕ} (h3 : 3 ≤ p) (hp : p ≤ N) (hk : ∀ n, 3 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) (d : Tok) (hd : Known d) :
    ∃ (tok : ℕ → Tok) (σ : Vals) (S' : States), Trace tok σ S' ∧ Loaded E s0 S' ∧ (∀ M, Greedy tok σ M) ∧ (∀ n, 3 ≤ n → Known (tok n)) ∧
      (∀ n, 3 ≤ n → n ≤ p → ids n = idOf (tok n) ∧ σ n = sig T0 (x n) 1 ∧ ∀ l j w, S' l j w n = S l j w n) ∧
      (∃ b : Bool, σ p ownerId = B (b = true)) ∧ ((Known (tok (p + 1)) ∧ Tells (σ p) (tok (p + 1))) ∨ tok (p + 1) = d) := by
  obtain ⟨tok, ids', x', S', N', hrow, _, old, T, L', G, tk, own, told⟩ := endless_net R L go ha h3 hp hk d hd
  refine ⟨tok, sigN x', S', T, L', G, fun n hn => (tk n hn).1, fun n hn h => ⟨?_, ?_, (old n h).2.2⟩, own, told⟩
  · rw [← (old n h).1]; exact (tk n hn).2
  · rw [sigN_at N' hrow hn, (old n h).2.1]

/-- If every endless run from the loaded states says the tokens `w`, then this run says them, one after the other, as far as it goes. -/
theorem forced {w : List Tok} (hw : ∀ (tok : ℕ → Tok) (σ : Vals) (S' : States), Trace tok σ S' → Loaded E s0 S' → (∀ M, Greedy tok σ M) →
      ∀ i t, w[i]? = some t → tok (4 + i) = t) (p : ℕ) (h3 : 3 ≤ p) :
    p ≤ N → p ≤ 3 + w.length → (∀ n, 3 ≤ n → n ≤ p → ∃ t, Known t ∧ ids n = idOf t) ∧ ∀ i t, w[i]? = some t → 4 + i ≤ p → ids (4 + i) = idOf t := by
  induction p, h3 using Nat.le_induction with
  | base =>
    intro _ _
    refine ⟨fun n h1 h2 => ?_, fun i t _ h => absurd h (by omega)⟩
    obtain rfl : n = 3 := by omega
    exact ⟨_, by decide, go⟩
  | succ p h3 ih =>
    intro hN hl
    obtain ⟨hk, ht⟩ := ih (by omega) (by omega)
    have hi : p - 3 < w.length := by omega
    -- the token that the record has here, and one that is different
    set t := w[p - 3] with htdef
    have hget : w[p - 3]? = some t := List.getElem?_eq_getElem hi
    obtain ⟨d, hd, hne⟩ : ∃ d : Tok, Known d ∧ d ≠ t := by
      by_cases h : t = ⟨M.fNT, 0⟩
      · exact ⟨⟨M.fHALT, 0⟩, by decide, by rw [h]; decide⟩
      · exact ⟨⟨M.fNT, 0⟩, by decide, fun h' => h h'.symm⟩
    obtain ⟨tok, σ, S', T, L', G, kn, old, ⟨b, hb⟩, told⟩ := endless R L go ha h3 (by omega) hk d hd
    have e := hw tok σ S' T L' G (p - 3) t hget
    rw [show 4 + (p - 3) = p + 1 by omega] at e
    rw [e] at told
    rcases told with ⟨k, tl⟩ | h
    · obtain ⟨o1, o2, _⟩ := old p h3 le_rfl
      rw [o2] at tl hb
      have E' : Early (rowCol txt (idOf (tok p))) (x p) := by
        rw [← o1]
        have A := R.net.at' p h3 (by omega)
        exact ⟨A.emb, A.ff, fun l hl e s hs => by rw [A.att l hl e s, attR_none _ _ _ hs, add_zero]⟩
      have nx := next_is (kn p h3) E' hb tl k (R.next p h3 (by omega))
      refine ⟨fun n h1 h2 => ?_, fun i u hu hi' => ?_⟩
      · by_cases h : n ≤ p
        · exact hk n h1 h
        · obtain rfl : n = p + 1 := by omega
          exact ⟨t, k, nx⟩
      · by_cases h : 4 + i ≤ p
        · exact ht i u hu h
        · obtain rfl : i = p - 3 := by omega
          rw [hget] at hu
          simp only [Option.some.injEq] at hu
          rw [show 4 + (p - 3) = p + 1 by omega, nx, hu]
    · exact absurd h.symm hne

end

/-! ### the main theorem in exact arithmetic -/

/-- What it means that the attention states after position `n` hold the machine state `s`: the three copies of the registers x1 to x31, the 8,192 words of the data memory in its two
halves, and the program counter as the target of the last jump and the number of instructions since then. -/
structure Holding (S : States) (n : ℕ) (s : M.State) : Prop where
  registers : ∀ p, p < 3 → RegRows (S 9 p 0 n) s.reg
  memory1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (s.ram (ramIdx h x r))
  memory2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x n) r (s.ram (ramIdx (16 + h) x r))
  anchor : s.anchor < 65536 ∧ ∀ c, S 1 0 0 n 0 c = bitRow 16 s.anchor c
  count : s.n ≤ 63 ∧ CntRow (S 1 1 0 n) s.n

/-- **The main theorem in exact arithmetic.**  Load any program, any memory and any registers, and give the start token.  Let the machine make any number of steps, and let `l` be the
tokens of their records.  Then the language model says exactly these tokens, one after the other, and after the last one its states hold the registers, the memory and the program
counter of the machine. -/
theorem model_runs_program {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S)
    (go : ids 3 = idOf ⟨M.fGO, 0⟩) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State}
    (h : Said E s0 l s) (hN : 3 + l.length ≤ N) : (∀ i t, l[i]? = some t → ids (4 + i) = idOf t) ∧ Holding S (3 + l.length) s := by
  have F := forced R L go ha (w := l) (fun tok σ S' T L' G => (run_right T L' (G (3 + l.length)) ha hn h le_rfl).1) (3 + l.length) (by omega) hN le_rfl
  refine ⟨fun i t ht => F.2 i t ht ?_, ?_⟩
  · have : i < l.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
    omega
  · obtain ⟨tok, σ, S', T, L', G, _, old, _, _⟩ := endless R L go ha (p := 3 + l.length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
    have I := (run_right T L' (G (3 + l.length)) ha hn h le_rfl).2
    have e := (old (3 + l.length) (by omega) le_rfl).2.2
    exact
      { registers := fun p hp => by rw [← e]; exact I.regs p hp
        memory1 := fun h hh x hx r hr => by rw [← e]; exact I.ram1 h hh x hx r hr
        memory2 := fun h hh x hx r hr => by rw [← e]; exact I.ram2 h hh x hx r hr
        anchor := ⟨I.anchor, fun c => by rw [← e]; exact I.ctrl.pcRow c⟩
        count := ⟨I.count, by rw [← e]; exact I.ctrl.cntRow⟩ }

/-- … and it goes on with the record of the next step, also when this step ends the run with a fault. -/
theorem model_says_next {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S)
    (go : ids 3 = idOf ⟨M.fGO, 0⟩) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State}
    (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N) :
    ∀ i t, (l ++ r.toks)[i]? = some t → ids (4 + i) = idOf t := by
  have F := forced R L go ha (w := l ++ r.toks) (fun tok σ S' T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by simp; omega))
    (3 + (l ++ r.toks).length) (by omega) hN le_rfl
  intro i t ht
  refine F.2 i t ht ?_
  have : i < (l ++ r.toks).length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
  omega

end Chip
