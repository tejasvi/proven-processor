/-
Chip.Conversation: several calls of the machine in one conversation.  From a start token the language model runs the program; the run ends with its end mark; text follows; and the next start token
finds the states loaded again, with the registers and the memory that the run has left.
-/
import Chip.Between

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### a token of the text in the published network -/

section
variable {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (D : DataOk) (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
  (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v))
include D N hrow hbef

/-- at every token, of the text or of the machine, a state of the network makes the step of the named head -/
theorem net_state {n : ℕ} (hn : 3 ≤ n) {l j w : ℕ} {h : HD} (hh : (headsOf l)[j]? = some h) {v : VH} (hv : h.vh[w]? = some v) :
    S l j w n = stepSt (sigN x) n h.k v (S l j w (n - 1)) := by
  have hl : l < 22 ∧ l % 2 = 1 := by
    by_contra hc
    have : headsOf l = [] := by unfold headsOf; split <;> first | rfl | (exfalso; revert hc; norm_num)
    rw [this] at hh; simp at hh
  have F := D.heads l hl.1 hl.2
  have hj : j < (headsOf l).length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hh; simp at hh
  have hj' : j < (hd l).length := by rw [← F.length_eq]; exact hj
  have hh' : (headsOf l)[j] = h := by rw [List.getElem?_eq_getElem hj] at hh; simpa using hh
  have ck : chkRows (T0.own l) T0.slot (hdRows h) (hd l)[j] = true := by
    have := List.forall₂_iff_get.mp F
    have := this.2 j hj hj'
    simpa [hh'] using this
  have hm : h ∈ headsOf l := by rw [← hh']; exact List.getElem_mem hj
  obtain ⟨sm, mv⟩ := chkMade_sound (D.made l hl.1 hl.2) h hm
  have hw : w < 2 := by
    have hw' : w < h.vh.length := by by_contra hc; rw [List.getElem?_eq_none (by omega)] at hv; simp at hv
    unfold small at sm; simp only [Bool.or_eq_true] at sm
    rcases sm with sm | sm
    · have := Nat.eq_of_beq_eq_true sm; omega
    · have := Nat.eq_of_beq_eq_true sm; omega
  have hv' : v ∈ h.vh := List.mem_of_getElem? hv
  have ne : kind (10 + w) (hd l)[j] ≠ [] := by
    intro hk
    have K := kind_ok (chkRows_sound ck) (10 + w)
    rw [(kindN_hd h sm).2.2.1 w v hv _ (by omega), (kindN_vh w hw v).2.2.2.2.1, hk] at K
    have := K.length_eq
    simp at this; exact (mv v hv').1 this
  rw [(N.at' n hn).state l j _ (List.getElem?_eq_getElem hj') w hw ne]
  exact stepR_eq (fun k hk => net_agree D N hrow hbef (n - k) l (by omega) (by omega)) sm ck hv hw _

end

/-- a position of the network with a token of the text -/
theorem net_textAt {txt : ℕ → ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (D : DataOk) (N : Net (fun n => rowCol txt (ids n)) x S)
    (hrow : ∀ n, 3 ≤ n → RowBase (rowCol txt (ids n)))
    (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (rowCol txt (ids n)) ∧ Before fun v => if v = 0 then 1 else rowCol txt (ids n) (T0.slot v)) {n : ℕ} (hn : 3 ≤ n)
    (hq : ids n < 248320) : TextAt txt (sigN x) S n (ids n) where
  one := by rw [sigN_at N hrow hn]; simp [sig]
  ff2 := by rw [sigN_at N hrow hn]; exact tok_eqns D (net_early N hn) (hrow n hn) 2 (by norm_num) (by norm_num) (by norm_num)
  val v h0 h1 := by
    rw [sigN_at N hrow hn, tok_row D (net_early N hn) h1 (by omega), row_value txt (by omega) h0 h1]
    unfold rowFeat; rw [ite_eq_left hq]
  state l j w h hh v hv := net_state D N hrow hbef hn hh hv
  flag := by
    obtain ⟨a, b, c, c', e, f, g, h⟩ := D.dest 1 438 (Or.inr (Or.inr rfl))
    rw [net_made D N hrow hbef n hn a b c c' e f h, g]
    have : sigN x n 4095 = 0 := by rw [sigN_at N hrow hn]; simp [sig]
    rw [this, zero_add]; rfl

/-! ### text in a conversation -/

theorem Talk.mono {txt : ℕ → ℕ} {N M : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (T : Talk txt N ids x S) (hM : M ≤ N) : Talk txt M ids x S :=
  ⟨T.net.mono hM, fun n hn h => T.exist n (by omega) h⟩

/-- **Any text in a conversation keeps the states loaded**: the same machine state, the same program, the same read-only data; only the text buffer may change.  No tool call in it may have more than 80
tokens, and none may be open at its beginning. -/
theorem Talk.text_keeps {txt : ℕ → ℕ} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (T : Talk txt N ids x S) {p e : ℕ} (h2 : 2 ≤ p) (hpe : p ≤ e) (heN : e ≤ N)
    (text : ∀ n, p < n → n ≤ e → ids n < 248320) (calls : ShortCalls ids p e) (off : Closed S p) {E : M.Env} {s : M.State} (L : Loaded E s (shiftS p S)) :
    (∃ text : ℕ → Word, Loaded { E with text := text } s (shiftS e S)) ∧ CallAt ids S p e := by
  -- the conversation as the front of an endless one
  obtain ⟨ids', x', S', N', old, new⟩ := run_on (rowCol txt) (fun _ _ => 0) (N := N) (by omega) T.net
  have i' : ∀ n, n ≤ N → ids' n = ids n := fun n hn => (old n hn).1
  have s' : ∀ n, n ≤ N → ∀ l j w, S' l j w n = S l j w n := fun n hn => (old n hn).2.2
  have lt : ∀ n, (n < 3 → ¬Silent x' n) → ids' n < 478644 := by
    intro n h
    by_cases hn : n ≤ N
    · rw [i' n hn]; exact T.exist n hn fun h3 hs => h h3 fun l s => by rw [(old n hn).2.1]; exact hs l s
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [new m (by omega)]; norm_num
  have hrow : ∀ n, 3 ≤ n → RowBase (rowCol txt (ids' n)) := fun n hn => rowBase_vrow txt (lt n fun h => absurd h (by omega))
  have hbef : ∀ n, n < 3 → ¬Silent x' n → RowBase (rowCol txt (ids' n)) ∧ Before fun v => if v = 0 then 1 else rowCol txt (ids' n) (T0.slot v) :=
    fun n _ hs => row_early txt (lt n fun _ => hs)
  have H : ∀ n, p < n → n ≤ e → TextAt txt (sigN x') S' n (ids' n) := fun n h1 h3 =>
    net_textAt data_ok N' hrow hbef (by omega) (by rw [i' n (by omega)]; exact text n h1 h3)
  have cs : ShortCalls ids' p e := fun a n h1 h3 h4 h5 h6 =>
    calls a n h1 h3 h4 (by rw [← i' a (by omega)]; exact h5) fun i h7 h8 => by rw [← i' i (by omega)]; exact h6 i h7 h8
  have off' : Closed S' p := by unfold Closed; simp only [s' p (by omega)]; exact off
  have L' : Loaded E s (shiftS p S') := L.congr fun l j w => by rw [shiftS_two, shiftS_two]; exact s' p (by omega) l j w
  obtain ⟨⟨t, K⟩, C⟩ := text_between h2 H cs off' L' e hpe le_rfl
  refine ⟨⟨t, K.congr fun l j w => by rw [shiftS_two, shiftS_two]; exact (s' e heN l j w).symm⟩, ?_⟩
  rcases C with C | ⟨a, h1, h3, h4, h5, h6, h7⟩
  · left; unfold Closed at C ⊢; simpa only [s' e heN] using C
  · refine Or.inr ⟨a, h1, h3, by rw [← i' a (by omega)]; exact h4, fun i h8 h9 => by rw [← i' i (by omega)]; exact h5 i h8 h9, fun c => by rw [← s' e heN]; exact h6 c, ?_⟩
    intro c; rw [← s' e heN]; exact h7 c

/-! ### from one call to the next -/

/-- Behind position `p` of a conversation the machine waits for a start token: the states hold the machine state `s` with the memories `E`, and no tool call is open. -/
structure Waiting (E : M.Env) (s : M.State) (S : States) (p : ℕ) : Prop where
  loaded : Loaded E s (shiftS p S)
  closed : Closed S p
  anchor : s.anchor < 65536
  count : s.n ≤ 63

/-- a run does not touch the flag of an open tool call -/
theorem model_flag {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (R : Greedily W N ids x S) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
    {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s)
    (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : 3 + (l ++ r.toks).length ≤ N) (c : ℕ) :
    S 1 5 0 (3 + (l ++ r.toks).length) 0 c = S 1 5 0 2 0 c := by
  have F := forced R L go ha (w := l ++ r.toks) (fun tok σ S' T L' G => run_next T L' (G (3 + (l ++ r.toks).length)) ha hn h hop hr (by simp; omega))
    (3 + (l ++ r.toks).length) (by omega) hN le_rfl
  obtain ⟨tok, ids', x', S', N', _, _, old, T, L', _, _, _, _⟩ := endless_net R L go ha (p := 3 + (l ++ r.toks).length) (by omega) hN F.1 ⟨M.fNT, 0⟩ (by decide)
  rw [← (old _ le_rfl).2.2, ← (old 2 (by omega)).2.2, arm_row T _ (by omega)]

theorem shiftS_shiftS {a p : ℕ} (ha : 2 ≤ a) (hp : 2 ≤ p) (S : States) : shiftS a (shiftS p S) = shiftS (a + p - 2) S := by
  funext l j w m; unfold shiftS; congr 1; omega

/-- **From one call to the next.**  In a conversation the machine waits behind position `p` in the state `s0`, and the start token stands at position `p + 1`.  The machine makes any number of steps, whose
records are `l`, and then a last one that ends the run (`r`, with the fault record and the end mark).  The language model generates greedily as long as the run lasts, up to position `e`.  Then any text
follows up to position `q`, in which no tool call has more than 80 tokens and none is open at its end.  Then the machine waits again behind position `q`: with the registers and the memory that the run
has left, at the instruction behind the one that ended it; only the text buffer holds another text. -/
theorem Talk.next_call {txt : ℕ → ℕ} {W : Tail txt} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {S : States} (T : Talk txt N ids x S) {p : ℕ} (h2 : 2 ≤ p) {E : M.Env} {s0 : M.State}
    (w : Waiting E s0 S p) (go : ids (p + 1) = idOf ⟨M.fGO, 0⟩) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step}
    (hr : M.stepM E s = some r) (stop : r.next = none) {e q : ℕ} (he : e = p + 1 + (l ++ r.toks).length)
    (greedy : ∀ n, p + 1 ≤ n → n < e → Picks W (x n 23) (ids (n + 1))) (heq : e ≤ q) (hq : q ≤ N) (text : ∀ n, e < n → n ≤ q → ids n < 248320)
    (calls : ShortCalls ids e q) (shut : Closed S q) : ∃ text : ℕ → Word, Waiting { E with text := text } s.next S q := by
  have R := (T.mono (show e ≤ N by omega)).run_from h2 (by omega) greedy
  have len : 3 + (l ++ r.toks).length ≤ e - (p - 2) := by omega
  have go' : ids (3 + (p - 2)) = idOf ⟨M.fGO, 0⟩ := by rw [show 3 + (p - 2) = p + 1 by omega]; exact go
  obtain ⟨K, b1, b2⟩ := model_loaded_behind R go' w.loaded w.anchor w.count h hop hr len stop
  rw [shiftS_shiftS (by omega) h2, show 3 + (l ++ r.toks).length + p - 2 = e by omega] at K
  have flag := model_flag R go' w.loaded w.anchor w.count h hop hr len
  have off : Closed S e := by
    have e1 : ∀ c, S 1 5 0 e 0 c = S 1 5 0 p 0 c := fun c => by
      have := flag c
      rw [shiftS_two] at this
      unfold shiftS at this
      rwa [show 3 + (l ++ r.toks).length + p - 2 = e by omega] at this
    unfold Closed; simp only [e1]; exact w.closed
  obtain ⟨⟨t, K'⟩, _⟩ := T.text_keeps (by omega) heq hq text calls off K
  exact ⟨t, K', shut, b1, b2⟩

end Chip
