/-
Chip.FloatMain: the published model as it runs, in the machine's arithmetic: a run, and the proof that it is the exact run, number by number, in every column of the stream at every position of
the records, and that the next token is the machine's, for greedy choice and for every sampler that follows the sampler rules.
-/
import Chip.FloatAtt
import Chip.Check.Parts
import Chip.Sampler
import Chip.Sharp

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### a run in the machine's arithmetic -/

/-- What the convolutions remember of the three positions before the start token: for a token there, the exact numbers of its rows; for no token, 0.  They are 16-bit numbers. -/
structure Before3 (txt : ℕ → ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) : Prop where
  before : ∀ n, n < 3 → Silent x n ∨ Early (rowCol txt (ids n)) (x n)
  pre : ∀ n, n < 3 → ¬Silent x n → ids n < 478644
  rows : ∀ n, n < 3 → ∀ l j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c n l j r = rdot (x n l) r.es ∧ Short (c n l j r)

/-- **A run of the published model in the machine's arithmetic** up to position `N`, which is at most that of the run's last token of the machine.  `ids n`: the number of the token at position `n`; `x n l`: the machine columns of the stream before part
`l`; `c`: what the convolutions keep; `T l j w n`: the state of value head `w` of key head `j` of attention part `l` after position `n`.  Behind the eleven layers stand the 32
original layers, the last norm and the head (`W`), which give the scores of all rows of the vocabulary; the next token is one that the sampler can take from these scores, at any temperature
up to 60, or one with the greatest score. -/
structure Runs (A : Arith) {txt : ℕ → ℕ} (W : TailQ txt) (Sm : Sampler) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States) : Prop where
  at' : ∀ n, 3 ≤ n → n ≤ N → FAt A (rowCol txt (ids n)) x c T n
  next : ∀ n, 3 ≤ n → n < N → ∃ sc, ScoresF A W (withText (x n 23)) sc ∧ CanTake Sm 478656 60 sc (ids (n + 1))

/-! ### one position -/

/-- the rows of query, key and value gave exact, short numbers -/
def RowsOk (x : ℕ → ℕ → Col) (c : Cache) (n l : ℕ) : Prop :=
  ∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c n l j r = rdot (x n l) r.es ∧ Short (c n l j r)

/-- **An attention part in the machine's arithmetic gives the exact stream** (proven in Chip.FloatAtt, see `att_ok`), as a statement with the relation `K` between exact and rounded states -/
def AttExact (A : Arith) (K : ℕ → ℕ → ℕ → St → St → Prop) : Prop :=
  ∀ (tok : ℕ → Tok) (row : ℕ → Col) (x : ℕ → ℕ → Col) (S : States), Net row x S → (∀ n, 3 ≤ n → RowBase (row n)) →
    (∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) → Trace tok (sigN x) S →
    ∀ n, 3 ≤ n → (∀ m, 3 ≤ m → m ≤ n → Site (sigN x m)) → (tok n).fam ≠ M.fBD → ∀ l, l < 22 → l % 2 = 1 →
    ∀ (x' y' : Col) (c : Cache) (F F' : ℕ → ℕ → St), (∀ s, s < 1408 → x' s = x n l s) → (∀ k, 1 ≤ k → k < 4 → RowsOk x c (n - k) l) →
      (∀ j w, K l j w (S l j w (n - 1)) (F j w)) → AttRun A (hd l) x' y' (fun k => c (n - k) l) F F' →
      (∀ s, s < 1408 → y' s = x n (l + 1) s) ∧ RowsOk x c n l ∧ ∀ j w, K l j w (S l j w n) (F' j w)

theorem att_ok (A : Arith) : AttExact A Kept := fun _ _ _ _ N h1 h2 T _ hn hS h11 _ hl e _ _ _ _ _ hx hc hK R =>
  att_exact data_ok N h1 h2 T hn hS h11 hl e hx (fun k a b j h hj => hc k a b j h hj) hK R

/-- the ranges behind the last part, when it spells a token -/
theorem spells_range {y : Col} {t : Tok} (h : Spells y t) (s : ℕ) : In (y s) (rgOut s) ∧ Short (y s) := by
  unfold rgOut
  by_cases h1 : 194 ≤ s ∧ s < 215
  · rw [ite_eq_left h1]
    have e := h.code (s - 194) (by omega)
    rw [show 194 + (s - 194) = s by omega] at e
    have key : ∃ z : ℤ, |z| ≤ 1 ∧ y s = z / 2 ^ 20 := by
      by_cases hb : codeBit t.fam t.pay (s - 194) = true
      · exact ⟨1, by norm_num, by rw [e, B_true hb]; norm_num⟩
      · exact ⟨-1, by norm_num, by rw [e, B_false hb]; norm_num⟩
    obtain ⟨z, h2, h3⟩ := key
    have := abs_le.mp h2
    exact ⟨⟨z, h3, this.1, this.2⟩, ⟨z, -20, by omega, by norm_num, by norm_num, by rw [h3, zpow_neg]; norm_num; ring⟩⟩
  · rw [ite_eq_right h1]
    by_cases h2 : s = 216
    · subst h2
      rw [ite_eq_left rfl, h.own]
      exact ⟨⟨1, by norm_num, le_rfl, le_rfl⟩, by simpa using short_int (z := 1) (by norm_num)⟩
    · rw [ite_eq_right h2, h.rest s h1 h2]
      exact ⟨⟨0, by norm_num, le_rfl, le_rfl⟩, short_zero⟩

/-! ### a feed-forward part, whatever the token is -/

theorem termsOf_congr {nx nx' : Col} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, nx' e.1 = nx e.1) : termsOf nx' es = termsOf nx es := List.map_congr_left fun e he => by rw [h e he]
theorem prods_congr {A : Arith} {nx nx' : Col} : ∀ {units : List Raw} {ps : List ℚ}, (∀ r ∈ units, ∀ e ∈ r.gate ++ r.up, nx' e.1 = nx e.1) → Prods A nx units ps → Prods A nx' units ps
  | [], [], _, _ => trivial
  | r :: rs, p :: ps, h, ⟨⟨g, u, h1, h2, h3⟩, h4⟩ => by
    have hr := h r List.mem_cons_self
    refine ⟨⟨g, u, ?_, ?_, h3⟩, prods_congr (fun q hq => h q (List.mem_cons_of_mem _ hq)) h4⟩
    · rwa [termsOf_congr fun e he => hr e (List.mem_append_left _ he)]
    · rwa [termsOf_congr fun e he => hr e (List.mem_append_right _ he)]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem rdot_congr {x x' : Col} {es : List (ℕ × ℕ)} (h : ∀ e ∈ es, x' e.1 = x e.1) : rdot x' es = rdot x es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨s, b⟩ := e
    show val16 b * (x' s / 2 ^ 37) + rdot x' es = val16 b * (x s / 2 ^ 37) + rdot x es
    rw [ih fun e he => h e (List.mem_cons_of_mem _ he), h (s, b) List.mem_cons_self]
theorem rawMlp_congr {x x' : Col} {units : List Raw} (h : ∀ r ∈ units, ∀ e ∈ r.gate ++ r.up, x' e.1 = x e.1) (s : ℕ) : rawMlp units x' s = rawMlp units x s := by
  induction units with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r List.mem_cons_self
    have e : rawU x' r = rawU x r := by
      unfold rawU
      rw [rdot_congr fun e he => hr e (List.mem_append_left _ he), rdot_congr fun e he => hr e (List.mem_append_right _ he)]
    unfold rawMlp; rw [e, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]

section
variable {tok : ℕ → Tok} {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N' : Net row x S) (base : ∀ n, 3 ≤ n → RowBase (row n))
include N' base

/-- **A feed-forward part before the last one, at any position where the values are ready.** -/
theorem ff_at {n : ℕ} (hn : 3 ≤ n) (Q : Ready (plainTau (sigN x n))) (tau : TauOk (sigN x n 155)) {l : ℕ} (h1 : 1 ≤ l) (h2 : l < 22) (e : l % 2 = 0) {A : Arith} {x' y' : Col}
    (hx : ∀ s, s < 1408 → x' s = x n l s) (R : FFRun A (ff l) x' y') : ∀ s, s < 1408 → y' s = x n (l + 1) s := by
  have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
  have z' : plainTau (sigN x n) 4095 = 0 := by unfold plainTau; rw [ite_eq_right (by norm_num)]; exact z
  have H : ∀ k, 1 ≤ k → k ≤ 22 → Holds (T0.own k) (x n k) (sigN x n) := fun k k1 k2 => by rw [sigN_at N' base hn]; exact tok_holds data_ok (net_early N' hn) (base n hn) k k1 k2
  have col := fun k (k1 : 1 ≤ k) (k2 : k ≤ 22) s (hs : s < 1408) => columns_at data_ok k1 k2 (H k k1 k2) z Q tau hs
  have next := (N'.at' n hn).ff l h1 (by omega) e
  have Hh : ∀ k, 1 ≤ k → k ≤ 22 → Holds (T0.own k) (hideCol (x n k)) (plainTau (sigN x n)) := fun k k1 k2 => (H k k1 k2).hide k1 k2
  have off : ∀ (y : Col) s, s ≠ 217 → hideCol y s = y s := fun y s h => by unfold hideCol; exact ite_eq_right h
  obtain ⟨nx, ps, d, r1, r2, r3, r4⟩ := R.congr hx
  have hnx := stream_norm_of (H l h1 (by omega)).cst (fun s a b => (col l h1 (by omega) s b).2.1 a) (fun _ _ => rfl) r1
  -- no unit reads the marker, so the part does the same with -1 in its column
  have check : partB (rgP l) (rgN l) (upC l) (stepOf l) (jsOf l) (bitsOf l) (rareBits l) (rareOf l) (dropOf l) (dropAt l) (ff l) = true := parts_ok l h1 (by omega) e
  have reads := partB_reads check
  have same : ∀ r ∈ ff l, ∀ p ∈ r.gate ++ r.up, hideCol (x n l) p.1 = x n l p.1 := fun r hr p hp => off _ _ (reads r hr p hp).2
  have mlp : ∀ s, rawMlp (ff l) (hideCol (x n l)) s = rawMlp (ff l) (x n l) s := rawMlp_congr same
  have rows := part_rows (A := A) check (fun s hs => column_rangeP data_ok h1 (by omega) (Hh l h1 (by omega)) z' Q.range (fun h => by omega) hs) ((Hh l h1 (by omega)).cst 0 (by norm_num)) (fun s hs => stepOf_inside l hs)
    (nx := fun s => hideCol (x n l) s / 2 ^ 37) (fun _ _ => rfl) (fun es => upC_sound Q z' (by omega) (Hh l h1 (by omega)) es)
    (prods_congr (fun r hr p hp => by show hideCol (x n l) p.1 / 2 ^ 37 = nx p.1; rw [same r hr p hp, hnx _ (reads r hr p hp).1]) r2) r3
  intro s hs
  obtain ⟨p1, p2, p3⟩ := rows s hs
  rw [mlp] at p1 p2
  have new : s ≠ 217 → ((rgN l s).k ≤ 100 → In (x n l s + rawMlp (ff l) (x n l) s) (rgN l s)) := fun h hk => by
    rw [← next s]
    have r := (col (l + 1) (by omega) (by omega) s hs).2.2 h
    unfold rgN at hk ⊢; rw [ite_eq_right (by omega)] at hk ⊢
    refine r.1 ?_
    unfold rgC at hk ⊢
    by_cases h62 : s < 62
    · rw [ite_eq_left h62]; exact Nat.zero_le _
    · rw [ite_eq_right h62] at hk ⊢; exact rgV_places _ hk
  rw [next s]
  by_cases hD : s ∈ dropOf l
  · have h : s ≠ 217 := by
      rintro rfl
      unfold dropOf at hD
      split at hD <;> simp at hD
    rw [off _ _ h] at p2
    exact p2 hD (new h) _ (r4 s hs)
  -- the change is short
  have shd : Short (rawMlp (ff l) (x n l) s) := by
    by_cases h : s = 217
    · -- the marker stays
      subst h
      have a := next 217
      rw [(H (l + 1) (by omega) (by omega)).col 217 (by norm_num), (H l h1 (by omega)).col 217 (by norm_num), (own_tau (by omega) (by omega) (s := 217) (by norm_num)).mpr rfl, (own_tau h1 (by omega) (s := 217) (by norm_num)).mpr rfl] at a
      have : rawMlp (ff l) (x n l) 217 = 0 := by linarith
      rw [this]; exact short_zero
    · by_cases hw : ∃ r ∈ ff l, r.out = s
      · have := colB_sound (p3 hw hD) (column_rangeP data_ok h1 (by omega) (Hh l h1 (by omega)) z' Q.range (fun h => by omega) hs) (y := x n l s + rawMlp (ff l) (x n l) s) (new h)
        rwa [off _ _ h, add_sub_cancel_left] at this
      · rw [(down_zero (units := ff l) (s := s) (fun r hr he => hw ⟨r, hr, he⟩) [] (x n l)).2]; exact short_zero
  have q := r4 s hs
  rw [p1 hD shd] at q
  exact q.pair (col l h1 (by omega) s hs).1 shd (by rw [← next s]; exact (col (l + 1) (by omega) (by omega) s hs).1)

/-- a feed-forward part at a position of a run -/
theorem ff_position {n : ℕ} (hn : 3 ≤ n) (hS : Site (sigN x n)) {l : ℕ} (h1 : 1 ≤ l) (h2 : l < 23) (e : l % 2 = 0) (hsp : l = 22 → ∃ t, Spells (x n 23) t) {A : Arith} {x' y' : Col}
    (hx : ∀ s, s < 1408 → x' s = x n l s) (R : FFRun A (ff l) x' y') : ∀ s, s < 1408 → y' s = x n (l + 1) s := by
  have E := net_early N' hn
  have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
  have H : ∀ k, 1 ≤ k → k ≤ 22 → Holds (T0.own k) (x n k) (sigN x n) := fun k k1 k2 => by rw [sigN_at N' base hn]; exact tok_holds data_ok E (base n hn) k k1 k2
  refine ff_exact data_ok h1 (by omega) (H l h1 (by omega)) z (site_range hS) (fun _ => by have := hS.1.text0; unfold isText at this; rw [ev_dim] at this; rw [this]; simp [B]) (fun es => upC_sound hS.ready z (by omega) (H l h1 (by omega)) es) (parts_ok l h1 h2 e) ((N'.at' n hn).ff l h1 h2 e)
    (fun s hs => ?_) hx R
  by_cases hl : l = 22
  · obtain ⟨t, ht⟩ := hsp hl
    subst hl
    have := spells_range ht s
    unfold rgN; rw [ite_eq_left rfl]
    exact ⟨fun _ => this.1, this.2⟩
  · unfold rgN; rw [ite_eq_right hl]
    have r := column_range data_ok (l := l + 1) (by omega) (by omega) (H (l + 1) (by omega) (by omega)) z (site_range hS) hs
    refine ⟨fun hk => r.1 ?_, column_short data_ok (by omega) (by omega) (H (l + 1) (by omega) (by omega)) z (site_range hS) hs⟩
    unfold rgC at hk ⊢
    by_cases h62 : s < 62
    · rw [ite_eq_left h62]; exact Nat.zero_le _
    · rw [ite_eq_right h62] at hk ⊢; exact rgV_places _ hk

/-- what holds at a position: the rounded stream is the exact one before and behind every part, the rows are exact, and the states are related -/
structure Good (K : ℕ → ℕ → ℕ → St → St → Prop) (x' : ℕ → ℕ → Col) (c : Cache) (F : States) (x : ℕ → ℕ → Col) (S : States) (n : ℕ) : Prop where
  stream : ∀ l, 1 ≤ l → l ≤ 23 → ∀ s, s < 1408 → x' n l s = x n l s
  rows : ∀ l, l < 22 → l % 2 = 1 → RowsOk x c n l
  states : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, K l j w (S l j w n) (F l j w n)

variable (before : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) (T : Trace tok (sigN x) S)
include before T

/-- one position of the rounded run, when the positions before are good -/
theorem good_position {A : Arith} {K : ℕ → ℕ → ℕ → St → St → Prop} (HA : AttExact A K) {n : ℕ} (hn : 3 ≤ n) (hS : ∀ m, 3 ≤ m → m ≤ n → Site (sigN x m)) (h11 : (tok n).fam ≠ M.fBD)
    (hsp : ∃ t, Spells (x n 23) t) {x' : ℕ → ℕ → Col} {c : Cache} {F : States} (R : FAt A (row n) x' c F n) (hrows : ∀ m, m < n → ∀ l, l < 22 → l % 2 = 1 → RowsOk x c m l)
    (hst : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, K l j w (S l j w (n - 1)) (F l j w (n - 1))) : Good K x' c F x S n := by
  have att : ∀ l, l < 22 → l % 2 = 1 → (∀ s, s < 1408 → x' n l s = x n l s) →
      (∀ s, s < 1408 → x' n (l + 1) s = x n (l + 1) s) ∧ RowsOk x c n l ∧ ∀ j w, K l j w (S l j w n) (F l j w n) := fun l h1 h2 hx =>
    HA tok row x S N' base before T n hn hS h11 l h1 h2 (x' n l) (x' n (l + 1)) c (fun j w => F l j w (n - 1)) (fun j w => F l j w n) hx (fun k k1 _ => hrows (n - k) (by omega) l h1 h2)
      (hst l h1 h2) (R.att l (by omega) h2)
  have key : ∀ l, 1 ≤ l → l ≤ 23 → ∀ s, s < 1408 → x' n l s = x n l s := by
    intro l h1
    induction l, h1 using Nat.le_induction with
    | base => intro _ s hs; rw [R.emb s hs, (N'.at' n hn).emb]
    | succ l h1 ih =>
      intro h2
      have hx := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one l with e | e
      · exact ff_position N' base hn (hS n hn le_rfl) h1 (by omega) e (fun _ => hsp) hx (R.ff l h1 (by omega) e)
      · exact (att l (by omega) e hx).1
  exact ⟨key, fun l h1 h2 => (att l h1 h2 (key l (by omega) (by omega))).2.1, fun l h1 h2 => (att l h1 h2 (key l (by omega) (by omega))).2.2⟩

end

/-! ### the whole run -/

/-- What every endless run in exact arithmetic from the loaded states does: it says the tokens `w`, and at every position before the last of them it is at a place of a record. -/
def MustSay (E : M.Env) (s0 : M.State) (w : List Tok) : Prop :=
  ∀ (tok : ℕ → Tok) (σ : Vals) (S : States), Trace tok σ S → Loaded E s0 S → (∀ M, Greedy tok σ M) →
    (∀ i t, w[i]? = some t → tok (4 + i) = t) ∧ ∀ n, 3 ≤ n → n < 3 + w.length → Site (σ n) ∧ (tok n).fam ≠ M.fBD

/-- the records of any number of steps … -/
theorem mustSay_run {E : M.Env} {s0 : M.State} (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) : MustSay E s0 l :=
  fun _ _ _ T L G => ⟨(run_right T L (G (3 + l.length)) ha hn h le_rfl).1, fun n h1 h2 =>
    ⟨site_of_run T L (G (3 + l.length)) L.cap ha hn h le_rfl n h1 h2, (inside_run T L (G (3 + l.length)) ha hn h le_rfl n h1 h2).fam11⟩⟩

/-- … and the record of the next one, also when this step ends the run -/
theorem mustSay_next {E : M.Env} {s0 : M.State} (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps)
    {r : M.Step} (hr : M.stepM E s = some r) : MustSay E s0 (l ++ r.toks) := by
  intro tok σ S T L G
  have hl : 3 + l.length + r.toks.length ≤ 3 + (l ++ r.toks).length := by rw [List.length_append]; omega
  refine ⟨run_next T L (G (3 + (l ++ r.toks).length)) ha hn h hop hr hl, fun n h1 h2 => ⟨site_of_next T L (G (3 + (l ++ r.toks).length)) L.cap ha hn h hop hr le_rfl n h1 h2, ?_⟩⟩
  by_cases hlt : n < 3 + l.length
  · exact (inside_run T L (G (3 + l.length)) ha hn h le_rfl n h1 hlt).fam11
  · rw [List.length_append] at h2
    obtain ⟨d, rfl⟩ : ∃ d, n = 3 + l.length + d := ⟨n - (3 + l.length), by omega⟩
    exact ((run_right T L (G (3 + (l ++ r.toks).length)) ha hn h (by rw [List.length_append]; omega)).2.inside T L (G (3 + (l ++ r.toks).length)) hop hr hl d (by omega)).fam11

/-- behind the eleventh layer the columns spell the token that is told -/
theorem position_spells {txt : ℕ → ℕ} {t₀ : Tok} (h₀ : Known t₀) {y : ℕ → Col} (E : Early (rowCol txt (idOf t₀)) y) {o : Prop} [Decidable o] (ho : sig T0 y 1 ownerId = B o) {t : Tok}
    (T : Tells (sig T0 y 1) t) : Spells (y 23) t := by
  have lt := tokId_lt h₀
  have base := rowBase_vrow txt (r := idOf t₀) (by unfold idOf; omega)
  have H := tok_holds data_ok E base 22 (by norm_num) le_rfl
  have H1 := tok_holds data_ok E base 1 le_rfl (by norm_num)
  have val : ∀ v, 0 < v → v < 286 → sig T0 y 1 v = feat t₀ v := by
    intro v h0 h1
    obtain ⟨a, b⟩ := slot_tok v h0 h1
    have := H1.col (T0.slot v) b
    rw [a, E.emb] at this
    unfold idOf at this
    rw [row_tok txt h₀ h0 h1] at this
    exact this.symm
  refine spells_of H (by simp [sig]) (E.ff 22 (by norm_num) (by norm_num) (by norm_num)) ?_ ?_ ?_ ho T
  · unfold isText; rw [ev_dim, val 153 (by norm_num) (by norm_num)]; simp [feat]
  · unfold muF; rw [ev_dim, val 154 (by norm_num) (by norm_num)]; simp [feat]
  · show sig T0 y 1 155 = -1; rw [val 155 (by norm_num) (by norm_num)]; simp [feat]

theorem Good.congr {K : ℕ → ℕ → ℕ → St → St → Prop} {x' : ℕ → ℕ → Col} {c : Cache} {F : States} {x y : ℕ → ℕ → Col} {S S' : States} {n : ℕ} (h : Good K x' c F x S n)
    (hx : y n = x n) (hS : ∀ l j w, S' l j w n = S l j w n) : Good K x' c F y S' n :=
  ⟨fun l h1 h2 s hs => by rw [hx]; exact h.stream l h1 h2 s hs, fun l h1 h2 => by unfold RowsOk; rw [hx]; exact h.rows l h1 h2, fun l h1 h2 j w => by rw [hS]; exact h.states l h1 h2 j w⟩

/-- **The rounded run is the exact run.**  Let the published model run in the machine's arithmetic, with any sampler that follows the rules, at any temperature up to 60, from states `F` that stand in
the relation `K` to loaded states `S0`.  If every endless exact run from these states says the tokens `w`, then this run says them too, as far as it goes, and at every position before the last of them every number of the stream, of
the rows and of the states is the exact one (the states as the relation `K` says); and behind the eleventh layer the columns spell a token. -/
theorem float_says {A : Arith} {txt : ℕ → ℕ} {W : TailQ txt} {Sm : Sampler} (hSm : SamplerRules Sm 478656 60) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States}
    (R : Runs A W Sm N ids x c F) {xe : ℕ → ℕ → Col} (B3 : Before3 txt ids xe c) {K : ℕ → ℕ → ℕ → St → St → Prop} (HA : AttExact A K) {E : M.Env} {s0 : M.State} {S0 : States}
    (L : Loaded E s0 S0) (hK : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, K l j w (S0 l j w 2) (F l j w 2)) (go : ids 3 = idOf ⟨M.fGO, 0⟩) (ha : s0.anchor < 65536) {w : List Tok} (hw : MustSay E s0 w)
    {q : ℕ} (hq : 3 ≤ q) (hqN : q ≤ N) (hqw : q ≤ 3 + w.length) :
    (∀ i t, w[i]? = some t → 4 + i ≤ q → ids (4 + i) = idOf t) ∧ ∃ (W' : Tail txt) (X : ℕ → ℕ → Col) (S : States), Greedily W' q ids X S ∧ Loaded E s0 S ∧
      ∀ n, 3 ≤ n → n < q → Good K x c F X S n ∧ ∃ t, Spells (withText (x n 23)) t := by
  obtain ⟨W', _⟩ := tail_exists txt
  -- the exact run with the same tokens
  obtain ⟨ids', X, S, Net1, old, new⟩ := run_on (rowCol txt) (fun n _ => ids n) le_rfl (N := 2) (ids := ids) (x := xe) (S := S0) ⟨B3.before, fun n h1 h2 => absurd h2 (by omega)⟩
  have eid : ∀ n, ids' n = ids n := by
    intro n
    by_cases h : n ≤ 2
    · exact (old n h).1
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact new m (by omega)
  have Net' : Net (fun n => rowCol txt (ids n)) X S := by
    have : (fun n => rowCol txt (ids' n)) = fun n => rowCol txt (ids n) := funext fun n => by rw [eid]
    rwa [this] at Net1
  have xo : ∀ n, n < 3 → X n = xe n := fun n h => (old n (by omega)).2.1
  have so : ∀ l j w, S l j w 2 = S0 l j w 2 := (old 2 le_rfl).2.2
  have L' : Loaded E s0 S := L.congr so
  have hw1 : ∀ (tok : ℕ → Tok) (σ : Vals) (S' : States), Trace tok σ S' → Loaded E s0 S' → (∀ M, Greedy tok σ M) → ∀ i t, w[i]? = some t → tok (4 + i) = t :=
    fun tok σ S' T L G => (hw tok σ S' T L G).1
  have claim : ∀ p, 3 ≤ p → p ≤ q → Greedily W' p ids X S ∧ ∀ n, 3 ≤ n → n < p → Good K x c F X S n ∧ ∃ t, Spells (withText (x n 23)) t := by
    intro p h3
    induction p, h3 using Nat.le_induction with
    | base =>
      intro _
      exact ⟨⟨⟨Net'.before, fun n h1 _ => Net'.at' n h1⟩, fun n hn hs => B3.pre n hn (by unfold Silent at hs ⊢; rwa [xo n hn] at hs), fun n h1 h2 => absurd h2 (by omega)⟩, fun n h1 h2 => absurd h2 (by omega)⟩
    | succ p h3 ih =>
      intro hp
      obtain ⟨Gp, good⟩ := ih (by omega)
      have hi : p - 3 < w.length := by omega
      obtain ⟨t, hget⟩ : ∃ t, w[p - 3]? = some t := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨d, hd, hne⟩ : ∃ d : Tok, Known d ∧ d ≠ t := by
        by_cases h : t = ⟨M.fNT, 0⟩
        · exact ⟨⟨M.fHALT, 0⟩, by decide, by rw [h]; decide⟩
        · exact ⟨⟨M.fNT, 0⟩, by decide, fun h' => h h'.symm⟩
      have F1 := forced Gp L' go ha hw1 p h3 le_rfl (by omega)
      obtain ⟨tok, ids2, x2, S2, N2, base2, bef2, old2, T2, L2, G2, tk2, ⟨b, hb⟩, told⟩ := endless_net Gp L' go ha h3 le_rfl F1.1 d hd
      obtain ⟨sy, st⟩ := hw tok (sigN x2) S2 T2 L2 G2
      have e := sy (p - 3) t hget
      rw [show 4 + (p - 3) = p + 1 by omega] at e
      rw [e] at told
      obtain ⟨k, tl⟩ := told.resolve_right (fun h => hne h.symm)
      have E2 : Early (rowCol txt (idOf (tok p))) (x2 p) := by
        have := net_early N2 h3
        rwa [(tk2 p h3).2] at this
      rw [sigN_at N2 base2 h3] at tl hb
      have sp : Spells (x2 p 23) t := position_spells (tk2 p h3).1 E2 hb tl
      have ep : x2 p = X p := (old2 p le_rfl).2.1
      -- this position
      have FA : FAt A (rowCol txt (ids2 p)) x c F p := by rw [(old2 p le_rfl).1]; exact R.at' p h3 (by omega)
      have g2 : Good K x c F x2 S2 p := by
        refine good_position N2 base2 bef2 T2 HA h3 (fun m m1 m2 => (st m m1 (by omega)).1) (st p h3 (by omega)).2 ⟨t, sp⟩ FA (fun m hm l h1 h2 => ?_) (fun l h1 h2 j v => ?_)
        · have em : x2 m = X m := (old2 m (by omega)).2.1
          unfold RowsOk; rw [em]
          by_cases hm3 : m < 3
          · rw [xo m hm3]; exact B3.rows m hm3 l
          · exact (good m (by omega) hm).1.rows l h1 h2
        · rw [(old2 (p - 1) (by omega)).2.2]
          by_cases hp3 : p = 3
          · subst hp3; show K l j v (S l j v 2) (F l j v 2); rw [so]; exact hK l h1 h2 j v
          · exact (good (p - 1) (by omega) (by omega)).1.states l h1 h2 j v
      have g : Good K x c F X S p := g2.congr ep.symm fun l j v => ((old2 p le_rfl).2.2 l j v).symm
      -- the next token
      obtain ⟨sc, hsc, hct⟩ := R.next p h3 (by omega)
      rw [ep] at sp tl hb E2
      have sp' : Spells (withText (x p 23)) t := by
        have col : ∀ s, s < 1408 → withText (x p 23) s = X p 23 s := fun s hs => by unfold withText; rw [ite_eq_left hs]; exact g.stream 23 (by norm_num) le_rfl s hs
        refine ⟨fun i hi => by rw [col _ (by omega)]; exact sp.code i hi, by rw [col _ (by norm_num)]; exact sp.own, fun s h1 h2 => ?_⟩
        by_cases hs : s < 1408
        · rw [col s hs]; exact sp.rest s h1 h2
        · unfold withText; exact ite_eq_right hs
      have nx : ids (p + 1) = idOf t := (token_forced A W k sp' hSm hsc).2 _ hct
      have pk : Picks W' (X p 23) (ids (p + 1)) := by rw [nx]; exact (next_of_tells W' (tk2 p h3).1 E2 hb tl k).picks
      refine ⟨⟨⟨Net'.before, fun n h1 _ => Net'.at' n h1⟩, Gp.pre, fun n h1 h2 => ?_⟩, fun n h1 h2 => ?_⟩
      · by_cases h : n < p
        · exact Gp.next n h1 h
        · obtain rfl : n = p := by omega
          exact pk
      · by_cases h : n < p
        · exact good n h1 h
        · obtain rfl : n = p := by omega
          exact ⟨g, t, sp'⟩
  obtain ⟨G, good⟩ := claim q hq le_rfl
  exact ⟨fun i t ht hi => (forced G L' go ha hw1 q hq le_rfl hqw).2 i t ht hi, W', X, S, G, L', good⟩

end Chip
