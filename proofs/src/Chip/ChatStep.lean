/-
Chip.ChatStep: one position of a chat with rounding, whatever its token is: a token of a record, a token of the text, the token that prints a character, or the end mark of a run.
-/
import Chip.ChatFloat
import Chip.ChatBack
import Chip.ChatReady

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- what stands at a position of a chat is what the attention parts need -/
theorem HeadsSharp.at {σ : Vals} {S : States} {n : ℕ} (H : HeadsSharp σ S n) (l : ℕ) : HeadsAt σ S n l where
  crisp := H.crisp l
  pieces := H.pieces
  counter j g hc hg := by
    obtain ⟨reset, stp, dest, e, h, r⟩ := H.counter l j g hc hg
    exact ⟨reset, stp, dest, e, h.reset01, h.step01, h.apart0, r, h.size⟩
  pairs := H.pairs l
  clear := H.clear.imp id fun h g hg v hv => h l g hg v hv

theorem plainTau_same {σ : Val} (h : σ 155 = -1) : plainTau σ = σ := by
  funext v; unfold plainTau; split_ifs with e
  · subst e; exact h.symm
  · rfl

section
variable {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N' : Net row x S) (base : ∀ n, 3 ≤ n → RowBase (row n))
include N' base

/-- **The last part at a token of the machine**, also where the machine rests. -/
theorem last_machine {n : ℕ} (hn : 3 ≤ n) (Q : Ready (sigN x n)) (t0 : sigN x n 153 = 0) {t : Tok} (ht : Spells (x n 23) t) {A : Arith} {x' y' : Col} (hx : ∀ s, s < 1408 → x' s = x n 22 s) (R : FFRun A (ff 22) x' y') :
    ∀ s, s < 1408 → y' s = x n 23 s := by
  have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
  have H : Holds (T0.own 22) (x n 22) (sigN x n) := by rw [sigN_at N' base hn]; exact tok_holds data_ok (net_early N' hn) (base n hn) 22 (by norm_num) le_rfl
  refine ff_exact data_ok (by norm_num) le_rfl H z Q.range (fun _ => t0) (fun es => upC_sound Q z (by norm_num) H es) (parts_ok 22 (by norm_num) (by norm_num) (by norm_num)) ((N'.at' n hn).ff 22 (by norm_num) (by norm_num) (by norm_num))
    (fun s hs => ?_) hx R
  have := spells_range ht s
  unfold rgN; rw [ite_eq_left rfl]
  exact ⟨fun _ => this.1, this.2⟩

end

/-! ### what the convolutions remember of the prompt -/

/-- a part uses the numbers of the last four positions only -/
theorem AttRun.recent {A : Arith} {hs : List (List RRow)} {x y : Col} {c c' : ℕ → ℕ → RRow → ℚ} {T T' : ℕ → ℕ → St} (e : ∀ k, k < 4 → c' k = c k) (R : AttRun A hs x y c T T') : AttRun A hs x y c' T T' := by
  obtain ⟨nx, f, d, hnorm, hheads, rest⟩ := R
  refine ⟨nx, f, d, hnorm, fun j h hj => ?_, rest⟩
  obtain ⟨now, Q, K, hQ, hK, run⟩ := hheads j h hj
  have ch : ∀ {r v}, Chan A (fun k => c k j) r v → Chan A (fun k => c' k j) r v := fun {r v} ⟨w, hw, e'⟩ => ⟨w, by
    beta_reduce at hw ⊢; rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]; exact hw, e'⟩
  have same : ∀ {rows : List RRow} {i : ℕ} {v : ℚ}, AtRow rows i (Chan A fun k => c k j) v → AtRow rows i (Chan A fun k => c' k j) v := by
    intro rows i v h
    unfold AtRow at h ⊢
    cases f : rows.find? fun r => Nat.beq r.i i with
    | none => rw [f] at h; exact h
    | some r => rw [f] at h; exact ch h
  refine ⟨fun t ht r hr => by rw [e 0 (by norm_num)]; exact now t ht r hr, Q, K, fun i hi => same (hQ i hi), fun i hi => same (hK i hi), fun w hw hne => ?_⟩
  obtain ⟨V, z, o, y, a, b, hV, rest⟩ := run w hw hne
  exact ⟨V, z, o, y, a, b, fun i hi => same (hV i hi), rest⟩

section
variable {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N' : Net row x S) (base : ∀ n, 3 ≤ n → RowBase (row n)) (before : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {n : ℕ} (hn : 3 ≤ n)
include N' base before hn

/-- **Where no value is written and nothing is stored, an attention part does the same whatever the convolutions remember**: the numbers `c` of the three positions before may be replaced by any exact ones. -/
theorem AttRun.swap {l : ℕ} (h2 : l < 22) (e : l % 2 = 1) (G : HeadsAt (sigN x) S n l) (Q : Ready (plainTau (sigN x n))) (tau : TauOk (sigN x n 155)) (B : ∀ g ∈ headsOf l, (∀ v ∈ g.vh, ev (sigN x n) v.b ≤ -128) ∨ nowH g = true)
    {A : Arith} {x' y' : Col} {c c' : ℕ → ℕ → RRow → ℚ} {F F' : ℕ → ℕ → St} (hx : ∀ s, s < 1408 → x' s = x n l s) (h0 : ∀ j, c' 0 j = c 0 j)
    (hc : ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c' k j r = rdot (x (n - k) l) r.es ∧ Short (c' k j r)) (R : AttRun A (hd l) x' y' c F F') : AttRun A (hd l) x' y' c' F F' := by
  obtain ⟨nx, f, d, hnorm, hheads, hrows, hy⟩ := R
  refine ⟨nx, f, d, hnorm, fun j h hj => ?_, hrows, hy⟩
  obtain ⟨pA, _⟩ := parts_checked h2 e
  have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
  have Hl : Holds (T0.own l) (x n l) (sigN x n) := by rw [sigN_at N' base hn]; exact tok_holds data_ok (net_early N' hn) (base n hn) l (by omega) (by omega)
  have hX := fun s (hs : s < 1408) => columns_at data_ok (by omega) (by omega) Hl z Q tau hs
  have hnx := stream_norm_of Hl.cst (fun s hs hs' => (hX s hs').2.1 hs) hx hnorm
  have H : ∀ k, k < 4 → Agree (T0.own l) ((fun m => x m l) (n - k)) (sigN x (n - k)) := fun k _ => net_agree data_ok N' base before (n - k) l (by omega) (by omega)
  obtain ⟨g, hg, hr⟩ := forall₂_at (data_ok.heads l h2 e) hj
  have hs := heads_small data_ok h2 e g (get_mem hg)
  have R := hheads j h hj
  have ok : HeadOk A (fun m => x m l) n nx (fun k => c' k j) h :=
    headOk_of pA (get_mem hj) hnx (fun s hs => (hX s hs).2.2) (by rw [h0]; exact R.now) (fun k k1 k4 t ht r hr' => hc k k1 k4 j h hj t ht r hr')
      (named_decay (y := fun m => x m l) H hs hr (G.crisp g (get_mem hg)).2) (named_taps (y := fun m => x m l) H hs hr G.pieces (tapsN_all l g (get_mem hg)))
  obtain ⟨t0, t1, t2⟩ := stored_taps hs hr
  refine R.swap (h0 j) (fun r hr' => by obtain ⟨ch, hch, e'⟩ := t0 r hr'; exact nowR_of (query_now l g (get_mem hg) ch hch) e') ?_
  rcases B g (get_mem hg) with sh | nw
  · left
    intro w hw hne b hb
    obtain ⟨v, hv⟩ := named_live hs hr hw hne
    have eb := at_lin (fun r hr' v hv' => ok.lin (8 + w) (by omega) r hr' v hv') hb
    rw [eb, (named_vh (y := fun m => x m l) H hs hr hv hw).2.2]; exact sh v (get_mem hv)
  · right
    unfold nowH at nw
    simp only [Bool.and_eq_true, List.all_eq_true] at nw
    exact ⟨fun r hr' => by obtain ⟨ch, hch, e'⟩ := t1 r hr'; exact nowR_of (nw.1 ch hch) e', fun w hw r hr' => by obtain ⟨v, hv, ch, hch, e'⟩ := t2 w hw r hr'; exact nowR_of (nw.2 v hv ch hch) e'⟩

/-- **One position of the rounded run, whatever its token is.**  Of the positions 0 to 2 nothing is known.  The count of caught tokens may be empty in the exact state and small in the machine's. -/
theorem good_from {A : Arith} (silent : ∀ m, m < 3 → Silent x m) (Q : Ready (plainTau (sigN x n))) (tau : TauOk (sigN x n 155)) (G : ∀ l, l < 22 → l % 2 = 1 → HeadsAt (sigN x) S n l)
    (C4 : Halves (sigN x n) isTCO (dim capwId) 440) (V : sigN x n 440 = vhOut (sigN x) n [pick 0 (neg isTCO), pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) 440)
    (B : n < 6 → ∀ l, ∀ g ∈ headsOf l, (∀ v ∈ g.vh, ev (sigN x n) v.b ≤ -128) ∨ nowH g = true)
    (last : ∀ {x' y' : Col}, (∀ s, s < 1408 → x' s = x n 22 s) → FFRun A (ff 22) x' y' → ∀ s, s < 1408 → y' s = x n 23 s) {x' : ℕ → ℕ → Col} {c : Cache} {F : States} (R : FAt A (row n) x' c F n)
    (hrows : ∀ m, 3 ≤ m → m < n → ∀ l, l < 22 → l % 2 = 1 → RowsOk x c m l) (hst : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, KeptP (sigN x n) l j w (S l j w (n - 1)) (F l j w (n - 1))) : GoodL x' c F x S n := by
  obtain ⟨c', hc'⟩ : ∃ c' : Cache, c' = fun m => if m < 3 then fun _ _ _ => 0 else c m := ⟨_, rfl⟩
  have c3 : ∀ m, 3 ≤ m → c' m = c m := fun m hm => by rw [hc']; exact ite_eq_right (by omega)
  have rows : ∀ m, m < n → ∀ l, l < 22 → l % 2 = 1 → RowsOk x c' m l := by
    intro m hm l h1 h2
    by_cases m3 : m < 3
    · intro j h _ t _ r _
      have z : c' m l j r = 0 := by rw [hc']; simp only [ite_eq_left m3]
      rw [z, show x m l = fun _ => 0 from funext fun s => silent m m3 l s, rdot_nothing]
      exact ⟨rfl, short_zero⟩
    · have := hrows m (by omega) hm l h1 h2
      unfold RowsOk at this ⊢; rw [c3 m (by omega)]; exact this
  have old : ∀ l, l < 22 → l % 2 = 1 → ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd l)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c' (n - k) l j r = rdot (x (n - k) l) r.es ∧ Short (c' (n - k) l j r) :=
    fun l h1 h2 k k1 _ j h hj t ht r hr => rows (n - k) (by omega) l h1 h2 j h hj t ht r hr
  -- the run with the exact numbers in the place of the unknown ones
  have run : ∀ l, l < 22 → l % 2 = 1 → (∀ s, s < 1408 → x' n l s = x n l s) → AttRun A (hd l) (x' n l) (x' n (l + 1)) (fun k => c' (n - k) l) (fun j w => F l j w (n - 1)) (fun j w => F l j w n) := by
    intro l h1 h2 hx
    have R1 := R.att l (by omega) h2
    by_cases h6 : n < 6
    · exact AttRun.swap N' base before hn h1 h2 (G l h1 h2) Q tau (B h6 l) hx (fun j => by show c' (n - 0) l j = c (n - 0) l j; rw [Nat.sub_zero, c3 n hn]) (old l h1 h2) R1
    · have same : ∀ k, k < 4 → (fun k => c' (n - k) l) k = (fun k => c (n - k) l) k := fun k hk => by show c' (n - k) l = c (n - k) l; rw [c3 (n - k) (by omega)]
      exact R1.recent same
  have exact : ∀ l, l < 22 → l % 2 = 1 → (∀ s, s < 1408 → x' n l s = x n l s) → ∀ F0 : ℕ → ℕ → St, (∀ j w, Kept l j w (S l j w (n - 1)) (F0 j w)) →
      AttRun A (hd l) (x' n l) (x' n (l + 1)) (fun k => c' (n - k) l) F0 (fun j w => F l j w n) →
      (∀ s, s < 1408 → x' n (l + 1) s = x n (l + 1) s) ∧ RowsOk x c' n l ∧ ∀ j w, KeptL l j w (S l j w n) (F l j w n) := by
    intro l h1 h2 hx F0 hK R2
    obtain ⟨a, b, d⟩ := att_at data_ok N' base before hn h1 h2 (G l h1 h2) Q tau (x' := x' n l) (y' := x' n (l + 1)) (c := fun k => c' (n - k) l) (F := F0) (F' := fun j w => F l j w n) hx (old l h1 h2) hK R2
    exact ⟨a, b, fun j w => Or.inl (d j w)⟩
  have att : ∀ l, l < 22 → l % 2 = 1 → (∀ s, s < 1408 → x' n l s = x n l s) →
      ((∀ s, s < 1408 → x' n (l + 1) s = x n (l + 1) s) ∨ l = 3 ∧ ev (sigN x n) isTCO = 0 ∧ (∀ s, s < 1408 → s ≠ 720 → x' n 4 s = x n 4 s) ∧ x n 4 720 = 0 ∧ -(1 / 2 ^ 109) ≤ x' n 4 720 ∧ x' n 4 720 ≤ 1 / 2 ^ 81) ∧
        RowsOk x c' n l ∧ ∀ j w, KeptL l j w (S l j w n) (F l j w n) := by
    intro l h1 h2 hx
    by_cases hk : ∀ j w, Kept l j w (S l j w (n - 1)) (F l j w (n - 1))
    · obtain ⟨a, b, d⟩ := exact l h1 h2 hx _ hk (run l h1 h2 hx)
      exact ⟨Or.inl a, b, d⟩
    -- the row of the count is empty in the exact state
    obtain ⟨j0, hk⟩ := not_forall.mp hk
    obtain ⟨w0, hk⟩ := not_forall.mp hk
    obtain ⟨⟨rfl, rfl, rfl⟩, β, hβ, hb⟩ := (hst l h1 h2 j0 w0).resolve_left hk
    have b1 : β ≤ 1 := by rcases hb with h | ⟨h, _⟩ <;> exact h.trans (by norm_num)
    have R2 := run 3 h1 h2 hx
    rcases C4.reset01 with t0 | t1
    · obtain ⟨a, b, r, k⟩ := att3_small data_ok N' base before hn (G 3 h1 h2) Q tau C4 t0 V (x' := x' n 3) (y' := x' n 4) (c := fun k => c' (n - k) 3) (F := fun j w => F 3 j w (n - 1)) (F' := fun j w => F 3 j w n) hx (old 3 h1 h2) hβ hb R2
      refine ⟨Or.inr ⟨rfl, t0, a, b⟩, r, fun j w => ?_⟩
      by_cases hl : j = 0 ∧ w = 0
      · obtain ⟨rfl, rfl⟩ := hl; exact Or.inr ⟨⟨rfl, rfl, rfl⟩, k⟩
      · exact Or.inl fun h => absurd (live3 h) hl
    · obtain ⟨F0, R3, K0⟩ := att3_open data_ok N' base before hn (G 3 h1 h2) Q tau C4 t1 (x' := x' n 3) (y' := x' n 4) (c := fun k => c' (n - k) 3) (F := fun j w => F 3 j w (n - 1)) (F' := fun j w => F 3 j w n) hx (old 3 h1 h2) hβ b1 R2
      obtain ⟨a, b, d⟩ := exact 3 h1 h2 hx F0 K0 R3
      exact ⟨Or.inl a, b, d⟩
  have key : ∀ l, 1 ≤ l → l ≤ 23 → (∀ s, s < 1408 → ¬(l = 4 ∧ s = 720) → x' n l s = x n l s) ∧
      (l = 4 → (∀ s, s < 1408 → x' n 4 s = x n 4 s) ∨ ev (sigN x n) isTCO = 0 ∧ x n 4 720 = 0 ∧ -(1 / 2 ^ 109) ≤ x' n 4 720 ∧ x' n 4 720 ≤ 1 / 2 ^ 81) := by
    intro l h1
    induction l, h1 using Nat.le_induction with
    | base => intro _; exact ⟨fun s hs _ => by rw [R.emb s hs, (N'.at' n hn).emb], fun h => absurd h (by norm_num)⟩
    | succ l h1 ih =>
      intro h2
      obtain ⟨hx, h4⟩ := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one l with e | e
      · refine ⟨fun s hs _ => ?_, fun h => absurd h (by omega)⟩
        by_cases l4 : l = 4
        · subst l4
          rcases h4 rfl with h | ⟨t0, x0, a, b⟩
          · exact ff_at N' base hn Q tau h1 (by norm_num) e h (R.ff 4 h1 (by norm_num) e) s hs
          · -- part 4 does not see the small number
            have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
            have H4 : Holds (T0.own 4) (x n 4) (sigN x n) := by rw [sigN_at N' base hn]; exact tok_holds data_ok (net_early N' hn) (base n hn) 4 (by norm_num) (by norm_num)
            have hX := fun s (hs : s < 1408) => columns_at data_ok (by norm_num) (by norm_num) H4 z Q tau hs
            have sh : ∀ s, s < 1408 → Short (x n 4 s / 2 ^ 37) := fun s hs => by
              by_cases h : s < 62
              · rw [H4.cst s h]; exact ⟨8, 0, by norm_num, by norm_num, by norm_num, by norm_num⟩
              · exact ((hX s hs).2.1 (by omega)).1
            have bit : ∀ i, i < 78 → x n 4 (markCol i) = 0 ∨ x n 4 (markCol i) = 1 := by
              intro i hi
              obtain ⟨o, lt, _, _, _, ⟨k0, lo, hi'⟩, _⟩ := mark_col hi
              have n217 : markCol i ≠ 217 := fun h => by
                have := (own_tau (l := 5) (by norm_num) (by norm_num) lt).mpr h; omega
              obtain ⟨z, e1, e2, e3⟩ := ((hX _ lt).2.2 n217).1 (by rw [k0]; exact Nat.zero_le _)
              rw [k0, pow_zero, div_one] at e1
              rw [lo] at e2; rw [hi'] at e3
              rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
              · left; rw [e1]; norm_num
              · right; rw [e1]; norm_num
            have x8 : x n 4 218 = 0 := by rw [H4.col 218 (by norm_num), own720.2.2]; have := t0; rwa [show ev (sigN x n) isTCO = sigN x n 156 from ev_dim _ _] at this
            have R4 := ff4_swap H4.cst sh (fun s a b => ((hX s b).2.1 a).2) x0 x8 bit (fun s hs h => hx s hs fun h' => h h'.2) a b (R.ff 4 h1 (by norm_num) e)
            exact ff_at N' base hn Q tau h1 (by norm_num) e (fun _ _ => rfl) R4 s hs
        have hx' : ∀ s, s < 1408 → x' n l s = x n l s := fun s hs => hx s hs fun h => l4 h.1
        by_cases h22 : l = 22
        · subst h22; exact last hx' (R.ff 22 h1 (by omega) e) s hs
        · exact ff_at N' base hn Q tau h1 (by omega) e hx' (R.ff l h1 (by omega) e) s hs
      · have hx' : ∀ s, s < 1408 → x' n l s = x n l s := fun s hs => hx s hs fun h => by omega
        rcases (att l (by omega) e hx').1 with h | ⟨rfl, t0, a, b⟩
        · exact ⟨fun s hs _ => h s hs, fun h' => Or.inl (by have e3 : l = 3 := (by omega); subst e3; exact h)⟩
        · exact ⟨fun s hs h => a s hs fun h' => h ⟨rfl, h'⟩, fun _ => Or.inr ⟨t0, b⟩⟩
  have odd : ∀ l, 1 ≤ l → l < 22 → l % 2 = 1 → ∀ s, s < 1408 → x' n l s = x n l s := fun l h1 h2 e s hs => (key l h1 (by omega)).1 s hs fun h => by omega
  have rn : ∀ l, l < 22 → l % 2 = 1 → RowsOk x c n l := fun l h1 h2 => by
    have := (att l h1 h2 (odd l (by omega) h1 h2)).2.1
    unfold RowsOk at this ⊢; rw [c3 n hn] at this; exact this
  exact ⟨fun l h1 h2 => (key l h1 h2).1, rn, fun l h1 h2 => (att l h1 h2 (odd l (by omega) h1 h2)).2.2⟩

end

/-- the sums of a code are 2 and -2 -/
theorem Tells.sums {σ : Val} {t : Tok} (h : Tells σ t) (i : ℕ) (hi : i < 21) : evS σ (exitU i) = 2 ∨ evS σ (exitU i) = -2 := by
  have := h i hi
  rw [div_eq_iff (by norm_num)] at this
  by_cases b : codeBit t.fam t.pay i = true
  · left; rw [this, B_true b]; norm_num
  · right; rw [this, B_false b]; norm_num

/-- **One position with rounding, whatever its token is.** -/
theorem step_exact (A : Arith) (txt : ℕ → ℕ) : StepExact A txt := by
  intro N ids X S R silent n h3 St near x c F FA hrows hst
  obtain ⟨base, before⟩ := net_rows (txt := txt) R.exist
  have G : ∀ l, l < 22 → l % 2 = 1 → HeadsAt (sigN X) S n l := fun l _ _ => St.sharp.at l
  have C4 := St.sharp.four.c440
  have V : sigN X n 440 = vhOut (sigN X) n [pick 0 (neg isTCO), pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) 440 := by
    rw [(R.reading h3).made 3 440 rfl, show headsOf 3 = heads3 from rfl]; simp only [partOut, heads3, numbered, List.sum_cons, List.sum_nil, add_zero, hd_cnt]
  have row : ∀ v, 0 < v → v < 286 → sigN X n v = rowFeat txt (ids n) v := fun v a b => net_feat R.net R.exist h3 a b
  -- at the first three positions no value is written and nothing is stored
  have quiet : n < 6 → ∀ l, ∀ g ∈ headsOf l, (∀ v ∈ g.vh, ev (sigN X n) v.b ≤ -128) ∨ nowH g = true := by
    intro h6
    have h0 : sigN X n 0 = 1 := by rw [sigN_at R.net base h3]; simp [sig]
    have zero : ∀ v, 0 < v → v < 132 → v ≠ 19 → sigN X n v = 0 := by
      intro v a b c19
      rw [row v a (by omega)]
      rcases near h6 with hq | go
      · unfold rowFeat; rw [ite_eq_left hq]; unfold textFeat textPat; rw [ite_eq_right (by omega), ite_eq_left b, val_zero]
      · rw [go]; unfold rowFeat idOf
        rw [ite_eq_right (by omega), ite_eq_left (by have := tokId_lt (t := ⟨M.fGO, 0⟩) (by decide); omega), Nat.add_sub_cancel_left, tokOf_tokId (by decide)]
        exact feat_go_zero a (Or.inl ⟨b, c19⟩)
    have form : ∀ f : Form, (f.all fun p => Nat.blt 0 p.1 && Nat.blt p.1 132 && !(Nat.beq p.1 19)) = true → ev (sigN X n) f = 0 := by
      intro f
      induction f with
      | nil => intro _; rfl
      | cons p f ih =>
        obtain ⟨d, k⟩ := p
        intro hf
        rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hf
        rw [ev_cons, ih hf.2, zero d (by simpa [Nat.blt_eq] using hf.1.1.1) (by simpa [Nat.blt_eq] using hf.1.1.2) (by have := hf.1.2; rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at this; exact this)]; ring
    refine back_shut h0 (fun f hf => form f ?_) St.sharp.seld
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  -- at a token of the machine: its own values, and the code of the next token
  have machine : ∀ {t₀ : Tok}, Known t₀ → ids n = idOf t₀ → (sigN X n 153 = 0 ∧ sigN X n 155 = -1) ∧ ∀ {o : Prop} [Decidable o], sigN X n ownerId = B o → ∃ t, Spells (X n 23) t := by
    intro t₀ k₀ e₀
    have ge : ¬ids n < 248320 := by rw [e₀]; unfold idOf; omega
    have val : ∀ v, 0 < v → v < 286 → sigN X n v = feat t₀ v := fun v a b => by
      rw [row v a b, e₀]; unfold rowFeat idOf
      rw [ite_eq_right (by omega), ite_eq_left (by have := tokId_lt k₀; omega), Nat.add_sub_cancel_left, tokOf_tokId k₀]
    refine ⟨⟨by rw [val 153 (by norm_num) (by norm_num)]; simp [feat], by rw [val 155 (by norm_num) (by norm_num)]; simp [feat]⟩, fun ho => ?_⟩
    obtain ⟨t, _, _, tl⟩ := St.told.resolve_left fun h => ge h.1
    have E : Early (rowCol txt (idOf t₀)) (X n) := by have := net_early R.net h3; rwa [e₀] at this
    rw [sigN_at R.net base h3] at ho tl
    exact ⟨t, position_spells k₀ E ho tl⟩
  rcases St.kind with ⟨site, t₀, k₀, e₀⟩ | ⟨⟨E, s, far, I, hop⟩, fl, tok⟩
  · -- a token of a record
    obtain ⟨⟨_, t5⟩, sp⟩ := machine k₀ e₀
    obtain ⟨t, sp⟩ := sp (o := True) (by obtain ⟨_, _, _, _, _, _, _, C⟩ := site; rw [C.own]; simp [B])
    exact good_from R.net base before h3 silent (by rw [plainTau_same t5]; exact site.ready) (Or.inl t5) G C4 V quiet (fun hx R' => ff_position R.net base h3 site (by norm_num) (by norm_num) (by norm_num) (fun _ => ⟨t, sp⟩) hx R') FA hrows hst
  · have Q := I.ready hop fl St.sharp.four row
    rcases tok with hq | ⟨t₀, _, k₀, e₀⟩
    · -- a token of the text
      have val : ∀ v, 0 < v → v < 286 → sigN X n v = textFeat txt (ids n) v := fun v a b => by rw [row v a b]; unfold rowFeat; rw [ite_eq_left hq]
      have W : TextLast (sigN X n) :=
        { text := by rw [val 153 (by norm_num) (by norm_num)]; unfold textFeat textPat; norm_num; have := val_bitP true; simpa [bitP, B] using this
          mute := by rw [val 154 (by norm_num) (by norm_num)]; unfold textFeat textPat; norm_num [val_zero]
          tau := by rw [val 155 (by norm_num) (by norm_num)]; unfold textFeat textPat; norm_num [val_tau]
          owner := fl 2917 (Or.inr (Or.inr rfl))
          code := fun i hi => by
            rcases St.told with ⟨_, h⟩ | ⟨t, _, _, h⟩
            · exact Or.inl (h i hi)
            · exact Or.inr (h.sums i hi) }
      exact good_from R.net base before h3 silent Q (Or.inr W.tau) G C4 V quiet (fun hx R' => last_at R.net base h3 Q W hx R') FA hrows hst
    · -- the token that prints a character, or the end mark
      obtain ⟨⟨t3, t5⟩, sp⟩ := machine k₀ e₀
      have own : sigN X n ownerId = B (sigN X n ownerId = 1) := by rcases fl 2917 (Or.inr (Or.inr rfl)) with h | h <;> rw [show ownerId = 2917 from rfl, h] <;> simp [B]
      obtain ⟨t, sp⟩ := sp own
      have Q' := Q
      rw [plainTau_same t5] at Q'
      exact good_from R.net base before h3 silent Q (Or.inl t5) G C4 V quiet (fun hx R' => last_machine R.net base h3 Q' t3 sp hx R') FA hrows hst

end Chip
