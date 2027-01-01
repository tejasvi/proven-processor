/-
Chip.ChatGood: one position of the rounded run, whatever its token is.  The rounding proof of Chip.FloatMain speaks of positions inside a run of the machine; here it is stated for any position at which the values are ready (`Ready`) and
the heads are sharp (`HeadsAt`).  Only the last part needs more: at a token of the text it has other ranges than at a token of the machine, and the kernel checks its units once more with these.
-/
import Chip.FloatMain

open scoped BigOperators

namespace Chip

/-! ### the last part at a token of the text -/

/-- the ranges before the last part at a token of the text: its mark is 1, and the mark that shuts the language model is 0 -/
def rgText (s : ℕ) : Rng := if T0.own 22 s = 153 then ⟨1, 1, 0⟩ else if T0.own 22 s = 154 then ⟨0, 0, 0⟩ else rgC 22 s
/-- the ranges behind it: the code columns hold a code or nothing, and every other column but the marker is empty -/
def rgSaid (s : ℕ) : Rng := if 194 ≤ s ∧ s < 215 then ⟨-1, 1, 20⟩ else if s = 217 then ⟨-1, 0, 0⟩ else ⟨0, 0, 0⟩
/-- the steps of the columns; the marker, which is 2 ^ -40 at a token of the text, has finer ones than at a token of the machine -/
def stepText (s : ℕ) : ℕ := if s = 217 then 271 else stepOf 22 s

theorem units_text : partB rgText rgSaid (upC 22) stepText (jsOf 22) (bitsOf 22) (rareBits 22) (rareOf 22) [] 0 (ff 22) = true := by decide +kernel

/-- **What the last part reads at a token of the text**: the mark of the text, no mark of the machine, the tiny marker; whether the machine writes the next token; and the 21 sums of the code are 0, or 2 and -2 for its bits. -/
structure TextLast (σ : Val) : Prop where
  text : σ 153 = 1
  mute : σ 154 = 0
  tau : σ 155 = 1 / 2 ^ 40
  owner : σ ownerId = 0 ∨ σ ownerId = 1
  code : ∀ i, i < 21 → evS σ (exitU i) = 0 ∨ evS σ (exitU i) = 2 ∨ evS σ (exitU i) = -2

section
variable {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N' : Net row x S) (base : ∀ n, 3 ≤ n → RowBase (row n))
include N' base

/-- **The last part at a token of the text.** -/
theorem last_at {n : ℕ} (hn : 3 ≤ n) (Q : Ready (plainTau (sigN x n))) (W : TextLast (sigN x n)) {A : Arith} {x' y' : Col} (hx : ∀ s, s < 1408 → x' s = x n 22 s) (R : FFRun A (ff 22) x' y') :
    ∀ s, s < 1408 → y' s = x n 23 s := by
  have z : sigN x n 4095 = 0 := by rw [sigN_at N' base hn]; simp [sig]
  have z' : plainTau (sigN x n) 4095 = 0 := by unfold plainTau; rw [ite_eq_right (by norm_num)]; exact z
  have H : Holds (T0.own 22) (x n 22) (sigN x n) := by rw [sigN_at N' base hn]; exact tok_holds data_ok (net_early N' hn) (base n hn) 22 (by norm_num) le_rfl
  have Hh := H.hide (by norm_num) le_rfl
  have tau : TauOk (sigN x n 155) := Or.inr W.tau
  have col := fun s (hs : s < 1408) => columns_at data_ok (by norm_num) le_rfl H z Q tau hs
  have next := (N'.at' n hn).ff 22 (by norm_num) (by norm_num) (by norm_num)
  have off : ∀ (y : Col) s, s ≠ 217 → hideCol y s = y s := fun y s h => by unfold hideCol; exact ite_eq_right h
  -- what stands behind the part
  obtain ⟨c, mu, ta, rest⟩ := exit_columns H z next
  have said : ∀ s, s ≠ 217 → In (x n 23 s) (rgSaid s) ∧ Short (x n 23 s) := by
    intro s h7
    unfold rgSaid
    by_cases h1 : 194 ≤ s ∧ s < 215
    · rw [ite_eq_left h1]
      have e := c (s - 194) (by omega)
      rw [show 194 + (s - 194) = s by omega] at e
      have key : ∃ y : ℤ, |y| ≤ 1 ∧ x n 23 s = y / 2 ^ 20 := by
        rcases W.code (s - 194) (by omega) with h | h | h <;> rw [h] at e
        · exact ⟨0, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨1, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨-1, by norm_num, by rw [e]; norm_num⟩
      obtain ⟨y, h2, h3⟩ := key
      have := abs_le.mp h2
      exact ⟨⟨y, h3, this.1, this.2⟩, ⟨y, -20, by omega, by norm_num, by norm_num, by rw [h3, zpow_neg]; norm_num; ring⟩⟩
    · rw [ite_eq_right h1, ite_eq_right h7]
      have : x n 23 s = 0 := by
        by_cases h6 : s = 216
        · subst h6; rw [mu, W.mute]
        · refine rest s ?_
          unfold keepCol
          have a : (Nat.ble 194 s && Nat.ble s 214) = false := by
            cases hb : (Nat.ble 194 s && Nat.ble s 214)
            · rfl
            · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hb; omega
          have b : Nat.beq s 216 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h6
          have d : Nat.beq s 217 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h7
          rw [a, b, d]; rfl
      rw [this]; exact ⟨⟨0, by norm_num, le_rfl, le_rfl⟩, short_zero⟩
  -- the marker: it stays, or it is taken away when the machine writes the next token
  have marker : Short (x n 23 217) ∧ Short (rawMlp (ff 22) (x n 22) 217) := by
    have t1 : ev (sigN x n) isText = B True := by unfold isText; rw [ev_dim, W.text, B_true trivial]
    have t2 : ev (sigN x n) muF = 0 := by unfold muF; rw [ev_dim]; exact W.mute
    have x7 : x n 22 217 = 1 / 2 ^ 40 := by rw [H.col 217 (by norm_num), (own_tau (by norm_num) le_rfl (s := 217) (by norm_num)).mpr rfl]; exact W.tau
    have a := next 217
    have key : rawMlp (ff 22) (x n 22) 217 = 0 ∨ rawMlp (ff 22) (x n 22) 217 = -(1 / 2 ^ 40) := by
      have e : x n 23 217 = 1 / 2 ^ 40 + evS (sigN x n) exitTauU / 2 ^ 41 := by rw [ta]; congr 1; exact W.tau
      rcases W.owner with h | h
      · rw [exit_tau H.one (o := False) (t := True) (by rw [h, B_false id]) t1, t2, B_false fun h => h.1] at e
        left; rw [x7] at a; linarith
      · rw [exit_tau H.one (o := True) (t := True) (by rw [h, B_true trivial]) t1, t2, B_true ⟨trivial, trivial⟩] at e
        right; rw [x7] at a; linarith
    rw [a, x7]
    rcases key with h | h <;> rw [h]
    · exact ⟨⟨1, -40, by norm_num, by norm_num, by norm_num, by norm_num⟩, short_zero⟩
    · exact ⟨by rw [add_neg_cancel]; exact short_zero, ⟨-1, -40, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  obtain ⟨nx, ps, d, r1, r2, r3, r4⟩ := R.congr hx
  have hnx := stream_norm_of H.cst (fun s a b => (col s b).2.1 a) (fun _ _ => rfl) r1
  have reads := partB_reads units_text
  have same : ∀ r ∈ ff 22, ∀ p ∈ r.gate ++ r.up, hideCol (x n 22) p.1 = x n 22 p.1 := fun r hr p hp => off _ _ (reads r hr p hp).2
  have mlp : ∀ s, rawMlp (ff 22) (hideCol (x n 22)) s = rawMlp (ff 22) (x n 22) s := rawMlp_congr same
  have before : ∀ s, s < 1408 → Ranged (hideCol (x n 22) s) (rgText s) := by
    intro s hs
    have r := column_range data_ok (by norm_num) le_rfl Hh z' Q.range hs
    unfold rgText
    have val : ∀ v, T0.own 22 s = v → v < 2954 → v ≠ 155 → hideCol (x n 22) s = sigN x n v := by
      intro v hv lt ne
      have h62 : 62 ≤ s := by
        by_contra hc
        have : ∀ s, s < 62 → T0.own 22 s ≠ 153 ∧ T0.own 22 s ≠ 154 ∧ T0.own 22 s = 4095 ∨ 62 ≤ s := by decide +kernel
        rcases this s (by omega) with h | h
        · rw [h.2.2] at hv; omega
        · omega
      rw [Hh.col s h62, hv]; unfold plainTau; exact ite_eq_right ne
    split_ifs with h1 h2
    · rw [val 153 h1 (by norm_num) (by norm_num), W.text]; exact ranged_int rfl (z := 1) (by norm_num) le_rfl le_rfl
    · rw [val 154 h2 (by norm_num) (by norm_num), W.mute]; exact ranged_int rfl (z := 0) (by norm_num) le_rfl le_rfl
    · exact r
  have rows := part_rows (A := A) units_text before (Hh.cst 0 (by norm_num)) (fun s hs => by unfold stepText; split_ifs; exacts [by norm_num, stepOf_inside 22 hs])
    (nx := fun s => hideCol (x n 22) s / 2 ^ 37) (fun _ _ => rfl) (fun es => upC_sound Q z' (by norm_num) Hh es)
    (prods_congr (fun r hr p hp => by show hideCol (x n 22) p.1 / 2 ^ 37 = nx p.1; rw [same r hr p hp, hnx _ (reads r hr p hp).1]) r2) r3
  intro s hs
  obtain ⟨p1, _, p3⟩ := rows s hs
  rw [mlp] at p1
  have shd : Short (rawMlp (ff 22) (x n 22) s) := by
    by_cases h : s = 217
    · rw [h]; exact marker.2
    · by_cases hw : ∃ r ∈ ff 22, r.out = s
      · have := colB_sound (p3 hw (by simp)) (before s hs) (y := x n 22 s + rawMlp (ff 22) (x n 22) s) fun _ => by rw [← next s]; exact (said s h).1
        rwa [off _ _ h, add_sub_cancel_left] at this
      · rw [(down_zero (units := ff 22) (s := s) (fun r hr he => hw ⟨r, hr, he⟩) [] (x n 22)).2]; exact short_zero
  have q := r4 s hs
  rw [p1 (by simp) shd] at q
  rw [next s]
  refine q.pair (col s hs).1 shd ?_
  rw [← next s]
  by_cases h : s = 217
  · rw [h]; exact marker.1
  · exact (said s h).2

/-! ### the whole position -/

/-- **One position of the rounded run, whatever its token is.**  The values are ready, the heads of every attention part are sharp, and the last part gives the exact stream.  If the positions before are good, this one is good too. -/
theorem good_at (before : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {n : ℕ} (hn : 3 ≤ n) (Q : Ready (plainTau (sigN x n))) (tau : TauOk (sigN x n 155))
    (G : ∀ l, l < 22 → l % 2 = 1 → HeadsAt (sigN x) S n l) {A : Arith} (last : ∀ {x' y' : Col}, (∀ s, s < 1408 → x' s = x n 22 s) → FFRun A (ff 22) x' y' → ∀ s, s < 1408 → y' s = x n 23 s)
    {x' : ℕ → ℕ → Col} {c : Cache} {F : States} (R : FAt A (row n) x' c F n) (hrows : ∀ m, m < n → ∀ l, l < 22 → l % 2 = 1 → RowsOk x c m l)
    (hst : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, Kept l j w (S l j w (n - 1)) (F l j w (n - 1))) : Good Kept x' c F x S n := by
  have att : ∀ l, l < 22 → l % 2 = 1 → (∀ s, s < 1408 → x' n l s = x n l s) → (∀ s, s < 1408 → x' n (l + 1) s = x n (l + 1) s) ∧ RowsOk x c n l ∧ ∀ j w, Kept l j w (S l j w n) (F l j w n) := fun l h1 h2 hx =>
    att_at data_ok N' base before hn h1 h2 (G l h1 h2) Q tau (x' := x' n l) (y' := x' n (l + 1)) (c := fun k => c (n - k) l) (F := fun j w => F l j w (n - 1)) (F' := fun j w => F l j w n) hx
      (fun k k1 _ j h hj t ht r hr => hrows (n - k) (by omega) l h1 h2 j h hj t ht r hr) (hst l h1 h2) (R.att l (by omega) h2)
  have key : ∀ l, 1 ≤ l → l ≤ 23 → ∀ s, s < 1408 → x' n l s = x n l s := by
    intro l h1
    induction l, h1 using Nat.le_induction with
    | base => intro _ s hs; rw [R.emb s hs, (N'.at' n hn).emb]
    | succ l h1 ih =>
      intro h2
      have hx := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one l with e | e
      · by_cases h22 : l = 22
        · subst h22; exact last hx (R.ff 22 h1 (by omega) e)
        · exact ff_at N' base hn Q tau h1 (by omega) e hx (R.ff l h1 (by omega) e)
      · exact (att l (by omega) e hx).1
  exact ⟨key, fun l h1 h2 => (att l h1 h2 (key l (by omega) (by omega))).2.1, fun l h1 h2 => (att l h1 h2 (key l (by omega) (by omega))).2.2⟩

end

end Chip
