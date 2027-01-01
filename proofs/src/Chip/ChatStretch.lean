/-
Chip.ChatStretch: behind a printed character the run goes on as behind a start token (see Chip.ChatPatch for the idea).
-/
import Chip.ChatPatch
import Chip.Site

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the state of a counter of a record behind a token that resets it -/
def justReset : St := fun r c => if r = 0 ∧ c = 2 then 128 else 0

/-- **The stretch of a run behind a printed character**, as the named circuit sees it.  Position 3 holds the character `q`, a token of the text; the positions from 4 on hold tokens of the machine.  Before the character stands the
token that printed it: so the run flag is on, no tool call is open, and the two counters of a record were just reset. -/
structure Stretch (txt : ℕ → ℕ) (q : ℕ) (tok : ℕ → Tok) (σ : Vals) (S : States) : Prop where
  tag : q ≠ qOpen ∧ q ≠ qClose
  start : ∀ n, n < 3 → Before (σ n)
  one : σ 3 0 = 1
  char : ∀ v, 0 < v → v < 286 → σ 3 v = textFeat txt q v
  feat : ∀ n, 4 ≤ n → ∀ v, v < 286 → σ n v = Chip.feat (tok n) v
  ff : ∀ n, 3 ≤ n → ∀ l, Eqns (σ n) (nodesOf l)
  state : ∀ n, 3 ≤ n → ∀ l j x, ∀ h : HD, (headsOf l)[j]? = some h → ∀ v : VH, h.vh[x]? = some v → S l j x n = stepSt σ n h.k v (S l j x (n - 1))
  made : ∀ n, 3 ≤ n → ∀ l v, madeBy l v → σ n v = partOut σ n (headsOf l) (fun j x => S l j x n) v
  rom : ∀ n, 3 ≤ n → ∀ b, b < 4 → σ n (562 + b) = σ n (2918 + b) + partOut σ n (headsOf 7) (fun j x => S 7 j x n) (562 + b)
  ram : ∀ n, 3 ≤ n → ∀ i, i < 32 → σ n (2689 + i) = σ n (2922 + i) + partOut σ n (headsOf 15) (fun j x => S 15 j x n) (2689 + i)
  run : ∀ c, S 1 4 0 2 0 c = bitRow 1 1 c
  shut : Closed S 2
  fresh : S 1 2 0 2 = justReset ∧ S 1 3 0 2 = justReset

/-- the states of the run with a start token at position 3: the two counters are reset there -/
def resetAt (S : States) : States := fun l j w n => if (l = 1 ∧ (j = 2 ∨ j = 3) ∧ w = 0) ∧ n = 3 then justReset else S l j w n

theorem resetAt_ne {S : States} {l j w n : ℕ} (h : ¬((l = 1 ∧ (j = 2 ∨ j = 3) ∧ w = 0) ∧ n = 3)) : resetAt S l j w n = S l j w n := ite_eq_right h

/-! ### the two counters of a record -/

/-- a reset clears the counter, whatever it held -/
theorem cnt_justReset {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 1) (hs : ev (σ n) stp = 0) (S : St) :
    stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S = justReset := by
  have hb : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  have ha : ev (σ n) (cntVH reset stp dest).a = 238 := by
    show ev (σ n) (smul 110 stp ++ smul 238 reset) = _; rw [ev_append, ev_smul, ev_smul, hs, hr]; push_cast; ring
  funext r c
  unfold stepSt justReset
  rw [cnt_keys h0 (Or.inr hr), ite_eq_left hr, ha]
  by_cases h : r = 0
  · subst h
    rw [ite_eq_left ⟨by simp, hb⟩]
    show newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c = _
    rw [cnt_new h0 (Or.inr hr), hr]
    by_cases h2 : c < 2
    · rw [ite_eq_left h2, ite_eq_right (by omega)]; norm_num
    · rw [ite_eq_right h2]; by_cases h3 : c = 2 <;> simp [h3]
  · rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
    unfold fade; norm_num

/-- what a counter holds in its second row does not matter: the next token writes this row anew, or clears everything -/
theorem cnt_heals {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : Bool01 (σ n) reset) (hs : ev (σ n) reset = 1 → ev (σ n) stp = 0) {S T : St} (h : ∀ r c, r ≠ 1 → S r c = T r c) :
    stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S = stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) T := by
  rcases hr with hr | hr
  · have hb : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
    funext r c
    unfold stepSt
    rw [cnt_keys h0 (Or.inl hr), ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num)]
    by_cases h1 : r = 1
    · subst h1; rw [ite_eq_left ⟨by simp, hb⟩, ite_eq_left ⟨by simp, hb⟩]
    · rw [ite_eq_right (by simp [h1]), ite_eq_right (by simp [h1]), h r c h1]
  · rw [cnt_justReset h0 hr (hs hr), cnt_justReset h0 hr (hs hr)]

/-- a token that neither resets nor counts leaves the counting row and writes the row of the constants -/
theorem cnt_waits {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 0) (hs : ev (σ n) stp = 0) (S : St) (r c : ℕ) (h1 : r ≠ 1) :
    stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S r c = S r c := by
  have ha : ev (σ n) (cntVH reset stp dest).a = 0 := by
    show ev (σ n) (smul 110 stp ++ smul 238 reset) = _; rw [ev_append, ev_smul, ev_smul, hs, hr]; push_cast; ring
  unfold stepSt
  rw [cnt_keys h0 (Or.inl hr), ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num), ite_eq_right (by simp [h1]), ha, fade_zero, one_mul]

theorem cnt_still_row {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 0) (S : St) (c : ℕ) :
    stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S 1 c = if c < 2 then 16777216 else 0 := by
  have hb : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  unfold stepSt
  rw [cnt_keys h0 (Or.inl hr), ite_eq_right (c := ev (σ n) reset = 1) (by rw [hr]; norm_num), ite_eq_left ⟨by simp, hb⟩]
  show newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c = _
  rw [cnt_new h0 (Or.inl hr), hr]
  by_cases h : c < 2 <;> simp [h]

/-! ### the values at the character -/

theorem feat_go_zero {v : ℕ} (h0 : 0 < v) (h : (v < 132 ∧ v ≠ 19) ∨ v = 156 ∨ v = 157) : feat goTok v = 0 := by
  unfold feat
  rw [ite_eq_right (by omega)]
  by_cases a : v ≤ 20
  · rw [ite_eq_left a]; exact B_false (show ¬18 = v - 1 by omega)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 36
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 51
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 66
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 68
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 84
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 100
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 109
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 116
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 124
  · rw [ite_eq_left a]; exact B_false fun h => absurd h.1 (by decide)
  rw [ite_eq_right a]; clear a
  by_cases a : v < 132
  · rw [ite_eq_left a]; exact B_false fun h => h.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.1 (by decide)
  rw [ite_eq_right a, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

section
variable {txt : ℕ → ℕ} {q : ℕ} {tok : ℕ → Tok} {σ : Vals} {S : States} (H : Stretch txt q tok σ S)
include H

/-- the character as a token of the text (Chip.Between) -/
theorem Stretch.at3 : TextAt txt σ S 3 q where
  one := H.one
  ff2 := H.ff 3 le_rfl 2
  val := H.char
  state l j x h hh v hv := H.state 3 le_rfl l j x h hh v hv
  flag := H.made 3 le_rfl 1 438 (Or.inr (Or.inr rfl))

theorem Stretch.armed0 : ev (σ 3) armed = 0 := by
  obtain ⟨_, _, a⟩ := H.at3.arm
  have a := a H.tag.1 H.tag.2
  have := H.at3.armed_of (b := false) (by rw [a]; exact H.shut.imp (fun h => ⟨rfl, h⟩) id)
  rw [this]; simp [B]

theorem Stretch.capw0 : σ 3 capwId = 0 := by
  have := H.at3.caught (b := false) (by rw [H.armed0]; simp [B])
  rw [this]; simp [B]

/-- where a start token stands now: its mark is 1, no other mark of a machine token, and no mark of a text token -/
theorem Stretch.go_feat {v : ℕ} (hv : v < 286) : asGo (σ 3) v = Chip.feat goTok v := by
  unfold asGo
  by_cases m : marked v = true
  · rw [ite_eq_left m, ite_eq_right (by omega)]
  · rw [ite_eq_right m]
    by_cases h0 : v = 0
    · subst h0; rw [H.one]; simp [Chip.feat]
    · have c : (v < 132 ∧ v ≠ 19) ∨ v = 156 ∨ v = 157 := by
        unfold marked at m
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at m
        omega
      rw [feat_go_zero (by omega) c, H.char v (by omega) hv]
      unfold textFeat textPat
      rcases c with ⟨h1, _⟩ | rfl | rfl
      · rw [ite_eq_right h0, ite_eq_left h1, val_zero]
      · have : Nat.beq q 248058 = false := by
          cases e : Nat.beq q 248058
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true e) H.tag.1
        norm_num
        rw [this, val_bitP]; simp [B]
      · have : Nat.beq q 248059 = false := by
          cases e : Nat.beq q 248059
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true e) H.tag.2
        norm_num
        rw [this, val_bitP]; simp [B]

/-- forms over the marks of machine tokens at the character: 0; at the start token: the mark of the start token -/
theorem Stretch.low (f : Form) (hf : ∀ e ∈ f, 0 < e.1 ∧ e.1 < 132) : ev (σ 3) f = 0 := H.at3.low f hf

theorem Stretch.go_ev {f : Form} (hf : ∀ e ∈ f, e.1 < 286) : ev (asGo (σ 3)) f = ev (Chip.feat goTok) f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    rw [ev_cons, ev_cons, H.go_feat (hf _ List.mem_cons_self), ih fun e he => hf e (List.mem_cons_of_mem _ he)]

end

/-- the marks of a token of the machine: whether a record begins behind it, whether it belongs to a division; and it is no token of the text -/
theorem marks_of {τ : Val} {t : Tok} (h : ∀ v, v < 286 → τ v = Chip.feat t v) :
    ev τ recStart = B (Tok.begins t) ∧ ev τ vReset = B (Tok.begins t ∨ Tok.quot t) ∧ ev τ isText = 0 ∧ ev τ isGO = B (t.fam = 18) ∧ ev τ isHALT = B (t.fam = 17) := by
  have fam : ∀ k, k < 20 → ev τ (dim (k + 1)) = B (t.fam = k) := fun k hk => by
    rw [ev_dim, h (k + 1) (by omega)]; unfold Chip.feat; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact B_congr (by simp)
  have fams : ∀ l : List ℕ, l.Nodup → (∀ k ∈ l, k < 20) → ev τ (l.map fun k => (k + 1, (1 : ℤ))) = B (t.fam ∈ l) := fun l hl h20 => fams_sum l hl fun k hk => fam k (h20 k hk)
  refine ⟨?_, ?_, ?_, fam 18 (by norm_num), fam 17 (by norm_num)⟩
  · refine (show ev τ recStart = _ from fams [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18] (by decide) (by decide)).trans (B_congr ?_)
    unfold Tok.begins; rw [final_iff, M.fGO]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · refine (show ev τ vReset = _ from fams [1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 17, 18, 9, 10] (by decide) (by decide)).trans (B_congr ?_)
    unfold Tok.begins Tok.quot; rw [final_iff, M.fGO, M.fQS, M.fQD]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto
  · unfold isText; rw [ev_dim, h 153 (by norm_num)]; simp [Chip.feat]

theorem bool01_of {τ : Val} {f : Form} {p : Prop} [Decidable p] (h : ev τ f = B p) : Bool01 τ f := by
  unfold Bool01; rw [h]; by_cases hp : p
  · right; exact B_true hp
  · left; exact B_false hp

/-- the step of a counter of a record: a token of the machine that does not reset it -/
theorem ev_wait {τ : Val} (h0 : τ 0 = 1) (reset : Form) : ev τ (neg reset ++ smul (-1) isText) = 1 - ev τ reset - ev τ isText := by rw [ev_append, ev_neg _ h0, ev_smul]; push_cast; ring

theorem unmarked {v : ℕ} (h : 305 ≤ v) : marked v = false := by
  cases e : marked v with
  | false => rfl
  | true =>
    exfalso
    unfold marked at e
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at e
    omega

section
variable {txt : ℕ → ℕ} {q : ℕ} {tok : ℕ → Tok} {σ : Vals} {S : States} (H : Stretch txt q tok σ S)
include H

theorem Stretch.go_one : goAt σ 3 0 = 1 := by rw [goAt_three, H.go_feat (by norm_num)]; simp [Chip.feat]

theorem Stretch.go_marks : ev (goAt σ 3) recStart = 1 ∧ ev (goAt σ 3) vReset = 1 ∧ ev (goAt σ 3) isText = 0 ∧ ev (goAt σ 3) isGO = 1 ∧ ev (goAt σ 3) isHALT = 0 := by
  obtain ⟨a, b, c, d, e⟩ := marks_of (τ := goAt σ 3) (t := goTok) fun v hv => by rw [goAt_three]; exact H.go_feat hv
  have bg : Tok.begins goTok := by unfold Tok.begins goTok; right; rfl
  exact ⟨by rw [a, B_true bg], by rw [b, B_true (Or.inl bg)], c, by rw [d, B_true (show goTok.fam = 18 from rfl)], by rw [e, B_false (by decide)]⟩

theorem Stretch.isTxt : ev (σ 3) isText = 1 := by rw [H.at3.isTxt, B_true trivial]
theorem Stretch.tco : ev (σ 3) isTCO = 0 := by rw [H.at3.opens, B_false H.tag.1]

/-! ### the run mark, and the head of the text buffer -/

theorem Stretch.run_keeps : stepSt (goAt σ) 3 [pick 0 (cst 1)] (regVH 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437)) (S 1 4 0 2) = S 1 4 0 2 := by
  obtain ⟨_, _, _, g, h⟩ := H.go_marks
  funext r c
  by_cases hr : r = 0
  · subst hr
    rw [reg_write (b := 1) _ H.go_one (by rw [ev_append, g, h]; norm_num) (fun i hi => by rw [g, show i = 0 by omega]; simp [B]) c]
    exact (H.run c).symm
  · unfold stepSt
    rw [row0_on H.go_one, ite_eq_right (by simp [hr])]
    show fade (ev (goAt σ 3) []) * _ = _
    rw [ev_nil, fade_zero, one_mul]

omit H in
theorem Stretch.text_keeps {j x : ℕ} {h : HD} {v : VH} (hh : (headsOf 19)[j]? = some h) (hv : h.vh[x]? = some v) (τ : Vals) (h0 : τ 3 0 = 1) (hc : τ 3 capwId = 0) (ht : ev (τ 3) isTCO = 0) (T : St) :
    stepSt τ 3 h.k v T = T := by
  have hj : j = 0 := by have := (List.getElem?_eq_some_iff.mp hh).1; have : j < 1 := this; omega
  subst hj
  have e : textHead = h := Option.some.inj hh
  subst e
  rw [textHead_eq] at hv
  have hx : x < 2 := by have := (List.getElem?_eq_some_iff.mp hv).1; exact this
  have ab : v.a = smul 238 isTCO ∧ v.b = gateB (dim capwId) := by
    interval_cases x <;> (have := Option.some.inj hv; subst this; exact ⟨rfl, rfl⟩)
  refine stepSt_keep T ?_ ?_
  · rw [ab.2, ev_gateB h0, ev_dim, hc]; norm_num
  · rw [ab.1, ev_smul, ht, mul_zero]

/-! ### the states -/

theorem Stretch.state_go (n : ℕ) (hn : 3 ≤ n) (l j x : ℕ) (h : HD) (hh : (headsOf l)[j]? = some h) (v : VH) (hv : h.vh[x]? = some v) :
    resetAt S l j x n = stepSt (goAt σ) n h.k v (resetAt S l j x (n - 1)) := by
  have hm : h ∈ headsOf l := List.mem_of_getElem? hh
  have hv' : v ∈ h.vh := List.mem_of_getElem? hv
  have real := H.state n hn l j x h hh v hv
  obtain ⟨_, lk, lv⟩ := lagH_all (lagH_part l h hm)
  have later : n ≠ 3 → ∀ T, stepSt (goAt σ) n h.k v T = stepSt σ n h.k v T := fun h3 T =>
    stepSt_eq (fun c hc => chv_lag (lk c hc) h3) (fun c hc => chv_lag (lv v hv' c hc) h3) (by rw [goAt_ne h3]) (by rw [goAt_ne h3]) T
  by_cases sp : l = 1 ∧ (j = 2 ∨ j = 3) ∧ x = 0
  · -- a counter of a record
    obtain ⟨rfl, hj, rfl⟩ := sp
    have sp : (1 = 1 ∧ (j = 2 ∨ j = 3) ∧ 0 = 0) := ⟨rfl, hj, rfl⟩
    obtain ⟨g1, g2, g3, _, _⟩ := H.go_marks
    obtain ⟨reset, dest, eh, fr, r1, r0, rb⟩ : ∃ (reset : Form) (dest : ℕ), h = counterHead reset (neg reset ++ smul (-1) isText) dest ∧ S 1 j 0 2 = justReset ∧ ev (goAt σ 3) reset = 1 ∧ ev (σ 3) reset = 0 ∧
        ∀ m, 4 ≤ m → Bool01 (σ m) reset := by
      rcases hj with rfl | rfl
      · exact ⟨recStart, 303, (Option.some.inj hh).symm, H.fresh.1, g1, H.low _ (by decide), fun m hm => bool01_of (marks_of (H.feat m hm)).1⟩
      · exact ⟨vReset, 304, (Option.some.inj hh).symm, H.fresh.2, g2, H.low _ (by decide), fun m hm => bool01_of (marks_of (H.feat m hm)).2.1⟩
    subst eh
    have ev' : cntVH reset (neg reset ++ smul (-1) isText) dest = v := Option.some.inj hv
    subst ev'
    by_cases h3 : n = 3
    · subst h3
      rw [show resetAt S 1 j 0 3 = justReset from ite_eq_left ⟨sp, rfl⟩]
      exact (cnt_justReset H.go_one r1 (by rw [ev_wait H.go_one, r1, g3]; norm_num) _).symm
    · rw [resetAt_ne fun h => h3 h.2, later h3, real]
      by_cases h4 : n = 4
      · subst h4
        have o4 : σ 4 0 = 1 := by rw [H.feat 4 le_rfl 0 (by norm_num)]; simp [Chip.feat]
        rw [show resetAt S 1 j 0 (4 - 1) = justReset from ite_eq_left ⟨sp, rfl⟩]
        refine cnt_heals o4 (rb 4 le_rfl) (fun e => by rw [ev_wait o4, e, (marks_of (H.feat 4 le_rfl)).2.2.1]; norm_num) fun r c hr => ?_
        show S 1 j 0 3 r c = _
        rw [H.state 3 le_rfl 1 j 0 _ hh _ hv, show S 1 j 0 (3 - 1) = justReset from fr]
        exact cnt_waits H.one r0 (by rw [ev_wait H.one, r0, H.isTxt]; norm_num) _ r c hr
      · rw [resetAt_ne fun h => h4 (by have := h.2; omega)]
  · rw [resetAt_ne fun h => sp h.1, resetAt_ne fun h => sp h.1]
    by_cases h3 : n = 3
    · subst h3
      have off : offH h = true → S l j x 3 = stepSt (goAt σ) 3 h.k v (S l j x (3 - 1)) := fun o => by
        obtain ⟨_, ok, ov⟩ := offH_all o
        obtain ⟨o1, o2, o3, _⟩ := ov v hv'
        rw [real]
        exact (stepSt_eq (fun c hc => chv_off (ok c hc) 3) (fun c hc => chv_off (o1 c hc) 3) (ev_goAt o3 3) (ev_goAt o2 3) _).symm
      by_cases h1 : l = 1
      · subst h1
        have hj6 : j < 6 := (List.getElem?_eq_some_iff.mp hh).1
        have o1 := List.all_eq_true.mp offH1
        have get : ∀ k, k ∈ [0, 1, 5] → j = k → offH h = true := fun k hk e => by
          have := o1 k hk
          rw [show heads1[k]? = some h from e ▸ hh] at this; simpa using this
        have one_vh : h.vh.length = 1 → x = 0 := fun e => by have := (List.getElem?_eq_some_iff.mp hv).1; omega
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 5 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl | rfl
        · exact off (get 0 (by simp) rfl)
        · exact off (get 1 (by simp) rfl)
        · exact off (get 5 (by simp) rfl)
        · exact absurd ⟨rfl, Or.inl rfl, one_vh (by rw [← Option.some.inj hh]; rfl)⟩ sp
        · exact absurd ⟨rfl, Or.inr rfl, one_vh (by rw [← Option.some.inj hh]; rfl)⟩ sp
        · have eh : regHead 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437) = h := Option.some.inj hh
          subst eh
          obtain rfl : x = 0 := one_vh rfl
          have e : regVH 1 (fun _ => isGO) (isGO ++ isHALT) (fun _ => 437) = v := Option.some.inj hv
          subst e
          rw [real]
          exact (stepSt_closed H.one _ _ rfl rfl (H.low _ (by decide))).trans H.run_keeps.symm
      by_cases h19 : l = 19
      · subst h19
        rw [real, Stretch.text_keeps hh hv σ H.one H.capw0 H.tco, Stretch.text_keeps hh hv (goAt σ) H.go_one (by rw [goAt_three, asGo_off (by decide)]; exact H.capw0) (by rw [ev_goAt (by decide)]; exact H.tco)]
      · exact off (offH_part h1 h19 h hm)
    · rw [real, later h3]

/-! ### what the heads add -/

omit H in
/-- what a part adds to a value, when the forms of its queries and output gates read none of the exchanged values -/
theorem part_go {l : ℕ} (h1 : l ≠ 1) (n : ℕ) (T : ℕ → ℕ → St) (v : ℕ) : partOut (goAt σ) n (headsOf l) T v = partOut σ n (headsOf l) T v := by
  refine partOut_eq (fun g hg => ?_) T v
  by_cases h19 : l = 19
  · subst h19
    have e : g = textHead := by have : g ∈ [textHead] := hg; simpa using this
    have o := offH19
    simp only [Bool.and_eq_true, List.all_eq_true] at o
    subst e
    exact ⟨fun c hc => chv_off (o.1.1 c hc) n, fun w hw p hp => ev_goAt ((o.2 w hw).2 p hp) n⟩
  · obtain ⟨oq, _, ov⟩ := offH_all (offH_part h1 h19 g hg)
    exact ⟨fun c hc => chv_off (oq c hc) n, fun w hw p hp => ev_goAt ((ov w hw).2.2.2 p hp) n⟩

theorem Stretch.made_go (n : ℕ) (hn : 3 ≤ n) (l v : ℕ) (hm : madeBy l v) : goAt σ n v = partOut (goAt σ) n (headsOf l) (fun j x => resetAt S l j x n) v := by
  have real := H.made n hn l v hm
  by_cases h1 : l = 1
  · subst h1
    by_cases h3 : n = 3
    · subst h3
      obtain ⟨g1, g2, _, _, _⟩ := H.go_marks
      have s : ∀ j, j ≠ 2 → j ≠ 3 → resetAt S 1 j 0 3 = S 1 j 0 3 := fun j a b => resetAt_ne fun h => by have := h.1.2.1; omega
      by_cases c3 : v = 303
      · subst c3
        rw [show goAt σ 3 303 = 0 by rw [goAt_three]; rfl]
        exact ((part1_vals (goAt σ) 3 fun j x => resetAt S 1 j x 3).2.1.trans (cnt_read0 _ H.go_one g1)).symm
      by_cases c4 : v = 304
      · subst c4
        rw [show goAt σ 3 304 = 0 by rw [goAt_three]; rfl]
        exact ((part1_vals (goAt σ) 3 fun j x => resetAt S 1 j x 3).2.2.1.trans (cnt_read0 _ H.go_one g2)).symm
      have mk : marked v = false := by
        have hv : (286 ≤ v ∧ v < 305) ∨ v = 437 ∨ v = 438 := hm
        cases e : marked v with
        | false => rfl
        | true =>
          exfalso
          unfold marked at e
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at e
          omega
      rw [goAt_three, asGo_off mk, real]
      show partOut σ 3 heads1 _ v = partOut (goAt σ) 3 heads1 _ v
      rw [part1_out, part1_out]
      have q0 : ∀ c ∈ [pick 0 (cst 1)], chv σ 3 c = chv (goAt σ) 3 c := fun c hc => by rw [List.mem_singleton.mp hc]; exact (chv_off (by decide) 3).symm
      have q1 : ∀ c ∈ [pick 0 (neg isJR), pick 1 (neg isJR)], chv σ 3 c = chv (goAt σ) 3 c := fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact (chv_off (by decide) 3).symm
      have zr : ∀ (m : ℕ) (f : ℕ → Form) (g : Form) (d : ℕ → ℕ), ∀ p ∈ (regVH m f g d).z, ev (σ 3) p.2 = ev (goAt σ 3) p.2 := fun m f g d p hp => by
        have hp' : p ∈ tab m fun i => (2 + i, cst 128) := hp
        obtain ⟨i, _, rfl⟩ := mem_tab hp'
        exact (ev_goAt (by decide : offF (cst 128) = true) 3).symm
      have zc : ∀ (r s : Form) (d : ℕ), ∀ p ∈ (cntVH r s d).z, ev (σ 3) p.2 = ev (goAt σ 3) p.2 := fun r s d p hp => by
        have hp' : p ∈ [((2 : ℕ), cst 128)] := hp
        rw [List.mem_singleton.mp hp']; exact (ev_goAt (by decide : offF (cst 128) = true) 3).symm
      rw [s 0 (by norm_num) (by norm_num), s 1 (by norm_num) (by norm_num), s 4 (by norm_num) (by norm_num), s 5 (by norm_num) (by norm_num),
        vhOut_zero σ 3 _ (cntVH recStart (neg recStart ++ smul (-1) isText) 303) _ v (cnt_dest (Ne.symm c3)), vhOut_zero σ 3 _ (cntVH vReset (neg vReset ++ smul (-1) isText) 304) _ v (cnt_dest (Ne.symm c4)),
        vhOut_zero (goAt σ) 3 _ (cntVH recStart (neg recStart ++ smul (-1) isText) 303) _ v (cnt_dest (Ne.symm c3)), vhOut_zero (goAt σ) 3 _ (cntVH vReset (neg vReset ++ smul (-1) isText) 304) _ v (cnt_dest (Ne.symm c4)),
        vhOut_eq q0 (zr _ _ _ _) (S 1 0 0 3) v, vhOut_eq q1 (zc _ _ _) (S 1 1 0 3) v, vhOut_eq q0 (zr _ _ _ _) (S 1 4 0 3) v, vhOut_eq q0 (zr _ _ _ _) (S 1 5 0 3) v]
    · rw [goAt_ne h3, real, show (fun j x => resetAt S 1 j x n) = fun j x => S 1 j x n from funext fun j => funext fun x => resetAt_ne fun h => h3 h.2]
      refine (partOut_eq (fun g hg => ?_) _ v).symm
      obtain ⟨lq, _, _⟩ := lagH_all (lagH_part 1 g hg)
      exact ⟨fun c hc => chv_lag (lq c hc) h3, fun _ _ _ _ => by rw [goAt_ne h3]⟩
  · have hv : 305 ≤ v := by
      unfold madeBy at hm
      split at hm <;> first | exact absurd rfl h1 | omega | exact hm.elim
    have e : goAt σ n v = σ n v := by
      by_cases h3 : n = 3
      · subst h3; rw [goAt_three, asGo_off (unmarked hv)]
      · rw [goAt_ne h3]
    rw [e, part_go h1, real, show (fun j x => resetAt S l j x n) = fun j x => S l j x n from funext fun j => funext fun x => resetAt_ne fun h => h1 h.1.1]

/-- **The stretch behind a printed character is a run from a start token.** -/
theorem Stretch.trace : Trace (fun n => if n = 3 then goTok else tok n) (goAt σ) (resetAt S) where
  go := ite_eq_left rfl
  start n hn := by rw [goAt_ne (by omega)]; exact H.start n hn
  feat n hn v hv := by
    by_cases h3 : n = 3
    · subst h3; rw [goAt_three, ite_eq_left rfl]; exact H.go_feat hv.1
    · rw [goAt_ne h3, ite_eq_right h3]; exact H.feat n (by omega) v hv.1
  code n hn v hv := by
    by_cases h3 : n = 3
    · subst h3; rw [goAt_three, ite_eq_left rfl]; exact H.go_feat (by omega)
    · rw [goAt_ne h3, ite_eq_right h3]; exact H.feat n (by omega) v (by omega)
  ff n hn l := by
    by_cases h3 : n = 3
    · subst h3
      rw [goAt_three]
      have real := H.ff 3 le_rfl l
      have o1 : asGo (σ 3) 0 = 1 := by have := H.go_one; rwa [goAt_three] at this
      obtain ⟨g1, g2, g3, _, _⟩ := H.go_marks
      rw [goAt_three] at g1 g2 g3
      unfold nodesOf at real ⊢
      split at real
      · -- the first feed-forward part: the marks of the counters, the mark of a caught token
        intro d hd
        have ed := real d hd
        have back : ∀ v, σ 3 v = partOut σ 3 (headsOf 1) (fun j x => S 1 j x 3) v → v = 303 ∨ v = 304 → σ 3 v = 1 := fun v hv hc => by
          have a := H.at3
          obtain ⟨p1, p2, p3, p4⟩ := part1_vals σ 3 fun j x => S 1 j x 3
          rcases hc with rfl | rfl
          · rw [hv, show headsOf 1 = heads1 from rfl, p2]
            have z : ev (σ 3) recStart = 0 := H.low _ (by decide)
            have st : S 1 2 0 3 = stepSt σ 3 [pick 0 recStart, pick 1 (neg recStart)] (cntVH recStart (neg recStart ++ smul (-1) isText) 303) justReset := by
              have := H.state 3 le_rfl 1 2 0 _ rfl _ rfl; rw [show S 1 2 0 (3 - 1) = justReset from H.fresh.1] at this; exact this
            have r0 : CntRow (S 1 2 0 3) 0 := fun c => by rw [st, cnt_waits H.one z (by rw [ev_wait H.one, z, H.isTxt]; norm_num) _ 0 c (by norm_num)]; simp [justReset]
            rw [cnt_read H.one r0 (fun _ => fun c => by rw [st]; exact cnt_still_row H.one z _ c) (Or.inl z), ite_eq_right (by rw [z]; norm_num)]; norm_num
          · rw [hv, show headsOf 1 = heads1 from rfl, p3]
            have z : ev (σ 3) vReset = 0 := H.low _ (by decide)
            have st : S 1 3 0 3 = stepSt σ 3 [pick 0 vReset, pick 1 (neg vReset)] (cntVH vReset (neg vReset ++ smul (-1) isText) 304) justReset := by
              have := H.state 3 le_rfl 1 3 0 _ rfl _ rfl; rw [show S 1 3 0 (3 - 1) = justReset from H.fresh.2] at this; exact this
            have r0 : CntRow (S 1 3 0 3) 0 := fun c => by rw [st, cnt_waits H.one z (by rw [ev_wait H.one, z, H.isTxt]; norm_num) _ 0 c (by norm_num)]; simp [justReset]
            rw [cnt_read H.one r0 (fun _ => fun c => by rw [st]; exact cnt_still_row H.one z _ c) (Or.inl z), ite_eq_right (by rw [z]; norm_num)]; norm_num
        have x3 : ev (σ 3) xj = 1 := by show ev (σ 3) (dim 303) = 1; rw [ev_dim]; exact back 303 (H.made 3 le_rfl 1 303 (Or.inl (by omega))) (Or.inl rfl)
        have x4 : ev (σ 3) xv = 1 := by show ev (σ 3) (dim 304) = 1; rw [ev_dim]; exact back 304 (H.made 3 le_rfl 1 304 (Or.inl (by omega))) (Or.inr rfl)
        unfold nodes2 at hd
        simp only [List.mem_append] at hd
        rcases hd with ((hd | hd) | hd) | hd
        · exact eqn_off (List.all_eq_true.mp off_cnt d hd) ed
        · obtain ⟨m, hm, hd⟩ := (mem_cat 66).mp hd
          rw [List.mem_singleton.mp hd]
          have v0 := jt_val H.one real (j := 0) (Or.inr ⟨H.low _ (by decide), by rw [x3]; norm_num⟩) m hm
          unfold Eqn
          rw [asGo_off (unmarked (by show 305 ≤ 368 + m; omega)), v0, evS_thermo o1 (n := 0) (Or.inl ⟨g1, rfl⟩)]; norm_num
        · obtain ⟨m, hm, hd⟩ := (mem_cat 3).mp hd
          rw [List.mem_singleton.mp hd]
          have v0 := vt_val H.one real (v := 0) (Or.inr ⟨H.low _ (by decide), by rw [x4]; norm_num⟩) m hm
          unfold Eqn
          rw [asGo_off (unmarked (by show 305 ≤ 434 + m; omega)), v0, evS_thermo o1 (n := 0) (Or.inl ⟨g2, rfl⟩)]; norm_num
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · unfold Eqn
            have a0 : ev (asGo (σ 3)) armed = B False := by rw [ev_off (by decide), H.armed0, B_false id]
            have t0 : ev (asGo (σ 3)) isTCO = B False := by rw [ev_off (by decide), H.tco, B_false id]
            rw [asGo_off (by decide), H.capw0, Says.gate o1 (.cons (show ev (asGo (σ 3)) isText = B False by rw [g3, B_false id]) (.cons a0 (.one (Says.ev_not o1 t0))))]; simp [B]
          · exact eqn_off off_owner ed
      · exact eqns_off off4 real
      · exact eqns_off off8 real
      · exact eqns_off off10 real
      · exact eqns_off off12 real
      · exact eqns_off off14 real
      · exact eqns_off off16 real
      · exact eqns_off off18 real
      · exact eqns_off off20 real
      · intro d hd; simp at hd
    · rw [goAt_ne h3]; exact H.ff n hn l
  state n hn l j x h hh v hv := H.state_go n hn l j x h hh v hv
  made n hn l v hm := H.made_go n hn l v hm
  rom n hn b hb := by
    have real := H.rom n hn b hb
    rw [part_go (by norm_num), show (fun j x => resetAt S 7 j x n) = fun j x => S 7 j x n from funext fun j => funext fun x => resetAt_ne fun h => absurd h.1.1 (by norm_num)]
    by_cases h3 : n = 3
    · subst h3; rw [goAt_three, asGo_off (unmarked (by omega)), asGo_off (unmarked (by omega))]; exact real
    · rw [goAt_ne h3]; exact real
  ram n hn i hi := by
    have real := H.ram n hn i hi
    rw [part_go (by norm_num), show (fun j x => resetAt S 15 j x n) = fun j x => S 15 j x n from funext fun j => funext fun x => resetAt_ne fun h => absurd h.1.1 (by norm_num)]
    by_cases h3 : n = 3
    · subst h3; rw [goAt_three, asGo_off (unmarked (by omega)), asGo_off (unmarked (by omega))]; exact real
    · rw [goAt_ne h3]; exact real

end

end Chip
