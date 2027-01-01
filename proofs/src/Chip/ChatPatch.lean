/-
Chip.ChatPatch: the stretch of a run behind a printed character is a run from a start token.  The character is a token of the text, but the record behind it begins as behind a start token: the run flag is on, and the counters of
the record were reset by the token that printed the character.  So a start token can be put in its place: every value that anything reads stays the same (`marked`, and the checks of Chip.ChatOffA to ChatOffC), and the two counters,
which differ in one row, agree again behind the next token.  Every theorem about runs then holds for the stretch.
-/
import Chip.ChatOffA
import Chip.ChatOffB
import Chip.ChatOffC
import Chip.Between

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### values that nobody reads may be exchanged -/

/-- the start token -/
def goTok : Tok := ⟨M.fGO, 0⟩

/-- the values at a start token in the place of a printed character -/
noncomputable def asGo (τ : Val) : Val := fun v => if marked v = true then (if v = 303 ∨ v = 304 then 0 else feat goTok v) else τ v
/-- the values of a run with a start token at position 3 -/
noncomputable def goAt (σ : Vals) : Vals := fun n => if n = 3 then asGo (σ 3) else σ n

theorem asGo_off {τ : Val} {v : ℕ} (h : marked v = false) : asGo τ v = τ v := by unfold asGo; rw [h]; simp
theorem goAt_three (σ : Vals) : goAt σ 3 = asGo (σ 3) := ite_eq_left rfl
theorem goAt_ne {σ : Vals} {n : ℕ} (h : n ≠ 3) : goAt σ n = σ n := ite_eq_right h

theorem ev_off {τ : Val} {f : Form} (h : offF f = true) : ev (asGo τ) f = ev τ f := by
  induction f with
  | nil => rfl
  | cons p f ih =>
    obtain ⟨d, c⟩ := p
    unfold offF at h ih
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [ev_cons, ev_cons, ih h.2, asGo_off (by simpa using h.1)]

theorem ev_goAt {σ : Vals} {f : Form} (h : offF f = true) (n : ℕ) : ev (goAt σ n) f = ev (σ n) f := by
  by_cases hn : n = 3
  · subst hn; rw [goAt_three]; exact ev_off h
  · rw [goAt_ne hn]

theorem evS_off {τ : Val} {us : List U} (h : (us.all fun u => offF u.a && offF u.b) = true) : evS (asGo τ) us = evS τ us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [evS_cons, evS_cons, ih h.2]
    unfold evU
    rw [ev_off h.1.1, ev_off h.1.2]

theorem eqn_off {τ : Val} {d : Node} (h : offN d = true) (e : Eqn τ d) : Eqn (asGo τ) d := by
  unfold offN at h
  rw [Bool.and_eq_true] at h
  unfold Eqn at e ⊢
  rw [asGo_off (by simpa using h.1), evS_off h.2]; exact e

theorem eqns_off {τ : Val} {ds : List Node} (h : ds.all offN = true) (e : Eqns τ ds) : Eqns (asGo τ) ds := fun d hd => eqn_off (List.all_eq_true.mp h d hd) (e d hd)

theorem chv_off {σ : Vals} {c : Ch} (h : offC c = true) (n : ℕ) : chv (goAt σ) n c = chv σ n c := by
  unfold chv; rw [ev_goAt h, ev_goAt h, ev_goAt h, ev_goAt h]
theorem chv_lag {σ : Vals} {c : Ch} (h : lagC c = true) {n : ℕ} (hn : n ≠ 3) : chv (goAt σ) n c = chv σ n c := by
  unfold lagC at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact chv_off h n
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold chv tapAt
    rw [h.1.1, h.1.2, h.2, goAt_ne hn]; simp

/-! ### the same channels give the same state and the same read -/

section
variable {σ σ' : Vals} {n : ℕ}

theorem rowsOn_eq {cs : List Ch} (h : ∀ c ∈ cs, chv σ' n c = chv σ n c) : rowsOn σ' n cs = rowsOn σ n cs := by
  unfold rowsOn
  rw [List.filter_congr fun c hc => by rw [h c hc]]

theorem newRow_eq {vs : List Ch} (h : ∀ c ∈ vs, chv σ' n c = chv σ n c) (c : ℕ) : newRow σ' n vs c = newRow σ n vs c := by
  unfold newRow
  cases e : vs.find? fun v => Nat.beq v.i c with
  | none => rfl
  | some v => simp only; rw [h v (List.mem_of_find?_eq_some e)]

theorem stepSt_eq {ks : List Ch} {h : VH} (hk : ∀ c ∈ ks, chv σ' n c = chv σ n c) (hv : ∀ c ∈ h.v, chv σ' n c = chv σ n c) (hb : ev (σ' n) h.b = ev (σ n) h.b) (ha : ev (σ' n) h.a = ev (σ n) h.a) (S : St) :
    stepSt σ' n ks h S = stepSt σ n ks h S := by
  funext r c
  unfold stepSt
  rw [rowsOn_eq hk, newRow_eq hv, hb, ha]

theorem vhOut_eq {qs : List Ch} {h : VH} (hq : ∀ c ∈ qs, chv σ' n c = chv σ n c) (hz : ∀ p ∈ h.z, ev (σ' n) p.2 = ev (σ n) p.2) (S : St) (v : ℕ) : vhOut σ' n qs h S v = vhOut σ n qs h S v := by
  unfold vhOut
  congr 1
  refine List.map_congr_left fun o _ => ?_
  have : ev (σ' n) ((h.z.find? fun z => Nat.beq z.1 o.1).getD (0, [])).2 = ev (σ n) ((h.z.find? fun z => Nat.beq z.1 o.1).getD (0, [])).2 := by
    cases e : h.z.find? fun z => Nat.beq z.1 o.1 with
    | none => rfl
    | some z => exact hz z (List.mem_of_find?_eq_some e)
  rw [this, rowsOn_eq hq]

theorem numbered_same {α β : Type} {f g : ℕ → α → β} (l : List α) (k : ℕ) (h : ∀ i, ∀ a ∈ l, f i a = g i a) : numbered f k l = numbered g k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [numbered_cons, numbered_cons, h k a List.mem_cons_self, ih (k + 1) fun i b hb => h i b (List.mem_cons_of_mem _ hb)]

theorem partOut_eq {hs : List HD} (h : ∀ g ∈ hs, (∀ c ∈ g.q, chv σ' n c = chv σ n c) ∧ ∀ v ∈ g.vh, ∀ p ∈ v.z, ev (σ' n) p.2 = ev (σ n) p.2) (S : ℕ → ℕ → St) (v : ℕ) :
    partOut σ' n hs S v = partOut σ n hs S v := by
  unfold partOut hdOut
  congr 1
  refine numbered_same hs 0 fun j g hg => ?_
  congr 1
  exact numbered_same g.vh 0 fun x w hw => vhOut_eq (h g hg).1 ((h g hg).2 w hw) _ _

end

/-- what the check of a head says -/
theorem offH_all {h : HD} (hh : offH h = true) : (∀ c ∈ h.q, offC c = true) ∧ (∀ c ∈ h.k, offC c = true) ∧ ∀ v ∈ h.vh, (∀ c ∈ v.v, offC c = true) ∧ offF v.a = true ∧ offF v.b = true ∧ ∀ p ∈ v.z, offF p.2 = true := by
  unfold offH at hh
  simp only [Bool.and_eq_true, List.all_eq_true] at hh
  refine ⟨hh.1.1, hh.1.2, fun v hv => ?_⟩
  have := hh.2 v hv
  unfold offV at this
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
theorem lagH_all {h : HD} (hh : lagH h = true) : (∀ c ∈ h.q, lagC c = true) ∧ (∀ c ∈ h.k, lagC c = true) ∧ ∀ v ∈ h.vh, ∀ c ∈ v.v, lagC c = true := by
  unfold lagH at hh
  simp only [Bool.and_eq_true, List.all_eq_true] at hh
  exact ⟨hh.1.1, hh.1.2, hh.2⟩
theorem offC_lag {c : Ch} (h : offC c = true) : lagC c = true := by unfold offC at h; unfold lagC; rw [h, Bool.true_or]
theorem offH_lag {h : HD} (hh : offH h = true) : lagH h = true := by
  obtain ⟨a, b, c⟩ := offH_all hh
  unfold lagH
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨fun x hx => offC_lag (a x hx), fun x hx => offC_lag (b x hx)⟩, fun v hv x hx => offC_lag ((c v hv).1 x hx)⟩

/-- the parts whose heads read none of the values -/
theorem offH_part {l : ℕ} (h1 : l ≠ 1) (h19 : l ≠ 19) : ∀ h ∈ headsOf l, offH h = true := by
  unfold headsOf
  split
  · exact absurd rfl h1
  · exact List.all_eq_true.mp offH3
  · exact List.all_eq_true.mp offH5
  · exact List.all_eq_true.mp offH7
  · exact List.all_eq_true.mp offH9
  · exact List.all_eq_true.mp offH11
  · exact List.all_eq_true.mp offH13
  · exact List.all_eq_true.mp offH15
  · exact List.all_eq_true.mp offH17
  · exact absurd rfl h19
  · intro h hh; simp at hh
theorem lagH_part (l : ℕ) : ∀ h ∈ headsOf l, lagH h = true := by
  by_cases h1 : l = 1
  · subst h1; exact List.all_eq_true.mp lag1
  by_cases h19 : l = 19
  · subst h19; exact List.all_eq_true.mp lag19
  exact fun h hh => offH_lag (offH_part h1 h19 h hh)

/-- the code of the next token does not depend on the exchanged values -/
theorem tells_off {τ : Val} {t : Tok} : Tells (asGo τ) t ↔ Tells τ t := by
  unfold Tells
  have e : ∀ i, i < 21 → evS (asGo τ) (exitU i) = evS τ (exitU i) := fun i hi => evS_off (List.all_eq_true.mp off_exit i (List.mem_range.mpr hi))
  constructor <;> intro h i hi
  · rw [← e i hi]; exact h i hi
  · rw [e i hi]; exact h i hi

end Chip
