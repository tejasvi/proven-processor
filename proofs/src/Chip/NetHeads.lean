/-
Chip.NetHeads: the stored rows of a head that passed the check compute what the named head computes.
-/
import Chip.Net

open scoped BigOperators

namespace Chip

/-! ### rows -/

theorem val16_int {b : ℕ} {t : ℤ} (h : ival b = t * 2 ^ 133) : val16 b = t := by
  unfold val16; rw [h]; push_cast; rw [mul_div_assoc]; norm_num
theorem val16_zero : val16 0 = 0 := by
  have : ival 0 = 0 * 2 ^ 133 := by decide
  have := val16_int this; simpa using this

theorem chkTaps_sound {ts : List ℤ} {bs : List ℕ} (h : chkTaps ts bs = true) (k : ℕ) : val16 (bs.getD k 0) = ((ts.getD k 0 : ℤ) : ℚ) := by
  induction ts generalizing bs k with
  | nil =>
    unfold chkTaps at h
    have : bs.getD k 0 = 0 := by
      by_cases hk : k < bs.length
      · have := List.all_eq_true.mp h (bs[k]) (List.getElem_mem hk)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact Nat.eq_of_beq_eq_true this
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this, val16_zero]; simp
  | cons t ts ih =>
    cases bs with
    | nil => simp [chkTaps] at h
    | cons b bs =>
      unfold chkTaps at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      cases k with
      | zero => simpa using val16_int h1
      | succ k =>
        cases ts with
        | nil =>
          have : bs = [] := by simpa using h2
          subst this; simpa using val16_zero
        | cons t' ts => simpa using ih h2 k

/-- the stored row `r` is the named row `n` -/
structure RowOk (own slot : ℕ → ℕ) (n : NRow) (r : RRow) : Prop where
  tag : r.tag = n.tag
  i : r.i = n.i
  taps : ∀ k, val16 (r.taps.getD k 0) = ((n.taps.getD k 0 : ℤ) : ℚ)
  form : n.tag < 10 → same (conv own r.es) (smul (2 ^ 170) n.f) = true
  out : 10 ≤ n.tag → ∃ v w b, n.f = [(v, w)] ∧ r.es = [(slot v, b)] ∧ 62 ≤ slot v ∧ val16 b = ((w : ℤ) : ℚ)

theorem chkRow_sound {own slot : ℕ → ℕ} {n : NRow} {r : RRow} (h : chkRow own slot n r = true) : RowOk own slot n r := by
  unfold chkRow at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨(Nat.eq_of_beq_eq_true h1).symm, (Nat.eq_of_beq_eq_true h2).symm, chkTaps_sound h3, fun ht => ?_, fun ht => ?_⟩
  · rw [show Nat.blt n.tag 10 = true by rw [Nat.blt_eq]; exact ht, Bool.cond_true] at h4; exact h4
  · rw [show Nat.blt n.tag 10 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, Bool.cond_false] at h4
    unfold chkOut at h4
    split at h4
    · rename_i v w s b hf he
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      obtain ⟨⟨a, b'⟩, c⟩ := h4
      have := Nat.eq_of_beq_eq_true a
      subst this
      exact ⟨v, w, b, hf, he, Nat.le_of_ble_eq_true b', val16_int c⟩
    · simp at h4

theorem chkRows_sound {own slot : ℕ → ℕ} {ns : List NRow} {rs : List RRow} (h : chkRows own slot ns rs = true) : List.Forall₂ (RowOk own slot) ns rs := by
  induction ns generalizing rs with
  | nil => cases rs with
    | nil => exact .nil
    | cons r rs => simp [chkRows] at h
  | cons n ns ih => cases rs with
    | nil => simp [chkRows] at h
    | cons r rs =>
      simp only [chkRows, Bool.and_eq_true] at h
      exact .cons (chkRow_sound h.1) (ih h.2)

/-- the named rows of one matrix -/
def kindN (t : ℕ) (ns : List NRow) : List NRow := ns.filter fun n => Nat.beq n.tag t

theorem kind_ok {own slot : ℕ → ℕ} {ns : List NRow} {rs : List RRow} (h : List.Forall₂ (RowOk own slot) ns rs) (t : ℕ) :
    List.Forall₂ (RowOk own slot) (kindN t ns) (kind t rs) := by
  induction h with
  | nil => exact .nil
  | cons h hs ih =>
    unfold kindN kind at ih ⊢
    rw [List.filter_cons, List.filter_cons, h.tag]
    split
    · exact .cons h ih
    · exact ih

theorem kindN_append (t : ℕ) (a b : List NRow) : kindN t (a ++ b) = kindN t a ++ kindN t b := List.filter_append ..
theorem kindN_same (t : ℕ) (ns : List NRow) (h : ∀ n ∈ ns, n.tag = t) : kindN t ns = ns := by
  unfold kindN; exact List.filter_eq_self.mpr fun n hn => by rw [h n hn]; exact Nat.beq_refl t
theorem kindN_other (t : ℕ) (ns : List NRow) (h : ∀ n ∈ ns, n.tag ≠ t) : kindN t ns = [] := by
  unfold kindN; exact List.filter_eq_nil_iff.mpr fun n hn hb => h n hn (Nat.eq_of_beq_eq_true hb)

/-- the parts of the rows of a value head -/
theorem kindN_vh (x : ℕ) (hx : x < 2) (v : VH) :
    kindN (2 + x) (vhRows x v) = v.v.map (chRow (2 + x)) ∧ kindN (4 + x) (vhRows x v) = v.z.map (fun p => ⟨4 + x, p.1, [], p.2⟩) ∧
      kindN (6 + x) (vhRows x v) = [⟨6 + x, 0, [], v.a⟩] ∧ kindN (8 + x) (vhRows x v) = [⟨8 + x, 0, [], v.b⟩] ∧
      kindN (10 + x) (vhRows x v) = v.out.map (fun p => ⟨10 + x, p.1, [], [(p.2.1, p.2.2)]⟩) ∧
      ∀ t, t < 2 ∨ (∃ y, y < 2 ∧ y ≠ x ∧ (t = 2 + y ∨ t = 4 + y ∨ t = 6 + y ∨ t = 8 + y ∨ t = 10 + y)) → kindN t (vhRows x v) = [] := by
  have t1 : ∀ n ∈ v.v.map (chRow (2 + x)), n.tag = 2 + x := by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; rfl
  have t2 : ∀ n ∈ v.z.map (fun p => (⟨4 + x, p.1, [], p.2⟩ : NRow)), n.tag = 4 + x := by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; rfl
  have t3 : ∀ n ∈ v.out.map (fun p => (⟨10 + x, p.1, [], [(p.2.1, p.2.2)]⟩ : NRow)), n.tag = 10 + x := by
    intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; rfl
  have mid : ([⟨6 + x, 0, [], v.a⟩, ⟨8 + x, 0, [], v.b⟩] : List NRow) = [⟨6 + x, 0, [], v.a⟩] ++ [⟨8 + x, 0, [], v.b⟩] := rfl
  unfold vhRows
  rw [mid]
  simp only [kindN_append]
  have s6 : ∀ n ∈ ([⟨6 + x, 0, [], v.a⟩] : List NRow), n.tag = 6 + x := by intro n hn; rw [List.mem_singleton.mp hn]
  have s8 : ∀ n ∈ ([⟨8 + x, 0, [], v.b⟩] : List NRow), n.tag = 8 + x := by intro n hn; rw [List.mem_singleton.mp hn]
  have o : ∀ (t u : ℕ) (l : List NRow), (∀ n ∈ l, n.tag = u) → u ≠ t → kindN t l = [] := fun t u l h hne => kindN_other t l fun n hn => by rw [h n hn]; exact hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kindN_same _ _ t1, o _ _ _ t2 (by omega), o _ _ _ s6 (by omega), o _ _ _ s8 (by omega), o _ _ _ t3 (by omega)]; simp
  · rw [o _ _ _ t1 (by omega), kindN_same _ _ t2, o _ _ _ s6 (by omega), o _ _ _ s8 (by omega), o _ _ _ t3 (by omega)]; simp
  · rw [o _ _ _ t1 (by omega), o _ _ _ t2 (by omega), kindN_same _ _ s6, o _ _ _ s8 (by omega), o _ _ _ t3 (by omega)]; simp
  · rw [o _ _ _ t1 (by omega), o _ _ _ t2 (by omega), o _ _ _ s6 (by omega), kindN_same _ _ s8, o _ _ _ t3 (by omega)]; simp
  · rw [o _ _ _ t1 (by omega), o _ _ _ t2 (by omega), o _ _ _ s6 (by omega), o _ _ _ s8 (by omega), kindN_same _ _ t3]; simp
  · intro t ht
    have ne : 2 + x ≠ t ∧ 4 + x ≠ t ∧ 6 + x ≠ t ∧ 8 + x ≠ t ∧ 10 + x ≠ t := by
      rcases ht with ht | ⟨y, hy, hyx, ht⟩ <;> omega
    rw [o _ _ _ t1 ne.1, o _ _ _ t2 ne.2.1, o _ _ _ s6 ne.2.2.1, o _ _ _ s8 ne.2.2.2.1, o _ _ _ t3 ne.2.2.2.2]; rfl

/-- a key head has one or two value heads -/
def small (h : HD) : Bool := Nat.beq h.vh.length 1 || Nat.beq h.vh.length 2

/-- the rows of a head by matrix -/
theorem kindN_hd (h : HD) (hs : small h = true) :
    kindN 0 (hdRows h) = h.q.map (chRow 0) ∧ kindN 1 (hdRows h) = h.k.map (chRow 1) ∧
      (∀ x v, h.vh[x]? = some v → ∀ t, (t = 2 + x ∨ t = 4 + x ∨ t = 6 + x ∨ t = 8 + x ∨ t = 10 + x) → kindN t (hdRows h) = kindN t (vhRows x v)) ∧
      (h.vh.length = 1 → kindN 11 (hdRows h) = []) := by
  have q : ∀ n ∈ h.q.map (chRow 0), n.tag = 0 := by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; rfl
  have k : ∀ n ∈ h.k.map (chRow 1), n.tag = 1 := by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; rfl
  have o : ∀ (t u : ℕ) (l : List NRow), (∀ n ∈ l, n.tag = u) → u ≠ t → kindN t l = [] := fun t u l h hne => kindN_other t l fun n hn => by rw [h n hn]; exact hne
  have hl : h.vh.length = 1 ∨ h.vh.length = 2 := by
    unfold small at hs; simp only [Bool.or_eq_true] at hs
    exact hs.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  have e0 : ∀ x v, x < 2 → ∀ t, t < 2 → kindN t (vhRows x v) = [] := fun x v hx t ht => (kindN_vh x hx v).2.2.2.2.2 t (Or.inl ht)
  have ex : ∀ x v y, x < 2 → y < 2 → y ≠ x → ∀ t, (t = 2 + y ∨ t = 4 + y ∨ t = 6 + y ∨ t = 8 + y ∨ t = 10 + y) → kindN t (vhRows x v) = [] :=
    fun x v y hx hy hne t ht => (kindN_vh x hx v).2.2.2.2.2 t (Or.inr ⟨y, hy, hne, ht⟩)
  unfold hdRows
  rcases hl with hl | hl
  · obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hl
    simp only [hv, numbered, List.flatten_cons, List.flatten_nil, List.append_nil, kindN_append]
    refine ⟨?_, ?_, fun x w hw t ht => ?_, fun _ => ?_⟩
    · rw [kindN_same _ _ q, o _ _ _ k (by omega), e0 0 v (by omega) 0 (by omega)]; simp
    · rw [o _ _ _ q (by omega), kindN_same _ _ k, e0 0 v (by omega) 1 (by omega)]; simp
    · have : x = 0 := by by_contra hx; rw [List.getElem?_eq_none (by simp; omega)] at hw; simp at hw
      subst this
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw
      rw [o _ _ _ q (by omega), o _ _ _ k (by omega)]; rfl
    · rw [o _ _ _ q (by omega), o _ _ _ k (by omega), ex 0 v 1 (by omega) (by omega) (by omega) 11 (by omega)]; rfl
  · obtain ⟨v, v', hv⟩ := List.length_eq_two.mp hl
    simp only [hv, numbered, List.flatten_cons, List.flatten_nil, List.append_nil, kindN_append]
    refine ⟨?_, ?_, fun x w hw t ht => ?_, fun h1 => by simp at h1⟩
    · rw [kindN_same _ _ q, o _ _ _ k (by omega), e0 0 v (by omega) 0 (by omega), e0 (0 + 1) v' (by omega) 0 (by omega)]; simp
    · rw [o _ _ _ q (by omega), kindN_same _ _ k, e0 0 v (by omega) 1 (by omega), e0 (0 + 1) v' (by omega) 1 (by omega)]; simp
    · have hx : x < 2 := by by_contra hx; rw [List.getElem?_eq_none (by simp; omega)] at hw; simp at hw
      rw [o _ _ _ q (by omega), o _ _ _ k (by omega)]
      interval_cases x
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw
        rw [ex (0 + 1) v' 0 (by omega) (by omega) (by omega) t ht]; simp
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hw; subst hw
        rw [ex 0 v 1 (by omega) (by omega) (by omega) t ht]; simp

/-! ### what they compute -/

section
variable {own slot : ℕ → ℕ} {x : ℕ → Col} {σ : Vals}

/-- every stored row that is a named form has the value of that form on the stream `y` -/
def Agree (own : ℕ → ℕ) (y : Col) (τ : Val) : Prop := ∀ (es : List (ℕ × ℕ)) (f : Form), same (conv own es) (smul (2 ^ 170) f) = true → rdot y es = ev τ f

/-- a stream that is 0 everywhere, as at a position without a token, agrees with values that are all 0 -/
theorem agree_zero {y : Col} {τ : Val} (hy : ∀ s, y s = 0) (ht : ∀ v, τ v = 0) : Agree own y τ := by
  intro es f h
  clear h
  have a : rdot y es = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih => obtain ⟨s, b⟩ := e; unfold rdot; rw [hy, ih]; simp
  have b : ev τ f = 0 := by
    induction f with
    | nil => simp
    | cons p f ih => obtain ⟨d, c⟩ := p; rw [ev_cons, ht, ih]; simp
  rw [a, b]

/-- a stored row times the normalised stream is the named form -/
theorem _root_.Chip.Holds.agree {y : Col} {τ : Val} (H : Holds own y τ) : Agree own y τ := by
  intro es f h
  rw [rdot_conv H, ev_same τ _ _ h, ev_smul]; push_cast; rw [mul_comm, mul_div_assoc]; norm_num

variable {n : ℕ} (H : ∀ k, k < 4 → Agree own (x (n - k)) (σ (n - k)))
include H

theorem chan_eq {t : ℕ} (ht : t < 10) {c : Ch} {r : RRow} (h : RowOk own slot (chRow t c) r) : chan x n r = chv σ n c := by
  have f := h.form ht
  have H0 := H 0 (by omega)
  rw [Nat.sub_zero] at H0
  unfold chan chv tapAt
  rw [h.taps 0, h.taps 1, h.taps 2, h.taps 3, H0 _ _ f, H 1 (by omega) _ _ f, H 2 (by omega) _ _ f,
    H 3 (by omega) _ _ f]
  rfl

theorem onR_eq {t : ℕ} (ht : t < 10) {cs : List Ch} {rs : List RRow} (h : List.Forall₂ (RowOk own slot) (cs.map (chRow t)) rs) : onR x n rs = rowsOn σ n cs := by
  induction cs generalizing rs with
  | nil => cases h; rfl
  | cons c cs ih =>
    cases h with
    | cons h hs =>
      have i := ih hs
      unfold onR rowsOn at i ⊢
      rw [List.filter_cons, List.filter_cons, chan_eq H ht h]
      split
      · rw [List.map_cons, List.map_cons, i, h.i]; rfl
      · exact i

theorem newR_eq {t : ℕ} (ht : t < 10) {cs : List Ch} {rs : List RRow} (h : List.Forall₂ (RowOk own slot) (cs.map (chRow t)) rs) (c : ℕ) :
    newR x n rs c = newRow σ n cs c := by
  induction cs generalizing rs with
  | nil => cases h; rfl
  | cons d cs ih =>
    cases h with
    | cons h hs =>
      have i := ih hs
      unfold newR newRow at i ⊢
      have hi : ∀ r : RRow, RowOk own slot (chRow t d) r → r.i = d.i := fun r h => h.i
      rw [List.find?_cons, List.find?_cons, hi _ h]
      cases hb : Nat.beq d.i c
      · simp only []; exact i
      · simp only []; rw [chan_eq H ht h]

omit H in
theorem formR_eq {y : Col} {τ : Val} (H0 : Agree own y τ) {t : ℕ} (ht : t < 10) {zs : List (ℕ × Form)} {rs : List RRow}
    (h : List.Forall₂ (RowOk own slot) (zs.map fun p => ⟨t, p.1, [], p.2⟩) rs) (c : ℕ) :
    formR y rs c = ev τ ((zs.find? fun z => Nat.beq z.1 c).getD (0, [])).2 := by
  induction zs generalizing rs with
  | nil => cases h; unfold formR; simp
  | cons z zs ih =>
    cases h with
    | cons h hs =>
      have i := ih hs
      unfold formR at i ⊢
      have hi : ∀ r : RRow, RowOk own slot ⟨t, z.1, [], z.2⟩ r → r.i = z.1 := fun r h => h.i
      rw [List.find?_cons, List.find?_cons, hi _ h]
      cases hb : Nat.beq z.1 c
      · simp only []; exact i
      · simp only []; rw [H0 _ _ (h.form ht)]; rfl

variable {h : HD} (hs : small h = true) {rs : List RRow} (hr : chkRows own slot (hdRows h) rs = true)
include hs hr

/-- the state after a position -/
theorem stepR_eq {w : ℕ} {v : VH} (hv : h.vh[w]? = some v) (hw : w < 2) (S : St) : stepR x n rs w S = stepSt σ n h.k v S := by
  have F := chkRows_sound hr
  obtain ⟨_, n1, nv, _⟩ := kindN_hd h hs
  obtain ⟨v2, _, v6, v8, _, _⟩ := kindN_vh w hw v
  have k1 := kind_ok F 1; rw [n1] at k1
  have k2 := kind_ok F (2 + w); rw [nv w v hv _ (Or.inl rfl), v2] at k2
  have k6 := kind_ok F (6 + w); rw [nv w v hv _ (by omega), v6] at k6
  have k8 := kind_ok F (8 + w); rw [nv w v hv _ (by omega), v8] at k8
  have H0 := H 0 (by omega)
  have f6 := formR_eq H0 (by omega) (zs := [(0, v.a)]) k6 0
  have f8 := formR_eq H0 (by omega) (zs := [(0, v.b)]) k8 0
  have z : ∀ f : Form, (([(0, f)] : List (ℕ × Form)).find? fun z => Nat.beq z.1 0).getD (0, []) = (0, f) := fun f => rfl
  rw [z] at f6 f8
  funext r c
  unfold stepR stepSt
  simp only [Nat.sub_zero] at f6 f8
  rw [onR_eq H (by omega) k1, newR_eq H (by omega) k2, f6, f8]

/-- what a value head adds to the column of a value that no other value shares -/
theorem addR_eq {w : ℕ} {v : VH} (hv : h.vh[w]? = some v) (hw : w < 2) (S : St) {d : ℕ} (inj : ∀ o ∈ v.out, slot o.2.1 = slot d → o.2.1 = d) :
    addR x n rs w S (slot d) = vhOut σ n h.q v S d := by
  have F := chkRows_sound hr
  obtain ⟨n0, _, nv, _⟩ := kindN_hd h hs
  obtain ⟨_, v4, _, _, v10, _⟩ := kindN_vh w hw v
  have k0 := kind_ok F 0; rw [n0] at k0
  have k4 := kind_ok F (4 + w); rw [nv w v hv _ (by omega), v4] at k4
  have k10 := kind_ok F (10 + w); rw [nv w v hv _ (by omega), v10] at k10
  have H0 := H 0 (by omega)
  simp only [Nat.sub_zero] at H0
  unfold addR vhOut
  rw [onR_eq H (by omega) k0]
  generalize kind (10 + w) rs = os at k10
  generalize v.out = outs at k10 inj
  induction outs generalizing os with
  | nil => cases k10; rfl
  | cons o outs ih =>
    cases k10 with
    | cons a as =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih _ as (fun o ho => inj o (List.mem_cons_of_mem _ ho))]
      congr 1
      obtain ⟨u, z, b, e1, e2, _, e3⟩ := a.out (by show 10 ≤ 10 + w; omega)
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e1
      obtain ⟨e1, e1'⟩ := e1
      rw [e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, a.i, formR_eq H0 (by omega) k4, e3, ← e1, ← e1']
      by_cases hd : o.2.1 = d
      · rw [ite_eq_left (by rw [hd]), ite_eq_left hd]
      · rw [ite_eq_right (fun h => hd (inj o List.mem_cons_self h)), ite_eq_right hd]

omit H in
/-- a head without a second value head has no output rows for it -/
theorem no_second (h1 : h.vh.length = 1) : kind 11 rs = [] := by
  have F := kind_ok (chkRows_sound hr) 11
  rw [(kindN_hd h hs).2.2.2 h1] at F
  exact List.forall₂_nil_left_iff.mp F

omit H in
/-- the output rows write the columns of the named outputs -/
theorem writes_named {w : ℕ} {v : VH} (hv : h.vh[w]? = some v) (hw : w < 2) {r : RRow} (hr' : r ∈ kind (10 + w) rs) {e : ℕ × ℕ} (he : e ∈ r.es) :
    ∃ o ∈ v.out, e.1 = slot o.2.1 := by
  have F := chkRows_sound hr
  obtain ⟨_, _, nv, _⟩ := kindN_hd h hs
  obtain ⟨_, _, _, _, v10, _⟩ := kindN_vh w hw v
  have k10 := kind_ok F (10 + w); rw [nv w v hv _ (by omega), v10] at k10
  generalize kind (10 + w) rs = os at k10 hr'
  generalize v.out = outs at k10
  induction outs generalizing os with
  | nil => cases k10; simp at hr'
  | cons o outs ih =>
    cases k10 with
    | cons a as =>
      rcases List.mem_cons.mp hr' with rfl | hr'
      · obtain ⟨u, z, b, e1, e2, _, _⟩ := a.out (by show 10 ≤ 10 + w; omega)
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e1
        rw [e2] at he
        exact ⟨o, List.mem_cons_self, by rw [List.mem_singleton.mp he, e1.1]⟩
      · obtain ⟨o', h1, h2⟩ := ih _ hr' as
        exact ⟨o', List.mem_cons_of_mem _ h1, h2⟩

end

end Chip
