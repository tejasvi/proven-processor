/-
Chip.FloatNamed: from the named heads to their stored rows, for the machine's arithmetic: the weights of every convolution, what the stored rows give at a position, and which rows a read-only table
reads.
-/
import Chip.FloatOut
import Chip.CrispHeads

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the convolutions of the named heads -/

/-- The weights of a named channel: one weight 1, at this position or one before; or the difference over two positions of a number that is 0 or 128. -/
def TapN (c : Ch) : Prop := c.t = [1, 0, 0, 0] ∨ c.t = [0, 1, 0, 0] ∨ ∃ last i, (last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) ∧ i < 15 ∧ c.f = smul 128 (pieceF last i) ∧
  (c.t = [1, -1, 0, 0] ∨ c.t = [1, 0, -1, 0] ∨ c.t = [1, 0, 0, -1])

/-- all channels of a head -/
structure TapsN (g : HD) : Prop where
  q : ∀ c ∈ g.q, TapN c
  k : ∀ c ∈ g.k, TapN c
  v : ∀ v ∈ g.vh, ∀ c ∈ v.v, TapN c

theorem tapN_ref {e : Form} {cs : List Ch} (h : ∀ c ∈ cs, TapN c) : ∀ c ∈ refCh e ++ cs, TapN c := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · simp only [refCh, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact Or.inl rfl
  · exact h c hc
theorem tapN_tab {m : ℕ} {f : ℕ → Ch} (h : ∀ i, i < m → TapN (f i)) : ∀ c ∈ tab m f, TapN c := by
  intro c hc; obtain ⟨i, hi, rfl⟩ := mem_tab hc; exact h i hi
theorem tapN_append {a b : List Ch} (h : ∀ c ∈ a, TapN c) (h' : ∀ c ∈ b, TapN c) : ∀ c ∈ a ++ b, TapN c := fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)
theorem tapN_one {c : Ch} (h : TapN c) : ∀ d ∈ [c], TapN d := fun d hd => by rw [List.mem_singleton.mp hd]; exact h
theorem tapN_two {c c' : Ch} (h : TapN c) (h' : TapN c') : ∀ d ∈ [c, c'], TapN d := fun d hd => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> assumption

/-- the sources of a register bit -/
theorem tapN_src (i : ℕ) (c : ℕ) : ∀ s ∈ regSrc i, TapN (bitCh c s.1 s.2) := by
  intro s hs
  unfold regSrc at hs
  rcases List.mem_append.mp hs with hs | hs
  · by_cases h15 : i < 15
    · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, i, Or.inl rfl, h15, rfl, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨_, i, Or.inr (Or.inl rfl), h15, rfl, Or.inr (Or.inl rfl)⟩)
    · rw [blt_no h15, Bool.cond_false] at hs
      by_cases h30 : i < 30
      · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨_, i - 15, Or.inr (Or.inl rfl), by omega, rfl, Or.inl rfl⟩)
      · rw [blt_no h30, Bool.cond_false, List.mem_singleton] at hs
        subst hs; exact Or.inl rfl
  · cases hb : (Nat.ble 2 i && Nat.blt i 20)
    · rw [hb, Bool.cond_false] at hs; simp at hs
    · rw [hb, Bool.cond_true, List.mem_singleton] at hs
      subst hs; exact Or.inr (Or.inl rfl)

theorem tapN_word (i : ℕ) (hi : i < 32) (c : ℕ) : TapN (bitCh c (pieceF (isSS0 ++ isSS1) (wordPiece i).1) (wordPiece i).2) := by
  unfold wordPiece
  by_cases h15 : i < 15
  · rw [show Nat.blt i 15 = true by simpa [Nat.blt_eq] using h15, Bool.cond_true]
    exact Or.inr (Or.inr ⟨_, i, Or.inr (Or.inr rfl), h15, rfl, Or.inr (Or.inr rfl)⟩)
  · rw [blt_no h15, Bool.cond_false]
    by_cases h30 : i < 30
    · rw [show Nat.blt i 30 = true by simpa [Nat.blt_eq] using h30, Bool.cond_true]
      exact Or.inr (Or.inr ⟨_, i - 15, Or.inr (Or.inr rfl), by omega, rfl, Or.inr (Or.inl rfl)⟩)
    · rw [blt_no h30, Bool.cond_false]
      exact Or.inr (Or.inr ⟨_, i - 30, Or.inr (Or.inr rfl), by omega, rfl, Or.inl rfl⟩)

theorem tapsN_reg (n : ℕ) (f : ℕ → Form) (g : Form) (dest : ℕ → ℕ) : TapsN (regHead n f g dest) :=
  ⟨tapN_one (Or.inl rfl), tapN_one (Or.inl rfl), fun v hv => by rw [List.mem_singleton.mp hv]; exact tapN_ref (tapN_tab fun _ _ => Or.inl rfl)⟩
theorem tapsN_cnt (reset stp : Form) (dest : ℕ) : TapsN (counterHead reset stp dest) :=
  ⟨tapN_two (Or.inl rfl) (Or.inl rfl), tapN_two (Or.inl rfl) (Or.inl rfl), fun v hv => by rw [List.mem_singleton.mp hv]; exact tapN_ref (tapN_one (Or.inl rfl))⟩
theorem tapsN_tbl (rw' : ℕ → List Form) (sel : ℕ → ℕ → ℕ → List Form) (dest : ℕ → ℕ) : TapsN (tableHead rw' sel dest) :=
  ⟨tapN_tab fun _ _ => Or.inl rfl, fun c hc => absurd hc (by show c ∉ ([] : List Ch); simp), fun v hv => by
    obtain ⟨x, _, rfl⟩ := mem_tab (show v ∈ tab 2 (tblVH sel dest) from hv)
    exact fun c hc => absurd hc (by show c ∉ ([] : List Ch); simp)⟩
theorem tapsN_file (sel dest : ℕ → ℕ) : TapsN (fileHead sel dest) :=
  ⟨tapN_tab fun _ _ => Or.inl rfl, tapN_tab fun _ _ => Or.inr (Or.inl rfl), fun v hv => by
    rw [List.mem_singleton.mp hv]
    refine tapN_ref fun c hc => ?_
    obtain ⟨j, a, ha, rfl⟩ := mem_numbered hc
    obtain ⟨i, _, hm⟩ := (mem_cat 32).1 (List.mem_of_getElem? ha)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    exact tapN_src i _ s hs⟩
theorem tapsN_quo (h : ℕ) : TapsN (quoHead h) :=
  ⟨tapN_one (Or.inl rfl), tapN_one (Or.inl rfl), fun v hv => by obtain ⟨x, _, rfl⟩ := mem_tab hv; exact tapN_ref (tapN_tab fun _ _ => Or.inl rfl)⟩
theorem tapsN_dig (port h : ℕ) : TapsN (digHead port h) := by
  refine ⟨?_, tapN_tab fun _ _ => Or.inr (Or.inl rfl), fun v hv => by obtain ⟨x, _, rfl⟩ := mem_tab hv; exact tapN_ref (tapN_tab fun _ _ => Or.inl rfl)⟩
  show ∀ c ∈ (bif Nat.beq port 1 then _ else _), TapN c
  cases Nat.beq port 1
  · exact tapN_tab fun _ _ => Or.inl rfl
  · exact tapN_tab fun _ _ => Or.inl rfl
theorem tapsN_ram (h : ℕ) (dest : ℕ → ℕ) : TapsN (ramHead h dest) :=
  ⟨tapN_tab fun _ _ => Or.inl rfl, tapN_tab fun _ _ => Or.inr (Or.inl rfl), fun v hv => by
    obtain ⟨x, _, rfl⟩ := mem_tab hv
    exact tapN_append (tapN_ref (tapN_tab fun _ _ => Or.inr (Or.inl rfl))) (tapN_tab fun i hi => tapN_word i hi _)⟩
theorem tapsN_text : TapsN textHead :=
  ⟨tapN_tab fun _ _ => Or.inl rfl, tapN_tab fun _ _ => Or.inl rfl, fun v hv => by obtain ⟨x, _, rfl⟩ := mem_tab hv; exact tapN_ref (tapN_tab fun _ _ => Or.inl rfl)⟩

/-- the convolutions of all heads -/
theorem tapsN_all : ∀ l, ∀ g ∈ headsOf l, TapsN g := by
  intro l g hg
  unfold headsOf at hg
  split at hg
  · simp only [heads1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [tapsN_reg _ _ _ _, tapsN_cnt _ _ _, tapsN_cnt _ _ _, tapsN_cnt _ _ _, tapsN_reg _ _ _ _, tapsN_reg _ _ _ _]
  · rw [List.mem_singleton.mp (show g ∈ [counterHead isTCO (dim capwId) 440] from hg)]; exact tapsN_cnt _ _ _
  · obtain ⟨i, _, rfl⟩ := mem_tab hg; exact tapsN_tbl _ _ _
  · obtain ⟨i, _, rfl⟩ := mem_tab hg; exact tapsN_tbl _ _ _
  · rcases List.mem_append.mp (show g ∈ [fileHead rs1Id (fun i => 761 + i), fileHead rs2Id (fun i => 793 + i), fileHead rdId (fun i => 825 + i)] ++ tab 4 quoHead from hg) with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact tapsN_file _ _
    · obtain ⟨i, _, rfl⟩ := mem_tab hg; exact tapsN_quo _
  · rcases List.mem_append.mp (show g ∈ tab 4 (digHead 1) ++ tab 4 (digHead 2) from hg) with hg | hg <;> obtain ⟨i, _, rfl⟩ := mem_tab hg <;> exact tapsN_dig _ _
  · obtain ⟨i, _, rfl⟩ := mem_tab hg; exact tapsN_ram _ _
  · obtain ⟨i, _, rfl⟩ := mem_tab hg; exact tapsN_ram _ _
  · obtain ⟨i, _, rfl⟩ := mem_tab hg; exact tapsN_tbl _ _ _
  · rw [List.mem_singleton.mp (show g ∈ [textHead] from hg)]; exact tapsN_text
  · simp at hg

/-! ### the stored rows of a named head at a position -/

/-- each member of the second list stands beside one of the first -/
theorem forall₂_mem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : List.Forall₂ R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => simp at hb
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨a, h2, h3⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ h2, h3⟩

theorem mem_kind {t : ℕ} {h : List RRow} {r : RRow} : r ∈ kind t h ↔ r ∈ h ∧ r.tag = t := by
  unfold kind; rw [List.mem_filter]; exact and_congr_right fun _ => ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by rw [h]; exact Nat.beq_refl t⟩

section
variable {own slot : ℕ → ℕ} {y : ℕ → Col} {σ : Vals} {n : ℕ} (H : ∀ k, k < 4 → Agree own (y (n - k)) (σ (n - k))) {g : HD} (hs : small g = true) {rs : List RRow}
  (hr : chkRows own slot (hdRows g) rs = true)
include H hs hr

/-- the chosen rows of query and key -/
theorem named_rows : onR y n (kind 0 rs) = rowsOn σ n g.q ∧ onR y n (kind 1 rs) = rowsOn σ n g.k := by
  have F := chkRows_sound hr
  obtain ⟨n0, n1, _, _⟩ := kindN_hd g hs
  have k0 := kind_ok F 0; rw [n0] at k0
  have k1 := kind_ok F 1; rw [n1] at k1
  exact ⟨onR_eq H (by omega) k0, onR_eq H (by omega) k1⟩

omit H in
theorem named_nokey (hk : g.k = []) : kind 1 rs = [] := by
  have k1 := kind_ok (chkRows_sound hr) 1
  rw [(kindN_hd g hs).2.1, hk] at k1
  exact List.forall₂_nil_left_iff.mp k1

/-- the written row, the decay and the write gate of a value head -/
theorem named_vh {w : ℕ} {v : VH} (hv : g.vh[w]? = some v) (hw : w < 2) :
    (∀ c, newR y n (kind (2 + w) rs) c = newRow σ n v.v c) ∧ formR (y n) (kind (6 + w) rs) 0 = ev (σ n) v.a ∧ formR (y n) (kind (8 + w) rs) 0 = ev (σ n) v.b := by
  have F := chkRows_sound hr
  obtain ⟨_, _, nv, _⟩ := kindN_hd g hs
  obtain ⟨v2, _, v6, v8, _, _⟩ := kindN_vh w hw v
  have k2 := kind_ok F (2 + w); rw [nv w v hv _ (Or.inl rfl), v2] at k2
  have k6 := kind_ok F (6 + w); rw [nv w v hv _ (by omega), v6] at k6
  have k8 := kind_ok F (8 + w); rw [nv w v hv _ (by omega), v8] at k8
  have H0 : Agree own (y n) (σ n) := by simpa using H 0 (by omega)
  exact ⟨fun c => newR_eq H (by omega) k2 c, formR_eq H0 (by omega) (zs := [(0, v.a)]) k6 0, formR_eq H0 (by omega) (zs := [(0, v.b)]) k8 0⟩

omit H hr in
/-- a key head has one or two value heads -/
theorem named_len : g.vh.length = 1 ∨ g.vh.length = 2 := by
  have := hs; unfold small at this; simp only [Bool.or_eq_true] at this
  exact this.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true

omit H hs in
/-- a head without a second value head has no rows for it -/
theorem named_none (h1 : g.vh.length = 1) {t : ℕ} (ht : t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9) : kind t rs = [] := by
  obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp h1
  have e : kindN t (hdRows g) = [] := by
    unfold hdRows
    simp only [hv, numbered, List.flatten_cons, List.flatten_nil, List.append_nil, kindN_append]
    rw [kindN_other t _ (by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; show (0 : ℕ) ≠ t; omega),
      kindN_other t _ (by intro n hn; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hn; show (1 : ℕ) ≠ t; omega),
      (kindN_vh 0 (by norm_num) v).2.2.2.2.2 t (Or.inr ⟨1, by norm_num, by norm_num, by omega⟩)]; rfl
  have := kind_ok (chkRows_sound hr) t
  rw [e] at this
  exact List.forall₂_nil_left_iff.mp this

/-- the decay rows have the values of the named forms -/
theorem named_decay (hW : WriteCrisp σ n g) : ∀ w, w < 2 → ∀ r ∈ kind (6 + w) rs, rdot (y n) r.es = 0 ∨ rdot (y n) r.es = 110 ∨ rdot (y n) r.es = 238 := by
  intro w hw r hr'
  have H0 : Agree own (y n) (σ n) := by simpa using H 0 (by omega)
  by_cases hl : w < g.vh.length
  · have hv := List.getElem?_eq_getElem hl
    have k6 := kind_ok (chkRows_sound hr) (6 + w)
    rw [(kindN_hd g hs).2.2.1 w _ hv _ (by omega), (kindN_vh w hw _).2.2.1] at k6
    obtain ⟨m, hm', a⟩ := forall₂_mem k6 hr'
    rw [List.mem_singleton.mp hm'] at a
    rw [H0 _ _ (a.form (by show 6 + w < 10; omega))]; exact hW.decay _ (List.getElem_mem hl)
  · obtain rfl : w = 1 := by have := named_len hs; omega
    rw [named_none hr (by have := named_len hs; omega) (t := 6 + 1) (by omega)] at hr'; simp at hr'

omit H in
/-- a value head with output rows is one of the named ones -/
theorem named_live {w : ℕ} (hw : w < 2) (hne : kind (10 + w) rs ≠ []) : ∃ v, g.vh[w]? = some v := by
  have hl := named_len hs
  by_cases h : w < g.vh.length
  · exact ⟨_, List.getElem?_eq_getElem h⟩
  · obtain rfl : w = 1 := by omega
    exact absurd (no_second hs hr (by omega)) hne

omit H in
/-- the output rows stand in the places of the named outputs -/
theorem named_out {w : ℕ} {v : VH} (hv : g.vh[w]? = some v) (hw : w < 2) : ∀ r ∈ kind (10 + w) rs, ∃ o ∈ v.out, r.i = o.1 := by
  intro r hr'
  have F := chkRows_sound hr
  obtain ⟨_, _, nv, _⟩ := kindN_hd g hs
  obtain ⟨_, _, _, _, v10, _⟩ := kindN_vh w hw v
  have k10 := kind_ok F (10 + w); rw [nv w v hv _ (by omega), v10] at k10
  obtain ⟨m, hm, a⟩ := forall₂_mem k10 hr'
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
  exact ⟨o, ho, a.i⟩

/-- every gate of the head is sharp -/
theorem named_crisp (hR : ReadCrisp σ n g) (hW : WriteCrisp σ n g) {w : ℕ} {v : VH} (hv : g.vh[w]? = some v) (hw : w < 2) : CrispR y n rs w := by
  have F := chkRows_sound hr
  obtain ⟨n0, n1, nv, _⟩ := kindN_hd g hs
  obtain ⟨v2, v4, _, _, _, _⟩ := kindN_vh w hw v
  have k0 := kind_ok F 0; rw [n0] at k0
  have k1 := kind_ok F 1; rw [n1] at k1
  have k2 := kind_ok F (2 + w); rw [nv w v hv _ (Or.inl rfl), v2] at k2
  have k4 := kind_ok F (4 + w); rw [nv w v hv _ (by omega), v4] at k4
  have H0 : Agree own (y n) (σ n) := by simpa using H 0 (by omega)
  obtain ⟨o0, o1⟩ := named_rows H hs hr
  obtain ⟨_, e6, e8⟩ := named_vh H hs hr hv hw
  have hm : v ∈ g.vh := List.mem_of_getElem? hv
  refine ⟨fun r hr' => ?_, by rw [o0]; exact hR.two, fun r hr' => ?_, by rw [e8]; exact hW.write v hm, by rw [e6]; exact hW.decay v hm, fun hb => ⟨fun r hr' => ?_, ?_⟩, fun hb r hr' => ?_⟩
  · obtain ⟨m, hm', a⟩ := forall₂_mem k0 hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm'
    rw [chan_eq H (by omega) a]; exact hR.query c hc
  · obtain ⟨m, hm', a⟩ := forall₂_mem k4 hr'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
    rw [H0 _ _ (a.form (by show 4 + w < 10; omega))]; exact hR.gates v hm p hp
  · obtain ⟨m, hm', a⟩ := forall₂_mem k1 hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm'
    rw [chan_eq H (by omega) a]; exact (hW.key v hm (by rw [← e8]; exact hb)).1 c hc
  · rw [o1]; exact (hW.key v hm (by rw [← e8]; exact hb)).2
  · obtain ⟨m, hm', a⟩ := forall₂_mem k2 hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm'
    rw [chan_eq H (by omega) a, show r.i = c.i from a.i]; exact hW.value v hm (by rw [← e8]; exact hb) c hc

/-- the convolutions of the stored rows, when the pieces of the payload are 0 or 1 at the four positions -/
theorem named_taps (T : ∀ last, (last = isF1 ∨ last = isF2 ∨ last = isSS0 ++ isSS1) → ∀ k, k < 4 → ∀ i, i < 15 → ∃ z : ℤ, ev (σ (n - k)) (pieceF last i) = z ∧ 0 ≤ z ∧ z ≤ 1) (hT : TapsN g) : ∀ t, t < 4 → ∀ r ∈ kind t rs, TapOk y n r := by
  have F := chkRows_sound hr
  obtain ⟨n0, n1, nv, _⟩ := kindN_hd g hs
  have one : ∀ (c : Ch) (t : ℕ), t < 10 → ∀ r, RowOk own slot (chRow t c) r → TapN c → TapOk y n r := by
    intro c t ht r h hc
    have e : ∀ k, val16 (r.taps.getD k 0) = ((c.t.getD k 0 : ℤ) : ℚ) := h.taps
    have f := h.form ht
    rcases hc with hc | hc | ⟨last, i, hl, hi, hf, hc⟩
    · exact Or.inl ⟨0, by norm_num, fun k hk => by rw [e, hc]; interval_cases k <;> norm_num⟩
    · exact Or.inl ⟨1, by norm_num, fun k hk => by rw [e, hc]; interval_cases k <;> norm_num⟩
    · right
      intro k hk
      have v : rdot (y (n - k)) r.es = 0 ∨ rdot (y (n - k)) r.es = 128 := by
        rw [H k hk _ _ f]
        show ev _ c.f = _ ∨ ev _ c.f = _
        obtain ⟨z, hz, h0, h1⟩ := T last hl k hk i hi
        rw [hf, ev_smul, hz]
        rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
        · left; norm_num
        · right; norm_num
      have w : val16 (r.taps.getD k 0) = 0 ∨ val16 (r.taps.getD k 0) = 1 ∨ val16 (r.taps.getD k 0) = -1 := by
        rw [e]; rcases hc with hc | hc | hc <;> rw [hc] <;> interval_cases k <;> norm_num
      tauto
  intro t ht r hr'
  have kt := kind_ok F t
  have ct : t = 0 ∨ t = 1 ∨ ∃ w, w < 2 ∧ t = 2 + w := by
    rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨t - 2, by omega, by omega⟩)
  rcases ct with rfl | rfl | ⟨w, hw, rfl⟩
  · rw [n0] at kt
    obtain ⟨m, hm, a⟩ := forall₂_mem kt hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact one c 0 (by omega) r a (hT.q c hc)
  · rw [n1] at kt
    obtain ⟨m, hm, a⟩ := forall₂_mem kt hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact one c 1 (by omega) r a (hT.k c hc)
  · by_cases hl : w < g.vh.length
    · have hv := List.getElem?_eq_getElem hl
      rw [nv w _ hv _ (Or.inl rfl), (kindN_vh w hw _).1] at kt
      obtain ⟨m, hm, a⟩ := forall₂_mem kt hr'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact one c (2 + w) (by omega) r a (hT.v _ (List.getElem_mem hl) c hc)
    · -- a head without a second value head has no rows for it
      have hl' := named_len hs
      obtain rfl : w = 1 := by omega
      rw [named_none hr (by omega) (t := 2 + 1) (by omega)] at hr'; simp at hr'

end

/-! ### the finite check of a part, for one head -/

/-- What the check of the stored rows says of a key head: the rows are exact and short, and the kept numbers are too. -/
theorem headOk_of {A : Arith} {l : ℕ} (hp : partA l = true) {y : ℕ → Col} {n : ℕ} {nx : Col} {c : ℕ → RRow → ℚ} {rs : List RRow} (hm : rs ∈ hd l)
    (hn : ∀ s, s < 1408 → nx s = y n s / 2 ^ 37) (hx : ∀ s, s < 1408 → s ≠ 217 → Ranged (y n s) (rgC l s)) (now : ∀ t, t < 4 → ∀ r ∈ kind t rs, Lin A nx r (c 0 r))
    (old : ∀ k, 1 ≤ k → k < 4 → ∀ t, t < 4 → ∀ r ∈ kind t rs, c k r = rdot (y (n - k)) r.es ∧ Short (c k r))
    (dec : ∀ w, w < 2 → ∀ r ∈ kind (6 + w) rs, rdot (y n) r.es = 0 ∨ rdot (y n) r.es = 110 ∨ rdot (y n) r.es = 238) (taps : ∀ t, t < 4 → ∀ r ∈ kind t rs, TapOk y n r) :
    HeadOk A y n nx c rs := by
  have hp := List.all_eq_true.mp hp rs hm
  rw [Bool.and_eq_true] at hp
  obtain ⟨hA, hP⟩ := hp
  have row : ∀ t r, r ∈ kind t rs → rowA l r = true ∧ r.tag = t := fun t r hr => ⟨List.all_eq_true.mp hA r (mem_kind.mp hr).1, (mem_kind.mp hr).2⟩
  have lin : ∀ t, t < 10 → ∀ r ∈ kind t rs, ∀ v, Lin A nx r v → v = rdot (y n) r.es ∧ (t < 4 → Short (rdot (y n) r.es)) := by
    intro t ht r hr v hv
    obtain ⟨h, e⟩ := row t r hr
    unfold rowA at h
    rw [e, show Nat.blt t 10 = true by rw [Nat.blt_eq]; exact ht, Bool.cond_true, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
      obtain ⟨a, b⟩ := rowK_sound hn hx hj hv
      exact ⟨a, fun _ => b⟩
    · simp only [Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨t1, t2⟩, h⟩ := h
      obtain ⟨ex, sum, _⟩ := rowE_sound hn hx h (by norm_num) (by norm_num)
      have sh : Short (rdot (y n) r.es) := by
        rcases dec (t - 6) (by omega) r (by rw [show 6 + (t - 6) = t by omega]; exact hr) with h | h | h <;> rw [h]
        · exact short_zero
        · exact short_int (z := 110) (by norm_num)
        · exact short_int (z := 238) (by norm_num)
      exact ⟨by rw [← sum]; exact RowRule.short hv ex (by rw [sum]; exact sh), fun _ => sh⟩
  have pl : ∀ t, t < 2 → ((kind t rs).map (·.i)).Nodup ∧ ∀ r ∈ kind t rs, r.i < 128 := by
    intro t ht
    have := List.all_eq_true.mp hP t (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [Bool.and_eq_true] at this
    refine ⟨nodupB_ok this.1, fun r hr => ?_⟩
    have := List.all_eq_true.mp this.2 r.i (List.mem_map.mpr ⟨r, hr, rfl⟩)
    simpa [Nat.blt_eq] using this
  refine ⟨fun t ht r hr v hv => (lin t ht r hr v hv).1, fun k hk t ht r hr => ?_, taps, fun t ht => (pl t ht).1, fun t ht => (pl t ht).2, fun w hw r hr => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · obtain ⟨a, b⟩ := lin t (by omega) r hr _ (now t ht r hr)
      rw [Nat.sub_zero, a]; exact ⟨rfl, b ht⟩
    · exact old k h hk t ht r hr
  · obtain ⟨h, e⟩ := row _ r hr
    unfold rowA at h
    rw [e, show Nat.blt (10 + w) 10 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, Bool.cond_false] at h
    split at h
    · simp only [Bool.and_eq_true, Nat.blt_eq] at h
      exact ⟨Nat.le_of_ble_eq_true h.1.2, h.2⟩
    · simp at h

/-! ### the rows of a read-only table -/

/-- a read-only table reads the pair of rows of the address, or nothing -/
theorem tbl_rows {σ : Vals} {n : ℕ} {rw' : ℕ → List Form} {hit : Prop} {p : ℕ} (h0 : σ n 0 = 1) (hp : p < 64)
    (hrw : ∀ i, i < 64 → (∀ f ∈ rw' i, Lit (ev (σ n) f)) ∧ (All (σ n) (rw' i) ↔ hit ∧ i = p)) :
    rowsOn σ n (tab 128 fun r => pick r (andPre (rw' (r % 64)))) = [] ∨ rowsOn σ n (tab 128 fun r => pick r (andPre (rw' (r % 64)))) = [p, p + 64] := by
  rw [rowsOn_tab (fun r => pick r (andPre (rw' (r % 64)))) id (fun r => ev (σ n) (andPre (rw' (r % 64)))) (fun _ _ => rfl)
    (fun r _ => chv_pick h0 _ _) (fun r _ => (ev_andPre h0 _ (hrw (r % 64) (Nat.mod_lt _ (by norm_num))).1).1)]
  rw [List.map_id]
  have e : ∀ r, r < 128 → (decide (ev (σ n) (andPre (rw' (r % 64))) = 1) = true ↔ hit ∧ (r = p ∨ r = p + 64)) := by
    intro r hr
    have hm : r % 64 < 64 := Nat.mod_lt _ (by norm_num)
    rw [decide_eq_true_iff, (ev_andPre h0 _ (hrw (r % 64) hm).1).2, (hrw (r % 64) hm).2]
    constructor
    · rintro ⟨a, c⟩; exact ⟨a, by omega⟩
    · rintro ⟨a, c⟩; exact ⟨a, by omega⟩
  by_cases hh : hit
  · right
    have : List.range 128 = List.range 64 ++ (List.range 64).map (64 + ·) := by rw [show 128 = 64 + 64 from rfl, List.range_add]
    have f1 := filter_range_one 64 p hp (fun r => decide (ev (σ n) (andPre (rw' (r % 64))) = 1)) (by
      intro i hi; rw [e i (by omega)]
      exact ⟨fun h => by omega, fun h => ⟨hh, Or.inl h⟩⟩)
    have f2 := filter_range_one 64 p hp ((fun r => decide (ev (σ n) (andPre (rw' (r % 64))) = 1)) ∘ (64 + ·)) (by
      intro i hi; simp only [Function.comp]; rw [e (64 + i) (by omega)]
      exact ⟨fun h => by omega, fun h => ⟨hh, Or.inr (by omega)⟩⟩)
    rw [this, List.filter_append, f1, List.filter_map, f2]
    simp [Nat.add_comm]
  · left
    exact filter_range_none 128 _ fun i hi => by
      cases hb' : decide (ev (σ n) (andPre (rw' (i % 64))) = 1)
      · rfl
      · exact absurd ((e i hi).mp hb').1 hh

section
variable {σ : Vals} {n : ℕ} (hS : Site (σ n))
include hS

theorem rom_rows (h : ℕ) (hh : h < 32) (dest : ℕ → ℕ) : ∃ p, p < 64 ∧ (rowsOn σ n (romHead h dest).q = [] ∨ rowsOn σ n (romHead h dest).q = [p, p + 64]) := by
  obtain ⟨_, w, a, b, d, q, k, C⟩ := hS
  have h0 := C.one
  obtain ⟨x, _, hx⟩ := C.index
  have hx : Bits (σ n) wF 16 x := hx
  refine ⟨x / 16 % 64, Nat.mod_lt _ (by norm_num), tbl_rows (rw' := fun p => litsOf (row wF 4 6) p ++ litsOf (row wF 11 5) h) h0 (hit := x / 2048 % 32 = h) (Nat.mod_lt _ (by norm_num))
    fun i hi => ?_⟩
  obtain ⟨a1, a2⟩ := lits_row h0 hx 4 6 i (by norm_num) (by norm_num; omega)
  obtain ⟨b1, b2⟩ := lits_row h0 hx 11 5 h (by norm_num) (by norm_num; omega)
  refine ⟨lits_append a1 b1, ?_⟩
  rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩

theorem drom_rows (h : ℕ) (hh : h < 16) : ∃ p, p < 64 ∧ (rowsOn σ n (dromHead h).q = [] ∨ rowsOn σ n (dromHead h).q = [p, p + 64]) := by
  obtain ⟨_, w, a, b, d, q, k, C⟩ := hS
  have h0 := C.one
  obtain ⟨e, _, he⟩ := C.address
  refine ⟨e / 64 % 64, Nat.mod_lt _ (by norm_num), tbl_rows (rw' := fun p => litsOf (row EA 6 6) p ++ litsOf (row EA 13 4) h) h0 (hit := e / 8192 % 16 = h) (Nat.mod_lt _ (by norm_num))
    fun j hj => ?_⟩
  obtain ⟨a1, a2⟩ := lits_row h0 he 6 6 j (by norm_num) (by norm_num; omega)
  obtain ⟨b1, b2⟩ := lits_row h0 he 13 4 h (by norm_num) (by norm_num; omega)
  refine ⟨lits_append a1 b1, ?_⟩
  rw [all_append, a2, b2]; norm_num; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, by omega⟩

end

end Chip
