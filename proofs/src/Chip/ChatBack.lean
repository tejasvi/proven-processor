/-
Chip.ChatBack: what the convolutions remember of the prompt does not matter.  Some channels of keys and values look up to three tokens back.  At the first three tokens of a chat they would see the last tokens of the prompt, of which the
theorems say nothing.  But there every head with such a channel has its write gate shut, and then the recurrent step does not use key and value at all.
-/
import Chip.FloatSeq
import Chip.ChatPlace

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### a head with rounding -/

/-- the convolution of a stored row looks at the present token only -/
def NowR (r : RRow) : Prop := ∀ k, 1 ≤ k → k < 4 → val16 (r.taps.getD k 0) = 0

theorem chan_now {A : Arith} {c c' : ℕ → RRow → ℚ} {r : RRow} {v : ℚ} (h0 : c' 0 = c 0) (h : NowR r) (H : Chan A c r v) : Chan A c' r v := by
  obtain ⟨w, hw, e⟩ := H
  refine ⟨w, ?_, e⟩
  rw [h 1 le_rfl (by norm_num), h 2 (by norm_num) (by norm_num), h 3 (by norm_num) (by norm_num)] at hw ⊢
  simp only [zero_mul] at hw ⊢
  rw [h0]; exact hw

/-- **A head whose write gates are shut, or whose channels look at the present token only, does the same whatever the convolutions remember.** -/
theorem HeadRun.swap {A : Arith} {nx : Col} {c c' : ℕ → RRow → ℚ} {rs : List RRow} {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (h0 : c' 0 = c 0) (q0 : ∀ r ∈ kind 0 rs, NowR r)
    (H : (∀ w, w < 2 → kind (10 + w) rs ≠ [] → ∀ b, AtRow (kind (8 + w) rs) 0 (Lin A nx) b → b ≤ -128) ∨ ((∀ r ∈ kind 1 rs, NowR r) ∧ ∀ w, w < 2 → ∀ r ∈ kind (2 + w) rs, NowR r)) (R : HeadRun A nx c rs T T' f) :
    HeadRun A nx c' rs T T' f := by
  obtain ⟨now, Q, K, hQ, hK, run⟩ := R
  have same : ∀ {rows : List RRow} {i : ℕ} {v : ℚ}, (∀ r ∈ rows, NowR r) → AtRow rows i (Chan A c) v → AtRow rows i (Chan A c') v := by
    intro rows i v hr h
    unfold AtRow at h ⊢
    cases e : rows.find? fun r => Nat.beq r.i i with
    | none => rw [e] at h; exact h
    | some r => rw [e] at h; exact chan_now h0 (hr r (List.mem_of_find?_eq_some e)) h
  have now' : ∀ t, t < 4 → ∀ r ∈ kind t rs, Lin A nx r (c' 0 r) := fun t ht r hr => by rw [h0]; exact now t ht r hr
  rcases H with H | ⟨H1, H2⟩
  · -- every write gate is shut
    have ex : ∀ r, ∃ v, Chan A c' r v := fun r => ⟨_, _, row_exists A _, rfl⟩
    choose g hg using ex
    refine ⟨now', Q, rowVal (kind 1 rs) g, fun i hi => same q0 (hQ i hi), fun i _ => rowVal_at hg i, fun w hw hne => ?_⟩
    obtain ⟨V, z, o, y, a, b, _, hz, ha, hb, st, rd, nm, out⟩ := run w hw hne
    have sh := H w hw hne b hb
    exact ⟨rowVal (kind (2 + w) rs) g, z, o, y, a, b, fun i _ => rowVal_at hg i, hz, ha, hb, ⟨fun r c hr hc hi _ => st.keep r c hr hc hi (Or.inl sh), fun r c _ _ _ hb' => absurd sh (by linarith),
      fun r c hr hc h0 h1 _ => st.low r c hr hc h0 h1 (Or.inl sh), fun r c _ _ hb' => absurd sh (by linarith)⟩, rd, nm, out⟩
  · refine ⟨now', Q, K, fun i hi => same q0 (hQ i hi), fun i hi => same H1 (hK i hi), fun w hw hne => ?_⟩
    obtain ⟨V, z, o, y, a, b, hV, rest⟩ := run w hw hne
    exact ⟨V, z, o, y, a, b, fun i hi => same (H2 w hw) (hV i hi), rest⟩

/-! ### the stored rows of a named head -/

section
variable {own slot : ℕ → ℕ} {g : HD} (hs : small g = true) {rs : List RRow} (hr : chkRows own slot (hdRows g) rs = true)
include hs hr

/-- the weights of the convolutions are those of the named channels -/
theorem stored_taps : (∀ r ∈ kind 0 rs, ∃ c ∈ g.q, ∀ k, val16 (r.taps.getD k 0) = ((c.t.getD k 0 : ℤ) : ℚ)) ∧ (∀ r ∈ kind 1 rs, ∃ c ∈ g.k, ∀ k, val16 (r.taps.getD k 0) = ((c.t.getD k 0 : ℤ) : ℚ)) ∧
    ∀ w, w < 2 → ∀ r ∈ kind (2 + w) rs, ∃ v ∈ g.vh, ∃ c ∈ v.v, ∀ k, val16 (r.taps.getD k 0) = ((c.t.getD k 0 : ℤ) : ℚ) := by
  have F := chkRows_sound hr
  obtain ⟨n0, n1, nv, _⟩ := kindN_hd g hs
  refine ⟨fun r hr' => ?_, fun r hr' => ?_, fun w hw r hr' => ?_⟩
  · have kt := kind_ok F 0; rw [n0] at kt
    obtain ⟨m, hm, a⟩ := forall₂_mem kt hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact ⟨c, hc, a.taps⟩
  · have kt := kind_ok F 1; rw [n1] at kt
    obtain ⟨m, hm, a⟩ := forall₂_mem kt hr'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    exact ⟨c, hc, a.taps⟩
  · have kt := kind_ok F (2 + w)
    by_cases hl : w < g.vh.length
    · have hv := List.getElem?_eq_getElem hl
      rw [nv w _ hv _ (Or.inl rfl), (kindN_vh w hw _).1] at kt
      obtain ⟨m, hm, a⟩ := forall₂_mem kt hr'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact ⟨_, List.getElem_mem hl, c, hc, a.taps⟩
    · obtain rfl : w = 1 := by have := named_len hs; omega
      rw [named_none hr (by have := named_len hs; omega) (t := 2 + 1) (by omega)] at hr'; simp at hr'

omit hs hr in
theorem nowR_of {c : Ch} (h : nowC c = true) {r : RRow} (e : ∀ k, val16 (r.taps.getD k 0) = ((c.t.getD k 0 : ℤ) : ℚ)) : NowR r := by
  unfold nowC at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  intro k h1 h4
  rw [e]
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · rw [h.1.1.2]; rfl
  · rw [h.1.2]; rfl
  · rw [h.2]; rfl

end

/-! ### which heads look back -/

/-- keys and values of a head look at the present token only -/
def nowH (g : HD) : Bool := (g.k.all nowC) && g.vh.all fun v => v.v.all nowC

theorem now_heads : (heads1.all nowH && heads3.all nowH && heads5.all nowH && heads7.all nowH && heads17.all nowH && heads19.all nowH && (tab 4 quoHead).all nowH) = true := by decide +kernel
theorem now_queries : ((heads1 ++ heads3 ++ heads5 ++ heads7 ++ heads9 ++ heads11).all (fun g => g.q.all nowC) && (heads13 ++ heads15 ++ heads17 ++ heads19).all fun g => g.q.all nowC) = true := by decide +kernel

theorem query_now (l : ℕ) : ∀ g ∈ headsOf l, ∀ c ∈ g.q, nowC c = true := by
  have k := now_queries
  simp only [Bool.and_eq_true, List.all_append, List.all_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, ⟨⟨g, h⟩, i⟩, j⟩ := k
  unfold headsOf
  split
  exacts [a, b, c, d, e, f, g, h, i, j, fun g hg => by simp at hg]

/-- **Where no value is written and no memory is stored to, a head that looks back has its write gate shut.** -/
theorem back_shut {σ : Val} (h0 : σ 0 = 1) (marks : ∀ f ∈ [regGate, isBD, isST0 ++ isSS0, isST1 ++ isSS1], ev σ f = 0) (sd : ∀ r, r < 8 → Bool01 σ (dim (seldId r))) (l : ℕ) :
    ∀ g ∈ headsOf l, (∀ v ∈ g.vh, ev σ v.b ≤ -128) ∨ nowH g = true := by
  have k := now_heads
  simp only [Bool.and_eq_true, List.all_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, q⟩ := k
  have shut : ∀ {g' : Form}, ev σ g' ≤ 0 → ev σ (gateB g') ≤ -128 := fun h => by rw [ev_gateB h0]; linarith
  have file : ∀ sel dest, ∀ v ∈ (fileHead sel dest).vh, ev σ v.b ≤ -128 := fun sel dest v hv => by
    rw [List.mem_singleton.mp hv]; exact shut (g' := regGate) (by rw [marks _ (by simp)])
  have dig : ∀ port i, i < 4 → ∀ v ∈ (digHead port i).vh, ev σ v.b ≤ -128 := fun port i hi v hv => by
    obtain ⟨x, hx, rfl⟩ := mem_tab hv
    refine shut (g' := isBD ++ dim (seldId (2 * i + x)) ++ cst (-1)) ?_
    rw [ev_append, ev_append, marks isBD (by simp), ev_cst _ h0]
    rcases sd (2 * i + x) (by omega) with h | h <;> rw [h] <;> norm_num
  have ram : ∀ h dest, ∀ v ∈ (ramHead h dest).vh, ev σ v.b ≤ -128 := fun h dest v hv => by
    obtain ⟨x, hx, rfl⟩ := mem_tab hv
    interval_cases x
    · exact shut (g' := isST0 ++ isSS0) (by rw [marks _ (by simp)])
    · exact shut (g' := isST1 ++ isSS1) (by rw [marks _ (by simp)])
  intro g hg
  unfold headsOf at hg
  split at hg
  · exact Or.inr (a g hg)
  · exact Or.inr (b g hg)
  · exact Or.inr (c g hg)
  · exact Or.inr (d g hg)
  · rcases List.mem_append.mp (show g ∈ [fileHead rs1Id (fun i => 761 + i), fileHead rs2Id (fun i => 793 + i), fileHead rdId (fun i => 825 + i)] ++ tab 4 quoHead from hg) with hg | hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> exact Or.inl (file _ _)
    · exact Or.inr (q g hg)
  · rcases List.mem_append.mp (show g ∈ tab 4 (digHead 1) ++ tab 4 (digHead 2) from hg) with hg | hg <;> obtain ⟨i, hi, rfl⟩ := mem_tab hg <;> exact Or.inl (dig _ i hi)
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => ramHead h fun i => 2922 + i) from hg); exact Or.inl (ram _ _)
  · obtain ⟨i, hi, rfl⟩ := mem_tab (show g ∈ tab 16 (fun h => ramHead (16 + h) fun i => 2689 + i) from hg); exact Or.inl (ram _ _)
  · exact Or.inr (e g hg)
  · exact Or.inr (f g hg)
  · simp at hg

end Chip
