/-
Chip.Val: the choice of the result.  Every result bit is a sum over 38 sources, each gated by operation marks; with exactly one mark set
only its own source counts, whatever the other sources hold, as long as each of their numbers is an integer that is at most 1.
-/
import Chip.Sem

open scoped BigOperators

namespace Chip

/-- a source: the literals that select it, and its 32 bits -/
abbrev Src := List Form × (ℕ → Form)

/-- the units of bit `i` of one source; a bit that is always 0 has none -/
def srcU (i : ℕ) (x : Src) : List U := match x.2 i with | [] => [] | b => tAnd (b :: x.1)

/-- every number that a source uses is a literal -/
def SrcLit (σ : Val) (x : Src) : Prop := (∀ f ∈ x.1, Lit (ev σ f)) ∧ ∀ i, i < 32 → Lit (ev σ (x.2 i))

theorem evS_srcU (σ : Val) (h0 : σ 0 = 1) (i : ℕ) (hi : i < 32) (x : Src) (h : SrcLit σ x) :
    evS σ (srcU i x) = 2 * B (ev σ (x.2 i) = 1 ∧ All σ x.1) := by
  unfold srcU
  have hb := h.2 i hi
  cases hx : x.2 i with
  | nil =>
    have : ¬((ev σ ([] : Form) = 1) ∧ All σ x.1) := by simp
    rw [B_false this]; simp
  | cons p f =>
    rw [hx] at hb
    simp only
    rw [evS_tAnd σ h0 _ _ _ (by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hb
      · exact h.1 l hl), ev_cst σ h0]
    have : B (All σ ((p :: f) :: x.1)) = B (ev σ (p :: f) = 1 ∧ All σ x.1) := B_congr (all_cons σ _ _)
    rw [this]; push_cast; ring

/-- the sources, each with the operations that its first literal adds up -/
def Heads (L : List Src) (O : List (List ℕ)) : Prop := L.map (fun x => x.1.head?) = O.map fun us => some (anyOf us)

/-- sources that are not selected add nothing -/
theorem sum_idle (σ : Val) (h0 : σ 0 = 1) {u : ℕ} (hM : Mark σ u) (i : ℕ) (hi : i < 32) (L : List Src) (O : List (List ℕ))
    (hH : Heads L O) (hL : ∀ x ∈ L, SrcLit σ x) (hO : ∀ us ∈ O, us.Nodup ∧ (∀ v ∈ us, v < 59) ∧ u ∉ us) :
    evS σ (L.foldr (fun x acc => srcU i x ++ acc) []) = 0 := by
  induction L generalizing O with
  | nil => rfl
  | cons x L ih =>
    cases O with
    | nil => simp [Heads] at hH
    | cons us O =>
      simp only [Heads, List.map_cons, List.cons.injEq] at hH
      rw [List.foldr_cons, evS_append, ih O hH.2 (fun y hy => hL y (List.mem_cons_of_mem _ hy)) fun w hw => hO w (List.mem_cons_of_mem _ hw),
        evS_srcU σ h0 i hi x (hL x List.mem_cons_self)]
      obtain ⟨a, b, c⟩ := hO us List.mem_cons_self
      have hh : anyOf us ∈ x.1 := List.mem_of_mem_head? hH.1
      rw [B_false]; · simp
      rintro ⟨_, hA⟩
      have := hA _ hh
      rw [ev_anyOf hM us a b, B_false c] at this
      norm_num at this

/-- the operations of the 38 sources, in order -/
def srcOps : List (List ℕ) :=
  [[uADD, uADDI, uSUB], [uLUI], [uAUIPC], [uMISA], [uAND, uANDI, uOR, uORI, uXOR, uXORI], [uSLL, uSLLI, uSRL, uSRLI, uSRA, uSRAI],
   [uLB, uLH, uLW, uLBU, uLHU], [uMUL], [uMULH, uMULHSU, uMULHU], [uSH1ADD, uSH2ADD, uSH3ADD], [uLW],
   [uLBU], [uLB], [uLHU], [uLH], [uLBU], [uLB], [uLBU], [uLB], [uLHU], [uLH], [uLBU], [uLB], [uLW],
   [uLBU], [uLB], [uLHU], [uLH], [uLBU], [uLB], [uLBU], [uLB], [uLHU], [uLH], [uLBU], [uLB], [uDIV, uDIVU], [uREM, uREMU]]

theorem heads_srcs : Heads srcs srcOps := by unfold Heads; rfl
theorem srcOps_ok : ∀ us ∈ srcOps, us.Nodup ∧ ∀ v ∈ us, v < 59 := by decide

/-- the units of a result bit are those of the sources, and for bit 0 the two comparison results -/
theorem valU_eq (i : ℕ) : valU i = srcs.foldr (fun x acc => srcU i x ++ acc) [] ++
    bif Nat.beq i 0 then tAnd [dim sltId, sltish] ++ tAnd [dim sltuId, sltuish] else [] := rfl

/-- the numbers that the choice of the result reads are literals -/
structure ValLit (σ : Val) : Prop where
  src : ∀ x ∈ srcs, SrcLit σ x
  slt : Lit (σ sltId)
  sltu : Lit (σ sltuId)

/-- the two comparison results add nothing unless the operation is a comparison -/
theorem slt_idle (σ : Val) (h0 : σ 0 = 1) {u : ℕ} (hM : Mark σ u) (hV : ValLit σ) (hu : u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) (i : ℕ) :
    evS σ (bif Nat.beq i 0 then tAnd [dim sltId, sltish] ++ tAnd [dim sltuId, sltuish] else []) = 0 := by
  have e1 : ev σ sltish = 0 := by
    unfold sltish; rw [ev_anyOf hM _ (by decide) (by decide), B_false]
    intro h; apply hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto
  have e2 : ev σ sltuish = 0 := by
    unfold sltuish; rw [ev_anyOf hM _ (by decide) (by decide), B_false]
    intro h; apply hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto
  cases Nat.beq i 0
  · rfl
  · rw [Bool.cond_true, evS_append, evS_tAnd σ h0, evS_tAnd σ h0]
    · rw [B_false (not_all_of σ (f := sltish) (by simp) (by rw [e1]; norm_num)), B_false (not_all_of σ (f := sltuish) (by simp) (by rw [e2]; norm_num))]
      ring
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [ev_dim]; exact hV.sltu
      · rw [e2]; exact Lit.zero
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [ev_dim]; exact hV.slt
      · rw [e1]; exact Lit.zero

theorem val_eqn {σ : Val} (E : Eqns σ nodes20) (i : ℕ) (hi : i < 32) : σ (valId i) = evS σ (valU i) / 2 := by
  have : (⟨valId i, valU i, 0⟩ : Node) ∈ nodes20 := by
    unfold nodes20
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [mem_cat]; exact ⟨i, hi, by simp⟩
  have := E _ this
  simpa [Eqn] using this

/-- With exactly the mark of operation `u` set, and `u` served by the source at place `k` alone, the result is that source's bits. -/
theorem val_of_src {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes20) {u : ℕ} (hM : Mark σ u) (hV : ValLit σ)
    (hu : u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) (k : ℕ) (x : Src) (hx : srcs = srcs.take k ++ x :: srcs.drop (k + 1))
    (h1 : ∀ us ∈ srcOps.take k, u ∉ us) (h2 : ∀ us ∈ srcOps.drop (k + 1), u ∉ us) (hs : All σ x.1) (i : ℕ) (hi : i < 32) :
    σ (valId i) = B (ev σ (x.2 i) = 1) := by
  rw [val_eqn E i hi, valU_eq, evS_append, slt_idle σ h0 hM hV hu]
  have hf : ∀ L M : List Src, evS σ ((L ++ M).foldr (fun x acc => srcU i x ++ acc) []) =
      evS σ (L.foldr (fun x acc => srcU i x ++ acc) []) + evS σ (M.foldr (fun x acc => srcU i x ++ acc) []) := by
    intro L M
    induction L with
    | nil => simp
    | cons y L ih => simp only [List.cons_append, List.foldr_cons, evS_append, ih]; ring
  have hH1 : Heads (srcs.take k) (srcOps.take k) := by
    have := congrArg (List.take k) heads_srcs
    simpa [Heads, List.map_take] using this
  have hH2 : Heads (srcs.drop (k + 1)) (srcOps.drop (k + 1)) := by
    have := congrArg (List.drop (k + 1)) heads_srcs
    simpa [Heads, List.map_drop] using this
  have m1 : ∀ y ∈ srcs.take k, SrcLit σ y := fun y hy => hV.src y (List.mem_of_mem_take hy)
  have m2 : ∀ y ∈ srcs.drop (k + 1), SrcLit σ y := fun y hy => hV.src y (List.mem_of_mem_drop hy)
  have mx : SrcLit σ x := hV.src x (by rw [hx]; simp)
  conv_lhs => rw [hx]
  rw [hf, List.foldr_cons, evS_append,
    sum_idle σ h0 hM i hi _ _ hH1 m1 fun us hus => ⟨(srcOps_ok us (List.mem_of_mem_take hus)).1, (srcOps_ok us (List.mem_of_mem_take hus)).2, h1 us hus⟩,
    sum_idle σ h0 hM i hi _ _ hH2 m2 fun us hus => ⟨(srcOps_ok us (List.mem_of_mem_drop hus)).1, (srcOps_ok us (List.mem_of_mem_drop hus)).2, h2 us hus⟩,
    evS_srcU σ h0 i hi x mx]
  have : B (ev σ (x.2 i) = 1 ∧ All σ x.1) = B (ev σ (x.2 i) = 1) := B_congr ⟨fun h => h.1, fun h => ⟨h, hs⟩⟩
  rw [this]; ring

/-- With the mark of a comparison set, the result is the comparison bit in bit 0 and zeros above. -/
theorem val_of_slt {σ : Val} (h0 : σ 0 = 1) (E : Eqns σ nodes20) {u : ℕ} (hM : Mark σ u) (hV : ValLit σ)
    (hu : u ∈ [uSLT, uSLTI, uSLTU, uSLTIU]) (i : ℕ) (hi : i < 32) :
    σ (valId i) = B (i = 0 ∧ (if u = uSLT ∨ u = uSLTI then σ sltId = 1 else σ sltuId = 1)) := by
  rw [val_eqn E i hi, valU_eq, evS_append,
    sum_idle σ h0 hM i hi _ _ heads_srcs hV.src fun us hus => ⟨(srcOps_ok us hus).1, (srcOps_ok us hus).2, by
      revert us; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl | rfl | rfl <;> decide⟩]
  have e1 : ev σ sltish = B (u = uSLT ∨ u = uSLTI) := by
    unfold sltish; rw [ev_anyOf hM _ (by decide) (by decide)]; exact B_congr (by simp)
  have e2 : ev σ sltuish = B (u = uSLTU ∨ u = uSLTIU) := by
    unfold sltuish; rw [ev_anyOf hM _ (by decide) (by decide)]; exact B_congr (by simp)
  by_cases hz : i = 0
  · subst hz
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, evS_append, evS_tAnd σ h0, evS_tAnd σ h0]
    · rw [ev_cst σ h0]
      have a1 : All σ [dim sltId, sltish] ↔ σ sltId = 1 ∧ (u = uSLT ∨ u = uSLTI) := by
        rw [all_cons, all_cons, ev_dim, e1, B_eq_one]; simp [all_nil]
      have a2 : All σ [dim sltuId, sltuish] ↔ σ sltuId = 1 ∧ (u = uSLTU ∨ u = uSLTIU) := by
        rw [all_cons, all_cons, ev_dim, e2, B_eq_one]; simp [all_nil]
      by_cases hc : u = uSLT ∨ u = uSLTI
      · have hc' : ¬(u = uSLTU ∨ u = uSLTIU) := by rcases hc with rfl | rfl <;> decide
        rw [B_congr a1, B_congr a2, B_false (p := σ sltuId = 1 ∧ _) (fun h => hc' h.2)]
        have : B (σ sltId = 1 ∧ (u = uSLT ∨ u = uSLTI)) = B (0 = 0 ∧ if u = uSLT ∨ u = uSLTI then σ sltId = 1 else σ sltuId = 1) :=
          B_congr (by simp [hc])
        rw [this]; push_cast; ring
      · have hc' : u = uSLTU ∨ u = uSLTIU := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; tauto
        rw [B_congr a1, B_congr a2, B_false (p := σ sltId = 1 ∧ _) (fun h => hc h.2)]
        have : B (σ sltuId = 1 ∧ (u = uSLTU ∨ u = uSLTIU)) = B (0 = 0 ∧ if u = uSLT ∨ u = uSLTI then σ sltId = 1 else σ sltuId = 1) :=
          B_congr (by simp [hc, hc'])
        rw [this]; push_cast; ring
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [ev_dim]; exact hV.sltu
      · rw [e2]; exact Lit.b _
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [ev_dim]; exact hV.slt
      · rw [e1]; exact Lit.b _
  · have : Nat.beq i 0 = false := by
      cases hb : Nat.beq i 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hz
    rw [this, Bool.cond_false, B_false (fun h => hz h.1)]; simp

end Chip
