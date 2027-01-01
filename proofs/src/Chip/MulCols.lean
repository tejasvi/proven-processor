/-
Chip.MulCols: the columns of the multiplier with their corrections and carries.  Whatever the operation is, each digit sum that enters the last
adder of the multiplier is an integer of at most 30; so when no operation of the multiplier runs, its result is 0.
-/
import Chip.Mul
import Chip.Adder

open scoped BigOperators

namespace Chip

/-- the operations of the multiplier, and those of the division group -/
def opsMUL : List ℕ := [uMUL, uMULH, uMULHSU, uMULHU]
def opsDIV : List ℕ := [uDIV, uDIVU, uREM, uREMU]

/-- the state of the multiplier's inputs for operation `u` -/
structure MulU (σ : Val) (u a b q : ℕ) : Prop where
  mark : Mark σ u
  inp : MulIn σ a b q (u ∈ opsDIV)

variable {σ : Val} {u a b q : ℕ}

theorem mulU_of (h0 : σ 0 = 1) (hm : Mark σ u) (ha : Bits σ A 32 a) (hb : Bits σ Bf 32 b) (hq : Bits σ quo 32 q) : MulU σ u a b q :=
  ⟨hm, h0, ha, hb, hq, by unfold divc; rw [ev_anyOf hm _ (by decide) (by decide)]; rfl⟩

/-- the first factor: the quotient register for the division group, else the first operand -/
def fac (u a q : ℕ) : ℕ := if u ∈ opsDIV then q else a

/-- the corrections of the high half for signed operands -/
def caN (u a b j : ℕ) : ℕ := if a.testBit 31 = true ∧ u ∈ [uMULH, uMULHSU] then 15 - dg b j else 0
def cbN (u a b j : ℕ) : ℕ := if b.testBit 31 = true ∧ u = uMULH then 15 - dg a j else 0
def p1N (u a b : ℕ) : ℕ :=
  (if a.testBit 31 = true ∧ u ∈ [uMULH, uMULHSU] then 1 else 0) + if b.testBit 31 = true ∧ u = uMULH then 1 else 0

/-- column `k` with its corrections -/
def colMN (u a b q k : ℕ) : ℕ :=
  colN (fac u a q) b k + (if 8 ≤ k then caN u a b (k - 8) + cbN u a b (k - 8) else 0) + if k = 8 then p1N u a b else 0

theorem colMN_le (u a b q k : ℕ) (hk : k < 16) : colMN u a b q k ≤ 255 := by
  unfold colMN
  have h1 : caN u a b (k - 8) ≤ 15 := by unfold caN; split_ifs <;> omega
  have h2 : cbN u a b (k - 8) ≤ 15 := by unfold cbN; split_ifs <;> omega
  have h3 : p1N u a b ≤ 2 := by unfold p1N; split_ifs <;> omega
  by_cases h : 8 ≤ k
  · have := colN_high (fac u a q) b k h hk
    split_ifs <;> omega
  · have := colN_low (fac u a q) b k (by omega)
    unfold colMax at this
    split_ifs <;> omega

theorem MulU.evMhA (h : MulU σ u a b q) : ev σ mhA = B (u ∈ [uMULH, uMULHSU]) := by
  unfold mhA; exact ev_anyOf h.mark _ (by decide) (by decide)
theorem MulU.evMULH (h : MulU σ u a b q) : ev σ (uf uMULH) = B (u = uMULH) := by
  rw [h.mark uMULH (by decide)]; exact B_congr eq_comm

theorem node_val {ns : List Node} (E : Eqns σ ns) {d : ℕ} {us : List U} (hm : (⟨d, us, 0⟩ : Node) ∈ ns) : σ d = evS σ us / 2 := by
  have := E _ hm; simpa [Eqn] using this

theorem MulU.ca (h : MulU σ u a b q) (E : Eqns σ nodes10) (j : ℕ) (hj : j < 8) : σ (mcaId j) = ((caN u a b j : ℕ) : ℚ) := by
  have hm : (⟨mcaId j, tAnd [A 31, mhA] 1 (nibInv Bf j), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))
    rw [mem_cat]; exact ⟨j, hj, by simp⟩
  have h0 := h.inp.one
  rw [node_val E hm, evS_tAnd σ h0, ev_nibInv h0 h.inp.b j (by omega)]
  · have : B (All σ [A 31, mhA]) = B (a.testBit 31 = true ∧ u ∈ [uMULH, uMULHSU]) := by
      apply B_congr; rw [all_cons, all_cons, h.inp.a 31 (by omega), h.evMhA, B_eq_one, B_eq_one]; simp [all_nil]
    rw [this]; unfold caN dg
    by_cases hc : a.testBit 31 = true ∧ u ∈ [uMULH, uMULHSU]
    · rw [B_true hc, ite_eq_left hc]; push_cast; ring
    · rw [B_false hc, ite_eq_right hc]; simp
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact h.inp.a.lit (by omega)
    · rw [h.evMhA]; exact Lit.b _

theorem MulU.cb (h : MulU σ u a b q) (E : Eqns σ nodes10) (j : ℕ) (hj : j < 8) : σ (mcbId j) = ((cbN u a b j : ℕ) : ℚ) := by
  have hm : (⟨mcbId j, tAnd [Bf 31, uf uMULH] 1 (nibInv A j), 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
    rw [mem_cat]; exact ⟨j, hj, by simp⟩
  have h0 := h.inp.one
  rw [node_val E hm, evS_tAnd σ h0, ev_nibInv h0 h.inp.a j (by omega)]
  · have : B (All σ [Bf 31, uf uMULH]) = B (b.testBit 31 = true ∧ u = uMULH) := by
      apply B_congr; rw [all_cons, all_cons, h.inp.b 31 (by omega), h.evMULH, B_eq_one, B_eq_one]; simp [all_nil]
    rw [this]; unfold cbN dg
    by_cases hc : b.testBit 31 = true ∧ u = uMULH
    · rw [B_true hc, ite_eq_left hc]; push_cast; ring
    · rw [B_false hc, ite_eq_right hc]; simp
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact h.inp.b.lit (by omega)
    · rw [h.evMULH]; exact Lit.b _

theorem MulU.p1 (h : MulU σ u a b q) (E : Eqns σ nodes10) : σ plus1Id = ((p1N u a b : ℕ) : ℚ) := by
  have hm : (⟨plus1Id, tAnd [A 31, mhA] ++ tAnd [Bf 31, uf uMULH], 0⟩ : Node) ∈ nodes10 := by
    unfold nodes10; simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simp)))))
  have h0 := h.inp.one
  rw [node_val E hm, evS_append, evS_tAnd σ h0, evS_tAnd σ h0, ev_cst σ h0]
  · have e1 : B (All σ [A 31, mhA]) = B (a.testBit 31 = true ∧ u ∈ [uMULH, uMULHSU]) := by
      apply B_congr; rw [all_cons, all_cons, h.inp.a 31 (by omega), h.evMhA, B_eq_one, B_eq_one]; simp [all_nil]
    have e2 : B (All σ [Bf 31, uf uMULH]) = B (b.testBit 31 = true ∧ u = uMULH) := by
      apply B_congr; rw [all_cons, all_cons, h.inp.b 31 (by omega), h.evMULH, B_eq_one, B_eq_one]; simp [all_nil]
    rw [e1, e2]; unfold p1N B
    split_ifs <;> norm_num
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact h.inp.b.lit (by omega)
    · rw [h.evMULH]; exact Lit.b _
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact h.inp.a.lit (by omega)
    · rw [h.evMhA]; exact Lit.b _

theorem cond_ble (m n : ℕ) (f : Form) : ev σ (bif Nat.ble m n then f else []) = if m ≤ n then ev σ f else 0 := by
  rw [cond_nil]; by_cases h : m ≤ n
  · rw [ite_eq_left (by simpa [Nat.ble_eq] using h), ite_eq_left h]
  · rw [ite_eq_right (by simpa [Nat.ble_eq] using h), ite_eq_right h]
theorem cond_beq (m n : ℕ) (f : Form) : ev σ (bif Nat.beq m n then f else []) = if m = n then ev σ f else 0 := by
  rw [cond_nil]; by_cases h : m = n
  · rw [ite_eq_left (by subst h; exact Nat.beq_refl m), ite_eq_left h]
  · rw [ite_eq_right (fun hh => h (Nat.eq_of_beq_eq_true hh)), ite_eq_right h]

theorem MulU.ev_colM (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (k : ℕ) (hk : k < 16) :
    ev σ (colM k) = ((colMN u a b q k : ℕ) : ℚ) := by
  unfold colM colMN
  rw [ev_append, ev_append, h.inp.ev_colS E F k, cond_ble, cond_beq, ev_append, ev_dim, ev_dim, ev_dim, h.p1 E]
  push_cast
  congr 1
  · congr 1
    by_cases h8 : 8 ≤ k
    · rw [ite_eq_left h8, ite_eq_left h8, h.ca E _ (by omega), h.cb E _ (by omega)]
    · rw [ite_eq_right h8, ite_eq_right h8]
/-- the columns of `a + q * b` and of `a - q * b`, the latter with an offset -/
def remPN (u a b q k : ℕ) : ℕ := dg a k + colN (fac u a q) b k
def remMN (u a b q k : ℕ) : ℕ := rmOff k + dg a k - colN (fac u a q) b k

theorem rmOff_big (k : ℕ) (hk : k < 8) : colMax k < rmOff k ∧ rmOff k + 15 ≤ 242 ∧ (k < 7 → rmOff k + 15 ≤ 212) := by
  interval_cases k <;> simp [colMax, rmOff]

theorem MulU.ev_remP (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (k : ℕ) (hk : k < 8) :
    ev σ (remP k) = ((remPN u a b q k : ℕ) : ℚ) := by
  unfold remP remPN
  rw [ev_append, ev_nib h.inp.a k (by omega), h.inp.ev_colS E F k]; push_cast; rfl

theorem MulU.ev_remM (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (k : ℕ) (hk : k < 8) :
    ev σ (remM k) = ((remMN u a b q k : ℕ) : ℚ) := by
  have h1 := colN_low (fac u a q) b k hk
  have h2 := (rmOff_big k hk).1
  unfold remM remMN
  rw [ev_append, ev_append, ev_smul, ev_nib h.inp.a k (by omega), h.inp.ev_colS E F k, ev_cst σ h.inp.one, Nat.cast_sub (by unfold fac at h1 ⊢; omega)]
  push_cast; unfold dg fac; push_cast; ring

/-- the carries of the three kinds of columns -/
theorem MulU.mc (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14) (k : ℕ) (hk : k < 16) :
    σ (mcId k) = ((colMN u a b q k / 16 : ℕ) : ℚ) := by
  have hm : (⟨mcId k, split (colM k) 0 255, 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))))
    rw [mem_cat]; exact ⟨k, hk, by simp⟩
  rw [node_val G hm, evS_split σ h.inp.one _ 0 255 _ (h.ev_colM E F k hk) (by omega) (colMN_le u a b q k hk)]; norm_num

theorem MulU.rpc (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14) (k : ℕ) (hk : k < 8) :
    σ (rpcId k) = ((remPN u a b q k / 16 : ℕ) : ℚ) := by
  have hm : (⟨rpcId k, split (remP k) 0 (15 + colMax k), 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_))))))
    rw [mem_cat]; exact ⟨k, hk, by simp⟩
  have h1 := colN_low (fac u a q) b k hk
  have h2 := dg_lt a k
  rw [node_val G hm, evS_split σ h.inp.one _ 0 _ _ (h.ev_remP E F k hk) (by omega) (by unfold remPN; omega)]; norm_num

theorem MulU.rmc (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14) (k : ℕ) (hk : k < 8) :
    σ (rmcId k) = ((remMN u a b q k / 16 : ℕ) : ℚ) := by
  have hm : (⟨rmcId k, split (remM k) (rmOff k - colMax k) (rmOff k + 15), 0⟩ : Node) ∈ nodes14 := by
    unfold nodes14; simp only [List.mem_append]
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ?_)))))
    rw [mem_cat]; exact ⟨k, hk, by simp⟩
  have h1 := colN_low (fac u a q) b k hk
  have h2 := dg_lt a k
  have h3 := (rmOff_big k hk).1
  rw [node_val G hm, evS_split σ h.inp.one _ _ _ _ (h.ev_remM E F k hk) (by unfold remMN; omega) (by unfold remMN; omega)]; norm_num

/-! ### the digit sums of the last adder -/

/-- a column's own digit plus the carry of the column below -/
def digSum (c : ℕ → ℕ) (k : ℕ) : ℕ := c k % 16 + if k = 0 then 0 else c (k - 1) / 16

theorem digSum_le (c : ℕ → ℕ) (k : ℕ) (h : ∀ j, j < k → c j ≤ 255) : digSum c k ≤ 30 := by
  unfold digSum
  have := Nat.mod_lt (c k) (show 0 < 16 by norm_num)
  split_ifs with hk
  · omega
  · have := h (k - 1) (by omega); omega

theorem ev_sub (e : Form) (c : ℕ → ℕ) (k : ℕ) (N : ℕ → ℕ) (he : ev σ e = ((N k : ℕ) : ℚ)) (hc : ∀ j, j ≤ k → σ (c j) = ((N j / 16 : ℕ) : ℚ)) :
    ev σ (e ++ smul (-16) (dim (c k)) ++ bif Nat.beq k 0 then [] else dim (c (k - 1))) = ((digSum N k : ℕ) : ℚ) := by
  have h1 := Nat.div_add_mod (N k) 16
  have h2 : ((N k : ℕ) : ℚ) = 16 * ((N k / 16 : ℕ) : ℚ) + ((N k % 16 : ℕ) : ℚ) := by exact_mod_cast h1.symm
  rw [ev_append, ev_append, ev_smul, ev_dim, he, hc k le_rfl]
  unfold digSum
  by_cases hk : k = 0
  · subst hk
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, ite_eq_left rfl, h2]; push_cast; simp
  · have : Nat.beq k 0 = false := by
      cases hb : Nat.beq k 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hk
    rw [this, Bool.cond_false, ite_eq_right hk, ev_dim, hc (k - 1) (by omega), h2]; push_cast; ring

theorem MulU.evMulAny (h : MulU σ u a b q) : ev σ mulAny = B (u ∈ opsMUL) := by
  unfold mulAny; exact ev_anyOf h.mark _ (by decide) (by decide)
theorem MulU.evRemc (h : MulU σ u a b q) : ev σ remc = B (u ∈ [uREM, uREMU]) := by
  unfold remc; exact ev_anyOf h.mark _ (by decide) (by decide)

/-- the three digit sums of place `k`, each an integer of at most 30 -/
theorem MulU.entries (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14) (hs : Bool01 σ (dim sigmaId))
    (k : ℕ) (hk : k < 16) : ∀ e ∈ mulForms k, Entry σ 30 e ∧ (mulAny ∈ e.2 ∨ remc ∈ e.2) := by
  have hr : ∀ j, j < 8 → remPN u a b q j ≤ 255 := by
    intro j hj
    have h1 := colN_low (fac u a q) b j hj
    have h2 := dg_lt a j
    unfold remPN; unfold colMax at h1; omega
  have hm : ∀ j, j < 8 → remMN u a b q j ≤ 255 := by
    intro j hj
    have h2 := dg_lt a j
    have h3 := (rmOff_big j hj).2.1
    unfold remMN; omega
  intro e he
  unfold mulForms at he
  simp only [List.mem_cons] at he
  rcases he with rfl | he
  · refine ⟨⟨⟨_, ev_sub _ mcId k (colMN u a b q) (h.ev_colM E F k hk) fun j hj => h.mc E F G j (by omega),
      digSum_le _ _ fun j hj => colMN_le u a b q j (by omega)⟩, ?_⟩, Or.inl (by simp)⟩
    intro f hf; simp only [List.mem_singleton] at hf; subst hf; rw [h.evMulAny]; exact Lit.b _
  · cases hb : Nat.blt k 8
    · rw [hb] at he; simp at he
    · have hk8 : k < 8 := by simpa [Nat.blt_eq] using hb
      rw [hb, Bool.cond_true] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · refine ⟨⟨⟨_, ev_sub _ rpcId k (remPN u a b q) (h.ev_remP E F k hk8) fun j hj => h.rpc E F G j (by omega),
          digSum_le _ _ fun j hj => hr j (by omega)⟩, ?_⟩, Or.inr (by simp)⟩
        intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rw [h.evRemc]; exact Lit.b _
        · exact hs.lit
      · refine ⟨⟨⟨_, ev_sub _ rmcId k (remMN u a b q) (h.ev_remM E F k hk8) fun j hj => h.rmc E F G j (by omega),
          digSum_le _ _ fun j hj => hm j (by omega)⟩, ?_⟩, Or.inr (by simp)⟩
        intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rw [h.evRemc]; exact Lit.b _
        · exact (hs.neg h.inp.one).lit

/-- when neither a multiplication nor a remainder runs, all 64 result bits of the multiplier are 0 -/
theorem MulU.idle (h : MulU σ u a b q) (E : Eqns σ nodes10) (F : Eqns σ nodes12) (G : Eqns σ nodes14) (I : Eqns σ nodes16)
    (K : Eqns σ nodes18) (hs : Bool01 σ (dim sigmaId)) (hu : u ∉ opsMUL) (hu' : u ∉ [uREM, uREMU]) (i : ℕ) (hi : i < 64) :
    σ (mresId i) = 0 := by
  have h1 : ∀ k, k < 16 → Eqns σ (stage1 mulBase mulForms 30 k) := by
    apply Eqns.cat.mp
    exact I.of_mem fun x hx => by
      unfold nodes16; simp only [List.mem_append]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))))
  have h2 : Eqns σ (stage2 mulBase mresId mcoutId 16) := K.of_mem fun x hx => by
    unfold nodes18; simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
  refine (adder_idle h.inp.one h1 h2 fun k hk e he => ?_).1 i (by omega)
  obtain ⟨a1, a2⟩ := h.entries E F G hs k hk e he
  refine ⟨a1, ?_⟩
  rcases a2 with a2 | a2
  · exact not_all_of σ a2 (by rw [h.evMulAny, B_false hu]; norm_num)
  · exact not_all_of σ a2 (by rw [h.evRemc, B_false hu']; norm_num)

end Chip
