/-
Chip.TableLemmas: one-hot rows, written rows and reads of the attention heads.
-/
import Chip.Table

open scoped BigOperators

namespace Chip

/-! ### lists -/

theorem catFrom_map {α : Type} (f : ℕ → α) (n lo : ℕ) : catFrom (fun i => [f i]) lo n = (List.range n).map fun i => f (lo + i) := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    rw [catFrom, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.singleton_append, add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left; intro i _
    simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega

theorem tab_eq {α : Type} (n : ℕ) (f : ℕ → α) : tab n f = (List.range n).map f := by
  unfold tab cat; rw [catFrom_map]; simp

theorem filter_range_one (n r : ℕ) (h : r < n) (p : ℕ → Bool) (hp : ∀ i, i < n → (p i = true ↔ i = r)) : (List.range n).filter p = [r] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hr : r = n
    · subst hr
      have e : (List.range r).filter p = [] := by
        rw [List.filter_eq_nil_iff]; intro i hi
        have := List.mem_range.mp hi
        rw [hp i (by omega)]; omega
      rw [e]; simp [(hp r (by omega)).mpr rfl]
    · rw [ih (by omega) fun i hi => hp i (by omega)]
      have : p n = false := by
        cases hb : p n
        · rfl
        · exact absurd ((hp n (by omega)).mp hb).symm hr
      simp [this]

theorem filter_range_none (n : ℕ) (p : ℕ → Bool) (hp : ∀ i, i < n → p i = false) : (List.range n).filter p = [] := by
  rw [List.filter_eq_nil_iff]; intro i hi; rw [hp i (List.mem_range.mp hi)]; simp

/-! ### chosen rows -/

/-- a form over the last four positions -/
def evT (σ : Vals) (n : ℕ) (f : Form) (t : List ℤ) : ℚ := chv σ n ⟨0, f, t⟩

theorem chv_now (σ : Vals) (n i : ℕ) (f : Form) : chv σ n ⟨i, f, [1, 0, 0, 0]⟩ = ev (σ n) f := by simp [chv, tapAt]
theorem chv_last (σ : Vals) (n i : ℕ) (f : Form) : chv σ n ⟨i, f, [0, 1, 0, 0]⟩ = ev (σ (n - 1)) f := by simp [chv, tapAt]

/-- a selecting channel at the present position -/
theorem chv_pick {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) (r : ℕ) (e : Form) : chv σ n (pick r e) = 256 * ev (σ n) e - 128 := by
  unfold pick; rw [chv_now, ev_append, ev_smul, ev_cst _ h0]; push_cast; ring
/-- a selecting channel one position back -/
theorem chv_pick1 {σ : Vals} {n : ℕ} (h0 : σ (n - 1) 0 = 1) (r : ℕ) (e : Form) : chv σ n (pick r e [0, 1, 0, 0]) = 256 * ev (σ (n - 1)) e - 128 := by
  unfold pick; rw [chv_last, ev_append, ev_smul, ev_cst _ h0]; push_cast; ring

/-- the row whose form is 1 is chosen, all others are not: `y i` are integers that are at most 1 -/
theorem rowsOn_tab {σ : Vals} {n m : ℕ} (c : ℕ → Ch) (g : ℕ → ℕ) (y : ℕ → ℚ) (hi : ∀ i, i < m → (c i).i = g i)
    (hy : ∀ i, i < m → chv σ n (c i) = 256 * y i - 128) (hl : ∀ i, i < m → Lit (y i)) :
    rowsOn σ n (tab m c) = ((List.range m).filter fun i => decide (y i = 1)).map g := by
  unfold rowsOn
  rw [tab_eq, List.filter_map, List.map_map]
  have : (List.range m).filter ((fun c => decide (0 < chv σ n c)) ∘ c) = (List.range m).filter fun i => decide (y i = 1) := by
    apply List.filter_congr
    intro i hi'
    have hm := List.mem_range.mp hi'
    simp only [Function.comp, hy i hm]
    obtain ⟨z, hz, hz1⟩ := hl i hm
    rw [hz]
    congr 1
    apply propext
    constructor
    · intro h
      have h2 : (0 : ℤ) < 256 * z - 128 := by exact_mod_cast h
      have : z = 1 := by omega
      rw [this]; norm_num
    · intro h; rw [h]; norm_num
  rw [this]
  apply List.map_congr_left
  intro i hi'
  exact hi i (List.mem_range.mp (List.mem_filter.mp hi').1)

/-- exactly one row is chosen -/
theorem rowsOn_one {σ : Vals} {n m : ℕ} (c : ℕ → Ch) (g : ℕ → ℕ) (y : ℕ → ℚ) (hi : ∀ i, i < m → (c i).i = g i)
    (hy : ∀ i, i < m → chv σ n (c i) = 256 * y i - 128) (hl : ∀ i, i < m → Lit (y i)) (r : ℕ) (hr : r < m)
    (h1 : ∀ i, i < m → (y i = 1 ↔ i = r)) : rowsOn σ n (tab m c) = [g r] := by
  rw [rowsOn_tab c g y hi hy hl, filter_range_one m r hr _ fun i hi' => by rw [decide_eq_true_iff]; exact h1 i hi']; rfl

/-- no row is chosen -/
theorem rowsOn_none {σ : Vals} {n m : ℕ} (c : ℕ → Ch) (g : ℕ → ℕ) (y : ℕ → ℚ) (hi : ∀ i, i < m → (c i).i = g i)
    (hy : ∀ i, i < m → chv σ n (c i) = 256 * y i - 128) (hl : ∀ i, i < m → Lit (y i))
    (h1 : ∀ i, i < m → y i ≠ 1) : rowsOn σ n (tab m c) = [] := by
  rw [rowsOn_tab c g y hi hy hl, filter_range_none m _ fun i hi' => by rw [decide_eq_false_iff_not]; exact h1 i hi']; rfl

/-- the sum of the literals minus their number plus 1 is 1 exactly when all are 1 -/
theorem ev_andPre {σ : Val} (h0 : σ 0 = 1) (l : List Form) (h : ∀ f ∈ l, Lit (ev σ f)) :
    Lit (ev σ (andPre l)) ∧ (ev σ (andPre l) = 1 ↔ All σ l) := by
  obtain ⟨z, h1, h2, h3⟩ := lits_sum (l.map (ev σ)) (by simpa using h)
  simp only [List.length_map] at h2 h3
  have e : ev σ (andPre l) = ((z + (1 - l.length) : ℤ) : ℚ) := by
    unfold andPre; rw [ev_append, ev_sum, h1, ev_cst σ h0]; push_cast; ring
  refine ⟨⟨_, e, by omega⟩, ?_⟩
  rw [e]
  constructor
  · intro hh
    have : z + (1 - l.length) = 1 := by exact_mod_cast hh
    have := h3.mp (by omega)
    simpa [All] using this
  · intro hh
    have := h3.mpr (by simpa [All] using hh)
    rw [this]; push_cast; ring

/-! ### written rows -/

/-- the row that a list of constant columns and `m` numbered bit columns writes -/
theorem newRow_ref {σ : Vals} {n m : ℕ} (e : Form) (c : ℕ → Ch) (hc : ∀ i, i < m → (c i).i = 2 + i) (k : ℕ) :
    newRow σ n (refCh e ++ tab m c) k =
      if k < 2 then max (ev (σ n) (smul 16777216 e)) 0 else if k < 2 + m then max (chv σ n (c (k - 2))) 0 else 0 := by
  unfold newRow refCh
  by_cases h0 : k = 0
  · subst h0; simp [chv_now]
  by_cases h1 : k = 1
  · subst h1; simp [chv_now]
  have e0 : Nat.beq 0 k = false := by
    cases hb : Nat.beq 0 k
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb).symm h0
  have e1 : Nat.beq 1 k = false := by
    cases hb : Nat.beq 1 k
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb).symm h1
  rw [ite_eq_right (by omega)]
  simp only [List.cons_append, List.nil_append, List.find?_cons, e0, e1]
  rw [tab_eq]
  by_cases hk : k < 2 + m
  · rw [ite_eq_left hk]
    have : ((List.range m).map c).find? (fun v => Nat.beq v.i k) = some (c (k - 2)) := by
      rw [List.find?_map]
      have hf : (List.range m).find? ((fun v => Nat.beq v.i k) ∘ c) = some (k - 2) := by
        rw [List.find?_range_eq_some]
        refine ⟨?_, by simp; omega, ?_⟩
        · simp only [Function.comp, hc (k - 2) (by omega), show 2 + (k - 2) = k by omega]; exact Nat.beq_refl k
        · intro j hj
          simp only [Function.comp, hc j (by omega)]
          cases hb : Nat.beq (2 + j) k
          · rfl
          · have := Nat.eq_of_beq_eq_true hb; omega
      rw [hf]; rfl
    rw [this]
  · rw [ite_eq_right hk]
    have : ((List.range m).map c).find? (fun v => Nat.beq v.i k) = none := by
      rw [List.find?_eq_none]
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      have := List.mem_range.mp hj
      rw [hc j this]
      intro hb; have := Nat.eq_of_beq_eq_true hb; omega
    rw [this]

/-! ### reads -/

theorem readCol_nil (S : St) (c : ℕ) : readCol S [] c = 0 := by simp [readCol]
/-- one row with its constant -/
theorem readCol_one (S : St) (r c : ℕ) (h : S r 0 = 16777216) : readCol S [r] c = S r c / 2097152 := by
  unfold readCol; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h]; norm_num; ring
/-- a row that was never written -/
theorem readCol_empty (S : St) (r c : ℕ) (h : S r 0 = 0) : readCol S [r] c = 0 := by
  unfold readCol; simp [h]
/-- two rows whose constants add up to `d` -/
theorem readCol_two (S : St) (r r' c : ℕ) (d : ℚ) (hd : d ≠ 0) (h : S r 0 + S r' 0 = d) : readCol S [r, r'] c = (S r c + S r' c) * 8 / d := by
  unfold readCol; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h]; rw [ite_eq_right hd]

/-! ### outputs -/

theorem sum_map_range (m : ℕ) (f : ℕ → ℚ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- a value head whose outputs are numbered columns adds to value `v` what its columns with this destination hold -/
theorem vhOut_tab (σ : Vals) (n m : ℕ) (qs : List Ch) (h : VH) (S : St) (z : ℕ → Form) (dest : ℕ → ℕ) (hz : h.z = tab m fun i => (2 + i, z i))
    (ho : h.out = tab m fun i => (2 + i, dest i, 128)) (v : ℕ) :
    vhOut σ n qs h S v = ∑ i ∈ Finset.range m, if dest i = v then 128 * (max (ev (σ n) (z i)) 0 * readCol S (rowsOn σ n qs) (2 + i)) else 0 := by
  unfold vhOut
  rw [ho, tab_eq, List.map_map, ← sum_map_range]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hm := List.mem_range.mp hi
  simp only [Function.comp]
  have : (h.z.find? fun w => Nat.beq w.1 (2 + i)) = some (2 + i, z i) := by
    rw [hz, tab_eq, List.find?_map]
    have hf : (List.range m).find? ((fun w : ℕ × Form => Nat.beq w.1 (2 + i)) ∘ fun i => (2 + i, z i)) = some i := by
      rw [List.find?_range_eq_some]
      refine ⟨by simp only [Function.comp]; exact Nat.beq_refl _, by simpa using hm, ?_⟩
      intro j hj
      simp only [Function.comp]
      cases hb : Nat.beq (2 + j) (2 + i)
      · rfl
      · have := Nat.eq_of_beq_eq_true hb; omega
    rw [hf]; rfl
  rw [this]; simp

end Chip
