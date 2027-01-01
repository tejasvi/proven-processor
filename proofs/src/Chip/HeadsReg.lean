/-
Chip.HeadsReg: the register file over the positions of a run.  Three heads hold the same 31 rows, one for each read port.  A bit of a register is
spread over several columns, one for each kind of token that can write it; at every write exactly one of them can be set, so the sum of the
columns is the bit.
-/
import Chip.RomRead

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- a numbered list as a table -/
theorem numbered_tab {α β : Type} (F : ℕ → α → β) (l : List α) (d : α) (lo : ℕ) : numbered F lo l = tab l.length fun j => F (lo + j) (l.getD j d) := by
  rw [numbered_eq, tab_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [h1]

/-- a sum over the columns of bit `i` is a sum over the sources of bit `i` -/
theorem sum_cols (G : RCol → ℚ) (i : ℕ) (hi : i < 32) :
    ∑ j ∈ Finset.range rcN, (if (rc j).1 = i then G (rc j) else 0) = ((regSrc i).map fun s => G (i, s)).sum := by
  have e1 : ∑ j ∈ Finset.range rcN, (if (rc j).1 = i then G (rc j) else 0) = (regCols.map fun p => if p.1 = i then G p else 0).sum := by
    rw [← sum_map_range]
    congr 1
  rw [e1]
  have e2 : ∀ (f : ℕ → List RCol) (n lo : ℕ), ((catFrom f lo n).map fun p => if p.1 = i then G p else 0).sum =
      ∑ k ∈ Finset.range n, ((f (lo + k)).map fun p => if p.1 = i then G p else 0).sum := by
    intro f n
    induction n with
    | zero => intro lo; simp [catFrom]
    | succ n ih =>
      intro lo
      rw [catFrom, List.map_append, List.sum_append, ih, Finset.sum_range_succ', add_comm]
      simp only [add_zero]
      congr 1
      apply Finset.sum_congr rfl; intro k _
      rw [show lo + 1 + k = lo + (k + 1) by ring]
  unfold regCols cat
  rw [e2, Finset.sum_eq_single i]
  · rw [Nat.zero_add, List.map_map]
    congr 1; apply List.map_congr_left; intro s _; simp
  · intro k _ hne
    rw [List.map_map]
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    simp only [Function.comp, Nat.zero_add]; rw [ite_eq_right hne]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-- the value head of the register file -/
def fileVH (dest : ℕ → ℕ) : VH :=
  ⟨refCh (cst 1) ++ numbered (fun c s => bitCh c s.2.1 s.2.2) 2 regCols, [], gateB regGate, numbered (fun c _ => (c, cst 128)) 2 regCols,
    numbered (fun c s => (c, dest s.1, 128)) 2 regCols⟩

theorem fileHead_eq (sel : ℕ → ℕ) (dest : ℕ → ℕ) : fileHead sel dest =
    ⟨tab 31 fun r => pick (r + 1) (dim (sel (r + 1))), tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0], [fileVH dest]⟩ := rfl

/-- the read of the register file: the bits of the chosen register, or 0 if none is chosen -/
theorem file_read {σ : Vals} {n : ℕ} {sel : ℕ → ℕ} {dest : ℕ → ℕ} {S : St} {reg : ℕ → Word} (h0 : σ n 0 = 1) (hS : RegRows S reg) {r : ℕ} (hr : r < 32)
    (hsel : ∀ k, 1 ≤ k → k < 32 → ev (σ n) (dim (sel k)) = B (k = r)) (hd : ∀ i k, i < 32 → dest i = dest k → i = k) (i : ℕ) (hi : i < 32) :
    vhOut σ n (tab 31 fun r => pick (r + 1) (dim (sel (r + 1)))) (fileVH dest) S (dest i) =
      if r = 0 then 0 else B ((reg r).toNat.testBit i = true) := by
  have hz : (fileVH dest).z = tab rcN fun j => (2 + j, cst 128) := numbered_tab (fun c (_ : RCol) => (c, cst 128)) regCols rc0 2
  have ho : (fileVH dest).out = tab rcN fun j => (2 + j, dest (rc j).1, 128) :=
    numbered_tab (fun c (s : RCol) => (c, dest s.1, (128 : ℤ))) regCols rc0 2
  rw [vhOut_tab σ n rcN _ _ S (fun _ => cst 128) (fun j => dest (rc j).1) hz ho]
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0]
    rw [rowsOn_none (fun r => pick (r + 1) (dim (sel (r + 1)))) (fun r => r + 1) (fun k => ev (σ n) (dim (sel (k + 1)))) (fun _ _ => rfl)
      (fun k _ => chv_pick h0 _ _) (fun k hk => by rw [hsel (k + 1) (by omega) (by omega)]; exact Lit.b _)
      (fun k hk => by rw [hsel (k + 1) (by omega) (by omega), B_false (by omega)]; norm_num)]
    apply Finset.sum_eq_zero; intro j _; rw [readCol_nil]; simp
  · rw [ite_eq_right hr0]
    rw [rowsOn_one (fun r => pick (r + 1) (dim (sel (r + 1)))) (fun r => r + 1) (fun k => ev (σ n) (dim (sel (k + 1)))) (fun _ _ => rfl)
      (fun k _ => chv_pick h0 _ _) (fun k hk => by rw [hsel (k + 1) (by omega) (by omega)]; exact Lit.b _) (r - 1) (by omega)
      (fun k hk => by rw [hsel (k + 1) (by omega) (by omega), B_eq_one]; omega)]
    rw [show r - 1 + 1 = r by omega]
    obtain ⟨c0, cs⟩ := hS r (by omega) hr
    have e : ∀ j ∈ Finset.range rcN, (if dest (rc j).1 = dest i then 128 * (max (ev (σ n) (cst 128)) 0 * readCol S [r] (2 + j)) else 0) =
        (1 / 128) * (if (rc j).1 = i then S r (2 + j) else 0) := by
      intro j _
      rw [readCol_one S r _ c0, ev_cst _ h0]
      by_cases hj : (rc j).1 = i
      · rw [ite_eq_left (by rw [hj]), ite_eq_left hj]; norm_num; ring
      · rw [ite_eq_right (fun h => hj (hd i _ hi h.symm).symm), ite_eq_right hj]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have := cs i hi
    unfold colSum at this
    rw [this]; ring

/-- One position of the register file: if the write gate is open and row `rd` was chosen one position before, that row takes the value `w` whose bit
`i` is the sum of the sources of bit `i`; else nothing changes. -/
theorem file_step {σ : Vals} {n : ℕ} {dest : ℕ → ℕ} {S : St} {reg : ℕ → Word} (h0 : σ n 0 = 1) (h1 : σ (n - 1) 0 = 1) (hS : RegRows S reg)
    {g : Prop} [Decidable g] (hg : ev (σ n) regGate = B g) {rd : ℕ} (hrd : rd < 32)
    (hk : ∀ k, 1 ≤ k → k < 32 → Lit (ev (σ (n - 1)) (dim (rdId k) ++ smul (-1) noWrite)) ∧ (ev (σ (n - 1)) (dim (rdId k) ++ smul (-1) noWrite) = 1 ↔ k = rd))
    {w : Word} (hw : g → rd ≠ 0 → ∀ i, i < 32 →
      ((regSrc i).map fun s => max (chv σ n ⟨0, smul 128 s.1, s.2⟩) 0).sum = 128 * B (w.toNat.testBit i = true)) :
    RegRows (stepSt σ n (tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) (fileVH dest) S)
      (fun r => if g ∧ r = rd then w else reg r) := by
  have hv : (fileVH dest).v = refCh (cst 1) ++ tab rcN fun j => bitCh (2 + j) (rc j).2.1 (rc j).2.2 := by
    show refCh (cst 1) ++ numbered (fun c (s : RCol) => bitCh c s.2.1 s.2.2) 2 regCols = _
    rw [numbered_tab _ regCols rc0 2]; rfl
  have hgate : 0 < ev (σ n) (fileVH dest).b ↔ g := by
    show 0 < ev (σ n) (gateB regGate) ↔ g
    rw [gate_open h0 (by rw [hg]; exact Lit.b _), hg, B_eq_one]
  have hrows : ∀ r, 1 ≤ r → r < 32 → (r ∈ rowsOn σ n (tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) ↔ r = rd) := by
    intro r hr1 hr2
    rw [rowsOn_tab (fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) (fun r => r + 1)
      (fun k => ev (σ (n - 1)) (dim (rdId (k + 1)) ++ smul (-1) noWrite)) (fun _ _ => rfl) (fun k _ => chv_pick1 h1 _ _)
      (fun k hk' => (hk (k + 1) (by omega) (by omega)).1)]
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_iff]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩; exact (hk (k + 1) (by omega) (by omega)).2.mp hk2
    · intro h; exact ⟨r - 1, ⟨by omega, by rw [show r - 1 + 1 = r by omega]; exact (hk r hr1 hr2).2.mpr h⟩, by omega⟩
  intro r hr1 hr2
  by_cases hw' : g ∧ r = rd
  · obtain ⟨hg1, hr⟩ := hw'
    subst hr
    have e : ∀ c, stepSt σ n (tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) (fileVH dest) S r c =
        newRow σ n (fileVH dest).v c := by
      intro c; unfold stepSt; rw [ite_eq_left ⟨(hrows r hr1 hr2).mpr rfl, hgate.mpr hg1⟩]
    simp only [e, hv]
    refine ⟨?_, ?_⟩
    · rw [newRow_ref (cst 1) _ (fun _ _ => rfl), ite_eq_left (by norm_num), ev_smul, ev_cst _ h0]; norm_num
    · intro i hi
      unfold colSum
      simp only [hg1, and_self, ite_true]
      rw [← hw hg1 (by omega) i hi]
      rw [← sum_cols (fun p => max (chv σ n ⟨0, smul 128 p.2.1, p.2.2⟩) 0) i hi]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      by_cases hji : (rc j).1 = i
      · rw [ite_eq_left hji, ite_eq_left hji, e, hv, newRow_ref (cst 1) _ (fun _ _ => rfl), ite_eq_right (by omega), ite_eq_left (by omega),
          show 2 + j - 2 = j by omega]
        rfl
      · rw [ite_eq_right hji, ite_eq_right hji]
  · have e : ∀ c, stepSt σ n (tab 31 fun r => pick (r + 1) (dim (rdId (r + 1)) ++ smul (-1) noWrite) [0, 1, 0, 0]) (fileVH dest) S r c = S r c := by
      intro c; unfold stepSt
      rw [ite_eq_right (fun h => hw' ⟨hgate.mp h.2, (hrows r hr1 hr2).mp h.1⟩)]
      show fade (ev (σ n) []) * S r c = _
      rw [ev_nil, fade_zero, one_mul]
    simp only [ite_eq_right hw']
    refine ⟨by rw [e]; exact (hS r hr1 hr2).1, fun i hi => ?_⟩
    rw [← (hS r hr1 hr2).2 i hi]
    unfold colSum
    apply Finset.sum_congr rfl; intro j _; rw [e]

/-- the loaded rows hold the registers -/
theorem loaded_reg {S : St} {reg : ℕ → Word} (h : ∀ r, 1 ≤ r → r < 32 → ∀ c, S r c = regRow (reg r) c) : RegRows S reg := by
  intro r h1 h2
  refine ⟨by rw [h r h1 h2]; simp [regRow, rowOf], fun i hi => ?_⟩
  unfold colSum
  have first : ∀ i, i < 32 → bitCol i - 2 < rcN ∧ (rc (bitCol i - 2)).1 = i ∧ 2 ≤ bitCol i := by
    unfold rcN rc; decide +kernel
  obtain ⟨f1, f2, f3⟩ := first i hi
  rw [Finset.sum_eq_single (bitCol i - 2)]
  · rw [ite_eq_left f2, h r h1 h2]
    unfold regRow rowOf
    rw [ite_eq_right (by omega), show 2 + (bitCol i - 2) - 2 = bitCol i - 2 by omega]
    have : regCols[bitCol i - 2]? = some (rc (bitCol i - 2)) := by
      unfold rc rcN at *; simp [f1]
    simp only [this, f2]
    rw [ite_eq_left (by omega)]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    by_cases hji : (rc j).1 = i
    · rw [ite_eq_left hji, h r h1 h2]
      unfold regRow rowOf
      rw [ite_eq_right (by omega), show 2 + j - 2 = j by omega]
      have : regCols[j]? = some (rc j) := by unfold rc rcN at *; simp [hj']
      simp only [this, hji]
      rw [ite_eq_right (by omega)]
    · rw [ite_eq_right hji]
  · intro h; exact absurd (Finset.mem_range.mpr f1) h

end Chip
