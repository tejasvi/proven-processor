/-
Chip.Boundary: what the attention parts read from the register file and the data memory.
-/
import Chip.Spell
import Chip.Fields
import Chip.Counters
import Chip.Fetch

open scoped BigOperators

namespace Chip

open M (Tok Word)

theorem numbered_append {α β : Type} (F : ℕ → α → β) (l m : List α) (k : ℕ) : numbered F k (l ++ m) = numbered F k l ++ numbered F (k + l.length) m := by
  induction l generalizing k with
  | nil => simp [numbered]
  | cons a l ih => simp only [List.cons_append, numbered, ih, List.length_cons, List.cons_append]; congr 3; omega

theorem partOut_append (σ : Vals) (n : ℕ) (l m : List HD) (S : ℕ → ℕ → St) (v : ℕ) :
    partOut σ n (l ++ m) S v = partOut σ n l S v + partOut σ n m (fun j => S (l.length + j)) v := by
  unfold partOut
  rw [numbered_append, List.sum_append, Nat.zero_add]
  congr 1
  rw [numbered_eq, numbered_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

/-- a key head without an output for `v` adds nothing -/
theorem hdOut_zero (σ : Vals) (n : ℕ) (h : HD) (S : ℕ → St) (v : ℕ) (hv : ∀ w ∈ h.vh, ∀ o ∈ w.out, o.2.1 ≠ v) : hdOut σ n h S v = 0 := by
  unfold hdOut
  rw [numbered_eq]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  have : p.1 ∈ h.vh := by
    have := List.mem_zipIdx hp; simp at this; exact this.2 ▸ List.getElem_mem _
  exact vhOut_zero _ _ _ _ _ _ (hv p.1 this)

theorem partOut_zero (σ : Vals) (n : ℕ) (l : List HD) (S : ℕ → ℕ → St) (v : ℕ) (hv : ∀ h ∈ l, ∀ w ∈ h.vh, ∀ o ∈ w.out, o.2.1 ≠ v) : partOut σ n l S v = 0 := by
  unfold partOut
  rw [numbered_eq]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  have : p.1 ∈ l := by
    have := List.mem_zipIdx hp; simp at this; exact this.2 ▸ List.getElem_mem _
  exact hdOut_zero _ _ _ _ _ (hv p.1 this)

/-- the values that a family of register-like outputs names -/
theorem file_dest {dest : ℕ → ℕ} {v : ℕ} (h : ∀ i, i < 32 → dest i ≠ v) : ∀ o ∈ (fileVH dest).out, o.2.1 ≠ v := by
  intro o ho
  have ho' : o ∈ numbered (fun c (s : RCol) => (c, dest s.1, (128 : ℤ))) 2 regCols := ho
  rw [numbered_tab _ regCols rc0 2, tab_eq] at ho'
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho'
  have hj' := List.mem_range.mp hj
  have b : ∀ j, j < regCols.length → (regCols.getD j rc0).1 < 32 := by decide +kernel
  exact h _ (b j hj')

theorem quo_dest (h v : ℕ) (hv : v < 857) : ∀ w ∈ (quoHead h).vh, ∀ o ∈ w.out, o.2.1 ≠ v := by
  intro w hw o ho
  unfold quoHead at hw
  simp only at hw
  rw [tab_eq] at hw
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
  simp only at ho
  rw [tab_eq] at ho
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp ho
  simp only; omega

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

/-- the three read ports: the bits of the chosen register, or 0 for register 0 -/
theorem port_read {reg : ℕ → Word} (hS : ∀ p, p < 3 → RegRows (S 9 p 0 n) reg) {r1 r2 r3 : ℕ} (h1 : r1 < 32) (h2 : r2 < 32) (h3 : r3 < 32)
    (s1 : ∀ k, 1 ≤ k → k < 32 → σ n (rs1Id k) = B (k = r1)) (s2 : ∀ k, 1 ≤ k → k < 32 → σ n (rs2Id k) = B (k = r2))
    (s3 : ∀ k, 1 ≤ k → k < 32 → σ n (rdId k) = B (k = r3)) :
    Bits (σ n) A 32 (if r1 = 0 then 0 else (reg r1).toNat) ∧ Bits (σ n) Bf 32 (if r2 = 0 then 0 else (reg r2).toNat) ∧
      Bits (σ n) C 32 (if r3 = 0 then 0 else (reg r3).toNat) := by
  have h0 := T.one hn
  have out : ∀ v, partOut σ n heads9 (fun j x => S 9 j x n) v =
      hdOut σ n (fileHead rs1Id fun i => 761 + i) (fun x => S 9 0 x n) v + (hdOut σ n (fileHead rs2Id fun i => 793 + i) (fun x => S 9 1 x n) v +
        hdOut σ n (fileHead rdId fun i => 825 + i) (fun x => S 9 2 x n) v) + partOut σ n (tab 4 quoHead) (fun j x => S 9 (3 + j) x n) v := by
    intro v
    unfold heads9
    rw [partOut_append]
    congr 1
    simp [partOut, numbered]
  have hf : ∀ (sel dest : ℕ → ℕ) (p v : ℕ), hdOut σ n (fileHead sel dest) (fun x => S 9 p x n) v =
      vhOut σ n (tab 31 fun r => pick (r + 1) (dim (sel (r + 1)))) (fileVH dest) (S 9 p 0 n) v := by
    intro sel dest p v; rw [fileHead_eq, hdOut_one]
  have qz : ∀ v, v < 857 → partOut σ n (tab 4 quoHead) (fun j x => S 9 (3 + j) x n) v = 0 := by
    intro v hv
    apply partOut_zero
    intro h hh
    rw [tab_eq] at hh
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hh
    exact quo_dest k v hv
  have fz : ∀ (sel dest : ℕ → ℕ) (p v : ℕ), (∀ i, i < 32 → dest i ≠ v) → hdOut σ n (fileHead sel dest) (fun x => S 9 p x n) v = 0 := by
    intro sel dest p v hv; rw [hf]; exact vhOut_zero _ _ _ _ _ _ (file_dest hv)
  have val : ∀ (r i : ℕ), (if r = 0 then (0 : ℚ) else B ((reg r).toNat.testBit i = true)) = B ((if r = 0 then 0 else (reg r).toNat).testBit i = true) := by
    intro r i; by_cases hr : r = 0
    · rw [ite_eq_left hr, ite_eq_left hr]; simp [B]
    · rw [ite_eq_right hr, ite_eq_right hr]
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold A
    rw [ev_dim, T.made n hn 9 (761 + i) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 9 = heads9 from rfl, out, qz _ (by omega),
      fz _ _ 1 _ (fun k hk => by omega), fz _ _ 2 _ (fun k hk => by omega), hf]
    have := file_read (σ := σ) (sel := rs1Id) (dest := fun i => 761 + i) h0 (hS 0 (by omega)) h1 (fun k a b => by rw [ev_dim]; exact s1 k a b)
      (fun i k _ h => by omega) i hi
    rw [this, val]; ring
  · unfold Bf
    rw [ev_dim, T.made n hn 9 (793 + i) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 9 = heads9 from rfl, out, qz _ (by omega),
      fz _ _ 0 _ (fun k hk => by omega), fz _ _ 2 _ (fun k hk => by omega), hf]
    have := file_read (σ := σ) (sel := rs2Id) (dest := fun i => 793 + i) h0 (hS 1 (by omega)) h2 (fun k a b => by rw [ev_dim]; exact s2 k a b)
      (fun i k _ h => by omega) i hi
    rw [this, val]; ring
  · unfold C
    rw [ev_dim, T.made n hn 9 (825 + i) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 9 = heads9 from rfl, out, qz _ (by omega),
      fz _ _ 0 _ (fun k hk => by omega), fz _ _ 1 _ (fun k hk => by omega), hf]
    have := file_read (σ := σ) (sel := rdId) (dest := fun i => 825 + i) h0 (hS 2 (by omega)) h3 (fun k a b => by rw [ev_dim]; exact s3 k a b)
      (fun i k _ h => by omega) i hi
    rw [this, val]; ring

/-- the memory word at the present address -/
theorem mem_read {ram : ℕ → Word} (h1 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 13 h x n) r (ram (ramIdx h x r)))
    (h2 : ∀ h, h < 16 → ∀ x, x < 2 → ∀ r, r < 128 → RamRow (S 15 h x n) r (ram (ramIdx (16 + h) x r))) {e : ℕ} (he : Bits (σ n) EA 32 e) :
    Bits (σ n) mem 32 (ram (e % 32768 / 4)).toNat := by
  have h0 := T.one hn
  intro i hi
  unfold mem
  have a1 : σ n (2922 + i) = ∑ h ∈ Finset.range 16, if e / 16384 % 2 * 16 + e / 4 % 16 = h then B ((ram (e % 32768 / 4)).toNat.testBit i = true) else 0 := by
    rw [T.made n hn 13 (2922 + i) (show _ ∧ _ from ⟨by omega, by omega⟩), show headsOf 13 = tab 16 (fun h => ramHead h fun i => 2922 + i) from rfl, partOut_tab]
    apply Finset.sum_congr rfl
    intro h hh
    exact ram_head h0 he (by have := Finset.mem_range.mp hh; omega) (dest := fun i => 2922 + i) (fun x hx r hr => h1 h (Finset.mem_range.mp hh) x hx r hr)
      (fun j k _ _ h => by omega) i hi
  have a2 : σ n (2689 + i) = σ n (2922 + i) + ∑ h ∈ Finset.range 16, if e / 16384 % 2 * 16 + e / 4 % 16 = 16 + h then B ((ram (e % 32768 / 4)).toNat.testBit i = true) else 0 := by
    rw [T.ram n hn i hi, show headsOf 15 = tab 16 (fun h => ramHead (16 + h) fun i => 2689 + i) from rfl, partOut_tab]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    exact ram_head h0 he (by have := Finset.mem_range.mp hh; omega) (dest := fun i => 2689 + i) (fun x hx r hr => h2 h (Finset.mem_range.mp hh) x hx r hr)
      (fun j k _ _ h => by omega) i hi
  rw [ev_dim, a2, a1]
  have hq : e / 16384 % 2 * 16 + e / 4 % 16 < 32 := by omega
  generalize e / 16384 % 2 * 16 + e / 4 % 16 = q at hq ⊢
  by_cases hlt : q < 16
  · rw [Finset.sum_ite_eq (Finset.range 16) q, ite_eq_left (Finset.mem_range.mpr hlt), Finset.sum_eq_zero (fun h _ => ite_eq_right (by omega)), add_zero]
  · rw [Finset.sum_eq_zero (s := Finset.range 16) (f := fun h => if q = h then _ else _) (fun h hh => ite_eq_right (by have := Finset.mem_range.mp hh; omega)),
      zero_add, Finset.sum_eq_single (q - 16)]
    · rw [ite_eq_left (by omega)]
    · intro h _ hne; exact ite_eq_right (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

end

end Chip
