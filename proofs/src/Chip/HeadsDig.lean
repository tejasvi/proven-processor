/-
Chip.HeadsDig: the digit file over the positions of a run without digit operations.  Eight registers of 128 digits are kept twice, once for each read
port; only the tokens of the digit operations write them.  Without such a token the rows stay as they are; the first port reads the digits
in the row of the present place in the record, and the second port reads nothing unless the operation is a digit operation.
-/
import Chip.HeadsText
import Chip.Boundary

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the value head of the digit file for register `R` at a port -/
def digVH (port R : ℕ) : VH :=
  ⟨refCh (cst 1) ++ tab 4 (fun b => bitCh (2 + b) (pBD b)), [], gateB (isBD ++ dim (seldId R) ++ cst (-1)), tab 4 fun b => (2 + b, cst 128),
    tab 4 fun b => (2 + b, 1087 + 32 * (port - 1) + 4 * R + b, 128)⟩

/-- the query channels of a port: the place in the record, or the row of the second index -/
def digQ (port : ℕ) : List Ch := bif Nat.beq port 1 then tab 64 (fun r => pick r (jEq r)) else tab 128 (fun r => pick r (dim (qrId r)))
def digK : List Ch := tab 128 fun r => pick r (dim (qrId r)) [0, 1, 0, 0]

theorem digHead_eq (port h : ℕ) : digHead port h = ⟨digQ port, digK, [digVH port (2 * h), digVH port (2 * h + 1)]⟩ := rfl

/-- the mark "the place in the record is `v`" of a head -/
theorem ev_jEq {σ : Val} (h0 : σ 0 = 1) {j : ℕ} (h : ∀ m, m < 66 → σ (jtId m) = B (m < j)) {v : ℕ} (hv : v < 66) : ev σ (jEq v) = B (j = v) := by
  unfold jEq
  have b : Nat.blt v 66 = true := by rw [Nat.blt_eq]; exact hv
  rw [b, Bool.cond_true, ev_append, ev_smul, ev_dim, h v hv]
  by_cases hz : v = 0
  · subst hz
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true, ev_cst σ h0]
    by_cases h1 : j = 0
    · rw [B_true h1, B_false (by omega)]; push_cast; ring
    · rw [B_false h1, B_true (by omega)]; push_cast; ring
  · have bz : Nat.beq v 0 = false := by
      cases hb : Nat.beq v 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) hz
    rw [bz, Bool.cond_false, ev_dim, h (v - 1) (by omega)]
    by_cases h1 : j = v
    · rw [B_true h1, B_true (by omega), B_false (by omega)]; push_cast; ring
    · by_cases h2 : v < j
      · rw [B_false h1, B_true (by omega), B_true h2]; push_cast; ring
      · rw [B_false h1, B_false (by omega), B_false h2]; push_cast; ring

theorem heads11_get {j : ℕ} (hj : j < 8) : (headsOf 11)[j]? = some (digHead (1 + j / 4) (j % 4)) := by
  have : ∀ j, j < 8 → (headsOf 11)[j]? = some (digHead (1 + j / 4) (j % 4)) := by
    intro j hj; interval_cases j <;> rfl
  exact this j hj

/-- the destinations of a value head lie in the 32 values of its port -/
theorem digVH_dest (port R v : ℕ) (hv : ∀ b, b < 4 → 1087 + 32 * (port - 1) + 4 * R + b ≠ v) : ∀ o ∈ (digVH port R).out, o.2.1 ≠ v := by
  intro o ho
  have ho' : o ∈ tab 4 fun b => (2 + b, 1087 + 32 * (port - 1) + 4 * R + b, (128 : ℤ)) := ho
  rw [tab_eq] at ho'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ho'
  exact hv b (List.mem_range.mp hb)

/-- the two ports, head by head -/
theorem dig_out (σ : Vals) (S : States) (n v : ℕ) : partOut σ n (headsOf 11) (fun j x => S 11 j x n) v =
    ∑ h ∈ Finset.range 4, hdOut σ n (digHead 1 h) (fun x => S 11 h x n) v + ∑ h ∈ Finset.range 4, hdOut σ n (digHead 2 h) (fun x => S 11 (4 + h) x n) v := by
  rw [show headsOf 11 = tab 4 (digHead 1) ++ tab 4 (digHead 2) from rfl, partOut_append, partOut_tab, partOut_tab]
  rfl

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

/-- a token that is no digit of a digit operation changes nothing in the digit file -/
theorem dig_step (hb : (tok n).fam ≠ M.fBD) (hs : ∀ r, r < 8 → Lit (σ n (seldId r))) {j x : ℕ} (hj : j < 8) (hx : x < 2) :
    S 11 j x n = S 11 j x (n - 1) := by
  have h0 := T.one hn
  have hv : (digHead (1 + j / 4) (j % 4)).vh[x]? = some (digVH (1 + j / 4) (2 * (j % 4) + x)) := by
    rw [digHead_eq]
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl
  rw [T.state n hn 11 j x _ (heads11_get hj) _ hv]
  apply stepSt_keep
  · show ¬0 < ev (σ n) (gateB (isBD ++ dim (seldId (2 * (j % 4) + x)) ++ cst (-1)))
    have e : ev (σ n) isBD = 0 := by
      have := T.fam hn 11 (by norm_num)
      rw [show isBD = dim (11 + 1) from rfl, this]; exact B_false hb
    obtain ⟨z, hz, hz1⟩ := hs (2 * (j % 4) + x) (by omega)
    rw [ev_gateB h0, ev_append, ev_append, ev_cst _ h0, ev_dim, e, hz, not_lt]
    have : (z : ℚ) ≤ 1 := by exact_mod_cast hz1
    push_cast; linarith
  · exact ev_nil _

/-- the first port reads bits: those of the digits in the row of the present place -/
theorem dig1_bool {j : ℕ} (hj : ∀ m, m < 66 → σ n (jtId m) = B (m < j))
    (hS : ∀ h, h < 4 → ∀ x, x < 2 → ∀ r, r < 128 → ∃ a, ∀ c, S 11 h x n r c = bitRow 4 a c) : ∀ R b, R < 8 → b < 4 → Bool01 (σ n) (digF 1 R b) := by
  intro R b hR hb
  have h0 := T.one hn
  have rows : rowsOn σ n (digQ 1) = if j < 64 then [j] else [] := by
    show rowsOn σ n (tab 64 fun r => pick r (jEq r)) = _
    by_cases h64 : j < 64
    · rw [ite_eq_left h64]
      exact rowsOn_one (fun r => pick r (jEq r)) id (fun r => ev (σ n) (jEq r)) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => by rw [ev_jEq h0 hj (by omega)]; exact Lit.b _) j h64 (fun r hr => by rw [ev_jEq h0 hj (by omega), B_eq_one]; exact eq_comm)
    · rw [ite_eq_right h64]
      exact rowsOn_none (fun r => pick r (jEq r)) id (fun r => ev (σ n) (jEq r)) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => by rw [ev_jEq h0 hj (by omega)]; exact Lit.b _) (fun r hr => by rw [ev_jEq h0 hj (by omega), B_false (by omega)]; norm_num)
  -- the value head of register R
  have own : Bool01 (σ n) (digF 1 R b) ↔ vhOut σ n (digQ 1) (digVH 1 R) (S 11 (R / 2) (R % 2) n) (1087 + 4 * R + b) = 0 ∨
      vhOut σ n (digQ 1) (digVH 1 R) (S 11 (R / 2) (R % 2) n) (1087 + 4 * R + b) = 1 := by
    unfold Bool01 digF
    rw [ev_dim, show 1087 + 32 * (1 - 1) + 4 * R + b = 1087 + 4 * R + b by omega,
      T.made n hn 11 (1087 + 4 * R + b) (show _ ∧ _ from ⟨by omega, by omega⟩), dig_out]
    have z2 : ∑ h ∈ Finset.range 4, hdOut σ n (digHead 2 h) (fun x => S 11 (4 + h) x n) (1087 + 4 * R + b) = 0 := by
      apply Finset.sum_eq_zero
      intro h hh
      rw [digHead_eq, hdOut_two, vhOut_zero _ _ _ _ _ _ (digVH_dest 2 _ _ fun b' _ => by omega), vhOut_zero _ _ _ _ _ _ (digVH_dest 2 _ _ fun b' _ => by omega), add_zero]
    have z1 : ∑ h ∈ Finset.range 4, hdOut σ n (digHead 1 h) (fun x => S 11 h x n) (1087 + 4 * R + b) =
        vhOut σ n (digQ 1) (digVH 1 R) (S 11 (R / 2) (R % 2) n) (1087 + 4 * R + b) := by
      rw [Finset.sum_eq_single (R / 2)]
      · rw [digHead_eq, hdOut_two]
        rcases Nat.mod_two_eq_zero_or_one R with h | h
        · rw [vhOut_zero σ n (digQ 1) (digVH 1 (2 * (R / 2) + 1)) _ _ (digVH_dest 1 _ _ fun b' _ => by omega), add_zero, h, show 2 * (R / 2) = R by omega]
        · rw [vhOut_zero σ n (digQ 1) (digVH 1 (2 * (R / 2))) _ _ (digVH_dest 1 _ _ fun b' _ => by omega), zero_add, h, show 2 * (R / 2) + 1 = R by omega]
      · intro h hh hne
        rw [digHead_eq, hdOut_two, vhOut_zero _ _ _ _ _ _ (digVH_dest 1 _ _ fun b' _ => by omega), vhOut_zero _ _ _ _ _ _ (digVH_dest 1 _ _ fun b' _ => by omega), add_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [z1, z2, add_zero]
  rw [own]
  have val := vhOut_tab σ n 4 (digQ 1) (digVH 1 R) (S 11 (R / 2) (R % 2) n) (fun _ => cst 128) (fun b => 1087 + 32 * (1 - 1) + 4 * R + b) rfl rfl (1087 + 4 * R + b)
  rw [val, Finset.sum_eq_single b, ite_eq_left (by omega), ev_cst _ h0, rows]
  · by_cases h64 : j < 64
    · rw [ite_eq_left h64]
      obtain ⟨a, ha⟩ := hS (R / 2) (by omega) (R % 2) (by omega) j (by omega)
      rw [readCol_one _ _ _ (by rw [ha 0, bitRow_const (by norm_num)]), ha, bitRow_bit (by omega) (by omega)]
      by_cases hh : a.testBit (2 + b - 2) = true
      · right; rw [B_true hh]; norm_num
      · left; rw [B_false hh]; norm_num
    · rw [ite_eq_right h64, readCol_nil]; left; norm_num
  · intro b' hb' hne; exact ite_eq_right (by omega)
  · intro h; exact absurd (Finset.mem_range.mpr hb) h

/-- the second port reads nothing when no row is chosen -/
theorem dig2_zero (hq : ∀ r, r < 128 → σ n (qrId r) = 0) : ∀ R b, R < 8 → b < 4 → ev (σ n) (digF 2 R b) = 0 := by
  intro R b hR hb
  have h0 := T.one hn
  have rows : rowsOn σ n (digQ 2) = [] := by
    show rowsOn σ n (tab 128 fun r => pick r (dim (qrId r))) = _
    exact rowsOn_none (fun r => pick r (dim (qrId r))) id (fun r => ev (σ n) (dim (qrId r))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
      (fun r hr => by rw [ev_dim, hq r hr]; exact Lit.zero) (fun r hr => by rw [ev_dim, hq r hr]; norm_num)
  have nil : ∀ (R' : ℕ) (Q : St) (v : ℕ), vhOut σ n (digQ 2) (digVH 2 R') Q v = 0 := by
    intro R' Q v
    rw [vhOut_tab σ n 4 (digQ 2) (digVH 2 R') Q (fun _ => cst 128) (fun b => 1087 + 32 * (2 - 1) + 4 * R' + b) rfl rfl v, rows]
    apply Finset.sum_eq_zero; intro c _; rw [readCol_nil]; simp
  unfold digF
  rw [ev_dim, T.made n hn 11 (1087 + 32 * (2 - 1) + 4 * R + b) (show _ ∧ _ from ⟨by omega, by omega⟩), dig_out]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro h _; rw [digHead_eq, hdOut_two, nil, nil, add_zero]
  · intro h hh
    have := Finset.mem_range.mp hh
    rw [digHead_eq, hdOut_two, vhOut_zero _ _ _ _ _ _ (digVH_dest 1 _ _ fun b' _ => by omega), vhOut_zero _ _ _ _ _ _ (digVH_dest 1 _ _ fun b' _ => by omega), add_zero]

end

/-- the rows of the second index are marked only for the operations BMAC, BMSB, BLD, BGET and BPRD -/
theorem qrows_zero {σ : Val} (h0 : σ 0 = 1) {u b j : ℕ} (hm : Mark σ u) (E : Eqns σ nodes10) (hB : Bits σ Bf 32 b) (hj : ∀ m, m < 66 → σ (jtId m) = B (m < j))
    (hr : ∀ i, 2 ≤ i → i < 7 → Bool01 σ (spare (i - 5))) (hs : ∀ i, i < 5 → Bool01 σ (slotRs2 i)) (hu : u ∉ [uBMAC, uBMSB, uBLD, uBGET, uBPRD]) :
    ∀ r, r < 128 → σ (qrId r) = 0 := by
  intro r hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
  have hE : Eqns σ (cat 128 fun r => [⟨qrId r, tEq (jInt ++ fromBits (row Bf 13 7)) r 0 193 1 [bnrow ++ uf uBGET] ++
      tEq (fromBits (row k7 0 7)) r 0 127 1 [uf uBPRD], 0⟩]) := E.of_mem fun x hx => by simp only [nodes10, List.mem_append, hx, true_or]
  have hn := Eqns.cat.mp hE r hr' _ (List.mem_singleton.mpr rfl)
  have k : ∀ i, i < 7 → Bool01 σ (k7 i) := by
    intro i hi
    unfold k7
    by_cases h5 : i < 5
    · rw [show Nat.blt i 5 = true by rw [Nat.blt_eq]; exact h5, Bool.cond_true]; exact hs i h5
    · rw [show Nat.blt i 5 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; exact h5, Bool.cond_false]; exact hr i (by omega) hi
  obtain ⟨a, ha, hA⟩ := exists_bits σ k7 7 k
  have e1 : ev σ (jInt ++ fromBits (row Bf 13 7)) = (((min j 66 : ℕ) + (b / 2 ^ 13 % 2 ^ 7 : ℕ) : ℕ) : ℚ) := by
    have ej : ev σ jInt = ((min j 66 : ℕ) : ℚ) := ev_marks jtId j 66 hj
    rw [ev_append, ej, ev_fromBits_row σ Bf b 7 13 fun i hi => hB _ (by omega)]; push_cast; rfl
  have e2 : ev σ (fromBits (row k7 0 7)) = ((a / 2 ^ 0 % 2 ^ 7 : ℕ) : ℚ) := ev_fromBits_row σ k7 a 7 0 fun i hi => hA _ (by omega)
  have l1 : ev σ (bnrow ++ uf uBGET) = 0 := by
    unfold bnrow
    rw [ev_append, ev_anyOf hm _ (by decide) (by decide), hm uBGET (by decide), B_false (by simp; tauto), B_false (by tauto)]; ring
  have l2 : ev σ (uf uBPRD) = 0 := by rw [hm uBPRD (by decide), B_false (by tauto)]
  have b1 : b / 2 ^ 13 % 2 ^ 7 < 128 := Nat.mod_lt _ (by norm_num)
  have b2 : a / 2 ^ 0 % 2 ^ 7 < 128 := Nat.mod_lt _ (by norm_num)
  refine hn.val ?_
  rw [evS_append, evS_tEq σ h0 _ _ 0 193 1 _ (by simp only [List.mem_singleton, forall_eq]; rw [l1]; exact Lit.zero)
      (((min j 66 + b / 2 ^ 13 % 2 ^ 7 : ℕ) : ℤ)) (by rw [e1]; push_cast; rfl) (by omega) (by push_cast; omega),
    evS_tEq σ h0 _ _ 0 127 1 _ (by simp only [List.mem_singleton, forall_eq]; rw [l2]; exact Lit.zero)
      ((a / 2 ^ 0 % 2 ^ 7 : ℕ) : ℤ) (by rw [e2]; push_cast; rfl) (by omega) (by omega),
    B_false (fun h => not_all_single l1 h.2), B_false (fun h => not_all_single l2 h.2)]
  ring

end Chip
