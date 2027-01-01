/-
Chip.HeadsQuo: the quotient digits over the positions of a run.  Eight one-row tables keep the digits of the last division, table `d` the one that was
written at place `d + 2` of its record.  A read shifts them: with `nd` digits so far, digit `d` comes out in place `nd - 1 - d`, so that the
quotient register holds the number that the digits so far make.  Without a mark `nd` the register is 0, whatever the tables hold.
-/
import Chip.HeadsDig
import Chip.DivAll

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the value head that keeps quotient digit `d`: one copy of the digit for each place where it can come out -/
def quoVH (d : ℕ) : VH :=
  ⟨refCh (cst 1) ++ tab (4 * (8 - d)) (fun c => bitCh (2 + c) (pQD (c % 4))), [], gateB (isQD ++ jEq (d + 2) ++ cst (-1)),
    tab (4 * (8 - d)) fun c => (2 + c, smul 128 (dim (ndId (d + 1 + c / 4)))), tab (4 * (8 - d)) fun c => (2 + c, 857 + c, 128)⟩

theorem quoHead_eq (h : ℕ) : quoHead h = ⟨[pick 0 (cst 1)], [pick 0 isQD], [quoVH (2 * h), quoVH (2 * h + 1)]⟩ := rfl

/-- the digits after one more token at place `j` of its record -/
def digNext (g : ℕ → ℕ) (t : Tok) (j d : ℕ) : ℕ := if t.fam = M.fQD ∧ j = d + 2 then t.pay % 16 else g d

theorem heads9_get {d : ℕ} (hd : d < 8) : (headsOf 9)[3 + d / 2]? = some (quoHead (d / 2)) := by
  have : ∀ d, d < 8 → (headsOf 9)[3 + d / 2]? = some (quoHead (d / 2)) := by intro d hd; interval_cases d <;> rfl
  exact this d hd

/-- what the four heads of the quotient add to one of its bits -/
theorem quo_out (σ : Vals) (S : States) (n : ℕ) {i : ℕ} (hi : i < 32) : partOut σ n (headsOf 9) (fun j x => S 9 j x n) (857 + i) =
    ∑ h ∈ Finset.range 4, hdOut σ n (quoHead h) (fun x => S 9 (3 + h) x n) (857 + i) := by
  have : headsOf 9 = [fileHead rs1Id (fun i => 761 + i), fileHead rs2Id (fun i => 793 + i), fileHead rdId (fun i => 825 + i)] ++ tab 4 quoHead := rfl
  rw [this, partOut_append, partOut_zero, zero_add, partOut_tab]
  · rfl
  · intro h hh w hw o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> rw [fileHead_eq] at hw <;> rw [List.mem_singleton.mp hw] at ho <;> exact file_dest (fun k hk => by omega) o ho

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {n : ℕ} (hn : 3 ≤ n)
include T hn

/-- the four digit bits of a quotient token -/
theorem Trace.payQD (i : ℕ) (hi : i < 4) : ev (σ n) (pQD i) = B ((tok n).fam = M.fQD ∧ ((tok n).pay % 16).testBit i = true) := by
  unfold pQD; rw [ev_dim, T.feat n hn (109 + i) ⟨by omega, by omega, by omega⟩]
  unfold Chip.feat
  simp only [show ¬(109 + i = 0) by omega, show ¬(109 + i ≤ 20) by omega, show ¬(109 + i < 36) by omega, show ¬(109 + i < 51) by omega,
    show ¬(109 + i < 66) by omega, show ¬(109 + i < 68) by omega, show ¬(109 + i < 84) by omega, show ¬(109 + i < 100) by omega, show ¬(109 + i < 109) by omega,
    show 109 + i < 116 by omega, ite_true, ite_false, show 109 + i - 109 = i by omega]
  apply B_congr
  rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

/-- One position: a quotient token at place `d + 2` writes its digit into table `d`; every other token leaves the tables as they are. -/
theorem quo_step {g : ℕ → ℕ} (hS : QuoRows S (n - 1) g) {j : ℕ} (hj : ∀ m, m < 66 → σ n (jtId m) = B (m < j)) : QuoRows S n (digNext g (tok n) j) := by
  intro d hd c
  have h0 := T.one hn
  have hv : (quoHead (d / 2)).vh[d % 2]? = some (quoVH d) := by
    rw [quoHead_eq]
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · rw [h]; show some (quoVH (2 * (d / 2))) = _; rw [show 2 * (d / 2) = d by omega]
    · rw [h]; show some (quoVH (2 * (d / 2) + 1)) = _; rw [show 2 * (d / 2) + 1 = d by omega]
  rw [T.state n hn 9 (3 + d / 2) (d % 2) _ (heads9_get hd) _ hv]
  have eq : ev (σ n) isQD = B ((tok n).fam = M.fQD) := T.fam hn 10 (by norm_num)
  have hg : ev (σ n) (isQD ++ jEq (d + 2) ++ cst (-1)) = B ((tok n).fam = M.fQD) + B (j = d + 2) - 1 := by
    rw [ev_append, ev_append, eq, ev_jEq h0 hj (by omega), ev_cst _ h0]; push_cast; ring
  have hl : Lit (ev (σ n) (isQD ++ jEq (d + 2) ++ cst (-1))) := by
    rw [hg]
    by_cases a : (tok n).fam = M.fQD <;> by_cases b : j = d + 2 <;> simp only [B, a, b, ite_true, ite_false]
    · exact ⟨1, by norm_num, le_rfl⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨-1, by norm_num, by norm_num⟩
  have open' : 0 < ev (σ n) (quoVH d).b ↔ (tok n).fam = M.fQD ∧ j = d + 2 := by
    show 0 < ev (σ n) (gateB _) ↔ _
    rw [gate_open h0 hl, hg]
    by_cases a : (tok n).fam = M.fQD <;> by_cases b : j = d + 2 <;> (simp [B, a, b]; try norm_num)
  show stepSt σ n [pick 0 isQD] (quoVH d) (S 9 (3 + d / 2) (d % 2) (n - 1)) 0 c = _
  unfold digNext
  by_cases hw : (tok n).fam = M.fQD ∧ j = d + 2
  · rw [ite_eq_left hw]
    have key : rowsOn σ n [pick 0 isQD] = [0] :=
      rowsOn_one (σ := σ) (n := n) (m := 1) (fun _ => pick 0 isQD) (fun _ => 0) (fun _ => ev (σ n) isQD) (fun _ _ => rfl)
        (fun i _ => chv_pick h0 _ _) (fun _ _ => by rw [eq]; exact Lit.b _) 0 (by omega) (fun i hi => by rw [eq, B_true hw.1]; simp; omega)
    unfold stepSt
    rw [key, ite_eq_left ⟨by simp, open'.mpr hw⟩]
    show newRow σ n (refCh (cst 1) ++ tab (4 * (8 - d)) fun c => bitCh (2 + c) (pQD (c % 4))) c = _
    rw [newRow_ref (cst 1) _ (fun _ _ => rfl)]
    unfold quoRow rowOf
    by_cases h2 : c < 2
    · rw [ite_eq_left h2, ite_eq_left h2, ev_smul, ev_cst _ h0]; norm_num
    · rw [ite_eq_right h2, ite_eq_right h2]
      beta_reduce
      by_cases h3 : c < 2 + 4 * (8 - d)
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
        unfold bitCh
        rw [chv_now, ev_smul, T.payQD hn _ (Nat.mod_lt _ (by norm_num))]
        rw [show B ((tok n).fam = M.fQD ∧ ((tok n).pay % 16).testBit ((c - 2) % 4) = true) = B (((tok n).pay % 16).testBit ((c - 2) % 4) = true) from
          B_congr ⟨fun h => h.2, fun h => ⟨hw.1, h⟩⟩]
        rw [show ((128 : ℤ) : ℚ) = 128 by norm_num, pos_or_zero]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
  · rw [ite_eq_right hw, stepSt_keep _ (fun h => hw (open'.mp h)) (ev_nil _)]
    exact hS d hd c

/-- What the quotient register reads, for any mark `nd`: bit `i % 4` of the digit that comes out in place `i / 4`, and 0 in the places above the digits so
far.  A mark is set for the number of digits `nd` between 1 and 8 only. -/
theorem quo_val {g : ℕ → ℕ} (hS : QuoRows S n g) {nd : ℕ} (hd : ∀ d, 1 ≤ d → d ≤ 8 → σ n (ndId d) = B (d = nd)) {i : ℕ} (hi : i < 32) :
    ev (σ n) (quo i) = B ((i / 4 < nd ∧ nd ≤ 8) ∧ (g (nd - 1 - i / 4)).testBit (i % 4) = true) := by
  have h0 := T.one hn
  unfold quo
  rw [ev_dim, T.made n hn 9 (857 + i) (show _ ∧ _ from ⟨by omega, by omega⟩), quo_out σ S n hi]
  -- one table
  have one : ∀ d, d < 8 → vhOut σ n [pick 0 (cst 1)] (quoVH d) (S 9 (3 + d / 2) (d % 2) n) (857 + i) =
      B ((i < 4 * (8 - d) ∧ d + 1 + i / 4 = nd) ∧ (g d).testBit (i % 4) = true) := by
    intro d hd8
    rw [vhOut_tab σ n (4 * (8 - d)) _ (quoVH d) _ (fun c => smul 128 (dim (ndId (d + 1 + c / 4)))) (fun c => 857 + c) rfl rfl, row0_on h0]
    by_cases hi4 : i < 4 * (8 - d)
    · rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, ev_smul, ev_dim, hd _ (by omega) (by omega), show ((128 : ℤ) : ℚ) = 128 by norm_num, pos_or_zero,
          readCol_one _ _ _ (by rw [hS d hd8 0]; simp [quoRow, rowOf]), hS d hd8]
        unfold quoRow rowOf
        rw [ite_eq_right (by omega), show 2 + i - 2 = i by omega]
        beta_reduce
        rw [ite_eq_left hi4]
        by_cases a : d + 1 + i / 4 = nd
        · rw [B_true a, show B ((i < 4 * (8 - d) ∧ d + 1 + i / 4 = nd) ∧ (g d).testBit (i % 4) = true) = B ((g d).testBit (i % 4) = true) from
            B_congr ⟨fun h => h.2, fun h => ⟨⟨hi4, a⟩, h⟩⟩]
          ring
        · have z : B ((i < 4 * (8 - d) ∧ d + 1 + i / 4 = nd) ∧ (g d).testBit (i % 4) = true) = 0 := B_false fun h => a h.1.2
          rw [B_false a, z]; ring
      · intro c _ hne; exact ite_eq_right (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr hi4) h
    · rw [B_false (fun h => hi4 h.1.1)]
      apply Finset.sum_eq_zero
      intro c hc
      have := Finset.mem_range.mp hc
      exact ite_eq_right (by omega)
  have pair : ∀ h ∈ Finset.range 4, hdOut σ n (quoHead h) (fun x => S 9 (3 + h) x n) (857 + i) =
      B ((i < 4 * (8 - 2 * h) ∧ 2 * h + 1 + i / 4 = nd) ∧ (g (2 * h)).testBit (i % 4) = true) +
        B ((i < 4 * (8 - (2 * h + 1)) ∧ 2 * h + 1 + 1 + i / 4 = nd) ∧ (g (2 * h + 1)).testBit (i % 4) = true) := by
    intro h hh
    have hh := Finset.mem_range.mp hh
    have a := one (2 * h) (by omega)
    have b := one (2 * h + 1) (by omega)
    rw [show 2 * h / 2 = h by omega, show 2 * h % 2 = 0 by omega] at a
    rw [show (2 * h + 1) / 2 = h by omega, show (2 * h + 1) % 2 = 1 by omega] at b
    rw [quoHead_eq, hdOut_two, a, b]
  rw [Finset.sum_congr rfl pair]
  by_cases hc : i / 4 < nd ∧ nd ≤ 8
  · -- the one table whose digit comes out here
    obtain ⟨hc1, hc2⟩ := hc
    set d := nd - 1 - i / 4 with hdd
    rw [Finset.sum_eq_single (d / 2)]
    · rcases Nat.mod_two_eq_zero_or_one d with h | h
      · rw [B_false (p := (i < 4 * (8 - (2 * (d / 2) + 1)) ∧ 2 * (d / 2) + 1 + 1 + i / 4 = nd) ∧ _) (fun x => by omega), add_zero]
        have e : 2 * (d / 2) = d := by omega
        rw [e]; exact B_congr ⟨fun x => ⟨⟨hc1, hc2⟩, x.2⟩, fun x => ⟨⟨by omega, by omega⟩, x.2⟩⟩
      · rw [B_false (p := (i < 4 * (8 - 2 * (d / 2)) ∧ 2 * (d / 2) + 1 + i / 4 = nd) ∧ _) (fun x => by omega), zero_add]
        have e : 2 * (d / 2) + 1 = d := by omega
        rw [e]; exact B_congr ⟨fun x => ⟨⟨hc1, hc2⟩, x.2⟩, fun x => ⟨⟨by omega, by omega⟩, x.2⟩⟩
    · intro h hh hne
      have hh := Finset.mem_range.mp hh
      rw [B_false (fun x => by omega), B_false (fun x => by omega), add_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [B_false (fun x => hc x.1)]
    apply Finset.sum_eq_zero
    intro h hh
    have hh := Finset.mem_range.mp hh
    rw [B_false (fun x => hc (by omega)), B_false (fun x => hc (by omega)), add_zero]

/-- without a mark the quotient register is 0, whatever the tables hold -/
theorem quo_none {g : ℕ → ℕ} (hS : QuoRows S n g) (hd : ∀ d, 1 ≤ d → d ≤ 8 → σ n (ndId d) = 0) : ∀ i, i < 32 → ev (σ n) (quo i) = 0 := by
  intro i hi
  rw [quo_val T hn hS (nd := 0) (fun d h1 h2 => by rw [hd d h1 h2, B_false (by omega)]) hi]
  exact B_false (by omega)

/-- in every state the quotient register holds bits -/
theorem quo_bool {g : ℕ → ℕ} (hS : QuoRows S n g) {nd : ℕ} (hd : ∀ d, 1 ≤ d → d ≤ 8 → σ n (ndId d) = B (d = nd)) : ∀ i, i < 32 → Bool01 (σ n) (quo i) := by
  intro i hi
  unfold Bool01; rw [quo_val T hn hS hd hi]
  by_cases hp : (i / 4 < nd ∧ nd ≤ 8) ∧ (g (nd - 1 - i / 4)).testBit (i % 4) = true
  · right; exact B_true hp
  · left; exact B_false hp

/-- With `nd` digits so far the quotient register holds the number that they make, the last one in the lowest place. -/
theorem quo_num {g : ℕ → ℕ} (hS : QuoRows S n g) {nd : ℕ} (h8 : nd ≤ 8) (hd : ∀ d, 1 ≤ d → d ≤ 8 → σ n (ndId d) = B (d = nd))
    (hg : ∀ d, d < nd → g d < 16) : Bits (σ n) quo 32 (num (fun i => if i < nd then g (nd - 1 - i) else 0) 8) := by
  refine bits_of_digits (fun i _ => ?_) (fun i hi bit hb => ?_)
  · split_ifs with h
    · exact hg _ (by omega)
    · norm_num
  · rw [quo_val T hn hS hd (by omega), show (4 * i + bit) / 4 = i by omega, show (4 * i + bit) % 4 = bit by omega]
    apply B_congr
    by_cases h : i < nd
    · rw [ite_eq_left h]; exact ⟨fun x => x.2, fun x => ⟨⟨h, h8⟩, x⟩⟩
    · rw [ite_eq_right h]; constructor
      · rintro ⟨⟨x, _⟩, _⟩; exact absurd x h
      · intro x; simp at x

end

end Chip
