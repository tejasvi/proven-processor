/-
Chip.HeadsRam: the data memory over the positions of a run.  32 key heads with two value heads of 128 rows hold 8,192 words.  A written row has two
blocks of 32 columns, one for a whole stored word and one for a word that is spelled by value tokens; one of the two is empty at every write.
-/
import Chip.HeadsReg

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the value head of the data memory -/
def ramVH (dest : ℕ → ℕ) (x : ℕ) : VH :=
  ⟨refCh (cst 1) ++ tab 32 (fun i => bitCh (2 + i) (dim (sdId i)) [0, 1, 0, 0]) ++
     tab 32 (fun i => bitCh (34 + i) (pieceF (isSS0 ++ isSS1) (wordPiece i).1) (wordPiece i).2), [],
   gateB (bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1),
   tab 64 fun c => (2 + c, smul 128 (bif Nat.beq x 0 then neg (EA 6) else EA 6)), tab 64 fun c => (2 + c, dest (c % 32), 128)⟩

/-- a word index from its pieces -/
theorem idx_split (v : ℕ) : 4096 * (v / 4096 % 2) + 32 * (v / 32 % 128) + 16 * (v / 16 % 2) + v % 16 = v % 8192 := by
  have h1 : v % 8192 = 4096 * (v / 4096 % 2) + v % 4096 := by omega
  have h2 : v % 4096 = 32 * (v / 32 % 128) + v % 32 := by omega
  have h3 : v % 32 = 16 * (v / 16 % 2) + v % 16 := by omega
  omega

theorem ramHead_eq (h : ℕ) (dest : ℕ → ℕ) : ramHead h dest =
    ⟨tab 128 fun r => pick r (andPre (ramSel h r)), tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0],
      [ramVH dest 0, ramVH dest 1]⟩ := rfl

theorem sel_lits {σ : Val} (h0 : σ 0 = 1) {e : ℕ} (he : Bits σ EA 32 e) {h r : ℕ} (hh : h < 32) (hr : r < 128) :
    (∀ g ∈ ramSel h r, Lit (ev σ g)) ∧ (All σ (ramSel h r) ↔ (e / 16384 % 2 * 16 + e / 4 % 16 = h ∧ r = e / 128 % 128)) := by
  obtain ⟨a1, a2⟩ := lits_row h0 he 7 7 r (by norm_num) (by norm_num; omega)
  obtain ⟨b1, b2⟩ := lits_row h0 he 2 4 (h % 16) (by norm_num) (by norm_num; omega)
  obtain ⟨c1, c2⟩ := lits_row h0 he 14 1 (h / 16) (by norm_num) (by norm_num; omega)
  unfold ramSel
  refine ⟨lits_append (lits_append a1 b1) c1, ?_⟩
  rw [all_append, all_append, a2, b2, c2]
  norm_num
  constructor
  · rintro ⟨⟨x, y⟩, z⟩; constructor <;> omega
  · rintro ⟨x, y⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- one key head of the data memory: the bits of the word at the address if the word lies in this head, else 0 -/
theorem ram_head {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) {e : ℕ} (he : Bits (σ n) EA 32 e) {h : ℕ} (hh : h < 32) {dest : ℕ → ℕ} {Sh : ℕ → St}
    {ram : ℕ → Word} (hS : ∀ x, x < 2 → ∀ r, r < 128 → RamRow (Sh x) r (ram (ramIdx h x r))) (hd : ∀ j k, j < 32 → k < 32 → dest j = dest k → j = k)
    (i : ℕ) (hi : i < 32) :
    hdOut σ n (ramHead h dest) Sh (dest i) =
      if e / 16384 % 2 * 16 + e / 4 % 16 = h then B ((ram (e % 32768 / 4)).toNat.testBit i = true) else 0 := by
  have rows : rowsOn σ n (tab 128 fun r => pick r (andPre (ramSel h r))) = if e / 16384 % 2 * 16 + e / 4 % 16 = h then [e / 128 % 128] else [] := by
    by_cases hq : e / 16384 % 2 * 16 + e / 4 % 16 = h
    · rw [ite_eq_left hq]
      exact rowsOn_one (fun r => pick r (andPre (ramSel h r))) id (fun r => ev (σ n) (andPre (ramSel h r))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => (ev_andPre h0 _ (sel_lits h0 he hh hr).1).1) _ (by omega)
        (fun r hr => by rw [(ev_andPre h0 _ (sel_lits h0 he hh hr).1).2, (sel_lits h0 he hh hr).2]; exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩)
    · rw [ite_eq_right hq]
      exact rowsOn_none (fun r => pick r (andPre (ramSel h r))) id (fun r => ev (σ n) (andPre (ramSel h r))) (fun _ _ => rfl) (fun r _ => chv_pick h0 _ _)
        (fun r hr => (ev_andPre h0 _ (sel_lits h0 he hh hr).1).1)
        (fun r hr => by rw [Ne, (ev_andPre h0 _ (sel_lits h0 he hh hr).1).2, (sel_lits h0 he hh hr).2]; exact fun h => hq h.1)
  have e6 : ev (σ n) (EA 6) = B (e / 64 % 2 = 1) := by
    rw [he 6 (by norm_num)]; apply B_congr
    rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  have gz : ∀ x, x < 2 → max (ev (σ n) (smul 128 (bif Nat.beq x 0 then neg (EA 6) else EA 6))) 0 = 128 * B (e / 64 % 2 = x) := by
    intro x hx
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · simp only [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      rw [ev_smul, ev_neg _ h0, e6, ← B_not, show ((128 : ℤ) : ℚ) = 128 by norm_num, max_eq_left (by have := B_nonneg (¬e / 64 % 2 = 1); linarith)]
      congr 1; exact B_congr (by omega)
    · simp only [show Nat.beq 1 0 = false from rfl, Bool.cond_false]
      rw [ev_smul, e6, show ((128 : ℤ) : ℚ) = 128 by norm_num, max_eq_left (by have := B_nonneg (e / 64 % 2 = 1); linarith)]
  have one : ∀ x, x < 2 → vhOut σ n (tab 128 fun r => pick r (andPre (ramSel h r))) (ramVH dest x) (Sh x) (dest i) =
      if e / 16384 % 2 * 16 + e / 4 % 16 = h ∧ e / 64 % 2 = x then B ((ram (e % 32768 / 4)).toNat.testBit i = true) else 0 := by
    intro x hx
    rw [vhOut_tab σ n 64 _ _ (Sh x) (fun _ => smul 128 (bif Nat.beq x 0 then neg (EA 6) else EA 6)) (fun c => dest (c % 32)) rfl rfl, rows, gz x hx]
    by_cases hq : e / 16384 % 2 * 16 + e / 4 % 16 = h
    · rw [ite_eq_left hq]
      by_cases hx6 : e / 64 % 2 = x
      · rw [ite_eq_left ⟨hq, hx6⟩, B_true hx6]
        have hidx : ramIdx h x (e / 128 % 128) = e % 32768 / 4 := by
          have a1 : h / 16 = e / 16384 % 2 := by omega
          have a2 : h % 16 = e / 4 % 16 := by omega
          have a3 : e / 16384 = e / 4 / 4096 := by omega
          have a4 : e / 128 = e / 4 / 32 := by omega
          have a5 : e / 64 = e / 4 / 16 := by omega
          have a6 : e % 32768 / 4 = e / 4 % 8192 := by omega
          unfold ramIdx
          rw [a1, a2, a6, ← hx6, a3, a4, a5]
          exact idx_split _
        have hrow := hS x hx (e / 128 % 128) (by omega)
        rw [hidx] at hrow
        rw [show Finset.range 64 = Finset.range (32 + 32) from rfl, Finset.sum_range_add]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · rw [ite_eq_left (by rw [Nat.mod_eq_of_lt hi]), ite_eq_left (by rw [show (32 + i) % 32 = i by omega])]
          rcases hrow with ⟨r0, rw0⟩ | ⟨r0, rb⟩
          · rw [readCol_empty _ _ _ r0, readCol_empty _ _ _ r0, rw0]; simp [B]
          · rw [readCol_one _ _ _ r0, readCol_one _ _ _ r0]
            have := rb i hi
            rw [show 2 + (32 + i) = 34 + i by omega]
            have e2 : 128 * (128 * 1 * (Sh x (e / 128 % 128) (2 + i) / 2097152)) + 128 * (128 * 1 * (Sh x (e / 128 % 128) (34 + i) / 2097152)) =
                (Sh x (e / 128 % 128) (2 + i) + Sh x (e / 128 % 128) (34 + i)) / 128 := by ring
            rw [e2, this]; ring
        · intro c hc hne
          have := Finset.mem_range.mp hc
          rw [ite_eq_right (fun h => hne (by have := hd _ _ (Nat.mod_lt _ (by norm_num)) hi h; omega))]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
        · intro c hc hne
          have := Finset.mem_range.mp hc
          rw [ite_eq_right (fun h => hne (by have := hd _ _ (Nat.mod_lt _ (by norm_num)) hi h; omega))]
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [ite_eq_right (fun h => hx6 h.2), B_false hx6]
        apply Finset.sum_eq_zero; intro c _; simp
    · rw [ite_eq_right hq, ite_eq_right (fun h => hq h.1)]
      apply Finset.sum_eq_zero; intro c _; rw [readCol_nil]; simp
  rw [ramHead_eq, hdOut_two, one 0 (by omega), one 1 (by omega)]
  by_cases hq : e / 16384 % 2 * 16 + e / 4 % 16 = h
  · rw [ite_eq_left hq]
    rcases (by omega : e / 64 % 2 = 0 ∨ e / 64 % 2 = 1) with h6 | h6 <;> simp [hq, h6]
  · simp [hq]

/-- the row that a store writes -/
theorem ram_new {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) (dest : ℕ → ℕ) (x c : ℕ) : newRow σ n (ramVH dest x).v c =
    if c < 2 then 16777216 else if c < 34 then max (128 * ev (σ (n - 1)) (dim (sdId (c - 2)))) 0
    else if c < 66 then max (chv σ n ⟨0, smul 128 (pieceF (isSS0 ++ isSS1) (wordPiece (c - 34)).1), (wordPiece (c - 34)).2⟩) 0 else 0 := by
  have hv : (ramVH dest x).v = refCh (cst 1) ++ tab 64 fun j =>
      if j < 32 then bitCh (2 + j) (dim (sdId j)) [0, 1, 0, 0] else bitCh (2 + j) (pieceF (isSS0 ++ isSS1) (wordPiece (j - 32)).1) (wordPiece (j - 32)).2 := by
    show refCh (cst 1) ++ tab 32 _ ++ tab 32 _ = _
    have p1 : tab 32 (fun i => bitCh (2 + i) (dim (sdId i)) [0, 1, 0, 0]) = (List.range 32).map fun j =>
        if j < 32 then bitCh (2 + j) (dim (sdId j)) [0, 1, 0, 0] else bitCh (2 + j) (pieceF (isSS0 ++ isSS1) (wordPiece (j - 32)).1) (wordPiece (j - 32)).2 := by
      rw [tab_eq]; apply List.map_congr_left; intro j hj; rw [ite_eq_left (List.mem_range.mp hj)]
    have p2 : tab 32 (fun i => bitCh (34 + i) (pieceF (isSS0 ++ isSS1) (wordPiece i).1) (wordPiece i).2) = (List.range 32).map ((fun j =>
        if j < 32 then bitCh (2 + j) (dim (sdId j)) [0, 1, 0, 0] else bitCh (2 + j) (pieceF (isSS0 ++ isSS1) (wordPiece (j - 32)).1) (wordPiece (j - 32)).2) ∘ (32 + ·)) := by
      rw [tab_eq]; apply List.map_congr_left; intro j hj
      simp only [Function.comp]; rw [ite_eq_right (by omega), show 32 + j - 32 = j by omega, show 2 + (32 + j) = 34 + j by omega]
    rw [p1, p2, List.append_assoc, tab_eq, show (64 : ℕ) = 32 + 32 from rfl, List.range_add, List.map_append, List.map_map]
  rw [hv, newRow_ref (cst 1) _ (fun j _ => by split_ifs <;> rfl)]
  by_cases h2 : c < 2
  · rw [ite_eq_left h2, ite_eq_left h2, ev_smul, ev_cst _ h0]; norm_num
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : c < 34
    · rw [ite_eq_left (by omega), ite_eq_left h3, ite_eq_left (by omega)]; unfold bitCh; rw [chv_last, ev_smul]; norm_num
    · rw [ite_eq_right h3]
      by_cases h4 : c < 66
      · rw [ite_eq_left (by omega), ite_eq_left h4, ite_eq_right (by omega), show c - 2 - 32 = c - 34 by omega]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h4]

/-- One position of a value head of the data memory.  `g`: the token is a store token for this value head; `st`: the instruction one position before
is a store; `e`: its address; `w`: the word that the two blocks spell. -/
theorem ram_step {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) (h1 : σ (n - 1) 0 = 1) {e : ℕ} (he : Bits (σ (n - 1)) EA 32 e) {h : ℕ} (hh : h < 32) {dest : ℕ → ℕ}
    {x : ℕ} {S : St} {ram : ℕ → Word} (hS : ∀ r, r < 128 → RamRow S r (ram r)) {st g : Prop} [Decidable st] [Decidable g]
    (hst : ev (σ (n - 1)) storesF = B st) (hg : ev (σ n) (bif Nat.beq x 0 then isST0 ++ isSS0 else isST1 ++ isSS1) = B g) {w : Word}
    (hw : g → st → ∀ i, i < 32 → max (128 * ev (σ (n - 1)) (dim (sdId i))) 0 +
      max (chv σ n ⟨0, smul 128 (pieceF (isSS0 ++ isSS1) (wordPiece i).1), (wordPiece i).2⟩) 0 = 128 * B (w.toNat.testBit i = true)) :
    ∀ r, r < 128 → RamRow (stepSt σ n (tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) (ramVH dest x) S) r
      (if g ∧ st ∧ e / 16384 % 2 * 16 + e / 4 % 16 = h ∧ r = e / 128 % 128 then w else ram r) := by
  intro r hr
  have ls : ∀ r, r < 128 → (∀ f ∈ ramSel h r ++ [storesF], Lit (ev (σ (n - 1)) f)) ∧
      (All (σ (n - 1)) (ramSel h r ++ [storesF]) ↔ (e / 16384 % 2 * 16 + e / 4 % 16 = h ∧ r = e / 128 % 128) ∧ st) := by
    intro r hr
    obtain ⟨a, b⟩ := sel_lits h1 he hh hr
    refine ⟨lits_append a (by intro f hf; rw [List.mem_singleton.mp hf, hst]; exact Lit.b _), ?_⟩
    rw [all_append, b, all_cons, hst, B_eq_one]; simp [all_nil]
  have hrow : r ∈ rowsOn σ n (tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) ↔
      (e / 16384 % 2 * 16 + e / 4 % 16 = h ∧ r = e / 128 % 128) ∧ st := by
    rw [rowsOn_tab (fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) id (fun r => ev (σ (n - 1)) (andPre (ramSel h r ++ [storesF])))
      (fun _ _ => rfl) (fun r _ => chv_pick1 h1 _ _) (fun r hr => (ev_andPre h1 _ (ls r hr).1).1)]
    simp only [List.map_id, List.mem_filter, List.mem_range, decide_eq_true_iff]
    rw [(ev_andPre h1 _ (ls r hr).1).2, (ls r hr).2]
    exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
  have hgate : 0 < ev (σ n) (ramVH dest x).b ↔ g := by
    show 0 < ev (σ n) (gateB _) ↔ g
    rw [gate_open h0 (by rw [hg]; exact Lit.b _), hg, B_eq_one]
  by_cases hc : g ∧ st ∧ e / 16384 % 2 * 16 + e / 4 % 16 = h ∧ r = e / 128 % 128
  · rw [ite_eq_left hc]
    have e1 : ∀ c, stepSt σ n (tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) (ramVH dest x) S r c = newRow σ n (ramVH dest x).v c := by
      intro c; unfold stepSt; rw [ite_eq_left ⟨hrow.mpr ⟨hc.2.2, hc.2.1⟩, hgate.mpr hc.1⟩]
    right
    refine ⟨by rw [e1, ram_new h0, ite_eq_left (by norm_num)], fun i hi => ?_⟩
    rw [e1, e1, ram_new h0, ram_new h0, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show 2 + i - 2 = i by omega, show 34 + i - 34 = i by omega]
    exact hw hc.1 hc.2.1 i hi
  · rw [ite_eq_right hc]
    have e1 : ∀ c, stepSt σ n (tab 128 fun r => pick r (andPre (ramSel h r ++ [storesF])) [0, 1, 0, 0]) (ramVH dest x) S r c = S r c := by
      intro c; unfold stepSt
      rw [ite_eq_right (fun h => hc ⟨hgate.mp h.2, (hrow.mp h.1).2, (hrow.mp h.1).1⟩)]
      show fade (ev (σ n) []) * S r c = _
      rw [ev_nil, fade_zero, one_mul]
    unfold RamRow; simp only [e1]; exact hS r hr

/-- a loaded row holds its word -/
theorem loaded_ram {S : St} {r : ℕ} {w : Word} (h : (S r = fun _ => 0) ∧ w = 0 ∨ ∀ c, S r c = bitRow 32 w.toNat c) : RamRow S r w := by
  rcases h with ⟨h, h'⟩ | h
  · exact Or.inl ⟨by rw [h], h'⟩
  · right
    refine ⟨by rw [h, bitRow_const (by norm_num)], fun i hi => ?_⟩
    rw [h, h, bitRow_bit (by omega) (by omega), bitRow_out (by omega) (by omega), show 2 + i - 2 = i by omega]; ring

end Chip
