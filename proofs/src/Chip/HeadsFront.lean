/-
Chip.HeadsFront: one-row tables, halving counters and read-only tables over the positions of a run.
-/
import Chip.TableLemmas
import Chip.Trace

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### small facts -/

theorem ev_gateB {σ : Val} (h0 : σ 0 = 1) (g : Form) : ev σ (gateB g) = 256 * ev σ g - 128 := by
  unfold gateB; rw [ev_append, ev_smul, ev_cst σ h0]; push_cast; ring
theorem gate_open {σ : Val} (h0 : σ 0 = 1) {g : Form} (h : Lit (ev σ g)) : 0 < ev σ (gateB g) ↔ ev σ g = 1 := by
  rw [ev_gateB h0]
  obtain ⟨z, hz, h1⟩ := h
  rw [hz]
  constructor
  · intro h
    have h2 : (0 : ℤ) < 256 * z - 128 := by exact_mod_cast h
    have : z = 1 := by omega
    rw [this]; norm_num
  · intro h; rw [h]; norm_num
theorem fade_zero : fade 0 = 1 := by simp [fade]
theorem max_mul128 {y : ℚ} (h : Lit y) : max (128 * y) 0 = 128 * B (y = 1) := by
  obtain ⟨z, hz, h1⟩ := h
  by_cases h2 : z = 1
  · rw [hz, h2]; norm_num [B]
  · have h3 : z ≤ 0 := by omega
    have : (z : ℚ) ≤ 0 := by exact_mod_cast h3
    rw [B_false (by rw [hz]; intro h; apply h2; exact_mod_cast h), hz, max_eq_right (by linarith)]; ring

/-- a value head without an output for `v` adds nothing to it -/
theorem vhOut_zero (σ : Vals) (n : ℕ) (qs : List Ch) (h : VH) (S : St) (v : ℕ) (hv : ∀ o ∈ h.out, o.2.1 ≠ v) : vhOut σ n qs h S v = 0 := by
  unfold vhOut
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hy
  rw [ite_eq_right (hv o ho)]

theorem hdOut_one (σ : Vals) (n : ℕ) (q k : List Ch) (w : VH) (S : ℕ → St) (v : ℕ) : hdOut σ n ⟨q, k, [w]⟩ S v = vhOut σ n q w (S 0) v := by
  simp [hdOut, numbered]
theorem hdOut_two (σ : Vals) (n : ℕ) (q k : List Ch) (w w' : VH) (S : ℕ → St) (v : ℕ) :
    hdOut σ n ⟨q, k, [w, w']⟩ S v = vhOut σ n q w (S 0) v + vhOut σ n q w' (S 1) v := by
  simp [hdOut, numbered]

theorem bitRow_const {m a c : ℕ} (h : c < 2) : bitRow m a c = 16777216 := by unfold bitRow rowOf; rw [ite_eq_left h]
theorem bitRow_bit {m a c : ℕ} (h : ¬c < 2) (h' : c < 2 + m) : bitRow m a c = 128 * B (a.testBit (c - 2) = true) := by
  unfold bitRow rowOf; rw [ite_eq_right h]; beta_reduce; rw [ite_eq_left (by omega)]
theorem bitRow_out {m a c : ℕ} (h : ¬c < 2) (h' : ¬c < 2 + m) : bitRow m a c = 0 := by
  unfold bitRow rowOf; rw [ite_eq_right h]; beta_reduce; rw [ite_eq_right (by omega)]

/-- a shut write gate and no decay: the state stays -/
theorem stepSt_closed {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) (ks : List Ch) {v : VH} (S : St) {g : Form} (ha : v.a = []) (hb : v.b = gateB g)
    (hg : ev (σ n) g = 0) : stepSt σ n ks v S = S := by
  funext r c
  unfold stepSt
  rw [ite_eq_right (fun h => by have := h.2; rw [hb, ev_gateB h0, hg] at this; norm_num at this), ha, ev_nil, fade_zero, one_mul]

/-! ### one-row tables -/

/-- the value head of a one-row table -/
def regVH (m : ℕ) (f : ℕ → Form) (g : Form) (dest : ℕ → ℕ) : VH :=
  ⟨refCh (cst 1) ++ tab m (fun i => bitCh (2 + i) (f i)), [], gateB g, tab m fun i => (2 + i, cst 128), tab m fun i => (2 + i, dest i, 128)⟩

theorem row0_on {σ : Vals} {n : ℕ} (h0 : σ n 0 = 1) : rowsOn σ n [pick 0 (cst 1)] = [0] := by
  have := rowsOn_one (σ := σ) (n := n) (m := 1) (fun _ => pick 0 (cst 1)) (fun _ => 0) (fun _ => 1) (fun _ _ => rfl)
    (fun i _ => by rw [chv_pick h0, ev_cst _ h0]; norm_num) (fun _ _ => Lit.one) 0 (by omega) (fun i hi => by simp; omega)
  exact this

/-- one position of a one-row table: at an open gate the row takes the present bits, else it stays -/
theorem reg_step {σ : Vals} {n m : ℕ} {f : ℕ → Form} {g : Form} {dest : ℕ → ℕ} {S : St} (h0 : σ n 0 = 1) {a b : ℕ}
    (hS : ∀ c, S 0 c = bitRow m a c) (hg : Lit (ev (σ n) g)) (hb : ev (σ n) g = 1 → ∀ i, i < m → ev (σ n) (f i) = B (b.testBit i = true)) :
    ∀ c, stepSt σ n [pick 0 (cst 1)] (regVH m f g dest) S 0 c = bitRow m (if ev (σ n) g = 1 then b else a) c := by
  intro c
  unfold stepSt
  rw [row0_on h0]
  have hc : (0 ∈ [0] ∧ 0 < ev (σ n) (regVH m f g dest).b) ↔ ev (σ n) g = 1 := by
    simp only [List.mem_singleton, true_and]; exact gate_open h0 hg
  by_cases hg1 : ev (σ n) g = 1
  · rw [ite_eq_left (hc.mpr hg1), ite_eq_left hg1]
    show newRow σ n (refCh (cst 1) ++ tab m (fun i => bitCh (2 + i) (f i))) c = _
    rw [newRow_ref (cst 1) _ (fun i _ => rfl)]
    by_cases h2 : c < 2
    · rw [ite_eq_left h2, bitRow_const h2, ev_smul, ev_cst _ h0]; norm_num
    · rw [ite_eq_right h2]
      by_cases h3 : c < 2 + m
      · rw [ite_eq_left h3, bitRow_bit h2 h3]
        unfold bitCh; rw [chv_now, ev_smul, hb hg1 (c - 2) (by omega)]
        rw [max_eq_left (by have := B_nonneg (b.testBit (c - 2) = true); push_cast; linarith)]; push_cast; ring
      · rw [ite_eq_right h3, bitRow_out h2 h3]
  · rw [ite_eq_right (fun h => hg1 (hc.mp h)), ite_eq_right hg1]
    show fade (ev (σ n) []) * S 0 c = _
    rw [ev_nil, fade_zero, one_mul, hS c]

/-- an open gate writes the row, whatever stood there -/
theorem reg_write {σ : Vals} {n m : ℕ} {f : ℕ → Form} {g : Form} {dest : ℕ → ℕ} (S : St) (h0 : σ n 0 = 1) {b : ℕ}
    (hg : ev (σ n) g = 1) (hb : ∀ i, i < m → ev (σ n) (f i) = B (b.testBit i = true)) :
    ∀ c, stepSt σ n [pick 0 (cst 1)] (regVH m f g dest) S 0 c = bitRow m b c := by
  intro c
  have hl : Lit (ev (σ n) g) := by rw [hg]; exact Lit.one
  have h := reg_step (S := fun _ c => bitRow m 0 c) (dest := dest) h0 (fun _ => rfl) hl (fun _ => hb) c
  rw [ite_eq_left hg] at h
  rw [← h]
  unfold stepSt
  rw [row0_on h0]
  have : (0 : ℕ) ∈ [0] ∧ 0 < ev (σ n) (regVH m f g dest).b := ⟨by simp, (gate_open h0 hl).mpr hg⟩
  rw [ite_eq_left this, ite_eq_left this]

/-- a table whose row was never written reads 0 -/
theorem reg_read_empty {σ : Vals} {n m : ℕ} {f : ℕ → Form} {g : Form} {dest : ℕ → ℕ} {S : St} (h0 : σ n 0 = 1) (hS : ∀ c, S 0 c = 0) (v : ℕ) :
    vhOut σ n [pick 0 (cst 1)] (regVH m f g dest) S v = 0 := by
  rw [vhOut_tab σ n m _ (regVH m f g dest) S (fun _ => cst 128) dest rfl rfl, row0_on h0]
  apply Finset.sum_eq_zero
  intro c _
  rw [readCol_empty _ _ _ (hS 0)]; simp

/-- the read of a one-row table -/
theorem reg_read {σ : Vals} {n m : ℕ} {f : ℕ → Form} {g : Form} {dest : ℕ → ℕ} {S : St} (h0 : σ n 0 = 1) {a : ℕ}
    (hS : ∀ c, S 0 c = bitRow m a c) (i : ℕ) (hi : i < m) (hd : ∀ j, j < m → dest j = dest i → j = i) :
    vhOut σ n [pick 0 (cst 1)] (regVH m f g dest) S (dest i) = B (a.testBit i = true) := by
  rw [vhOut_tab σ n m _ _ S (fun _ => cst 128) dest rfl rfl, row0_on h0, Finset.sum_eq_single i]
  · rw [ite_eq_left rfl, ev_cst _ h0, readCol_one S 0 _ (by rw [hS 0, bitRow_const (by norm_num)]), hS,
      bitRow_bit (by omega) (by omega), show 2 + i - 2 = i by omega]
    norm_num; ring
  · intro j hj hne
    rw [ite_eq_right (fun h => hne (hd j (Finset.mem_range.mp hj) h))]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

/-! ### halving counters -/

/-- the value head of a counter -/
def cntVH (reset stp : Form) (dest : ℕ) : VH :=
  ⟨refCh (neg reset) ++ [bitCh 2 reset], smul 110 stp ++ smul 238 reset, always, [(2, cst 128)], [(2, dest, 128)]⟩

/-- the counting row holds `128 / 2 ^ k` -/
def CntRow (S : St) (k : ℕ) : Prop := ∀ c, S 0 c = if c = 2 then 128 * (1 / 2) ^ k else 0

theorem cnt_keys {σ : Vals} {n : ℕ} {reset : Form} (h0 : σ n 0 = 1) (hr : Bool01 (σ n) reset) :
    rowsOn σ n [pick 0 reset, pick 1 (neg reset)] = if ev (σ n) reset = 1 then [0] else [1] := by
  unfold rowsOn
  rcases hr with h | h
  · rw [ite_eq_right (by rw [h]; norm_num)]
    simp only [List.filter_cons, List.filter_nil, chv_pick h0, ev_neg _ h0, h]; norm_num [pick]
  · rw [ite_eq_left h]
    simp only [List.filter_cons, List.filter_nil, chv_pick h0, ev_neg _ h0, h]; norm_num [pick]

theorem cnt_query {σ : Vals} {n : ℕ} {reset : Form} (h0 : σ n 0 = 1) (hr : Bool01 (σ n) reset) :
    rowsOn σ n [pick 0 (neg reset), pick 1 (neg reset)] = if ev (σ n) reset = 1 then [] else [0, 1] := by
  unfold rowsOn
  rcases hr with h | h
  · rw [ite_eq_right (by rw [h]; norm_num)]
    simp only [List.filter_cons, List.filter_nil, chv_pick h0, ev_neg _ h0, h]; norm_num [pick]
  · rw [ite_eq_left h]
    simp only [List.filter_cons, List.filter_nil, chv_pick h0, ev_neg _ h0, h]; norm_num [pick]

theorem cnt_new {σ : Vals} {n : ℕ} {reset : Form} (h0 : σ n 0 = 1) (hr : Bool01 (σ n) reset) (c : ℕ) :
    newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c =
      if c < 2 then 16777216 * (1 - ev (σ n) reset) else if c = 2 then 128 * ev (σ n) reset else 0 := by
  have := newRow_ref (σ := σ) (n := n) (m := 1) (neg reset) (fun i => bitCh (2 + i) reset) (fun _ _ => rfl) c
  rw [show refCh (neg reset) ++ [bitCh 2 reset] = refCh (neg reset) ++ tab 1 (fun i => bitCh (2 + i) reset) from rfl, this]
  have hn : 0 ≤ ev (σ n) reset ∧ ev (σ n) reset ≤ 1 := by rcases hr with h | h <;> rw [h] <;> norm_num
  by_cases h2 : c < 2
  · rw [ite_eq_left h2, ite_eq_left h2, ev_smul, ev_neg _ h0, max_eq_left (by push_cast; nlinarith [hn.2])]; push_cast; ring
  · rw [ite_eq_right h2, ite_eq_right h2]
    by_cases h3 : c = 2
    · rw [ite_eq_left (by omega), ite_eq_left h3]; unfold bitCh; rw [chv_now, ev_smul, max_eq_left (by push_cast; linarith [hn.1])]; push_cast; ring
    · rw [ite_eq_right (by omega), ite_eq_right h3]

/-- the number of steps after one more position -/
noncomputable def cntNext (σ : Val) (reset stp : Form) (k : ℕ) : ℕ := if ev σ reset = 1 then 0 else if ev σ stp = 1 then k + 1 else k

/-- one position of a counter -/
theorem cnt_step {σ : Vals} {n : ℕ} {reset stp : Form} {dest k : ℕ} {S : St} (h0 : σ n 0 = 1) (hS : CntRow S k)
    (hr : Bool01 (σ n) reset) (hs : ev (σ n) reset = 0 → Bool01 (σ n) stp) :
    CntRow (stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S) (cntNext (σ n) reset stp k) ∧
      (ev (σ n) reset = 0 → ∀ c, stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S 1 c = if c < 2 then 16777216 else 0) := by
  have ha : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  have hd : ev (σ n) (cntVH reset stp dest).a = 110 * ev (σ n) stp + 238 * ev (σ n) reset := by
    show ev (σ n) (smul 110 stp ++ smul 238 reset) = _; rw [ev_append, ev_smul, ev_smul]; push_cast; ring
  constructor
  · intro c
    unfold stepSt cntNext
    rw [cnt_keys h0 hr, hd]
    rcases hr with h | h
    · rw [ite_eq_right (c := ev (σ n) reset = 1) (by rw [h]; norm_num), ite_eq_right (c := ev (σ n) reset = 1) (by rw [h]; norm_num),
        ite_eq_right (by simp), hS c, h]
      rcases hs h with s | s
      · rw [ite_eq_right (c := ev (σ n) stp = 1) (by rw [s]; norm_num), s]; norm_num [fade]
      · rw [ite_eq_left s, s]
        by_cases hc : c = 2
        · rw [ite_eq_left hc, ite_eq_left hc]; norm_num [fade, pow_succ]; ring
        · rw [ite_eq_right hc, ite_eq_right hc]; ring
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left ⟨by simp, ha⟩]
      show newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c = _
      rw [cnt_new h0 (Or.inr h), h]
      by_cases h2 : c < 2
      · rw [ite_eq_left h2, ite_eq_right (by omega)]; norm_num
      · rw [ite_eq_right h2]
        by_cases h3 : c = 2
        · rw [ite_eq_left h3, ite_eq_left h3]; norm_num
        · rw [ite_eq_right h3, ite_eq_right h3]
  · intro h c
    unfold stepSt
    rw [cnt_keys h0 hr, ite_eq_right (c := ev (σ n) reset = 1) (by rw [h]; norm_num), ite_eq_left ⟨by simp, ha⟩]
    show newRow σ n (refCh (neg reset) ++ [bitCh 2 reset]) c = _
    rw [cnt_new h0 hr, h]
    by_cases h2 : c < 2
    · rw [ite_eq_left h2, ite_eq_left h2]; norm_num
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : c = 2
      · rw [ite_eq_left h3]; norm_num
      · rw [ite_eq_right h3]

/-- a reset starts the counting row, whatever stood there -/
theorem cnt_reset {σ : Vals} {n : ℕ} {reset stp : Form} {dest : ℕ} (S : St) (h0 : σ n 0 = 1) (hr : ev (σ n) reset = 1) :
    CntRow (stepSt σ n [pick 0 reset, pick 1 (neg reset)] (cntVH reset stp dest) S) 0 := by
  have h := (cnt_step (S := fun _ c => if c = 2 then 128 * (1 / 2) ^ 0 else 0) (stp := stp) (dest := dest) (k := 0) h0 (fun _ => rfl) (Or.inr hr)
    (fun h => by rw [hr] at h; norm_num at h)).1
  have e : cntNext (σ n) reset stp 0 = 0 := by unfold cntNext; rw [ite_eq_left hr]
  rw [e] at h
  intro c
  rw [← h c]
  have ha : (0 : ℚ) < ev (σ n) (cntVH reset stp dest).b := by show 0 < ev (σ n) always; unfold always; rw [ev_cst _ h0]; norm_num
  unfold stepSt
  rw [cnt_keys h0 (Or.inr hr), ite_eq_left hr, ite_eq_left ⟨by simp, ha⟩, ite_eq_left ⟨by simp, ha⟩]

/-- the read of a counter: 0 at a reset, else `1 / 2 ^ k` -/
theorem cnt_read {σ : Vals} {n : ℕ} {reset stp : Form} {dest k : ℕ} {S : St} (h0 : σ n 0 = 1) (hS : CntRow S k)
    (h1 : ev (σ n) reset = 0 → ∀ c, S 1 c = if c < 2 then 16777216 else 0) (hr : Bool01 (σ n) reset) :
    vhOut σ n [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) S dest = if ev (σ n) reset = 1 then 0 else (1 / 2) ^ k := by
  have := vhOut_tab σ n 1 [pick 0 (neg reset), pick 1 (neg reset)] (cntVH reset stp dest) S (fun _ => cst 128) (fun _ => dest) rfl rfl dest
  rw [this, cnt_query h0 hr]
  simp only [Finset.sum_range_one, ite_true, ev_cst _ h0]
  rcases hr with h | h
  · rw [ite_eq_right (c := ev (σ n) reset = 1) (by rw [h]; norm_num), ite_eq_right (c := ev (σ n) reset = 1) (by rw [h]; norm_num),
      readCol_two S 0 1 2 16777216 (by norm_num) (by rw [hS 0, h1 h 0]; norm_num), hS 2, h1 h 2]
    norm_num; ring
  · rw [ite_eq_left h, ite_eq_left h, readCol_nil]; norm_num

/-! ### read-only tables -/

/-- the value heads of a read-only table -/
def tblVH (sel : ℕ → ℕ → ℕ → List Form) (dest : ℕ → ℕ) (x : ℕ) : VH :=
  ⟨[], [], always, tab 64 fun c => (2 + c, smul 128 (andPre (sel (c / 32) (c % 32 / 4) x))), tab 64 fun c => (2 + c, dest (c % 4), 128)⟩

/-- a table without keys never changes -/
theorem tbl_step (σ : Vals) (n : ℕ) (sel : ℕ → ℕ → ℕ → List Form) (dest : ℕ → ℕ) (x : ℕ) (S : St) : stepSt σ n [] (tblVH sel dest x) S = S := by
  funext r c
  unfold stepSt rowsOn
  simp only [List.filter_nil, List.map_nil, List.not_mem_nil, false_and, ite_false]
  show fade (ev (σ n) []) * S r c = _
  rw [ev_nil, fade_zero, one_mul]

/-- What a read-only table adds to its output `dest b`: byte `b` of the chosen word, divided by 256, or nothing if the word lies in another head.
`hit`: the head is chosen; `p`, `hf`, `k`, `x0`: pair of rows, half, word in the half, value head. -/
theorem tbl_read {σ : Vals} {n : ℕ} {rw : ℕ → List Form} {sel : ℕ → ℕ → ℕ → List Form} {dest : ℕ → ℕ} {S : ℕ → St} {words : ℕ → Word}
    {base : ℕ → ℕ} {hit : Prop} [Decidable hit] {p hf k x0 : ℕ} (h0 : σ n 0 = 1) (hp : p < 64) (hhf : hf < 2) (hk : k < 8) (hx : x0 < 2)
    (hrw : ∀ i, i < 64 → (∀ f ∈ rw i, Lit (ev (σ n) f)) ∧ (All (σ n) (rw i) ↔ hit ∧ i = p))
    (hsel : ∀ a b x, a < 2 → b < 8 → x < 2 → (∀ f ∈ sel a b x, Lit (ev (σ n) f)) ∧ (All (σ n) (sel a b x) ↔ a = hf ∧ b = k ∧ x = x0))
    (hS : ∀ x, x < 2 → ∀ r, r < 128 → ∀ c, S x r c = tableRow words (base x) r c)
    (b : ℕ) (hb : b < 4) (hd : ∀ j, j < 4 → dest j = dest b → j = b) :
    hdOut σ n (tableHead rw sel dest) S (dest b) =
      if hit then (M.byte (words (base x0 + 16 * p + 8 * hf + k)) b : ℚ) / 256 else 0 := by
  -- the chosen rows
  have rows : rowsOn σ n (tab 128 fun r => pick r (andPre (rw (r % 64)))) = if hit then [p, p + 64] else [] := by
    rw [rowsOn_tab (fun r => pick r (andPre (rw (r % 64)))) id (fun r => ev (σ n) (andPre (rw (r % 64)))) (fun _ _ => rfl)
      (fun r _ => chv_pick h0 _ _) (fun r _ => (ev_andPre h0 _ (hrw (r % 64) (Nat.mod_lt _ (by norm_num))).1).1)]
    rw [List.map_id]
    have e : ∀ r, r < 128 → (decide (ev (σ n) (andPre (rw (r % 64))) = 1) = true ↔ hit ∧ (r = p ∨ r = p + 64)) := by
      intro r hr
      have hm : r % 64 < 64 := Nat.mod_lt _ (by norm_num)
      rw [decide_eq_true_iff, (ev_andPre h0 _ (hrw (r % 64) hm).1).2, (hrw (r % 64) hm).2]
      constructor
      · rintro ⟨a, c⟩; exact ⟨a, by omega⟩
      · rintro ⟨a, c⟩; exact ⟨a, by omega⟩
    by_cases hh : hit
    · rw [ite_eq_left hh]
      have : List.range 128 = List.range 64 ++ (List.range 64).map (64 + ·) := by
        rw [show 128 = 64 + 64 from rfl, List.range_add]
      have f1 := filter_range_one 64 p hp (fun r => decide (ev (σ n) (andPre (rw (r % 64))) = 1)) (by
        intro i hi; rw [e i (by omega)]
        exact ⟨fun h => by omega, fun h => ⟨hh, Or.inl h⟩⟩)
      have f2 := filter_range_one 64 p hp ((fun r => decide (ev (σ n) (andPre (rw (r % 64))) = 1)) ∘ (64 + ·)) (by
        intro i hi; simp only [Function.comp]; rw [e (64 + i) (by omega)]
        exact ⟨fun h => by omega, fun h => ⟨hh, Or.inr (by omega)⟩⟩)
      rw [this, List.filter_append, f1, List.filter_map, f2]
      simp [Nat.add_comm]
    · rw [ite_eq_right hh]
      exact filter_range_none 128 _ fun i hi => by
        cases hb' : decide (ev (σ n) (andPre (rw (i % 64))) = 1)
        · rfl
        · exact absurd ((e i hi).mp hb').1 hh
  -- one value head
  have one : ∀ x, x < 2 → vhOut σ n (tab 128 fun r => pick r (andPre (rw (r % 64)))) (tblVH sel dest x) (S x) (dest b) =
      if hit ∧ x = x0 then (M.byte (words (base x0 + 16 * p + 8 * hf + k)) b : ℚ) / 256 else 0 := by
    intro x hx'
    rw [vhOut_tab σ n 64 _ _ (S x) (fun c => smul 128 (andPre (sel (c / 32) (c % 32 / 4) x))) (fun c => dest (c % 4)) rfl rfl, rows]
    by_cases hh : hit
    · rw [ite_eq_left hh]
      by_cases hxx : x = x0
      · rw [ite_eq_left ⟨hh, hxx⟩]
        subst hxx
        rw [Finset.sum_eq_single (32 * hf + 4 * k + b)]
        · rw [ite_eq_left (by rw [show (32 * hf + 4 * k + b) % 4 = b by omega])]
          have hs := hsel ((32 * hf + 4 * k + b) / 32) ((32 * hf + 4 * k + b) % 32 / 4) x (by omega) (by omega) hx'
          have hv := ev_andPre h0 _ hs.1
          rw [ev_smul, show ((128 : ℤ) : ℚ) = 128 by norm_num, max_mul128 hv.1, B_true (hv.2.mpr (hs.2.mpr ⟨by omega, by omega, rfl⟩))]
          rw [readCol_two (S x) p (p + 64) _ 33554432 (by norm_num) (by
            rw [hS x hx' p (by omega), hS x hx' (p + 64) (by omega)]; norm_num [tableRow, rowOf])]
          rw [hS x hx' p (by omega), hS x hx' (p + 64) (by omega)]
          unfold tableRow rowOf
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have hc : 2 + (32 * hf + 4 * k + b) - 2 = 32 * hf + 4 * k + b := by omega
          rw [hc]
          have e1 : p / 64 = 0 := by omega
          have e2 : (p + 64) / 64 = 1 := by omega
          have e3 : p % 64 = p := by omega
          have e4 : (p + 64) % 64 = p := by omega
          have e5 : (32 * hf + 4 * k + b) / 32 = hf := by omega
          have e6 : (32 * hf + 4 * k + b) % 32 / 4 = k := by omega
          have e7 : (32 * hf + 4 * k + b) % 4 = b := by omega
          rw [e1, e2, e3, e4]
          beta_reduce
          rw [e5, e6, e7]
          have hl : 32 * hf + 4 * k + b < 64 := by omega
          rcases (by omega : hf = 0 ∨ hf = 1) with h | h
          · rw [ite_eq_left ⟨hl, h⟩, ite_eq_right (by omega)]; ring
          · rw [ite_eq_right (by omega), ite_eq_left ⟨hl, h⟩]; ring
        · intro c hc hne
          have hcl := Finset.mem_range.mp hc
          by_cases hdb : dest (c % 4) = dest b
          · rw [ite_eq_left hdb]
            have hcb := hd (c % 4) (Nat.mod_lt _ (by norm_num)) hdb
            have hs := hsel (c / 32) (c % 32 / 4) x (by omega) (by omega) hx'
            have hv := ev_andPre h0 _ hs.1
            rw [ev_smul, show ((128 : ℤ) : ℚ) = 128 by norm_num, max_mul128 hv.1, B_false (fun h => by
              obtain ⟨h1, h2, _⟩ := hs.2.mp (hv.2.mp h); apply hne; omega)]
            ring
          · rw [ite_eq_right hdb]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [ite_eq_right (fun h => hxx h.2)]
        apply Finset.sum_eq_zero
        intro c hc
        have hcl := Finset.mem_range.mp hc
        have hs := hsel (c / 32) (c % 32 / 4) x (by omega) (by omega) hx'
        have hv := ev_andPre h0 _ hs.1
        rw [ev_smul, show ((128 : ℤ) : ℚ) = 128 by norm_num, max_mul128 hv.1, B_false (fun h => hxx (hs.2.mp (hv.2.mp h)).2.2)]
        simp
    · rw [ite_eq_right hh, ite_eq_right (fun h => hh h.1)]
      apply Finset.sum_eq_zero
      intro c _
      rw [readCol_nil]; simp
  have hh2 : tableHead rw sel dest = ⟨tab 128 fun r => pick r (andPre (rw (r % 64))), [], [tblVH sel dest 0, tblVH sel dest 1]⟩ := rfl
  rw [hh2, hdOut_two, one 0 (by omega), one 1 (by omega)]
  by_cases hh : hit
  · rw [ite_eq_left hh]
    rcases (by omega : x0 = 0 ∨ x0 = 1) with h | h
    · subst h; simp [hh]
    · subst h; simp [hh]
  · simp [hh]

end Chip
