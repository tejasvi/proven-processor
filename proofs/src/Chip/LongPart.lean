/-
Chip.LongPart: the third attention part, which counts the caught tokens, when the row of this count is empty in the exact run and holds a small number in the machine's.  The stream behind it is the exact one but for column 720, and part 4
does not see the difference.  At the token that opens the next call the old number is cleared, and the machine's state is the exact one again.
-/
import Chip.LongSwap
import Chip.ChatCrisp

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### the one head of part 3 -/

theorem hd3_len : (hd 3).length = 1 := by decide +kernel
/-- this head has one output row: what is read at place 2, times 128, goes to column 720 -/
def out3B (h : List RRow) : Bool := (match kind 10 h with
  | [r] => Nat.beq r.i 2 && (match r.es with | [(s, b)] => Nat.beq s 720 && (ival b == 128 * 2 ^ 133) | _ => false)
  | _ => false) && (kind 11 h).isEmpty
theorem hd3_out : (hd 3).all out3B = true := by decide +kernel
theorem out3B_sound {h : List RRow} (e : out3B h = true) : ∃ r b, kind 10 h = [r] ∧ r.i = 2 ∧ r.es = [(720, b)] ∧ val16 b = 128 ∧ kind 11 h = [] := by
  unfold out3B at e
  rw [Bool.and_eq_true] at e
  obtain ⟨e, e2⟩ := e
  split at e
  · rename_i r hr
    rw [Bool.and_eq_true] at e
    obtain ⟨e1, e⟩ := e
    split at e
    · rename_i s b hb
      simp only [Bool.and_eq_true, beq_iff_eq] at e
      have hs := Nat.eq_of_beq_eq_true e.1
      exact ⟨r, b, hr, Nat.eq_of_beq_eq_true e1, by rw [hb, hs], by have := val16_int (t := 128) e.2; simpa using this, List.isEmpty_iff.mp e2⟩
    · simp at e
  · simp at e
/-- column 720 is empty before this part and holds the counter of caught text behind it; column 218 holds the mark of the token that opens a call -/
theorem own720 : T0.own 3 720 = 4095 ∧ T0.own 4 720 = 440 ∧ T0.own 4 218 = 156 := by decide +kernel

theorem live3 {j w : ℕ} (h : Live 3 j w) : j = 0 ∧ w = 0 := by
  obtain ⟨hw, h, hj, hne⟩ := h
  have a : j < (hd 3).length := (List.getElem?_eq_some_iff.mp hj).1
  rw [hd3_len] at a
  obtain rfl : j = 0 := by omega
  refine ⟨rfl, ?_⟩
  by_contra hw'
  obtain rfl : w = 1 := by omega
  obtain ⟨r, b, _, _, _, _, k11⟩ := out3B_sound (List.all_eq_true.mp hd3_out h (List.mem_of_getElem? hj))
  exact hne k11

/-! ### the relations -/

/-- The relation between the exact state `S` and the machine's state `T`, behind a position: `Kept`; or, in the counter of caught text, nothing in the exact state and a small number in the machine's. -/
def KeptL (l j w : ℕ) (S T : St) : Prop := Kept l j w S T ∨ (l = 3 ∧ j = 0 ∧ w = 0) ∧ KeptB (1025 / 2 ^ 84) S T
/-- … and before a position: there the small number may be twice as large, if the token at this position is caught -/
def KeptP (σ : Val) (l j w : ℕ) (S T : St) : Prop :=
  Kept l j w S T ∨ (l = 3 ∧ j = 0 ∧ w = 0) ∧ ∃ β : ℚ, KeptB β S T ∧ (β ≤ 1025 / 2 ^ 84 ∨ β ≤ 2049 / 2 ^ 84 ∧ ev σ (dim capwId) = 1)

theorem KeptL.before {l j w : ℕ} {S T : St} (h : KeptL l j w S T) (σ : Val) : KeptP σ l j w S T := h.imp id fun ⟨e, h⟩ => ⟨e, _, h, Or.inl le_rfl⟩

/-- **The state behind 80 halvings, with its row emptied**: the machine's number is small. -/
theorem KeptC.emptied {S S' T : St} (h : KeptC S T) (row : CntRow S 80) (e0 : ∀ c, S' 0 c = 0) (e1 : ∀ c, S' 1 c = S 1 c) : KeptB (2049 / 2 ^ 84) S' T := by
  have s := row 2
  rw [ite_eq_left rfl] at s
  rcases h.row0 with ⟨z, _⟩ | ⟨m, hm, hS, h0, h2⟩
  · rw [z 2] at s; norm_num at s
  refine ⟨e0, h0, ?_, by simp only [e1]; exact h.row1⟩
  have m1 : (m : ℚ) ≤ 80 := by exact_mod_cast hm
  have sp : 0 ≤ S 0 2 := by rw [s]; positivity
  have e : (m : ℚ) / 2 ^ 19 * S 0 2 ≤ 80 / 2 ^ 19 * S 0 2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right m1 (by norm_num)) sp
  obtain ⟨a, b⟩ := abs_le.mp h2
  rw [s] at a b e
  norm_num at a b e ⊢; constructor <;> linarith

/-- What holds at a position: the rounded stream is the exact one before and behind every part, but perhaps for the count of caught tokens, column 720 before part 4; the rows are exact, and the states are related. -/
structure GoodL (x' : ℕ → ℕ → Col) (c : Cache) (F : States) (x : ℕ → ℕ → Col) (S : States) (n : ℕ) : Prop where
  stream : ∀ l, 1 ≤ l → l ≤ 23 → ∀ s, s < 1408 → ¬(l = 4 ∧ s = 720) → x' n l s = x n l s
  rows : ∀ l, l < 22 → l % 2 = 1 → RowsOk x c n l
  states : ∀ l, l < 22 → l % 2 = 1 → ∀ j w, KeptL l j w (S l j w n) (F l j w n)

section
variable (D : DataOk) {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
  (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {n : ℕ} (hn : 3 ≤ n) (G : HeadsAt (sigN x) S n 3)
  (Q : Ready (plainTau (sigN x n))) (tau : TauOk (sigN x n 155)) (C4 : Halves (sigN x n) isTCO (dim capwId) 440)
include D N hrow hbef hn G Q tau C4

/-- the head of part 3, its stored rows, and what they say about the decay number -/
theorem head3_ok {A : Arith} {x' : Col} {c : ℕ → ℕ → RRow → ℚ} {F F' : ℕ → ℕ → St} (hx : ∀ s, s < 1408 → x' s = x n 3 s)
    (hc : ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd 3)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c k j r = rdot (x (n - k) 3) r.es ∧ Short (c k j r)) {nx : Col} {f : ℕ → ℕ → ℕ → ℚ}
    (hnorm : StreamNorm A x' nx) (hheads : ∀ j h, (hd 3)[j]? = some h → HeadRun A nx (fun k => c k j) h (F j) (F' j) (f j)) :
    ∃ rs : List RRow, hd 3 = [rs] ∧ HeadOk A (fun m => x m 3) n nx (fun k => c k 0) rs ∧ HeadRun A nx (fun k => c k 0) rs (F 0) (F' 0) (f 0) ∧ kind 10 rs ≠ [] ∧ CrispR (fun m => x m 3) n rs 0 ∧
      onR (fun m => x m 3) n (kind 0 rs) = (if ev (sigN x n) isTCO = 1 then [] else [0, 1]) ∧ onR (fun m => x m 3) n (kind 1 rs) = (if ev (sigN x n) isTCO = 1 then [0] else [1]) ∧
      (∀ c, newR (fun m => x m 3) n (kind 2 rs) c = if c < 2 then 16777216 * (1 - ev (sigN x n) isTCO) else if c = 2 then 128 * ev (sigN x n) isTCO else 0) ∧
      formR (x n 3) (kind 6 rs) 0 = 110 * ev (sigN x n) (dim capwId) + 238 * ev (sigN x n) isTCO ∧ formR (x n 3) (kind 8 rs) 0 = 128 ∧ S 3 0 0 n = stepR (fun m => x m 3) n rs 0 (S 3 0 0 (n - 1)) := by
  obtain ⟨pA, _⟩ := parts_checked (l := 3) (by norm_num) (by norm_num)
  have h0 : sigN x n 0 = 1 := by rw [sigN_at N hrow hn]; simp [sig]
  have z : sigN x n 4095 = 0 := by rw [sigN_at N hrow hn]; simp [sig]
  have H3 : Holds (T0.own 3) (x n 3) (sigN x n) := by rw [sigN_at N hrow hn]; exact tok_holds D (net_early N hn) (hrow n hn) 3 (by norm_num) (by norm_num)
  have hX := fun s (hs : s < 1408) => columns_at D (by norm_num) (by norm_num) H3 z Q tau hs
  have hnx := stream_norm_of H3.cst (fun s hs hs' => (hX s hs').2.1 hs) hx hnorm
  have H : ∀ k, k < 4 → Agree (T0.own 3) ((fun m => x m 3) (n - k)) (sigN x (n - k)) := fun k _ => net_agree D N hrow hbef (n - k) 3 (by omega) (by omega)
  obtain ⟨rs, hrs⟩ : ∃ rs, hd 3 = [rs] := List.length_eq_one_iff.mp hd3_len
  have hj : (hd 3)[0]? = some rs := by rw [hrs]; rfl
  obtain ⟨r, b, k10, _⟩ := out3B_sound (List.all_eq_true.mp hd3_out rs (by rw [hrs]; simp))
  have hne : kind 10 rs ≠ [] := by rw [k10]; simp
  obtain ⟨g, hg, hr⟩ := forall₂_at (D.heads 3 (by norm_num) (by norm_num)) hj
  obtain rfl : g = counterHead isTCO (dim capwId) 440 := (Option.some.inj hg).symm
  have hs := heads_small D (l := 3) (by norm_num) (by norm_num) _ (get_mem hg)
  have gv : (counterHead isTCO (dim capwId) 440).vh[0]? = some (cntVH isTCO (dim capwId) 440) := rfl
  obtain ⟨cR, cW⟩ := G.crisp _ (get_mem hg)
  have ok : HeadOk A (fun m => x m 3) n nx (fun k => c k 0) rs := headOk_of pA (get_mem hj) hnx (fun s hs => (hX s hs).2.2) (hheads 0 rs hj).now (fun k k1 k4 t ht r hr' => hc k k1 k4 0 rs hj t ht r hr')
    (named_decay (y := fun m => x m 3) H hs hr cW) (named_taps (y := fun m => x m 3) H hs hr G.pieces (tapsN_all 3 _ (get_mem hg)))
  have C := named_crisp (y := fun m => x m 3) H hs hr cR cW gv (by norm_num)
  obtain ⟨e2, e6, e8⟩ := named_vh (y := fun m => x m 3) H hs hr gv (by norm_num)
  obtain ⟨o0, o1⟩ := named_rows (y := fun m => x m 3) H hs hr
  refine ⟨rs, hrs, ok, hheads 0 rs hj, hne, C, by rw [o0]; exact cnt_query h0 C4.reset01, by rw [o1]; exact cnt_keys h0 C4.reset01, fun c => by rw [e2 c]; exact cnt_new h0 C4.reset01 c, ?_, ?_,
    (N.at' n hn).state 3 0 rs hj 0 (by norm_num) hne⟩
  · refine e6.trans ?_
    show ev (sigN x n) (smul 110 (dim capwId) ++ smul 238 isTCO) = _
    rw [ev_append, ev_smul, ev_smul]; push_cast; ring
  · refine e8.trans ?_
    show ev (sigN x n) always = 128
    unfold always; rw [ev_cst _ h0]; norm_num

/-- **The third attention part with a small count.**  The exact stream holds 0 in the column of the counter and the machine's stream a small number; every other column is exact. -/
theorem att3_small (t0 : ev (sigN x n) isTCO = 0)
    (V : sigN x n 440 = vhOut (sigN x) n [pick 0 (neg isTCO), pick 1 (neg isTCO)] (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) 440) {A : Arith} {x' y' : Col} {c : ℕ → ℕ → RRow → ℚ} {F F' : ℕ → ℕ → St} (hx : ∀ s, s < 1408 → x' s = x n 3 s)
    (hc : ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd 3)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c k j r = rdot (x (n - k) 3) r.es ∧ Short (c k j r)) {β : ℚ}
    (hK : KeptB β (S 3 0 0 (n - 1)) (F 0 0)) (hβ : β ≤ 1025 / 2 ^ 84 ∨ β ≤ 2049 / 2 ^ 84 ∧ ev (sigN x n) (dim capwId) = 1) (R : AttRun A (hd 3) x' y' c F F') :
    (∀ s, s < 1408 → s ≠ 720 → y' s = x n 4 s) ∧ (x n 4 720 = 0 ∧ -(1 / 2 ^ 109) ≤ y' 720 ∧ y' 720 ≤ 1 / 2 ^ 81) ∧
      (∀ j h, (hd 3)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c 0 j r = rdot (x n 3) r.es ∧ Short (c 0 j r)) ∧ KeptB (1025 / 2 ^ 84) (S 3 0 0 n) (F' 0 0) := by
  obtain ⟨nx, f, d, hnorm, hheads, hrows, hy⟩ := R
  obtain ⟨rs, hrs, ok, run, hne, C, e0, e1, e2, e6, e8, st⟩ := head3_ok D N hrow hbef hn G Q tau C4 hx hc hnorm hheads
  have n1 : ¬ev (sigN x n) isTCO = 1 := by rw [t0]; norm_num
  have z : sigN x n 4095 = 0 := by rw [sigN_at N hrow hn]; simp [sig]
  have Hl : ∀ k, 1 ≤ k → k ≤ 22 → Holds (T0.own k) (x n k) (sigN x n) := fun k k1 k2 => by rw [sigN_at N hrow hn]; exact tok_holds D (net_early N hn) (hrow n hn) k k1 k2
  have H3 := Hl 3 (by norm_num) (by norm_num)
  have hX := fun s (hs : s < 1408) => columns_at D (by norm_num) (by norm_num) H3 z Q tau hs
  obtain ⟨r, b, k10, ri, re, vb, k11⟩ := out3B_sound (List.all_eq_true.mp hd3_out rs (by rw [hrs]; simp))
  rw [t0, mul_zero, add_zero] at e6
  have a6 : formR (x n 3) (kind 6 rs) 0 = 0 ∨ formR (x n 3) (kind 6 rs) 0 = 110 := by rcases C4.step01 t0 with h | h <;> rw [e6, h] <;> norm_num
  obtain ⟨K1, K2, K3, K4⟩ := head_tiny ok run hne C (by rw [e0]; exact ite_eq_right n1) (by rw [e1]; exact ite_eq_right n1) (fun c => by rw [e2 c, t0]; norm_num) a6 e8 hK
    (hβ.imp id fun ⟨h, h'⟩ => ⟨h, by rw [e6, h']; norm_num⟩)
  rw [← st] at K1 K2
  have v440 : sigN x n 440 = 0 := by
    have h0 : sigN x n 0 = 1 := by rw [sigN_at N hrow hn]; simp [sig]
    rw [V, vhOut_tab (sigN x) n 1 _ (cntVH isTCO (dim capwId) 440) (S 3 0 0 n) (fun _ => cst 128) (fun _ => 440) rfl rfl 440, cnt_query h0 (Or.inl t0), ite_eq_right n1]
    simp only [Finset.sum_range_one, ite_true, ev_cst _ h0]
    rw [readCol_two (S 3 0 0 n) 0 1 2 16777216 (by norm_num) (by rw [K1.empty, K2]; norm_num), K1.empty, K2]; norm_num
  -- the output rows
  have tm : ∀ s, outTerms f s (hd 3) = [if 720 = s then 128 * f 0 0 2 else 0] := by
    intro s; rw [hrs]; unfold outTerms
    simp [numbered, k10, k11, re, vb, ri]
  have x3 : x n 3 720 = 0 := by rw [H3.col 720 (by norm_num), own720.1, z]
  have keep : ∀ s, s ≠ 720 → x n 4 s = x n 3 s := by
    intro s hne'
    refine (net_early N hn).att 3 (by norm_num) (by norm_num) s ?_
    rintro ⟨h, hh, w, hw, q, hq, e, he, hes⟩
    rw [hrs] at hh
    obtain rfl := List.mem_singleton.mp hh
    rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
    · rw [show 10 + 0 = 10 from rfl, k10] at hq
      obtain rfl := List.mem_singleton.mp hq
      rw [re] at he
      rw [List.mem_singleton.mp he] at hes
      exact hne' hes.symm
    · rw [show 10 + 1 = 11 from rfl, k11] at hq; simp at hq
  have x4 : x n 4 720 = 0 := by rw [(Hl 4 (by norm_num) (by norm_num)).col 720 (by norm_num), own720.2.1, v440]
  refine ⟨fun s hs' hne' => ?_, ⟨x4, ?_⟩, fun j h hj t ht r hr => ?_, K1⟩
  · have r1 := hrows s hs'
    rw [tm, ite_eq_right (Ne.symm hne')] at r1
    have r2 := hy s hs'
    rw [r1.one short_zero, hx s hs'] at r2
    have sh := (hX s hs').1
    rw [r2.pair sh short_zero (by rwa [add_zero]), add_zero, keep s hne']
  · have r1 := hrows 720 (by norm_num)
    rw [tm, ite_eq_left rfl] at r1
    obtain ⟨b1, b2⟩ := r1.small (by unfold nz; exact (List.length_filter_le _ _).trans (by simp)) (by simp) (a := 110) (b := 81) (by norm_num) (by norm_num)
      (by rw [List.sum_singleton]; have := mul_le_mul_of_nonneg_left K3 (show (0 : ℚ) ≤ 128 by norm_num); exact le_trans (by norm_num) this)
      (by rw [List.sum_singleton]; have := mul_le_mul_of_nonneg_left K4 (show (0 : ℚ) ≤ 128 by norm_num); exact this.trans (by norm_num))
    have r2 := hy 720 (by norm_num)
    rw [hx 720 (by norm_num), x3] at r2
    refine r2.small ?_ (by simp) (a := 109) (b := 81) (by norm_num) (by norm_num) (by simpa using b1) (by simpa using b2)
    unfold nz
    rw [List.filter_cons_of_neg (by simp)]
    exact (List.length_filter_le _ _).trans (by simp)
  · have j0 : j < 1 := by have := (List.getElem?_eq_some_iff.mp hj).1; rwa [hd3_len] at this
    obtain rfl : j = 0 := by omega
    rw [hrs] at hj
    obtain rfl : rs = h := Option.some.inj hj
    exact ok.kept 0 (by norm_num) t ht r hr

/-- **The token that opens the next call.**  Everything old is cleared there; so the machine's state may be replaced by one without the small number. -/
theorem att3_open (t1 : ev (sigN x n) isTCO = 1) {A : Arith} {x' y' : Col} {c : ℕ → ℕ → RRow → ℚ} {F F' : ℕ → ℕ → St} (hx : ∀ s, s < 1408 → x' s = x n 3 s)
    (hc : ∀ k, 1 ≤ k → k < 4 → ∀ j h, (hd 3)[j]? = some h → ∀ t, t < 4 → ∀ r ∈ kind t h, c k j r = rdot (x (n - k) 3) r.es ∧ Short (c k j r)) {β : ℚ} (hK : KeptB β (S 3 0 0 (n - 1)) (F 0 0)) (hβ : β ≤ 1)
    (R : AttRun A (hd 3) x' y' c F F') : ∃ F0 : ℕ → ℕ → St, AttRun A (hd 3) x' y' c F0 F' ∧ ∀ j w, Kept 3 j w (S 3 j w (n - 1)) (F0 j w) := by
  obtain ⟨nx', f', d', hnorm', hheads', hrows', hy'⟩ := R
  obtain ⟨rs, hrs, ok, _, hne, _, _, _, _, e6, _, _⟩ := head3_ok D N hrow hbef hn G Q tau C4 hx hc hnorm' hheads'
  rw [t1, C4.apart0 t1] at e6
  have hj : (hd 3)[0]? = some rs := by rw [hrs]; rfl
  obtain ⟨r, b, _, _, _, _, k11⟩ := out3B_sound (List.all_eq_true.mp hd3_out rs (by rw [hrs]; simp))
  refine ⟨fun j w => if j = 0 ∧ w = 0 then fun r c => if r = 0 ∧ c = 2 then 0 else F 0 0 r c else F j w, ⟨nx', f', d', hnorm', fun j h hj' => ?_, hrows', hy'⟩, fun j w hl => ?_⟩
  · have j0 : j < 1 := by have := (List.getElem?_eq_some_iff.mp hj').1; rwa [hd3_len] at this
    obtain rfl : j = 0 := by omega
    rw [hrs] at hj'
    obtain rfl : rs = h := Option.some.inj hj'
    obtain ⟨now, Q', Ky, hQ, hK', run⟩ := hheads' 0 rs hj
    refine ⟨now, Q', Ky, hQ, hK', fun w hw hne' => ?_⟩
    have w0 : w = 0 := by
      rcases (by omega : w = 0 ∨ w = 1) with h | rfl
      · exact h
      · exact absurd k11 hne'
    subst w0
    obtain ⟨V, zz, o, y, a, b, hV, hz, ha, hb, st, rest⟩ := run 0 hw hne'
    have ea : a = 238 := by
      rw [at_lin (fun r hr v hv => ok.lin 6 (by omega) r hr v hv) ha, e6]; norm_num
    refine ⟨V, zz, o, y, a, b, hV, hz, ha, hb, ?_, rest⟩
    have := st.cleared ea (r0 := 0) (c0 := 2) hK.tiny.1 (hK.tiny.2.trans hβ)
    simpa using this
  · obtain ⟨rfl, rfl⟩ := live3 hl
    rw [ite_eq_left (show cntHead 3 0 = true from rfl)]
    simp only [and_self, ite_true]
    refine ⟨Or.inl ⟨hK.empty, fun c hc => ?_⟩, hK.row1.1, fun c hc => ?_⟩
    · by_cases h : c = 2
      · simp [h]
      · rw [ite_eq_right (by simp [h])]; exact hK.rest c hc h
    · rw [ite_eq_right (by simp)]; exact hK.row1.2 c hc

end

end Chip
