/-
Chip.FloatChan: the channels of query, key and value.  Each is the stored number of its row at one position, or the difference of two such numbers that are 0 or 128; so the convolution is exact, and
behind the activation stands the exact channel, 0 instead of a negative one.
-/
import Chip.FloatRows

open scoped BigOperators

namespace Chip

/-! ### sums that are exact -/

/-- terms that are all 0 or the same short number -/
theorem exact_same {ts : List ℚ} {q : ℚ} (hq : Short q) (h : ∀ t ∈ ts, t = 0 ∨ t = q) (hl : ts.length ≤ 65536) : Exact24 ts := by
  obtain ⟨z, e, hz, e1, e2, rfl⟩ := hq
  refine exact24_of e (fun t ht => ?_) ?_ (by omega) (by omega)
  · rcases h t ht with h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨z, h⟩
  · have p : (0 : ℚ) < 2 ^ e := by positivity
    have each : ∀ u ∈ ts.map abs, u ≤ 256 * (2 : ℚ) ^ e := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      rcases h t ht with h | h
      · rw [h, abs_zero]; positivity
      · rw [h, abs_mul, abs_of_pos p]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) p.le
    have := List.sum_le_length_nsmul _ _ each
    rw [List.length_map, nsmul_eq_mul] at this
    refine this.trans ?_
    have l1 : (ts.length : ℚ) ≤ 65536 := by exact_mod_cast hl
    have : (ts.length : ℚ) * (256 * 2 ^ e) ≤ 65536 * (256 * 2 ^ e) := mul_le_mul_of_nonneg_right l1 (by positivity)
    refine this.trans (le_of_eq ?_); norm_num; ring

/-- terms that are not negative and whole multiples of one power of two -/
theorem exact_pos {ts : List ℚ} {e : ℤ} (h : ∀ t ∈ ts, 0 ≤ t ∧ Multiple e t) (hs : ts.sum ≤ 2 ^ 24 * (2 : ℚ) ^ e) (e1 : -126 ≤ e) (e2 : e ≤ 102) : Exact24 ts := by
  refine exact24_of e (fun t ht => (h t ht).2) ?_ e1 e2
  have : ts.map abs = ts := by
    conv_rhs => rw [← List.map_id ts]
    exact List.map_congr_left fun t ht => abs_of_nonneg (h t ht).1
  rw [this]; exact hs

/-! ### one channel -/

/-- The weights of the convolution: one weight 1; or weights 1 and -1 on numbers that are 0 or 128. -/
def TapOk (x : ℕ → Col) (n : ℕ) (r : RRow) : Prop :=
  (∃ k0, k0 < 4 ∧ ∀ k, k < 4 → val16 (r.taps.getD k 0) = if k = k0 then 1 else 0) ∨
    ∀ k, k < 4 → val16 (r.taps.getD k 0) = 0 ∨ ((val16 (r.taps.getD k 0) = 1 ∨ val16 (r.taps.getD k 0) = -1) ∧ (rdot (x (n - k)) r.es = 0 ∨ rdot (x (n - k)) r.es = 128))

theorem chan_exact {A : Arith} {x : ℕ → Col} {n : ℕ} {c : ℕ → RRow → ℚ} {r : RRow} (hc : ∀ k, k < 4 → c k r = rdot (x (n - k)) r.es ∧ Short (c k r)) (ht : TapOk x n r) {v : ℚ}
    (h : Chan A c r v) : v = A.silu16 (chan x n r) := by
  obtain ⟨w, hw, rfl⟩ := h
  have e : [val16 (r.taps.getD 0 0) * c 0 r, val16 (r.taps.getD 1 0) * c 1 r, val16 (r.taps.getD 2 0) * c 2 r, val16 (r.taps.getD 3 0) * c 3 r].sum = chan x n r := by
    unfold chan
    rw [(hc 0 (by norm_num)).1, (hc 1 (by norm_num)).1, (hc 2 (by norm_num)).1, (hc 3 (by norm_num)).1, Nat.sub_zero]
    simp only [List.sum_cons, List.sum_nil]; ring
  congr 1
  rcases ht with ⟨k0, h0, ht⟩ | ht
  · -- one number
    have one : ∀ t ∈ [val16 (r.taps.getD 0 0) * c 0 r, val16 (r.taps.getD 1 0) * c 1 r, val16 (r.taps.getD 2 0) * c 2 r, val16 (r.taps.getD 3 0) * c 3 r], t = 0 ∨ t = c k0 r := by
      have each : ∀ k, k < 4 → val16 (r.taps.getD k 0) * c k r = 0 ∨ val16 (r.taps.getD k 0) * c k r = c k0 r := by
        intro k hk
        rw [ht k hk]
        by_cases h : k = k0
        · right; rw [ite_eq_left h, one_mul, h]
        · left; rw [ite_eq_right h, zero_mul]
      intro t hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [each 0 (by norm_num), each 1 (by norm_num), each 2 (by norm_num), each 3 (by norm_num)]
    have s : chan x n r = c k0 r := by
      rw [← e]
      simp only [List.sum_cons, List.sum_nil, ht 0 (by norm_num), ht 1 (by norm_num), ht 2 (by norm_num), ht 3 (by norm_num)]
      interval_cases k0 <;> norm_num
    have sh := (hc k0 h0).2
    rw [hw.short (exact_same sh one (by simp)) (by rw [e, s]; exact sh), e]
  · -- differences of numbers that are 0 or 128
    have each : ∀ k, k < 4 → ∃ z : ℤ, |z| ≤ 1 ∧ val16 (r.taps.getD k 0) * c k r = 128 * z := by
      intro k hk
      rw [(hc k hk).1]
      rcases ht k hk with h | ⟨h | h, h' | h'⟩ <;> rw [h]
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨0, by norm_num, by rw [h']; simp⟩
      · exact ⟨1, by norm_num, by rw [h']; norm_num⟩
      · exact ⟨0, by norm_num, by rw [h']; simp⟩
      · exact ⟨-1, by norm_num, by rw [h']; norm_num⟩
    obtain ⟨z0, a0, e0⟩ := each 0 (by norm_num)
    obtain ⟨z1, a1, e1⟩ := each 1 (by norm_num)
    obtain ⟨z2, a2, e2⟩ := each 2 (by norm_num)
    obtain ⟨z3, a3, e3⟩ := each 3 (by norm_num)
    rw [e0, e1, e2, e3] at hw e
    rw [abs_le] at a0 a1 a2 a3
    have sum : ([128 * (z0 : ℚ), 128 * z1, 128 * z2, 128 * z3] : List ℚ).sum = ((z0 + z1 + z2 + z3 : ℤ) : ℚ) * (2 : ℚ) ^ (7 : ℤ) := by
      simp only [List.sum_cons, List.sum_nil]; push_cast; norm_num; ring
    have b : ∀ z : ℤ, -1 ≤ z ∧ z ≤ 1 → |128 * (z : ℚ)| ≤ 128 := by
      intro z hz
      have h1 : (-1 : ℚ) ≤ z := by exact_mod_cast hz.1
      have h2 : (z : ℚ) ≤ 1 := by exact_mod_cast hz.2
      rw [abs_le]; constructor <;> linarith
    have ex : Exact24 ([128 * (z0 : ℚ), 128 * z1, 128 * z2, 128 * z3] : List ℚ) := by
      refine exact24_of 7 (fun t hm => ?_) ?_ (by norm_num) (by norm_num)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [⟨z0, by norm_num; ring⟩, ⟨z1, by norm_num; ring⟩, ⟨z2, by norm_num; ring⟩, ⟨z3, by norm_num; ring⟩]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have := b z0 a0; have := b z1 a1; have := b z2 a2; have := b z3 a3
        exact le_trans (b := (512 : ℚ)) (by linarith) (by norm_num)
    rw [hw.short ex ⟨z0 + z1 + z2 + z3, 7, by rw [abs_le]; constructor <;> omega, by norm_num, by norm_num, sum⟩, e]

/-! ### the channels of a matrix -/

/-- the exact channel at place `i`, before the activation; 0 where no row is stored -/
def chanR (x : ℕ → Col) (n : ℕ) (rs : List RRow) (i : ℕ) : ℚ :=
  match rs.find? fun r => Nat.beq r.i i with
  | none => 0
  | some r => chan x n r

theorem silu0 (A : Arith) : A.silu 0 = 0 := A.silu_zero 0 (Or.inr rfl)
theorem silu16_0 (A : Arith) : A.silu16 0 = 0 := A.silu16_zero 0 (Or.inr rfl)

theorem at_chan {A : Arith} {x : ℕ → Col} {n : ℕ} {c : ℕ → RRow → ℚ} {rs : List RRow} (hc : ∀ r ∈ rs, ∀ v, Chan A c r v → v = A.silu16 (chan x n r)) {i : ℕ} {v : ℚ}
    (h : AtRow rs i (Chan A c) v) : v = A.silu16 (chanR x n rs i) := by
  unfold AtRow at h
  unfold chanR
  cases hf : rs.find? fun r => Nat.beq r.i i with
  | none => rw [hf] at h; simp only at h ⊢; rw [h, silu16_0]
  | some r => rw [hf] at h; exact hc r (List.mem_of_find?_eq_some hf) v h

theorem at_lin {A : Arith} {x nx : Col} {rs : List RRow} (hr : ∀ r ∈ rs, ∀ v, Lin A nx r v → v = rdot x r.es) {i : ℕ} {v : ℚ} (h : AtRow rs i (Lin A nx) v) : v = formR x rs i := by
  unfold AtRow at h
  unfold formR
  cases hf : rs.find? fun r => Nat.beq r.i i with
  | none => rw [hf] at h; exact h
  | some r => rw [hf] at h; exact hr r (List.mem_of_find?_eq_some hf) v h

theorem newR_chanR (x : ℕ → Col) (n : ℕ) (rs : List RRow) (i : ℕ) : newR x n rs i = max (chanR x n rs i) 0 := by
  unfold newR chanR
  cases rs.find? fun r => Nat.beq r.i i with
  | none => simp
  | some r => rfl

/-- a property of all rows holds at every place, if 0 has it too -/
theorem chanR_of {x : ℕ → Col} {n : ℕ} {rs : List RRow} {P : ℚ → Prop} (h0 : P 0) {i : ℕ} (h : ∀ r ∈ rs, r.i = i → P (chan x n r)) : P (chanR x n rs i) := by
  unfold chanR
  cases hf : rs.find? fun r => Nat.beq r.i i with
  | none => exact h0
  | some r => exact h r (List.mem_of_find?_eq_some hf) (Nat.eq_of_beq_eq_true (by have := List.find?_some hf; exact this))
theorem formR_of {x : Col} {rs : List RRow} {P : ℚ → Prop} (h0 : P 0) {i : ℕ} (h : ∀ r ∈ rs, r.i = i → P (rdot x r.es)) : P (formR x rs i) := by
  unfold formR
  cases hf : rs.find? fun r => Nat.beq r.i i with
  | none => exact h0
  | some r => exact h r (List.mem_of_find?_eq_some hf) (Nat.eq_of_beq_eq_true (by have := List.find?_some hf; exact this))

theorem nodupB_ok : ∀ {l : List ℕ}, nodupB l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
    intro h
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2⟩
    exact h.1 a hm (Nat.beq_refl a)

/-- a place is chosen when its channel is positive -/
theorem mem_onR {x : ℕ → Col} {n : ℕ} {rs : List RRow} (nd : (rs.map (·.i)).Nodup) (i : ℕ) : i ∈ onR x n rs ↔ 0 < chanR x n rs i := by
  unfold onR chanR
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    have ih := ih nd.2
    rw [List.filter_cons, List.find?_cons]
    by_cases hi : r.i = i
    · subst hi
      rw [show Nat.beq r.i r.i = true from Nat.beq_refl _]
      simp only
      by_cases hc : 0 < chan x n r
      · simp [hc]
      · rw [ite_eq_right (by simpa using hc)]
        constructor
        · intro hm
          obtain ⟨r', h1, h2⟩ := List.mem_map.mp hm
          exact absurd (List.mem_map.mpr ⟨r', (List.mem_filter.mp h1).1, h2⟩) nd.1
        · intro h; exact absurd h hc
    · rw [beqF hi]
      simp only
      rw [← ih]
      split
      · simp [Ne.symm hi]
      · rfl

/-- sharp channels: behind the activation 128 at the chosen places and 0 at all others -/
theorem sharp_vec {A : Arith} {x : ℕ → Col} {n : ℕ} {rs : List RRow} (nd : (rs.map (·.i)).Nodup) (hs : ∀ r ∈ rs, Sharp (chan x n r)) (i : ℕ) :
    A.silu16 (chanR x n rs i) = if i ∈ onR x n rs then 128 else 0 := by
  have : chanR x n rs i = 0 ∨ Sharp (chanR x n rs i) := chanR_of (P := fun y => y = 0 ∨ Sharp y) (Or.inl rfl) fun r hr _ => Or.inr (hs r hr)
  by_cases hp : 0 < chanR x n rs i
  · rw [ite_eq_left ((mem_onR nd i).mpr hp)]
    rcases this with h | h | h
    · rw [h] at hp; exact absurd hp (lt_irrefl _)
    · rw [h, A.silu16_id 128 le_rfl]
    · linarith
  · rw [ite_eq_right fun h => hp ((mem_onR nd i).mp h)]
    rcases this with h | h | h
    · rw [h, silu16_0]
    · rw [h] at hp; norm_num at hp
    · exact A.silu16_zero _ (Or.inl h)

/-- a channel that is a whole multiple of 128, at most 128, or the constant: the activation gives its positive part -/
theorem silu_part {A : Arith} {y : ℚ} (h : (y = 0 ∨ y = 16777216) ∨ ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) : A.silu y = max y 0 := by
  rcases h with (rfl | rfl) | ⟨z, rfl, hz⟩
  · rw [silu0]; simp
  · rw [A.silu_id _ (by norm_num)]; norm_num
  · rcases (by omega : z = 1 ∨ z = 0 ∨ z ≤ -1) with rfl | rfl | h
    · rw [A.silu_id _ (by norm_num)]; norm_num
    · simp [silu0]
    · have : (z : ℚ) ≤ -1 := by exact_mod_cast h
      rw [A.silu_zero _ (Or.inl (by linarith)), max_eq_right (by linarith)]

/-- a channel that is a whole multiple of 128, at most 128, or the constant: the activation with a 16-bit result gives its positive part -/
theorem silu16_part {A : Arith} {y : ℚ} (h : (y = 0 ∨ y = 16777216) ∨ ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) : A.silu16 y = max y 0 := by
  rcases h with (rfl | rfl) | ⟨z, rfl, hz⟩
  · rw [silu16_0]; simp
  · rw [A.silu16_id _ (by norm_num)]; norm_num
  · rcases (by omega : z = 1 ∨ z = 0 ∨ z ≤ -1) with rfl | rfl | h
    · rw [A.silu16_id _ (by norm_num)]; norm_num
    · simp [silu16_0]
    · have : (z : ℚ) ≤ -1 := by exact_mod_cast h
      rw [A.silu16_zero _ (Or.inl (by linarith)), max_eq_right (by linarith)]

end Chip
