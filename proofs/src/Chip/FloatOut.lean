/-
Chip.FloatOut: the output rows of an attention part in the machine's arithmetic.  What the heads hand over are whole multiples of `2 ^ -15`, none of them negative, or the number of one counter; so the
sum for a column is exact in 32 bits and short, and the rounded sum with the stream is the exact stream behind the part.
-/
import Chip.FloatTab

open scoped BigOperators

namespace Chip

/-! ### lists that are numbered -/

theorem mem_numbered {α β : Type} {F : ℕ → α → β} {b : β} : ∀ {l : List α} {k : ℕ}, b ∈ numbered F k l → ∃ j a, l[j]? = some a ∧ b = F (k + j) a := by
  intro l
  induction l with
  | nil => intro k h; simp [numbered] at h
  | cons a l ih =>
    intro k h
    rw [numbered] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, a, rfl, rfl⟩
    · obtain ⟨j, a', h1, h2⟩ := ih h
      exact ⟨j + 1, a', by simpa using h1, by rw [h2]; congr 1; omega⟩

theorem numbered_congr {α β : Type} {F G : ℕ → α → β} : ∀ {l : List α} {k : ℕ}, (∀ j a, l[j]? = some a → F (k + j) a = G (k + j) a) → numbered F k l = numbered G k l := by
  intro l
  induction l with
  | nil => intro k _; rfl
  | cons a l ih =>
    intro k h
    have h0 := h 0 a rfl
    rw [Nat.add_zero] at h0
    rw [numbered, numbered, h0, ih fun j a' h' => ?_]
    have := h (j + 1) a' (by simpa using h')
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem numbered_flatten_sum {α : Type} (F : ℕ → α → List ℚ) : ∀ (l : List α) (k : ℕ), (numbered F k l).flatten.sum = (numbered (fun j a => (F j a).sum) k l).sum := by
  intro l
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; rw [numbered, numbered, List.flatten_cons, List.sum_append, List.sum_cons, ih]

theorem flatMap_sum {α : Type} (F : α → List ℚ) (l : List α) : (l.flatMap F).sum = (l.map fun a => (F a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-! ### the terms of a column -/

/-- one product of an output row for column `s` -/
theorem mem_outTerms {f : ℕ → ℕ → ℕ → ℚ} {s : ℕ} {hs : List (List RRow)} {t : ℚ} (h : t ∈ outTerms f s hs) :
    ∃ j h, hs[j]? = some h ∧ ∃ w, w < 2 ∧ ∃ r ∈ kind (10 + w) h, ∃ e ∈ r.es, t = if e.1 = s then val16 e.2 * f j w r.i else 0 := by
  unfold outTerms at h
  obtain ⟨l, hl, ht⟩ := List.mem_flatten.mp h
  obtain ⟨j, h', h1, rfl⟩ := mem_numbered hl
  rw [Nat.zero_add] at ht
  obtain ⟨w, hw, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
  exact ⟨j, h', h1, w, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega, r, hr, e, he, rfl⟩

/-- the products of a column add up to what the part adds in exact arithmetic, when the heads hand over the exact numbers -/
theorem outTerms_sum {x : ℕ → Col} {n : ℕ} {S : ℕ → ℕ → St} {f : ℕ → ℕ → ℕ → ℚ} {hs : List (List RRow)}
    (hf : ∀ j h, hs[j]? = some h → ∀ w, w < 2 → ∀ r ∈ kind (10 + w) h, f j w r.i = max (formR (x n) (kind (4 + w) h) r.i) 0 * readCol (S j w) (onR x n (kind 0 h)) r.i) (s : ℕ) :
    (outTerms f s hs).sum = attR x n hs S s := by
  unfold outTerms attR
  rw [numbered_flatten_sum]
  congr 1
  apply numbered_congr
  intro j h hj
  rw [Nat.zero_add]
  have one : ∀ w, w < 2 → ((kind (10 + w) h).flatMap fun r => r.es.map fun e => if e.1 = s then val16 e.2 * f j w r.i else 0).sum = addR x n h w (S j w) s := by
    intro w hw
    unfold addR
    rw [flatMap_sum]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [hf j h hj w hw r hr]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.sum_append]
  rw [one 0 (by norm_num), one 1 (by norm_num)]

/-! ### what the check says -/

theorem headsB_ok {l : ℕ} : ∀ {hs : List (List RRow)} {k : ℕ}, headsB l k hs = true → ∀ j h, hs[j]? = some h → ∀ w, w < 2 → ∀ r ∈ kind (10 + w) h, outB l (k + j) w r = true := by
  intro hs
  induction hs with
  | nil => intro k _ j h hj; simp at hj
  | cons a hs ih =>
    intro k hk j h hj w hw r hr
    unfold headsB at hk
    rw [Bool.and_eq_true] at hk
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
      exact List.all_eq_true.mp (List.all_eq_true.mp hk.1 w (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) r hr
    | succ j =>
      have := ih hk.2 j h (by simpa using hj) w hw r hr
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem outTerms_len (f : ℕ → ℕ → ℕ → ℚ) (s : ℕ) (hs : List (List RRow)) : (outTerms f s hs).length = outLen hs := by
  unfold outTerms outLen
  suffices ∀ k, (numbered (fun j (h : List RRow) => [0, 1].flatMap fun w => (kind (10 + w) h).flatMap fun r => r.es.map fun e => if e.1 = s then val16 e.2 * f j w r.i else 0) k hs).flatten.length =
      (hs.map fun h => ([0, 1].map fun w => ((kind (10 + w) h).map fun r => r.es.length).sum).sum).sum from this 0
  induction hs with
  | nil => intro k; rfl
  | cons h hs ih =>
    intro k
    rw [numbered, List.flatten_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    congr 1
    simp only [List.length_flatMap, List.length_map]

/-! ### the stream behind the part -/

/-- a number in its range is short -/
theorem ranged_short0 {l s : ℕ} {y : ℚ} (h : Ranged y (rgC l s)) : Short y := by
  unfold rgC at h
  by_cases h62 : s < 62
  · rw [ite_eq_left h62] at h
    obtain ⟨z, hz, h1, h2⟩ := h.1 (by show 0 ≤ KM; omega)
    have : z = 2 ^ 40 := le_antisymm h2 h1
    exact ⟨1, 40, by norm_num, by norm_num, by norm_num, by rw [hz, this]; norm_num⟩
  · rw [ite_eq_right h62] at h
    obtain ⟨z, e, h1, h2, h3, h4⟩ := (ranged_short h).1
    have two : (2 : ℚ) ≠ 0 := by norm_num
    by_cases h5 : e + 37 ≤ 100
    · refine ⟨z, e + 37, h1, by omega, h5, ?_⟩
      rw [zpow_add₀ two, ← mul_assoc, ← h4]; norm_num
    · -- a number of this size cannot occur
      have b := (ranged_short h).2
      have p : (2 : ℚ) ^ (63 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hy : y = z * (2 : ℚ) ^ e * 2 ^ 37 := by rw [← h4]; field_simp
      by_cases hz : z = 0
      · rw [hy, hz]; simpa using short_zero
      · exfalso
        have z1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
        rw [hy, abs_mul, abs_mul, abs_of_pos (show (0 : ℚ) < 2 ^ e by positivity), abs_of_pos (show (0 : ℚ) < 2 ^ 37 by norm_num)] at b
        have : (1 : ℚ) * 2 ^ (63 : ℤ) ≤ |(z : ℚ)| * 2 ^ e := mul_le_mul z1 p (by positivity) (abs_nonneg _)
        norm_num at this b; linarith

theorem ranged_bounds {y : ℚ} {r : Rng} (h : Ranged y r) (hk : r.k ≤ KM) : (r.lo : ℚ) / 2 ^ r.k ≤ y ∧ y ≤ (r.hi : ℚ) / 2 ^ r.k := by
  obtain ⟨z, hz, h1, h2⟩ := h.1 hk
  have p : (0 : ℚ) < 2 ^ r.k := by positivity
  rw [hz]
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) p.le, div_le_div_of_nonneg_right (by exact_mod_cast h2) p.le⟩

/-- a sum of zeros is 0 -/
theorem row_of_zeros {A : Arith} {ts : List ℚ} {out : ℚ} (h : RowRule A ts out) (h0 : ∀ t ∈ ts, t = 0) : out = 0 ∧ ts.sum = 0 := by
  have b : ts.sum = 0 := List.sum_eq_zero h0
  have : Exact24 ts := exact24_of 0 (fun t ht => ⟨0, by rw [h0 t ht]; simp⟩) (by
    rw [List.sum_eq_zero fun y hy => by obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy; rw [h0 t ht, abs_zero]]; norm_num) (by norm_num) (by norm_num)
  exact ⟨by rw [h.short this (by rw [b]; exact short_zero), b], b⟩

/-- **The stream behind an attention part.**  `X`, `Y`: the exact columns before and behind; `f`: what the heads hand over, the exact numbers. -/
theorem out_part {A : Arith} {l : ℕ} (hc : outsB l = true) {x : ℕ → Col} {n : ℕ} {S : ℕ → ℕ → St} {f : ℕ → ℕ → ℕ → ℚ} {X Y d : Col}
    (hX : ∀ s, s < 1408 → Short (X s) ∧ (s ≠ 217 → Ranged (X s) (rgC l s))) (hY : ∀ s, s < 1408 → Short (Y s) ∧ (s ≠ 217 → Ranged (Y s) (rgC (l + 1) s))) (tau : (rgC l 217).lo < 0) (hXY : ∀ s, Y s = X s + attR x n (hd l) S s)
    (hf : ∀ j h, (hd l)[j]? = some h → ∀ w, w < 2 → ∀ r ∈ kind (10 + w) h,
      f j w r.i = max (formR (x n) (kind (4 + w) h) r.i) 0 * readCol (S j w) (onR x n (kind 0 h)) r.i ∧
        (bif cntHead l j then Short (128 * f j w r.i) else ∃ z : ℕ, z ≤ 256 ∧ f j w r.i = (z : ℚ) / 2 ^ 15 : Prop))
    (hd' : ∀ s, s < 1408 → RowRule A (outTerms f s (hd l)) (d s)) : ∀ s, s < 1408 → ∀ r, RowRule A [X s, d s] r → r = Y s := by
  unfold outsB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hB, hL⟩, n12⟩, n13⟩, n23⟩ := hc
  have hB := fun j h hj w hw r hr => by have := headsB_ok hB j h hj w hw r hr; rwa [Nat.zero_add] at this
  intro s hs
  have sum := outTerms_sum (fun j h hj w hw r hr => (hf j h hj w hw r hr).1) s
  have shY : Short (Y s) := (hY s hs).1
  intro r0 hr0'
  have fin : d s = (outTerms f s (hd l)).sum ∧ Short (d s) → r0 = Y s := fun ⟨e, h⟩ => by
    have q : X s + d s = Y s := by rw [e, sum, ← hXY s]
    rw [hr0'.pair (hX s hs).1 h (by rw [q]; exact shY), q]
  apply fin
  -- what a term for this column can be
  have term : ∀ t ∈ outTerms f s (hd l), t = 0 ∨ ∃ j h, (hd l)[j]? = some h ∧ ∃ w, w < 2 ∧ ∃ r ∈ kind (10 + w) h, ∃ b, r.es = [(s, b)] ∧ val16 b = 128 ∧ t = 128 * f j w r.i ∧
      outB l j w r = true := by
    intro t ht
    obtain ⟨j, h, hj, w, hw, r, hr, e, he, rfl⟩ := mem_outTerms ht
    by_cases hes : e.1 = s
    · right
      have o := hB j h hj w hw r hr
      have o' := o
      unfold outB at o
      split at o
      · rename_i s0 b hr0
        rw [hr0] at he
        rw [List.mem_singleton.mp he] at hes ⊢
        simp only at hes; subst hes
        simp only [Bool.and_eq_true, beq_iff_eq] at o
        have v : val16 b = 128 := by have := val16_int (t := 128) (by rw [o.1.1.1.1.1]; norm_num); simpa using this
        exact ⟨j, h, hj, w, hw, r, hr, b, hr0, v, by rw [ite_eq_left rfl, v], o'⟩
      · simp at o
    · left; exact ite_eq_right hes
  by_cases hz : ∀ t ∈ outTerms f s (hd l), t = 0
  · -- nothing is written
    obtain ⟨a, b⟩ := row_of_zeros (hd' s hs) hz
    rw [a, b]; exact ⟨rfl, short_zero⟩
  push Not at hz
  obtain ⟨t0, ht0, hne⟩ := hz
  obtain ⟨j0, h0, hj0, w0, hw0, r0, hr0, b0, he0, hv0, e0, o0⟩ := (term t0 ht0).resolve_left hne
  unfold outB at o0
  rw [he0] at o0
  simp only [Bool.and_eq_true] at o0
  have o0 := o0.2
  cases hc0 : cntHead l j0 with
  | true =>
    -- the column of a counter: one product
    rw [hc0, Bool.cond_true] at o0
    simp only [Bool.and_eq_true] at o0
    simp only [decide_eq_true_eq] at o0
    obtain ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, a1⟩, a2⟩, a3⟩ := o0
    have n217 : s ≠ 217 := by rintro rfl; rw [a1] at tau; exact lt_irrefl _ tau
    have a3 := Nat.eq_of_beq_eq_true a3
    have q1 := Nat.eq_of_beq_eq_true q1
    have q2 := Nat.eq_of_beq_eq_true q2
    have q3 := Nat.eq_of_beq_eq_true q3
    have q4 : KM < (rgC (l + 1) s).k := by simpa [Nat.blt_eq] using q4
    have sh : Short t0 := by
      have := (hf j0 h0 hj0 w0 hw0 r0 hr0).2
      rw [hc0, Bool.cond_true] at this
      rw [e0]; exact this
    have same : ∀ t ∈ outTerms f s (hd l), t = 0 ∨ t = t0 := by
      intro t ht
      rcases term t ht with h | ⟨j, h, hj, w, hw, r, hr, b, he, hv, e, o⟩
      · exact Or.inl h
      · right
        unfold outB at o
        rw [he] at o
        simp only [Bool.and_eq_true] at o
        have o := o.2
        cases hc : cntHead l j with
        | true =>
          rw [hc, Bool.cond_true] at o
          simp only [Bool.and_eq_true] at o
          obtain ⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, _⟩, _⟩, _⟩, _⟩ := o
          have p1 := Nat.eq_of_beq_eq_true p1
          have p2 := Nat.eq_of_beq_eq_true p2
          have p3 := Nat.eq_of_beq_eq_true p3
          have jj : j = j0 := by
            have p4 : cntSlot l j = cntSlot l j0 := by rw [← p3, ← q3]
            unfold cntHead at hc hc0
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hc hc0
            by_cases l3 : l = 3
            · -- the third part has one head
              subst l3
              have one : (hd 3).length = 1 := by decide +kernel
              have a1 : j < (hd 3).length := (List.getElem?_eq_some_iff.mp hj).1
              have a2 : j0 < (hd 3).length := (List.getElem?_eq_some_iff.mp hj0).1
              omega
            · have nb : Nat.beq l 3 = false := by
                cases hb : Nat.beq l 3
                · rfl
                · exact absurd (Nat.eq_of_beq_eq_true hb) l3
              rw [nb] at hc hc0
              simp only [Bool.false_eq_true, or_false] at hc hc0
              obtain ⟨⟨c1, c2⟩, c3⟩ := hc
              obtain ⟨⟨_, d2⟩, d3⟩ := hc0
              have c1 := Nat.eq_of_beq_eq_true c1
              have c2 := Nat.le_of_ble_eq_true c2
              have c3 := Nat.le_of_ble_eq_true c3
              have d2 := Nat.le_of_ble_eq_true d2
              have d3 := Nat.le_of_ble_eq_true d3
              subst c1
              rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;> rcases (by omega : j0 = 1 ∨ j0 = 2 ∨ j0 = 3) with rfl | rfl | rfl
              · rfl
              · exact absurd p4 n12
              · exact absurd p4 n13
              · exact absurd p4.symm n12
              · rfl
              · exact absurd p4 n23
              · exact absurd p4.symm n13
              · exact absurd p4.symm n23
              · rfl
          rw [e, e0, jj, p1, p2, q1, q2]
        | false =>
          rw [hc, Bool.cond_false] at o
          simp only [Bool.and_eq_true] at o
          have := Nat.le_of_ble_eq_true o.1.1.1
          omega
    have ex : Exact24 (outTerms f s (hd l)) := exact_same sh same (by rw [outTerms_len]; exact Nat.le_of_ble_eq_true hL)
    have x0 : X s = 0 := by
      obtain ⟨z, hz, z1, z2⟩ := ((hX s hs).2 n217).1 (by rw [a3]; unfold KM; norm_num)
      rw [a1] at z1; rw [a2] at z2
      rw [hz, show z = 0 by omega]; simp
    have tot : (outTerms f s (hd l)).sum = Y s := by rw [sum, hXY s, x0, zero_add]
    exact (hd' s hs).short' ex (by rw [tot]; exact shY)
  | false =>
    -- bits and bytes
    rw [hc0, Bool.cond_false] at o0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at o0
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := o0
    have n217 : s ≠ 217 := by rintro rfl; exact absurd tau (not_lt.mpr q4)
    have q1 := Nat.le_of_ble_eq_true q1
    have q3 := Nat.le_of_ble_eq_true q3
    have parts : ∀ t ∈ outTerms f s (hd l), 0 ≤ t ∧ Multiple (-8) t := by
      intro t ht
      rcases term t ht with h | ⟨j, h, hj, w, hw, r, hr, b, he, hv, e, o⟩
      · rw [h]; exact ⟨le_rfl, 0, by simp⟩
      · unfold outB at o
        rw [he] at o
        simp only [Bool.and_eq_true] at o
        have o := o.2
        cases hc : cntHead l j with
        | true =>
          rw [hc, Bool.cond_true] at o
          simp only [Bool.and_eq_true] at o
          have : KM < (rgC (l + 1) s).k := by simpa [Nat.blt_eq] using o.1.1.1.2
          omega
        | false =>
          have := (hf j h hj w hw r hr).2
          rw [hc, Bool.cond_false] at this
          obtain ⟨z, _, hz⟩ := this
          rw [e, hz]
          exact ⟨by positivity, z, by push_cast; norm_num; ring⟩
    have pos : 0 ≤ (outTerms f s (hd l)).sum := List.sum_nonneg fun t ht => (parts t ht).1
    have small : (outTerms f s (hd l)).sum ≤ 1 := by
      have a := (ranged_bounds ((hX s hs).2 n217) q3).1
      have b := (ranged_bounds ((hY s hs).2 n217) q1).2
      have p : (0 : ℚ) < 2 ^ (rgC (l + 1) s).k := by positivity
      have b' : ((rgC (l + 1) s).hi : ℚ) / 2 ^ (rgC (l + 1) s).k ≤ 1 := by rw [div_le_one p]; exact_mod_cast q2
      have a' : (0 : ℚ) ≤ ((rgC l s).lo : ℚ) / 2 ^ (rgC l s).k := div_nonneg (by exact_mod_cast q4) (by positivity)
      have := hXY s
      rw [← sum] at this
      linarith
    have ex : Exact24 (outTerms f s (hd l)) := exact_pos parts (small.trans (by norm_num)) (by norm_num) (by norm_num)
    obtain ⟨z, hz⟩ := Multiple.sum fun t ht => (parts t ht).2
    refine (hd' s hs).short' ex ⟨z, -8, ?_, by norm_num, by norm_num, hz⟩
    rw [hz] at pos small
    have e8 : (2 : ℚ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
    rw [e8] at pos small
    have z1 : (z : ℚ) ≤ 256 := by linarith
    have z0 : (0 : ℚ) ≤ z := by linarith
    rw [abs_of_nonneg (by exact_mod_cast z0)]; exact_mod_cast z1

end Chip
