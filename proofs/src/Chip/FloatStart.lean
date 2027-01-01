/-
Chip.FloatStart: a machine whose states are loaded states can begin a run: they stand in the relation `Kept` to the exact ones.
-/
import Chip.FloatAtt
import Chip.Published
import Chip.Written

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-! ### what is asked of the start -/

/-- The two rows of a halving counter before the start token: each was never written, or stands as a counter leaves it. -/
structure CntStart (S : St) : Prop where
  /-- the count: `128 / 2 ^ m` in column 2 after at most 80 halvings -/
  row0 : (∀ c, S 0 c = 0) ∨ ∃ m, m ≤ 80 ∧ CntRow S m
  /-- the constants that the count is measured by -/
  row1 : (∀ c, S 1 c = 0) ∨ ∀ c, S 1 c = if c < 2 then 16777216 else 0

/-- What the machine's arithmetic asks of the loaded states besides `Loaded`, for rows that the exact run never looks at: no such row holds anything but what a counter writes. -/
structure StartRows (S : States) : Prop where
  /-- the counter of the place in a record, which the start token sets anew -/
  place : CntStart (S 1 2 0 2)
  /-- the counter of the tokens since the last digit of a quotient, which the start token sets anew -/
  digit : CntStart (S 1 3 0 2)
  /-- the second row of the counter of caught text: never written, or its constants -/
  text : (∀ c, S 3 0 0 2 1 c = 0) ∨ ∀ c, S 3 0 0 2 1 c = if c < 2 then 16777216 else 0

theorem CntStart.kept {S : St} (h : CntStart S) : KeptC S S := by
  refine ⟨?_, h.row1, fun _ _ => rfl⟩
  rcases h.row0 with h | ⟨m, hm, h⟩
  · exact Or.inl ⟨h, fun c _ => h c⟩
  · refine Or.inr ⟨m, hm, h, fun c _ hne => by rw [h c, ite_eq_right hne], ?_⟩
    rw [sub_self, abs_zero, h 2, ite_eq_left rfl]; positivity

/-! ### the read-only tables -/

/-- a loaded read-only table: constants everywhere, and bytes in pairs of rows -/
theorem tabRows_of {S : St} {words : ℕ → Word} {base : ℕ} (h : ∀ r, r < 128 → ∀ c, S r c = tableRow words base r c) : TabRows S := by
  refine ⟨fun r hr => ⟨by rw [h r hr]; rfl, by rw [h r hr]; rfl⟩, fun p hp c h2 hc => ?_, fun r c hr _ => ?_⟩
  swap
  · rw [h r hr]
    unfold tableRow rowOf
    beta_reduce
    split_ifs
    · exact wellIn_nat (n := 16777216) (by norm_num)
    · exact wellIn_nat ((byte_le _ _).trans (by norm_num))
    · exact Or.inl rfl
  rw [h p (by omega), h (p + 64) (by omega)]
  unfold tableRow rowOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show p / 64 = 0 by omega, show (p + 64) / 64 = 1 by omega]
  beta_reduce
  generalize hb : base + 16 * (p % 64) + 8 * ((c - 2) / 32) + (c - 2) % 32 / 4 = a
  generalize hb' : base + 16 * ((p + 64) % 64) + 8 * ((c - 2) / 32) + (c - 2) % 32 / 4 = a'
  rcases (by omega : ¬(c - 2 < 64) ∨ (c - 2 < 64 ∧ (c - 2) / 32 = 0) ∨ (c - 2 < 64 ∧ (c - 2) / 32 = 1)) with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [ite_eq_right fun h => h3 h.1, ite_eq_right fun h => h3 h.1]; exact ⟨le_rfl, le_rfl, 0, by norm_num, by norm_num⟩
  · rw [ite_eq_left ⟨h3, h4⟩, ite_eq_right fun h => by omega]
    exact ⟨Nat.cast_nonneg _, le_rfl, _, byte_le _ _, by rw [add_zero]⟩
  · rw [ite_eq_right fun h => by omega, ite_eq_left ⟨h3, h4⟩]
    exact ⟨le_rfl, Nat.cast_nonneg _, _, byte_le _ _, by rw [zero_add]⟩

/-! ### which tables hold bits -/

theorem bitTable_of {l j w : ℕ} {g : HD} {v : VH} (hg : (headsOf l)[j]? = some g) (hs : small g = true) (hv : g.vh[w]? = some v) (hc : cntHead l j = false)
    (ht : ¬(l = 5 ∨ l = 7 ∨ l = 17)) : BitTable l j w := by
  have hj := (List.getElem?_eq_some_iff.mp hg).1
  have hw := (List.getElem?_eq_some_iff.mp hv).1
  have hw2 : w < 2 := by have := named_len hs; omega
  unfold headsOf at hg hj
  split at hg
  · have hj : j < 6 := hj
    unfold BitTable
    interval_cases j
    · cases hg; exact Or.inl ⟨rfl, Or.inl rfl, Nat.lt_one_iff.mp hw⟩
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · cases hg; exact Or.inl ⟨rfl, Or.inr (Or.inl rfl), Nat.lt_one_iff.mp hw⟩
    · cases hg; exact Or.inl ⟨rfl, Or.inr (Or.inr rfl), Nat.lt_one_iff.mp hw⟩
  · exact absurd hc (by simp [cntHead])
  · exact absurd (Or.inl rfl) ht
  · exact absurd (Or.inr (Or.inl rfl)) ht
  · have hj : j < 7 := hj
    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
    by_cases h3 : j < 3
    · refine Or.inl ⟨h3, ?_⟩
      have : g.vh.length = 1 := by
        interval_cases j <;> rw [← Option.some.inj hg] <;> rfl
      omega
    · exact Or.inr ⟨by omega, hj, hw2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, hj, hw2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hj, hw2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hj, hw2⟩)))
  · exact absurd (Or.inr (Or.inr rfl)) ht
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Nat.lt_one_iff.mp hj, hw2⟩)))
  · simp at hg

/-! ### the start -/

/-- only the 128 rows and columns of the machine's state matter -/
theorem Kept.congr {l j w : ℕ} {S T T' : St} (h : Kept l j w S T) (e : SameSt T' T) : Kept l j w S T' := by
  intro hl
  have h := h hl
  by_cases hc : cntHead l j = true
  · rw [ite_eq_left hc] at h ⊢
    refine ⟨?_, h.row1.1, fun c hc => by rw [e 1 c (by norm_num) hc]; exact h.row1.2 c hc⟩
    rcases h.row0 with ⟨a, b⟩ | ⟨m, hm, a, b, d⟩
    · exact Or.inl ⟨a, fun c hc => by rw [e 0 c (by norm_num) hc]; exact b c hc⟩
    · exact Or.inr ⟨m, hm, a, fun c hc hne => by rw [e 0 c (by norm_num) hc]; exact b c hc hne, by rw [e 0 2 (by norm_num) (by norm_num)]; exact d⟩
  · rw [ite_eq_right hc] at h ⊢
    by_cases ht : l = 5 ∨ l = 7 ∨ l = 17
    · rw [ite_eq_left ht] at h ⊢; exact ⟨h.1, fun r c hr hc => (e r c hr hc).trans (h.2 r c hr hc)⟩
    · rw [ite_eq_right ht] at h ⊢; exact ⟨h.1, fun r c hr hc => (e r c hr hc).trans (h.2 r c hr hc)⟩

/-- **The start.**  A machine whose states are loaded states, number by number, can begin a run. -/
theorem Loaded.kept {E : M.Env} {s : M.State} {S F : States} (L : Loaded E s S) (R : StartRows S) (hn : s.n ≤ 63) (hF : ∀ l j w r c, r < 128 → c < 128 → F l j w 2 r c = S l j w 2 r c) :
    ∀ l, l < 22 → l % 2 = 1 → ∀ j w, Kept l j w (S l j w 2) (F l j w 2) := by
  intro l h2 e j w
  refine Kept.congr (T := S l j w 2) ?_ fun r c hr hc => hF l j w r c hr hc
  have D := data_ok
  rintro ⟨hw, rs, hj, hne⟩
  obtain ⟨g, hg, hr⟩ := forall₂_at (D.heads l h2 e) hj
  have hs := heads_small D h2 e g (get_mem hg)
  obtain ⟨v, hv⟩ := named_live hs hr hw hne
  have hw1 := (List.getElem?_eq_some_iff.mp hv).1
  by_cases hc : cntHead l j = true
  · rw [ite_eq_left hc]
    unfold cntHead at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with ⟨⟨a, b⟩, c⟩ | a
    · obtain rfl := Nat.eq_of_beq_eq_true a
      have j1 := Nat.le_of_ble_eq_true b
      have j3 := Nat.le_of_ble_eq_true c
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
      · cases hg
        obtain rfl : w = 0 := Nat.lt_one_iff.mp hw1
        exact CntStart.kept ⟨Or.inr ⟨s.n, by omega, L.cnt0⟩, L.cnt1.symm⟩
      · cases hg
        obtain rfl : w = 0 := Nat.lt_one_iff.mp hw1
        exact R.place.kept
      · cases hg
        obtain rfl : w = 0 := Nat.lt_one_iff.mp hw1
        exact R.digit.kept
    · obtain rfl := Nat.eq_of_beq_eq_true a
      have j0 : j < 1 := (List.getElem?_eq_some_iff.mp hg).1
      obtain rfl : j = 0 := by omega
      cases hg
      obtain rfl : w = 0 := Nat.lt_one_iff.mp hw1
      exact CntStart.kept ⟨L.cap, R.text⟩
  · rw [ite_eq_right hc]
    by_cases ht : l = 5 ∨ l = 7 ∨ l = 17
    · rw [ite_eq_left ht]
      refine ⟨?_, fun _ _ _ _ => rfl⟩
      have hj' := (List.getElem?_eq_some_iff.mp hg).1
      rcases ht with rfl | rfl | rfl
      · have hj' : j < 16 := hj'
        exact tabRows_of (words := E.rom) (base := 2048 * j + 1024 * w) fun r hr c => by have := L.rom j (by omega) w hw r hr c; rwa [ite_eq_left hj'] at this
      · have hj' : j < 16 := hj'
        refine tabRows_of (words := E.rom) (base := 2048 * (16 + j) + 1024 * w) fun r hr c => ?_
        have := L.rom (16 + j) (by omega) w hw r hr c
        rwa [ite_eq_right (by omega), show 16 + j - 16 = j by omega] at this
      · have hj' : j < 16 := hj'
        exact tabRows_of (words := E.drom) (base := 2048 * j + 1024 * w) fun r hr c => L.drom j hj' w hw r hr c
    · rw [ite_eq_right ht]
      exact ⟨L.clean l j w (bitTable_of hg hs hv (by simpa using hc) ht), fun _ _ _ _ => rfl⟩

/-- **What a loader writes meets `StartRows`.** -/
theorem Written.start {E : M.Env} {s : M.State} {S : States} (W : Written E s S) : StartRows S := by
  have one : ∀ j, j = 2 ∨ j = 3 → CntStart (S 1 j 0 2) := fun j hj => by
    rcases W.fresh j hj with h | ⟨a, b⟩
    · exact ⟨Or.inl (h 0 (by norm_num)), Or.inl (h 1 (by norm_num))⟩
    · exact ⟨Or.inr ⟨0, by norm_num, fun c => by rw [a]; norm_num⟩, Or.inr b⟩
  exact ⟨one 2 (Or.inl rfl), one 3 (Or.inr rfl), W.cap1⟩

end Chip
