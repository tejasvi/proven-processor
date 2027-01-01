/-
Chip.FloatBits: the tables of bits in the machine's arithmetic.  Every entry is 0, 128 or the constant 2^24; so a written row is the new one exactly, all other rows stay, and what is read, behind the
norm of the head, is the exact number.
-/
import Chip.FloatChan
import Chip.Table

open scoped BigOperators

namespace Chip

/-- the machine's state is the exact one, in all 128 rows and columns -/
def SameSt (T S : St) : Prop := ∀ r c, r < 128 → c < 128 → T r c = S r c

theorem clean_bounds {S : St} (hS : Clean S) {r : ℕ} (hr : r < 128) (c : ℕ) : 0 ≤ S r c ∧ (c < 2 → S r c ≤ 16777216) ∧ (2 ≤ c → S r c ≤ 128) := by
  rcases hS r hr with h | ⟨h0, h1, h⟩
  · rw [h c]; norm_num
  · by_cases h2 : c < 2
    · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    · rcases h c (by omega) with h | h <;> rw [h] <;> norm_num

/-- its entries are well inside the range -/
theorem clean_wellIn {S : St} (hS : Clean S) {r : ℕ} (hr : r < 128) (c : ℕ) : WellIn (S r c) := by
  rcases hS r hr with h | ⟨h0, h1, h⟩
  · exact Or.inl (h c)
  · by_cases h2 : c < 2
    · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · rw [h0]; exact wellIn_nat (n := 16777216) (by norm_num)
      · rw [h1]; exact wellIn_nat (n := 16777216) (by norm_num)
    · rcases h c (by omega) with h | h
      · exact Or.inl h
      · rw [h]; exact wellIn_nat (n := 128) (by norm_num)

/-- One position of a table of bits: a shut write gate or no chosen row leave the state as it is; a chosen row takes the new one. -/
theorem bits_step {K V : ℕ → ℚ} {a b : ℚ} {T T' S S' : St} (R : StateRule K V a b T T') (ha : a = 0) (hb : Sharp b) {on : List ℕ} {N : ℕ → ℚ}
    (hK : 0 < b → (∀ i, i < 128 → K i = if i ∈ on then 128 else 0) ∧ on.length ≤ 1)
    (hV : 0 < b → (∀ c, c < 128 → V c = N c) ∧ N 0 = 16777216 ∧ N 1 = 16777216 ∧ ∀ c, 2 ≤ c → N c = 0 ∨ N c = 128) (hS : Clean S) (hT : SameSt T S)
    (hS' : ∀ r c, S' r c = if r ∈ on ∧ 0 < b then N c else S r c) : SameSt T' S' ∧ Clean S' := by
  have ins : ∀ r c, r < 128 → c < 128 → WellIn (T r c) := fun r c hr hc => by rw [hT r c hr hc]; exact clean_wellIn hS hr c
  by_cases hw : 0 < b
  · have hb' : 128 ≤ b := by rcases hb with h | h <;> linarith
    obtain ⟨k1, k2⟩ := hK hw
    obtain ⟨v1, v2, v3, v4⟩ := hV hw
    refine ⟨fun r c hr hc => ?_, fun r hr => ?_⟩
    · rw [hS']
      by_cases hm : r ∈ on
      · -- the chosen row
        obtain rfl : on = [r] := by
          rcases on with _ | ⟨q, _ | ⟨q', l⟩⟩
          · simp at hm
          · rw [List.mem_singleton.mp hm]
          · simp only [List.length_cons] at k2; omega
        rw [ite_eq_left ⟨hm, hw⟩]
        obtain ⟨p0, p1, p2⟩ := clean_bounds hS hr c
        rw [← hT r c hr hc] at p0 p1 p2
        rw [← v1 c hc]
        refine R.write r c hr hc (ins r c hr hc) hb' (fun i hi => by rw [k1 i hi]; simp) (Or.inl ha) p0 ?_
        rw [v1 c hc]
        by_cases h2 : c < 2
        · right
          have : N c = 16777216 := by rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> assumption
          rw [this]; exact ⟨Or.inr rfl, p1 h2⟩
        · rcases v4 c (by omega) with h | h
          · left; exact h
          · right; rw [h]; exact ⟨Or.inl rfl, p2 (by omega)⟩
      · rw [ite_eq_right fun h => hm h.1, ← hT r c hr hc]
        refine (R.keep r c hr hc (ins r c hr hc) (Or.inr ?_)).1 ha
        rcases on with _ | ⟨q, _ | ⟨q', l⟩⟩
        · left; intro i hi; rw [k1 i hi]; simp
        · by_cases hq : q < 128
          · right; exact ⟨q, hq, fun h => hm (by rw [h]; simp), fun i hi => by rw [k1 i hi]; simp⟩
          · left; intro i hi; rw [k1 i hi, ite_eq_right]; simp; omega
        · simp only [List.length_cons] at k2; omega
    · by_cases hm : r ∈ on
      · right
        have e : ∀ c, S' r c = N c := fun c => by rw [hS', ite_eq_left ⟨hm, hw⟩]
        exact ⟨by rw [e, v2], by rw [e, v3], fun c hc => by rw [e]; exact v4 c hc⟩
      · have e : ∀ c, S' r c = S r c := fun c => by rw [hS', ite_eq_right fun h => hm h.1]
        simp only [e]; exact hS r hr
  · have hb' : b ≤ -128 := by rcases hb with h | h <;> linarith
    have e : ∀ r c, S' r c = S r c := fun r c => by rw [hS', ite_eq_right fun h => hw h.2]
    refine ⟨fun r c hr hc => ?_, fun r hr => by simp only [e]; exact hS r hr⟩
    rw [e, ← hT r c hr hc]
    exact (R.keep r c hr hc (ins r c hr hc) (Or.inl hb')).1 ha

/-- A table of bits that is cleared at a position, where nothing is written into it. -/
theorem bits_clear {K V : ℕ → ℚ} {a b : ℚ} {T T' S S' : St} (R : StateRule K V a b T T') (ha : a = 238) (hb : Sharp b) (h0 : ¬0 < b) (hS : Clean S) (hT : SameSt T S) (hS' : ∀ r c, S' r c = 0) : SameSt T' S' ∧ Clean S' := by
  have hb' : b ≤ -128 := by
    rcases hb with h | h
    · exact absurd (by linarith) h0
    · exact h
  refine ⟨fun r c hr hc => ?_, fun r _ => Or.inl (hS' r)⟩
  rw [hS']; exact (R.keep r c hr hc (by rw [hT r c hr hc]; exact clean_wellIn hS hr c) (Or.inl hb')).2.2 ha

/-! ### the read -/

section
variable {A : Arith} {Q : ℕ → ℚ} {T S : St} {o y : ℕ → ℚ} (R : ReadRule A Q T o) (hn : NormRule A 128 o y) (hT : SameSt T S)
include R hn hT

/-- two chosen rows with the constants, or one of them empty: the sum of their numbers, divided by an eighth of the constants -/
theorem read_pair {r r' : ℕ} (hr : r < 128) (hr' : r' < 128) (hne : r ≠ r') (hQ : ∀ i, i < 128 → Q i = if i = r ∨ i = r' then 128 else 0) {k : ℤ} (hk : k = 24 ∨ k = 25)
    (h0 : S r 0 + S r' 0 = (2 : ℚ) ^ k) (h1 : S r 1 + S r' 1 = (2 : ℚ) ^ k) (pos : ∀ c, c < 128 → 0 ≤ S r c ∧ 0 ≤ S r' c)
    (hS : ∀ c, 2 ≤ c → c < 128 → ∃ z : ℕ, z ≤ 256 ∧ S r c + S r' c = z) (ins : ∀ c, c < 128 → WellIn (S r c) ∧ WellIn (S r' c)) {c : ℕ} (hc : c < 128) (h2 : 2 ≤ c) :
    y c = readCol S [r, r'] c := by
  have := read_two R hn (e := 0) (by norm_num) (fun q hq c hc => by
    have hq' : q < 128 := by rcases hq with rfl | rfl <;> assumption
    rw [hT q c hq' hc, sub_self, abs_zero, zero_mul]) (fun q hq c hc => by
    rcases hq with rfl | rfl
    · rw [hT q c hr hc]; exact (ins c hc).1
    · rw [hT q c hr' hc]; exact (ins c hc).2) hr hr' hne hQ hk h0 h1 pos (fun c h2 hc => by
      obtain ⟨z, hz, e⟩ := hS c h2 hc
      exact ⟨z, 0, by rw [abs_of_nonneg (by omega)]; omega, by norm_num, le_rfl, by rw [e]; push_cast; ring⟩) hc h2
  rw [this, readCol_two S r r' c _ (by positivity) h0]

/-- What is read from a table of bits, behind the norm of the head: the exact number, a whole multiple of `2 ^ -22` of at most 256 of these. -/
theorem read_clean (hS : Clean S) {on : List ℕ} (hl : on.length ≤ 2) (nd : on.Nodup) (h128 : ∀ r ∈ on, r < 128) (hQ : ∀ i, i < 128 → Q i = if i ∈ on then 128 else 0) {c : ℕ}
    (hc : c < 128) (h2 : 2 ≤ c) : y c = readCol S on c ∧ ∃ z : ℕ, z ≤ 256 ∧ readCol S on c = (z : ℚ) / 2 ^ 22 := by
  have zero : (∀ c, c < 128 → o c = 0) → y c = 0 := fun h => hn.zero h hc
  rcases on with _ | ⟨r, _ | ⟨r', _ | ⟨q, l⟩⟩⟩
  · -- nothing is read
    rw [readCol_nil]
    exact ⟨zero (R.none fun i hi => by rw [hQ i hi]; simp), 0, by norm_num, by norm_num⟩
  · -- one row
    have hr := h128 r (by simp)
    have hQ' : ∀ i, i < 128 → Q i = if i = r then 128 else 0 := fun i hi => by rw [hQ i hi]; simp
    rcases hS r hr with h | ⟨h0, h1, h⟩
    · rw [readCol_empty S r c (h 0)]
      refine ⟨zero fun c hc => ?_, 0, by norm_num, by norm_num⟩
      obtain ⟨κ, _, _, k2⟩ := R.one r hr hQ'
      obtain ⟨w, w1, w2⟩ := k2 c hc (Or.inl (by rw [hT r c hr hc, h c]))
      rw [hT r c hr hc, h c, mul_zero, sub_zero, abs_zero, mul_zero, zero_div] at w2
      rw [w1, abs_nonpos_iff.mp w2, A.rb_short 0 short_zero]
    · rw [readCol_one S r c h0]
      refine ⟨read_one R hn (e := 0) (by norm_num) (fun c hc => by rw [hT r c hr hc, sub_self, abs_zero, zero_mul]) hr hQ' h0 h1 (fun c h2 _ => ?_) hc h2, ?_⟩
      · rcases h c h2 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨7, by norm_num, by norm_num, by rw [h]; norm_num⟩
      · rcases h c h2 with h | h
        · exact ⟨0, by norm_num, by rw [h]; norm_num⟩
        · exact ⟨256, by norm_num, by rw [h]; norm_num⟩
  · -- two rows
    have hr := h128 r (by simp)
    have hr' := h128 r' (by simp)
    have hne : r ≠ r' := by simpa using nd
    have hQ' : ∀ i, i < 128 → Q i = if i = r ∨ i = r' then 128 else 0 := fun i hi => by rw [hQ i hi]; simp
    have pos : ∀ c, c < 128 → 0 ≤ S r c ∧ 0 ≤ S r' c := fun c _ => ⟨(clean_bounds hS hr c).1, (clean_bounds hS hr' c).1⟩
    have ins : ∀ c, c < 128 → WellIn (S r c) ∧ WellIn (S r' c) := fun c _ => ⟨clean_wellIn hS hr c, clean_wellIn hS hr' c⟩
    rcases hS r hr with h | ⟨h0, h1, h⟩ <;> rcases hS r' hr' with h' | ⟨h0', h1', h'⟩
    · have e : readCol S [r, r'] c = 0 := by unfold readCol; simp [h 0, h' 0]
      rw [e]
      refine ⟨zero fun c hc => ?_, 0, by norm_num, by norm_num⟩
      obtain ⟨w, w1, w2⟩ := R.two r r' hr hr' hne hQ' c hc (Or.inl (by rw [hT r c hr hc, h c])) (Or.inl (by rw [hT r' c hr' hc, h' c])) (by rw [hT r c hr hc, h c]) (by rw [hT r' c hr' hc, h' c])
      rw [hT r c hr hc, hT r' c hr' hc, h c, h' c, add_zero, zero_div, zero_div, sub_zero] at w2
      rw [w1, abs_nonpos_iff.mp w2, A.rb_short 0 short_zero]
    · have s : ∀ c, 2 ≤ c → S r c + S r' c = 0 ∨ S r c + S r' c = 128 := fun c hc => by rw [h c, zero_add]; exact h' c hc
      refine ⟨read_pair R hn hT hr hr' hne hQ' (k := 24) (Or.inl rfl) (by rw [h, h0']; norm_num) (by rw [h, h1']; norm_num) pos (fun c hc _ => ?_) ins hc h2, ?_⟩
      · rcases s c hc with e | e
        · exact ⟨0, by norm_num, by rw [e]; simp⟩
        · exact ⟨128, by norm_num, by rw [e]; norm_num⟩
      · rw [readCol_two S r r' c 16777216 (by norm_num) (by rw [h, h0']; norm_num)]
        rcases s c h2 with e | e
        · exact ⟨0, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨256, by norm_num, by rw [e]; norm_num⟩
    · have s : ∀ c, 2 ≤ c → S r c + S r' c = 0 ∨ S r c + S r' c = 128 := fun c hc => by rw [h' c, add_zero]; exact h c hc
      refine ⟨read_pair R hn hT hr hr' hne hQ' (k := 24) (Or.inl rfl) (by rw [h', h0]; norm_num) (by rw [h', h1]; norm_num) pos (fun c hc _ => ?_) ins hc h2, ?_⟩
      · rcases s c hc with e | e
        · exact ⟨0, by norm_num, by rw [e]; simp⟩
        · exact ⟨128, by norm_num, by rw [e]; norm_num⟩
      · rw [readCol_two S r r' c 16777216 (by norm_num) (by rw [h', h0]; norm_num)]
        rcases s c h2 with e | e
        · exact ⟨0, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨256, by norm_num, by rw [e]; norm_num⟩
    · have s : ∀ c, 2 ≤ c → S r c + S r' c = 0 ∨ S r c + S r' c = 128 ∨ S r c + S r' c = 256 := fun c hc => by
        rcases h c hc with e | e <;> rcases h' c hc with e' | e' <;> rw [e, e'] <;> norm_num
      refine ⟨read_pair R hn hT hr hr' hne hQ' (k := 25) (Or.inr rfl) (by rw [h0, h0']; norm_num) (by rw [h1, h1']; norm_num) pos (fun c hc _ => ?_) ins hc h2, ?_⟩
      · rcases s c hc with e | e | e
        · exact ⟨0, by norm_num, by rw [e]; simp⟩
        · exact ⟨128, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨256, by norm_num, by rw [e]; norm_num⟩
      · rw [readCol_two S r r' c 33554432 (by norm_num) (by rw [h0, h0']; norm_num)]
        rcases s c h2 with e | e | e
        · exact ⟨0, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨128, by norm_num, by rw [e]; norm_num⟩
        · exact ⟨256, by norm_num, by rw [e]; norm_num⟩
  · simp only [List.length_cons] at hl; omega

end

end Chip
