/-
Chip.FloatOne: one key head at one position, in the machine's arithmetic, when its tables hold bits or are read-only tables of bytes: the states behind the position are the exact ones, and what the
head hands to the output rows is exact.
-/
import Chip.FloatBits

open scoped BigOperators

namespace Chip

/-! ### what is known about a key head at a position -/

/-- The stored rows of a key head and the numbers that the convolution keeps.  `x m`: the exact stream before this part at position `m`; `nx`: the normed stream; `c k r`: the number of row `r`, `k`
positions back. -/
structure HeadOk (A : Arith) (x : ℕ → Col) (n : ℕ) (nx : Col) (c : ℕ → RRow → ℚ) (h : List RRow) : Prop where
  lin : ∀ t, t < 10 → ∀ r ∈ kind t h, ∀ v, Lin A nx r v → v = rdot (x n) r.es
  kept : ∀ k, k < 4 → ∀ t, t < 4 → ∀ r ∈ kind t h, c k r = rdot (x (n - k)) r.es ∧ Short (c k r)
  taps : ∀ t, t < 4 → ∀ r ∈ kind t h, TapOk x n r
  nd : ∀ t, t < 2 → ((kind t h).map (·.i)).Nodup
  lt : ∀ t, t < 2 → ∀ r ∈ kind t h, r.i < 128
  out : ∀ w, w < 2 → ∀ r ∈ kind (10 + w) h, 2 ≤ r.i ∧ r.i < 128

/-- The gates, keys and queries of value head `w` are sharp (as `ReadCrisp` and `WriteCrisp` say it of the named head). -/
structure CrispR (x : ℕ → Col) (n : ℕ) (h : List RRow) (w : ℕ) : Prop where
  query : ∀ r ∈ kind 0 h, Sharp (chan x n r)
  two : (onR x n (kind 0 h)).length ≤ 2
  gates : ∀ r ∈ kind (4 + w) h, ∃ z : ℤ, rdot (x n) r.es = 128 * z ∧ z ≤ 1
  write : Sharp (formR (x n) (kind (8 + w) h) 0)
  decay : formR (x n) (kind (6 + w) h) 0 = 0 ∨ formR (x n) (kind (6 + w) h) 0 = 110 ∨ formR (x n) (kind (6 + w) h) 0 = 238
  key : 0 < formR (x n) (kind (8 + w) h) 0 → (∀ r ∈ kind 1 h, Sharp (chan x n r)) ∧ (onR x n (kind 1 h)).length ≤ 1
  value : 0 < formR (x n) (kind (8 + w) h) 0 → ∀ r ∈ kind (2 + w) h, (r.i < 2 → chan x n r = 0 ∨ chan x n r = 16777216) ∧ (2 ≤ r.i → ∃ z : ℤ, chan x n r = 128 * z ∧ z ≤ 1)

theorem onR_nodup {x : ℕ → Col} {n : ℕ} {rs : List RRow} (h : (rs.map (·.i)).Nodup) : (onR x n rs).Nodup := h.sublist (List.filter_sublist.map _)
theorem onR_lt {x : ℕ → Col} {n : ℕ} {rs : List RRow} (h : ∀ r ∈ rs, r.i < 128) : ∀ i ∈ onR x n rs, i < 128 := by
  intro i hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hi
  exact h r (List.mem_filter.mp hr).1

section
variable {A : Arith} {x : ℕ → Col} {n : ℕ} {nx : Col} {c : ℕ → RRow → ℚ} {h : List RRow} (K : HeadOk A x n nx c h)
include K

/-- a channel of query, key or value is the exact one behind the activation -/
theorem HeadOk.chan {t : ℕ} (ht : t < 4) {i : ℕ} {v : ℚ} (h' : AtRow (kind t h) i (Chan A c) v) : v = A.silu16 (chanR x n (kind t h) i) :=
  at_chan (fun r hr _ hv => chan_exact (fun k hk => K.kept k hk t ht r hr) (K.taps t ht r hr) hv) h'

/-- the query: 128 at the chosen rows, 0 elsewhere -/
theorem HeadOk.query {w : ℕ} (C : CrispR x n h w) {Q : ℕ → ℚ} (hQ : ∀ i, i < 128 → AtRow (kind 0 h) i (Chan A c) (Q i)) :
    ∀ i, i < 128 → Q i = if i ∈ onR x n (kind 0 h) then 128 else 0 := fun i hi => by
  rw [K.chan (by norm_num) (hQ i hi), sharp_vec (K.nd 0 (by norm_num)) C.query]

/-- What a head hands to its output rows: the number read, times the gate; both are exact, and so is the product. -/
theorem HeadOk.hand {w : ℕ} (hw : w < 2) (C : CrispR x n h w) {z y : ℕ → ℚ} (hz : ∀ i, i < 128 → AtRow (kind (4 + w) h) i (Lin A nx) (z i)) {i : ℕ} (hi : i < 128) {q : ℚ}
    (hy : y i = q) (hq : ∃ z : ℕ, z ≤ 256 ∧ q = (z : ℚ) / 2 ^ 22) {f : ℚ} (hf : RowRule A [y i * A.silu (z i)] f) :
    f = max (formR (x n) (kind (4 + w) h) i) 0 * q ∧ ∃ z : ℕ, z ≤ 256 ∧ max (formR (x n) (kind (4 + w) h) i) 0 * q = (z : ℚ) / 2 ^ 15 := by
  have e := at_lin (fun r hr v hv => K.lin (4 + w) (by omega) r hr v hv) (hz i hi)
  have g : ∃ z : ℤ, formR (x n) (kind (4 + w) h) i = 128 * z ∧ z ≤ 1 := formR_of (P := fun y => ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) ⟨0, by simp, by norm_num⟩ fun r hr _ => C.gates r hr
  rw [hy, e, silu_part (Or.inr g)] at hf
  have m : max (formR (x n) (kind (4 + w) h) i) 0 = 0 ∨ max (formR (x n) (kind (4 + w) h) i) 0 = 128 := by
    obtain ⟨z, h1, h2⟩ := g
    rw [h1]
    rcases (by omega : z = 1 ∨ z ≤ 0) with rfl | h
    · right; norm_num
    · left; have : (z : ℚ) ≤ 0 := by exact_mod_cast h
      exact max_eq_right (by linarith)
  obtain ⟨k, hk, hq⟩ := hq
  rcases m with m | m <;> rw [m] at hf ⊢
  · rw [mul_zero] at hf; exact ⟨by rw [hf.one short_zero, zero_mul], 0, by norm_num, by norm_num⟩
  · have e : q * 128 = (k : ℚ) / 2 ^ 15 := by rw [hq]; ring
    refine ⟨?_, k, hk, by rw [mul_comm, e]⟩
    rw [hf.one ⟨k, -15, by rw [abs_of_nonneg (by omega)]; omega, by norm_num, by norm_num, by rw [e]; push_cast; norm_num; ring⟩, mul_comm]

/-- A head whose tables hold bits.  Nothing fades, or everything does and nothing is written. -/
theorem head_bits {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (H : HeadRun A nx c h T T' f) {w : ℕ} (hw : w < 2) (hne : kind (10 + w) h ≠ []) (C : CrispR x n h w)
    (ha : formR (x n) (kind (6 + w) h) 0 = 0 ∨ formR (x n) (kind (6 + w) h) 0 = 238 ∧ ¬0 < formR (x n) (kind (8 + w) h) 0) (h1 : 0 < formR (x n) (kind (8 + w) h) 0 → newR x n (kind (2 + w) h) 0 = 16777216 ∧ newR x n (kind (2 + w) h) 1 = 16777216)
    {S : St} (hS : Clean S) (hT : SameSt (T w) S) :
    SameSt (T' w) (stepR x n h w S) ∧ Clean (stepR x n h w S) ∧ ∀ r ∈ kind (10 + w) h,
      f w r.i = max (formR (x n) (kind (4 + w) h) r.i) 0 * readCol (stepR x n h w S) (onR x n (kind 0 h)) r.i ∧ ∃ z : ℕ, z ≤ 256 ∧ f w r.i = (z : ℚ) / 2 ^ 15 := by
  obtain ⟨Q, Ky, hQ, hK, run⟩ := H.run
  obtain ⟨V, z, o, y, a, b, hV, hz, ha', hb', hSt, hRd, hNm, hf⟩ := run w hw hne
  have ea := at_lin (fun r hr v hv => K.lin (6 + w) (by omega) r hr v hv) ha'
  have eb := at_lin (fun r hr v hv => K.lin (8 + w) (by omega) r hr v hv) hb'
  obtain ⟨s1, s2⟩ : SameSt (T' w) (stepR x n h w S) ∧ Clean (stepR x n h w S) := by
    rcases ha with ha | ⟨ha, hb0⟩
    swap
    · rw [ha] at ea
      refine bits_clear hSt ea (by rw [eb]; exact C.write) (by rw [eb]; exact hb0) hS hT fun r c => ?_
      unfold stepR
      rw [ite_eq_right fun h => hb0 h.2, ha]; unfold fade; norm_num
    rw [ha] at ea
    exact bits_step hSt ea (by rw [eb]; exact C.write) (on := onR x n (kind 1 h)) (N := newR x n (kind (2 + w) h)) (S' := stepR x n h w S)
        (fun hp => by
          rw [eb] at hp
          obtain ⟨k1, k2⟩ := C.key hp
          exact ⟨fun i hi => by rw [K.chan (by norm_num) (hK i hi), sharp_vec (K.nd 1 (by norm_num)) k1], k2⟩)
        (fun hp => by
          rw [eb] at hp
          have v := C.value hp
          refine ⟨fun c hc => ?_, (h1 hp).1, (h1 hp).2, fun c hc => ?_⟩
          · rw [K.chan (by omega) (hV c hc), newR_chanR]
            refine silu16_part (chanR_of (P := fun y => (y = 0 ∨ y = 16777216) ∨ ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) (Or.inl (Or.inl rfl)) fun r hr hi => ?_)
            by_cases h2 : r.i < 2
            · exact Or.inl ((v r hr).1 h2)
            · exact Or.inr ((v r hr).2 (by omega))
          · rw [newR_chanR]
            obtain ⟨z, e, hz⟩ := chanR_of (x := x) (n := n) (rs := kind (2 + w) h) (i := c) (P := fun y => ∃ z : ℤ, y = 128 * z ∧ z ≤ 1) ⟨0, by simp, by norm_num⟩ fun r hr hi => (v r hr).2 (by omega)
            rw [e]
            rcases (by omega : z = 1 ∨ z ≤ 0) with rfl | h
            · right; norm_num
            · left; have : (z : ℚ) ≤ 0 := by exact_mod_cast h
              exact max_eq_right (by linarith))
        hS hT (fun r c => by unfold stepR; rw [ha, fade_zero, one_mul, eb])
  refine ⟨s1, s2, fun r hr => ?_⟩
  obtain ⟨o1, o2⟩ := K.out w hw r hr
  obtain ⟨r1, r2⟩ := read_clean hRd hNm s1 s2 C.two (onR_nodup (K.nd 0 (by norm_num))) (onR_lt (K.lt 0 (by norm_num))) (K.query C hQ) o2 o1
  obtain ⟨e1, e2⟩ := K.hand hw C hz o2 r1 r2 (hf r.i o2)
  rw [e1]
  exact ⟨rfl, e2⟩

end

end Chip
