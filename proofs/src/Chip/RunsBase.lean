/-
Chip.RunsBase: at an instruction of the base set the model says the record of one step of the machine, token by token, and its states hold the state after it.
-/
import Chip.Writes
import Chip.Position

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- Greedy generation in the exact machine, up to position `N`: if the code columns show the code of a token that exists, this is the next token. -/
def Greedy (tok : ℕ → Tok) (σ : Vals) (N : ℕ) : Prop := ∀ n, 3 ≤ n → n < N → ∀ t, Known t → Tells (σ n) t → tok (n + 1) = t

/-- the code of a token that exists belongs to no other such token -/
theorem tells_unique {σ : Val} {t t' : Tok} (h : Tells σ t) (h' : Tells σ t') (k : Known t) (k' : Known t') : t = t' := by
  have bits : ∀ i, i < 21 → codeBit t.fam t.pay i = codeBit t'.fam t'.pay i := by
    intro i hi
    have e := (h i hi).symm.trans (h' i hi)
    have e2 : B (codeBit t.fam t.pay i = true) = B (codeBit t'.fam t'.pay i = true) := by
      have : (2 * B (codeBit t.fam t.pay i = true) - 1 : ℚ) = 2 * B (codeBit t'.fam t'.pay i = true) - 1 := by
        field_simp at e; linarith
      linarith
    cases c : codeBit t.fam t.pay i <;> cases c' : codeBit t'.fam t'.pay i <;> rw [c, c'] at e2 <;> simp [B] at e2
  have small : ∀ {x n i : ℕ}, x < 2 ^ n → n ≤ i → x.testBit i = false := fun hx hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))
  have f5 : ∀ {t : Tok}, Known t → t.fam < 2 ^ 5 := fun k => lt_trans k.1 (by norm_num)
  have p16 : ∀ {t : Tok}, Known t → t.pay < 2 ^ 16 := fun k => lt_of_lt_of_le k.2 (famSize_le _ k.1)
  have ef : t.fam = t'.fam := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 5
    · have := bits i (by omega)
      unfold codeBit at this
      rwa [ite_eq_left hi, ite_eq_left hi] at this
    · rw [small (f5 k) (by omega), small (f5 k') (by omega)]
  have ep : t.pay = t'.pay := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 16
    · have := bits (i + 5) (by omega)
      unfold codeBit at this
      rwa [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel] at this
    · rw [small (p16 k) (by omega), small (p16 k') (by omega)]
  cases t; cases t'; simp only at ef ep; rw [ef, ep]

/-- `Greedy` can be met: it holds when at every position before `N` the next token exists and its code is the one that is shown -/
theorem greedy_of {tok : ℕ → Tok} {σ : Vals} {N : ℕ} (h : ∀ n, 3 ≤ n → n < N → Known (tok (n + 1)) ∧ Tells (σ n) (tok (n + 1))) : Greedy tok σ N :=
  fun n h3 hN _ hk ht => tells_unique (h n h3 hN).2 ht (h n h3 hN).1 hk

theorem two_of_length {α : Type} {l : List α} {a b : α} (h : l = [a, b]) : l[0]? = some a ∧ l[1]? = some b := by subst h; exact ⟨rfl, rfl⟩

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok σ N)
include T L G

/-- the next token is the next one of the record -/
theorem Inv.said {n : ℕ} {s : M.State} {j : ℕ} (I : Inv E tok σ S n s j) (hop : M.opOf (E.rom s.pc) ∈ baseOps) {r : M.Step} (hr : M.step E s = some r)
    (hN : n < N) {t : Tok} (ht : r.toks[j]? = some t) : tok (n + 1) = t :=
  G n I.pos hN t (M.step_known hr t (List.mem_of_getElem? ht)) ((I.posIn T L hop).position hr ht)

variable {n : ℕ} {s : M.State} (I : Inv E tok σ S n s 0) (hop : M.opOf (E.rom s.pc) ∈ baseOps) {r : M.Step} (hr : M.step E s = some r)
include I hop hr

/-- the inner tokens of a record, one after the other -/
theorem Inv.walk (m : ℕ) (hN : n + m ≤ N) (hm : ∀ i, i < m → ∃ t, r.toks[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX]) :
    Inv E tok σ S (n + m) s m ∧ ∀ i, i < m → ∀ t, r.toks[i]? = some t → tok (n + 1 + i) = t := by
  induction m with
  | zero => exact ⟨I, fun i h => absurd h (by omega)⟩
  | succ m ih =>
    obtain ⟨J, K⟩ := ih (by omega) fun i h => hm i (by omega)
    obtain ⟨t, h1, h2⟩ := hm m (by omega)
    have h3 := J.said T L G hop hr (by omega) h1
    refine ⟨J.mid T L (by rw [h3]; exact h2), fun i hi t' ht' => ?_⟩
    by_cases h : i < m
    · exact K i h t' ht'
    · have : i = m := by omega
      subst this
      rw [show n + 1 + i = n + i + 1 by omega, h3]
      rw [h1] at ht'; simpa using ht'

/-- a record whose tokens except the last one are inner tokens: all its tokens are said, and before the last one the state is still the old one -/
theorem Inv.whole (m : ℕ) (hN : n + r.toks.length ≤ N) (hl : r.toks.length = m + 1) (hm : ∀ i, i < m → ∃ t, r.toks[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX]) :
    (∀ i t, r.toks[i]? = some t → tok (n + 1 + i) = t) ∧ Inv E tok σ S (n + m) s m := by
  obtain ⟨J, K⟩ := I.walk T L G hop hr m (by omega) hm
  refine ⟨fun i t ht => ?_, J⟩
  have hi : i < m + 1 := by rw [← hl]; by_contra h; rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
  by_cases h : i < m
  · exact K i h t ht
  · have : i = m := by omega
    subst this
    rw [show n + 1 + i = n + i + 1 by omega]
    exact J.said T L G hop hr (by omega) ht

/-- One step of the machine that ends before position `N`: the model says its record, and the states hold the state after it. -/
theorem Inv.record (hN : n + r.toks.length ≤ N) : (∀ i t, r.toks[i]? = some t → tok (n + 1 + i) = t) ∧ ∀ s', r.next = some s' → Inv E tok σ S (n + r.toks.length) s' 0 := by
  have none_before : ∀ i, i < 0 → ∃ t, r.toks[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX] := fun i h => absurd h (by omega)
  have w0 := fun hl => I.whole T L G hop hr 0 hN hl none_before
  have R := M.step_rec hr
  cases R with
  | refresh h =>
    obtain ⟨K, J⟩ := w0 rfl
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    exact I.refresh T L (K 0 _ rfl)
  | silent h =>
    obtain ⟨K, J⟩ := w0 rfl
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    exact I.quiet T L (by rw [show n + 1 = n + 1 + 0 from rfl, K 0 _ rfl]) h
  | goto w h hb =>
    obtain ⟨K, J⟩ := w0 rfl
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    exact I.goto T L hop (K 0 _ rfl) h hb
  | call w h hb =>
    obtain ⟨K, J⟩ := w0 rfl
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    exact I.call T L hop (K 0 _ rfl) h hb
  | word h ho he =>
    obtain ⟨K, J⟩ := w0 rfl
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    exact I.word T L hop rfl h ho he (by rw [show n + 1 = n + 1 + 0 from rfl, K 0 _ rfl]; split_ifs <;> rfl)
  | part m h ho he =>
    obtain ⟨K, J⟩ := I.whole T L G hop hr 3 hN rfl fun i hi => by interval_cases i <;> exact ⟨_, rfl, by simp⟩
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    have p := I.pos
    exact J.part T L hop h ho he (by rw [show n + 3 + 1 = n + 1 + 3 by omega, K 3 _ rfl]; split_ifs <;> rfl) (by omega)
      (by rw [show n + 3 = n + 1 + 2 by omega]; exact K 2 _ rfl) (by rw [show n + 3 - 1 = n + 1 + 1 by omega]; exact K 1 _ rfl)
      (by rw [show n + 3 - 2 = n + 1 + 0 by omega]; exact K 0 _ rfl)
  | fault c _ =>
    have fam : ∀ i, i < 9 → ∃ t, (M.faultRec c s.pc)[i]? = some t ∧ t.fam ∈ [M.fV, M.fFLT, M.fHEX] := by
      intro i hi; unfold M.faultRec; interval_cases i <;> exact ⟨_, rfl, by simp⟩
    obtain ⟨K, J⟩ := I.whole T L G hop hr 9 hN rfl fam
    exact ⟨K, fun s' hs => by simp at hs⟩
  | halt h ho =>
    obtain ⟨K, J⟩ := w0 rfl
    exact ⟨K, fun s' hs => by simp at hs⟩
  | value v h hw hv =>
    have p := I.pos
    rcases M.valRec_cases v with ⟨t0, e, f0, sp⟩ | ⟨t1, t0, e, f1, f0, sp⟩ | ⟨t2, t1, t0, e, f2, f1, f0, sp⟩
    · obtain ⟨K, J⟩ := w0 (by simp [e])
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      have k0 : tok (n + 1) = t0 := K 0 t0 (by simp [e])
      simp only [e, List.length_singleton]
      exact I.value T L hop h hw (Or.inl (by rw [k0, f0]; rfl)) (fun i hi => by rw [k0]; exact sp _ _ i hi)
    · obtain ⟨K, J⟩ := I.whole T L G hop hr 1 hN (by simp [e]) fun i hi => by
        interval_cases i; exact ⟨t1, by simp [e], by rw [f1]; simp⟩
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      have k1 : tok (n + 1) = t1 := K 0 t1 (by simp [e])
      have k0 : tok (n + 1 + 1) = t0 := K 1 t0 (by simp [e])
      simp only [e, List.length_cons, List.length_nil]
      exact J.value T L hop h hw (Or.inr (Or.inl ⟨by rw [k0, f0]; rfl, by rw [k1, f1]; rfl⟩)) (fun i hi => by rw [k0, k1]; exact sp _ i hi)
    · obtain ⟨K, J⟩ := I.whole T L G hop hr 2 hN (by simp [e]) fun i hi => by
        interval_cases i
        · exact ⟨t2, by simp [e], by rw [f2]; simp⟩
        · exact ⟨t1, by simp [e], by rw [f1]; simp⟩
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      have k2 : tok (n + 1) = t2 := K 0 t2 (by simp [e])
      have k1 : tok (n + 2) = t1 := K 1 t1 (by simp [e])
      have k0 : tok (n + 2 + 1) = t0 := by rw [show n + 2 + 1 = n + 1 + 2 by omega]; exact K 2 t0 (by simp [e])
      simp only [e, List.length_cons, List.length_nil]
      exact J.value T L hop h hw (Or.inr (Or.inr ⟨by rw [k0, f0]; rfl, by rw [k1, f1]; rfl, by rw [show n + 2 - 1 = n + 1 by omega, k2, f2]; rfl, by omega⟩))
        (fun i hi => by rw [show n + 2 - 1 = n + 1 by omega, k0, k1, k2]; exact sp i hi)

end

end Chip
