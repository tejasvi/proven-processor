/-
Chip.Runs: the tokens of a run are the records of the machine, for any number of steps: the base instructions, multiplication,
division and shifted additions.
-/
import Chip.WithinM
import Chip.RunsBase

open scoped BigOperators

namespace Chip

open M (Tok Word)

/-- the tokens of a value before the last one are value pieces -/
theorem valRec_inner (x : Word) {i : ℕ} (h : i + 1 < (M.valRec x).length) : ∃ t, (M.valRec x)[i]? = some t ∧ t.fam = M.fV := by
  rcases M.valRec_cases x with ⟨t0, e, _⟩ | ⟨t1, t0, e, f1, _⟩ | ⟨t2, t1, t0, e, f2, f1, _⟩ <;> rw [e] at h ⊢ <;>
    simp only [List.length_cons, List.length_nil] at h
  · omega
  · have : i = 0 := by omega
    subst this; exact ⟨t1, rfl, f1⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨t2, rfl, f2⟩
    · exact ⟨t1, rfl, f1⟩

theorem valRec_len (x : Word) : 1 ≤ (M.valRec x).length ∧ (M.valRec x).length ≤ 3 := by unfold M.valRec; split_ifs <;> simp

theorem next_base {t : Tok} (h : t.fam ∈ baseFams) : nextDigit t = 8 := by
  obtain ⟨_, h9, h10, _⟩ := baseFams_ok _ h
  unfold nextDigit; rw [ite_eq_right (show ¬t.fam = M.fQS from h9), ite_eq_right (show ¬t.fam = M.fQD from h10)]
theorem next_V {t : Tok} (h : t.fam = M.fV) : nextDigit t = 8 := next_base (by rw [h]; decide)

section
variable {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok σ N)
include T L

/-- the tokens of a value have been said: register `rd` holds it -/
theorem InvM.ends {n : ℕ} {s : M.State} {j v : ℕ} {g : ℕ → ℕ} (I : InvM E tok σ S n s j v g) (hop : M.opOf (E.rom s.pc) ∈ mOps) (h63 : s.n ≠ 63) {x : Word}
    (K : ∀ i t, (M.valRec x)[i]? = some t → tok (n + 1 + i) = t) :
    Inv E tok σ S (n + (M.valRec x).length) (s.set (M.rdOf (E.rom s.pc)) x).next 0 := by
  have p := I.pos
  rcases M.valRec_cases x with ⟨t0, e, f0, sp⟩ | ⟨t1, t0, e, f1, f0, sp⟩ | ⟨t2, t1, t0, e, f2, f1, f0, sp⟩
  · have k0 : tok (n + 1) = t0 := K 0 t0 (by simp [e])
    simp only [e, List.length_singleton]
    exact I.value T L hop h63 (Or.inl (by rw [k0, f0]; rfl)) (fun i hi => by rw [k0]; exact sp _ _ i hi)
  · have k1 : tok (n + 1) = t1 := K 0 t1 (by simp [e])
    have k0 : tok (n + 1 + 1) = t0 := K 1 t0 (by simp [e])
    have J := I.mid T L (by rw [k1, f1]; simp)
    simp only [e, List.length_cons, List.length_nil]
    exact J.value T L hop h63 (Or.inr (Or.inl ⟨by rw [k0, f0]; rfl, by rw [k1, f1]; rfl⟩)) (fun i hi => by rw [k0, k1]; exact sp _ i hi)
  · have k2 : tok (n + 1) = t2 := K 0 t2 (by simp [e])
    have k1 : tok (n + 2) = t1 := K 1 t1 (by simp [e])
    have k0 : tok (n + 2 + 1) = t0 := by rw [show n + 2 + 1 = n + 1 + 2 by omega]; exact K 2 t0 (by simp [e])
    have J := (I.mid T L (by rw [k2, f2]; simp)).mid T L (by rw [show n + 1 + 1 = n + 2 from rfl, k1, f1]; simp)
    simp only [e, List.length_cons, List.length_nil]
    exact J.value T L hop h63 (Or.inr (Or.inr ⟨by rw [show n + 1 + 1 + 1 = n + 2 + 1 from rfl, k0, f0]; rfl, by rw [show n + 1 + 1 = n + 2 from rfl, k1, f1]; rfl,
        by rw [show n + 1 + 1 - 1 = n + 1 by omega, k2, f2]; rfl, by omega⟩))
      (fun i hi => by rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 + 1 = n + 2 + 1 from rfl, show n + 1 + 1 = n + 2 from rfl, k0, k1, k2]; exact sp i hi)

include G

/-- the next token is the next one of the record -/
theorem InvM.said {n : ℕ} {s : M.State} {j v : ℕ} {g : ℕ → ℕ} (I : InvM E tok σ S n s j v g) (hop : M.opOf (E.rom s.pc) ∈ mOps) (h66 : j ≤ 66) (h3 : v ≤ 3)
    (h8 : j - v - 1 ≤ 8) {r : M.Step} (hr : M.stepM E s = some r) (hN : n < N)
    (hT : s.n = 63 ∨ M.opOf (E.rom s.pc) ∉ M.divOps ∨ M.rdOf (E.rom s.pc) = 0 → 8 ≤ nextDigit (tok n))
    (hD : s.n ≠ 63 → M.opOf (E.rom s.pc) ∈ M.divOps → M.rdOf (E.rom s.pc) ≠ 0 →
      DivAt (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc))) j v (nextDigit (tok n)) (quoNow g (j - v - 1)))
    {t : Tok} (ht : r.toks[j]? = some t) : tok (n + 1) = t :=
  G n I.pos hN t (M.stepM_known hr t (List.mem_of_getElem? ht)) ((I.posM T L hop h66 h3 h8).position hr hT hD ht)

variable {n : ℕ} {s : M.State} (I : Inv E tok σ S n s 0) (hop : M.opOf (E.rom s.pc) ∈ mOps)
include I hop

/-- the first token of a record -/
theorem Inv.saidM {r : M.Step} (hr : M.stepM E s = some r) (hN : n < N) {t : Tok} (ht : r.toks[0]? = some t) : tok (n + 1) = t := by
  obtain ⟨g, J⟩ := I.toM
  have e := next_base I.fam
  exact J.said T L G hop (by norm_num) (by norm_num) (by norm_num) hr hN (fun _ => by omega) (fun _ _ _ => Or.inl ⟨rfl, by omega⟩) ht

/-- the record of a multiplication or a shifted addition with a register to write -/
theorem Inv.walk_mul (hu : M.opOf (E.rom s.pc) ∈ M.mulOps) (hrd : M.rdOf (E.rom s.pc) ≠ 0) {x : Word}
    (hr : M.stepM E s = some (M.finish s (M.rdOf (E.rom s.pc)) x)) (hN : n + (M.valRec x).length ≤ N) : ∀ i t, (M.valRec x)[i]? = some t → tok (n + 1 + i) = t := by
  have nd : M.opOf (E.rom s.pc) ∉ M.divOps := by
    have : ∀ u ∈ M.mulOps, u ∉ M.divOps := by decide
    exact this _ hu
  have tk : (M.finish s (M.rdOf (E.rom s.pc)) x).toks = M.valRec x := by unfold M.finish; rw [ite_eq_right hrd]
  have len := valRec_len x
  have W : ∀ m, m + 1 ≤ (M.valRec x).length → (∃ g, InvM E tok σ S (n + m) s m m g) ∧ nextDigit (tok (n + m)) = 8 ∧
      ∀ i, i < m → ∀ t, (M.valRec x)[i]? = some t → tok (n + 1 + i) = t := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨I.toM, next_base I.fam, fun i h => absurd h (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨⟨g, J⟩, e8, K⟩ := ih (by omega)
      obtain ⟨t, h1, h2⟩ := valRec_inner x (i := m) (by omega)
      have h3 := J.said T L G hop (by omega) (by omega) (by omega) hr (by omega) (fun _ => by omega) (fun _ hd => absurd hd nd) (by rw [tk]; exact h1)
      have J' := J.mid T L (by rw [h3, h2]; simp)
      rw [ite_eq_left (by rw [h3]; exact h2)] at J'
      refine ⟨⟨_, J'⟩, by rw [show n + (m + 1) = n + m + 1 by omega, h3]; exact next_V h2, fun i hi t' ht' => ?_⟩
      by_cases h : i < m
      · exact K i h t' ht'
      · have : i = m := by omega
        subst this
        rw [show n + 1 + i = n + i + 1 by omega, h3]
        rw [h1] at ht'; simpa using ht'
  intro i t ht
  have hi : i < (M.valRec x).length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at ht; simp at ht
  obtain ⟨⟨g, J⟩, e8, _⟩ := W i (by omega)
  rw [show n + 1 + i = n + i + 1 by omega]
  exact J.said T L G hop (by omega) (by omega) (by omega) hr (by omega) (fun _ => by omega) (fun _ hd => absurd hd nd) (by rw [tk]; exact ht)

/-- the record of a division with a register to write: all its tokens are said, and after the last digit the tables hold the digits of the quotient -/
theorem Inv.walk_div (h63 : s.n ≠ 63) (hu : M.opOf (E.rom s.pc) ∈ M.divOps) (hrd : M.rdOf (E.rom s.pc) ≠ 0) {a b x : Word}
    (ha : a = s.get (M.rs1Of (E.rom s.pc))) (hb : b = s.get (M.rs2Of (E.rom s.pc)))
    (hr : M.stepM E s = some (M.finishDiv s (M.opOf (E.rom s.pc)) (M.rdOf (E.rom s.pc)) a b x))
    (hN : n + (M.digitRec (M.opOf (E.rom s.pc)) a b ++ M.valRec x).length ≤ N) :
    (∀ i t, (M.digitRec (M.opOf (E.rom s.pc)) a b ++ M.valRec x)[i]? = some t → tok (n + 1 + i) = t) ∧
      ∃ g, InvM E tok σ S (n + (9 - M.firstDigit (M.opOf (E.rom s.pc)) a b)) s (9 - M.firstDigit (M.opOf (E.rom s.pc)) a b) 0 g := by
  set op := M.opOf (E.rom s.pc) with hopd
  set k0 := M.firstDigit op a b with hk0
  have k8 : k0 ≤ 8 := M.firstDigit_le _ _ _
  have tk : (M.finishDiv s op (M.rdOf (E.rom s.pc)) a b x).toks = M.digitRec op a b ++ M.valRec x := by unfold M.finishDiv; rw [ite_eq_right hrd]
  have len := valRec_len x
  have total : (M.digitRec op a b ++ M.valRec x).length = 9 - k0 + (M.valRec x).length := by rw [List.length_append, M.digitRec_length]
  have start0 : quotAt (absV op a.toNat) (absV op b.toNat) k0 = 0 := quotAt_start op a.isLt b.isLt
  -- the number in the register, when the tables hold the first digits
  have reg : ∀ (g : ℕ → ℕ) (nd : ℕ), k0 + nd ≤ 8 → (∀ d, d < nd → g d = M.quotDigit op a b (k0 + d)) →
      quoNow g nd = quotAt (absV op a.toNat) (absV op b.toNat) (k0 + nd) := by
    intro g nd h1 h2
    rw [← quotAt_digits start0 h1]
    unfold quoNow
    apply num_congr
    intro i _
    by_cases hi : i < nd
    · rw [ite_eq_left hi, ite_eq_left hi, h2 _ (by omega)]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi]
  -- where the division stands
  have at' : ∀ (m : ℕ) (g : ℕ → ℕ) (t : ℕ), t = (if 1 ≤ m ∧ m ≤ 8 - k0 then k0 + (m - 1) else 8) →
      (∀ d, d + 1 < m → d < 8 - k0 → g d = M.quotDigit op a b (k0 + d)) → DivAt op a b m (m - (9 - k0)) t (quoNow g (m - (m - (9 - k0)) - 1)) := by
    intro m g t ht hg
    unfold DivAt
    simp only [← hk0]
    by_cases h0 : m = 0
    · left; refine ⟨h0, ?_⟩; rw [ht, ite_eq_right (by omega)]
    · right
      by_cases h1 : m ≤ 9 - k0
      · left
        refine ⟨by omega, h1, by omega, ?_, ?_⟩
        · rw [ht]; split_ifs <;> omega
        · rw [show m - (m - (9 - k0)) - 1 = m - 1 by omega]
          exact reg g (m - 1) (by omega) fun d hd => hg d (by omega) (by omega)
      · right
        refine ⟨by omega, by first | rfl | trivial, ?_, ?_⟩
        · rw [ht, ite_eq_right (by omega)]
        · rw [show m - (m - (9 - k0)) - 1 = 8 - k0 by omega, reg g (8 - k0) (by omega) fun d hd => hg d (by omega) hd, show k0 + (8 - k0) = 8 by omega]
  have notT : ¬(s.n = 63 ∨ op ∉ M.divOps ∨ M.rdOf (E.rom s.pc) = 0) := by
    rintro (h | h | h)
    · exact h63 h
    · exact h hu
    · exact hrd h
  have W : ∀ m, m + 1 ≤ 9 - k0 + (M.valRec x).length → (∃ g, InvM E tok σ S (n + m) s m (m - (9 - k0)) g ∧
      ∀ d, d + 1 < m → d < 8 - k0 → g d = M.quotDigit op a b (k0 + d)) ∧
      nextDigit (tok (n + m)) = (if 1 ≤ m ∧ m ≤ 8 - k0 then k0 + (m - 1) else 8) ∧
      ∀ i, i < m → ∀ t, (M.digitRec op a b ++ M.valRec x)[i]? = some t → tok (n + 1 + i) = t := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨g, J⟩ := I.toM
      exact ⟨⟨g, by rw [show 0 - (9 - k0) = 0 by omega]; exact J, fun d h => absurd h (by omega)⟩, by rw [ite_eq_right (by omega)]; exact next_base I.fam,
        fun i h => absurd h (by omega)⟩
    | succ m ih =>
      intro hm
      obtain ⟨⟨g, J, hg⟩, e8, K⟩ := ih (by omega)
      -- the next token
      obtain ⟨t, h1⟩ : ∃ t, (M.digitRec op a b ++ M.valRec x)[m]? = some t := ⟨_, List.getElem?_eq_getElem (by rw [total]; omega)⟩
      have h3 : tok (n + m + 1) = t := J.said T L G hop (by omega) (by omega) (by omega) hr (by omega) (fun h => absurd h notT)
        (fun _ _ _ => by rw [← ha, ← hb]; exact at' m g _ e8 hg) (by rw [tk]; exact h1)
      have Kn : ∀ i, i < m + 1 → ∀ t, (M.digitRec op a b ++ M.valRec x)[i]? = some t → tok (n + 1 + i) = t := by
        intro i hi t' ht'
        by_cases h : i < m
        · exact K i h t' ht'
        · have : i = m := by omega
          subst this
          rw [show n + 1 + i = n + i + 1 by omega, h3]
          rw [h1] at ht'; simpa using ht'
      have h2 := h1
      rw [M.div_tok, ← hk0] at h2
      by_cases m0 : m = 0
      · -- the start token
        rw [ite_eq_left m0] at h2
        simp only [Option.some.injEq] at h2
        have hf : (tok (n + m + 1)).fam = M.fQS := by rw [h3, ← h2]
        have J' := J.mid T L (by rw [hf]; simp)
        rw [ite_eq_right (by rw [hf]; decide)] at J'
        refine ⟨⟨_, by rw [show m + 1 - (9 - k0) = 0 by omega]; exact J', fun d hd => absurd hd (by omega)⟩, ?_, Kn⟩
        rw [show n + (m + 1) = n + m + 1 by omega, h3, ← h2]
        unfold nextDigit
        rw [ite_eq_left rfl]
        show k0 = _
        split_ifs <;> omega
      · rw [ite_eq_right m0] at h2
        by_cases m1 : m ≤ 8 - k0
        · -- a digit token
          rw [ite_eq_left m1] at h2
          simp only [Option.some.injEq] at h2
          have q16 := M.quotDigit_lt op a b (k0 + (m - 1))
          have hf : (tok (n + m + 1)).fam = M.fQD := by rw [h3, ← h2]
          have J' := J.mid T L (by rw [hf]; simp)
          rw [ite_eq_right (by rw [hf]; decide)] at J'
          refine ⟨⟨_, by rw [show m + 1 - (9 - k0) = 0 by omega]; exact J', fun d hd1 hd2 => ?_⟩, ?_, Kn⟩
          · unfold digNext
            by_cases hd : m + 1 = d + 2
            · rw [ite_eq_left ⟨hf, hd⟩, h3, ← h2, show d = m - 1 by omega]
              show (16 * (k0 + (m - 1)) + M.quotDigit op a b (k0 + (m - 1))) % 16 = _
              omega
            · rw [ite_eq_right (fun h => hd h.2)]; exact hg d (by omega) hd2
          · rw [show n + (m + 1) = n + m + 1 by omega, h3, ← h2]
            unfold nextDigit
            rw [ite_eq_right (show ¬M.fQD = M.fQS by decide), ite_eq_left rfl]
            show (16 * (k0 + (m - 1)) + M.quotDigit op a b (k0 + (m - 1))) / 16 + 1 = _
            split_ifs <;> omega
        · -- a token of the result
          rw [ite_eq_right m1] at h2
          obtain ⟨t', h4, h5⟩ := valRec_inner x (i := m - (9 - k0)) (by omega)
          rw [h4] at h2
          simp only [Option.some.injEq] at h2
          have hf : (tok (n + m + 1)).fam = M.fV := by rw [h3, ← h2]; exact h5
          have J' := J.mid T L (by rw [hf]; simp)
          rw [ite_eq_left hf] at J'
          refine ⟨⟨_, by rw [show m + 1 - (9 - k0) = m - (9 - k0) + 1 by omega]; exact J', fun d hd1 hd2 => ?_⟩, ?_, Kn⟩
          · unfold digNext
            rw [ite_eq_right (fun h => by rw [hf] at h; exact absurd h.1 (by decide))]
            exact hg d (by omega) hd2
          · rw [show n + (m + 1) = n + m + 1 by omega, next_V hf, ite_eq_right (by omega)]
  refine ⟨fun i t ht => ?_, ?_⟩
  · have hi : i < 9 - k0 + (M.valRec x).length := by by_contra h; rw [List.getElem?_eq_none (by rw [total]; omega)] at ht; simp at ht
    obtain ⟨⟨g, J, hg⟩, e8, _⟩ := W i (by omega)
    rw [show n + 1 + i = n + i + 1 by omega]
    exact J.said T L G hop (by omega) (by omega) (by omega) hr (by omega) (fun h => absurd h notT)
      (fun _ _ _ => by rw [← ha, ← hb]; exact at' i g _ e8 hg) (by rw [tk]; exact ht)
  · obtain ⟨⟨g, J, _⟩, _⟩ := W (9 - k0) (by omega)
    exact ⟨g, by rw [Nat.sub_self] at J; exact J⟩

/-- One step of these operations that ends before position `N`: the model says its record, and the states hold the state after it. -/
theorem Inv.recordM {r : M.Step} (hr : M.stepM E s = some r) (hN : n + r.toks.length ≤ N) :
    (∀ i t, r.toks[i]? = some t → tok (n + 1 + i) = t) ∧ ∀ s', r.next = some s' → Inv E tok σ S (n + r.toks.length) s' 0 := by
  have one : ∀ {t0 : Tok}, r.toks = [t0] → n + r.toks.length ≤ N → tok (n + 1) = t0 ∧ ∀ i t, r.toks[i]? = some t → tok (n + 1 + i) = t := by
    intro t0 e hN
    have k0 : tok (n + 1) = t0 := I.saidM T L G hop hr (by rw [e] at hN; simp only [List.length_singleton] at hN; omega) (by rw [e]; rfl)
    refine ⟨k0, fun i t ht => ?_⟩
    rw [e] at ht
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; rw [← ht]; exact k0
    | succ i => simp at ht
  by_cases h63 : s.n = 63
  · -- the refresh of the counter
    have hs := hr
    unfold M.stepM at hs
    rw [ite_eq_left h63] at hs
    unfold M.step at hs
    rw [ite_eq_left h63] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    obtain ⟨k0, K⟩ := one rfl hN
    refine ⟨K, fun s' hs => ?_⟩
    simp only [Option.some.injEq] at hs; subst hs
    exact I.refresh T L k0
  have ops : M.opOf (E.rom s.pc) ∈ M.mulOps ∨ M.opOf (E.rom s.pc) ∈ M.divOps := by
    have : ∀ u ∈ mOps, u ∈ M.mulOps ∨ u ∈ M.divOps := by decide
    exact this _ hop
  rcases M.stepM_cases hr with h | ⟨_, hu, x, _, rfl⟩ | ⟨_, hu, rfl⟩
  · rw [M.step_none h63 ops] at h; simp at h
  · by_cases hrd : M.rdOf (E.rom s.pc) = 0
    · have e : M.finish s (M.rdOf (E.rom s.pc)) x = ⟨[⟨M.fNT, 0⟩], some s.next⟩ := by unfold M.finish; rw [ite_eq_left hrd]
      rw [e] at one hN ⊢
      obtain ⟨k0, K⟩ := one rfl hN
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      exact I.quiet T L (by rw [k0]) h63
    · have e : M.finish s (M.rdOf (E.rom s.pc)) x = ⟨M.valRec x, some (s.set (M.rdOf (E.rom s.pc)) x).next⟩ := by unfold M.finish; rw [ite_eq_right hrd]
      have K := I.walk_mul T L G hop hu hrd hr (by rw [e] at hN; exact hN)
      rw [e]
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      obtain ⟨g, J⟩ := I.toM
      exact J.ends T L hop h63 K
  · by_cases hrd : M.rdOf (E.rom s.pc) = 0
    · have e : M.finishDiv s (M.opOf (E.rom s.pc)) (M.rdOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc)))
          (divSpec (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc)))) = ⟨[⟨M.fNT, 0⟩], some s.next⟩ := by
        unfold M.finishDiv; rw [ite_eq_left hrd]
      rw [e] at one hN ⊢
      obtain ⟨k0, K⟩ := one rfl hN
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      exact I.quiet T L (by rw [k0]) h63
    · obtain ⟨K, g, J⟩ := I.walk_div T L G hop h63 hu hrd rfl rfl hr (by unfold M.finishDiv at hN; rw [ite_eq_right hrd] at hN; exact hN)
      generalize divSpec (M.opOf (E.rom s.pc)) (s.get (M.rs1Of (E.rom s.pc))) (s.get (M.rs2Of (E.rom s.pc))) = x at hr K ⊢
      generalize s.get (M.rs1Of (E.rom s.pc)) = a at hr K J ⊢
      generalize s.get (M.rs2Of (E.rom s.pc)) = b at hr K J ⊢
      have e : M.finishDiv s (M.opOf (E.rom s.pc)) (M.rdOf (E.rom s.pc)) a b x =
          ⟨M.digitRec (M.opOf (E.rom s.pc)) a b ++ M.valRec x, some (s.set (M.rdOf (E.rom s.pc)) x).next⟩ := by
        unfold M.finishDiv; rw [ite_eq_right hrd]
      rw [e]
      refine ⟨K, fun s' hs => ?_⟩
      simp only [Option.some.injEq] at hs; subst hs
      have ln := M.digitRec_length (M.opOf (E.rom s.pc)) a b
      show Inv E tok σ S (n + (M.digitRec (M.opOf (E.rom s.pc)) a b ++ M.valRec x).length) _ 0
      rw [List.length_append, ln, ← Nat.add_assoc]
      refine J.ends T L hop h63 fun i t ht => ?_
      have := K (9 - M.firstDigit (M.opOf (E.rom s.pc)) a b + i) t (by
        rw [List.getElem?_append_right (by rw [ln]; omega), ln, Nat.add_sub_cancel_left]; exact ht)
      rw [← this]; congr 1; omega

end

/-! ### any number of steps -/

/-- the operations that a run may contain: the base set, the multiplications and divisions, the shifted additions.  (Of the environment calls the machine's step leaves out the one that prints a character.) -/
def runOps : List ℕ := baseOps ++ mOps

/-- `Said E s l s'`: some steps of the machine lead from `s` to `s'` and write the tokens `l`; every instruction is one of the operations covered -/
inductive Said (E : M.Env) (s : M.State) : List Tok → M.State → Prop
  | start : Said E s [] s
  | step {l : List Tok} {t s' : M.State} {r : M.Step} (h : Said E s l t) (hop : M.opOf (E.rom t.pc) ∈ runOps) (hr : M.stepM E t = some r)
      (hn : r.next = some s') : Said E s (l ++ r.toks) s'

/-- a step of the machine without multiplication and division is one of these steps -/
theorem Said.base {E : M.Env} {s : M.State} {l : List Tok} {t s' : M.State} {r : M.Step} (h : Said E s l t) (hop : M.opOf (E.rom t.pc) ∈ baseOps)
    (hr : M.step E t = some r) (hn : r.next = some s') : Said E s (l ++ r.toks) s' := h.step (List.mem_append_left _ hop) (M.stepM_step hr) hn

/-- one step of any of these operations -/
theorem Inv.recordAll {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok σ N)
    {n : ℕ} {s : M.State} (I : Inv E tok σ S n s 0) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step} (hr : M.stepM E s = some r) (hN : n + r.toks.length ≤ N) :
    (∀ i t, r.toks[i]? = some t → tok (n + 1 + i) = t) ∧ ∀ s', r.next = some s' → Inv E tok σ S (n + r.toks.length) s' 0 := by
  rcases List.mem_append.mp hop with h | h
  · have nb : ∀ u ∈ baseOps, u ∉ M.mulOps ∧ u ∉ M.divOps := by decide
    rcases M.stepM_cases hr with hb | ⟨_, hu, _⟩ | ⟨_, hu, _⟩
    · exact I.record T L G h hb hN
    · exact absurd hu (nb _ h).1
    · exact absurd hu (nb _ h).2
  · exact I.recordM T L G h hr hN

/-- every token that a run of the machine writes exists -/
theorem Said.known {E : M.Env} {s : M.State} {l : List Tok} {s' : M.State} (h : Said E s l s') : ∀ t ∈ l, Known t := by
  induction h with
  | start => intro t ht; simp at ht
  | step h hop hr hn' ih =>
    intro t ht
    rcases List.mem_append.mp ht with h1 | h1
    · exact ih t h1
    · exact M.stepM_known hr t h1

/-- Any number of steps with the base instructions, multiplication, division and shifted additions whose records end at position `N` or before: after the
start token the model writes the records of the machine, and at their end its states hold the state of the machine. -/
theorem run_right {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok σ N)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hN : 3 + l.length ≤ N) :
    (∀ i t, l[i]? = some t → tok (4 + i) = t) ∧ Inv E tok σ S (3 + l.length) s 0 := by
  induction h with
  | start => exact ⟨fun i t ht => by simp at ht, Inv.start T L ha hn⟩
  | step h hop hr hn' ih =>
    rename_i l t s' r
    rw [List.length_append] at hN
    obtain ⟨K, I⟩ := ih (by omega)
    obtain ⟨K', I'⟩ := I.recordAll T L G hop hr (by omega)
    refine ⟨fun i t ht => ?_, by rw [List.length_append, ← Nat.add_assoc]; exact I' s' hn'⟩
    by_cases hi : i < l.length
    · rw [List.getElem?_append_left hi] at ht; exact K i t ht
    · rw [List.getElem?_append_right (by omega)] at ht
      have := K' _ t ht
      rwa [show 3 + l.length + 1 + (i - l.length) = 4 + i by omega] at this

/-- … and the next step, also when it ends the run with a fault -/
theorem run_next {tok : ℕ → Tok} {σ : Vals} {S : States} (T : Trace tok σ S) {E : M.Env} {s0 : M.State} (L : Loaded E s0 S) {N : ℕ} (G : Greedy tok σ N)
    (ha : s0.anchor < 65536) (hn : s0.n ≤ 63) {l : List Tok} {s : M.State} (h : Said E s0 l s) (hop : M.opOf (E.rom s.pc) ∈ runOps) {r : M.Step}
    (hr : M.stepM E s = some r) (hN : 3 + l.length + r.toks.length ≤ N) : ∀ i t, (l ++ r.toks)[i]? = some t → tok (4 + i) = t := by
  obtain ⟨K, I⟩ := run_right T L G ha hn h (by omega)
  obtain ⟨K', _⟩ := I.recordAll T L G hop hr hN
  intro i t ht
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at ht; exact K i t ht
  · rw [List.getElem?_append_right (by omega)] at ht
    have := K' _ t ht
    rwa [show 3 + l.length + 1 + (i - l.length) = 4 + i by omega] at this

end Chip
