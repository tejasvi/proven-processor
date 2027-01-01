/-
Chip.Says: what the literals of an AND gate say.  `Says σ lits p`: every literal is a number that a gate can work with, and all of them are 1
exactly when `p` holds.  The value of an AND gate is then `B p`, and lists of literals are put together piece by piece.
-/
import Chip.Sem

open scoped BigOperators

namespace Chip

/-- every literal of the list is an integer that is at most 1, and all of them are 1 exactly when `p` holds -/
structure Says (σ : Val) (lits : List Form) (p : Prop) : Prop where
  lit : ∀ l ∈ lits, Lit (ev σ l)
  iff : All σ lits ↔ p

namespace Says
variable {σ : Val}

theorem nil : Says σ [] True := ⟨by simp, by simp [All]⟩

theorem cons {f : Form} {l : List Form} {p q : Prop} [Decidable p] (hf : ev σ f = B p) (h : Says σ l q) : Says σ (f :: l) (p ∧ q) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · rw [hf]; exact Lit.b _
    · exact h.lit x hx
  · rw [all_cons, h.iff, hf, B_eq_one]

theorem one {f : Form} {p : Prop} [Decidable p] (hf : ev σ f = B p) : Says σ [f] p := by
  have := cons hf nil
  exact ⟨this.lit, by rw [this.iff]; simp⟩

theorem append {l m : List Form} {p q : Prop} (h : Says σ l p) (h' : Says σ m q) : Says σ (l ++ m) (p ∧ q) :=
  ⟨fun x hx => (List.mem_append.mp hx).elim (h.lit x) (h'.lit x), by rw [all_append, h.iff, h'.iff]⟩

theorem congr {l : List Form} {p q : Prop} (h : Says σ l p) (e : p ↔ q) : Says σ l q := ⟨h.lit, h.iff.trans e⟩

/-- the literals that spell `v` on `n` bits from bit `lo` -/
theorem spell (h0 : σ 0 = 1) {f : ℕ → Form} {m a : ℕ} (h : Bits σ f m a) (lo n v : ℕ) (hm : lo + n ≤ m) (hv : v < 2 ^ n) :
    Says σ (litsOf (row f lo n) v) (a / 2 ^ lo % 2 ^ n = v) := by
  refine ⟨lit_litsOf σ h0 _ (fun x hx => ?_) v, all_litsOf σ h0 f a n lo v hv fun i hi => h _ (by omega)⟩
  obtain ⟨i, hi, rfl⟩ := (mem_row n lo).mp hx
  exact h.bool (by omega)

/-- the complements of `n` bits from bit `lo` -/
theorem nots (h0 : σ 0 = 1) {f : ℕ → Form} {m a : ℕ} (h : Bits σ f m a) (lo n : ℕ) (hm : lo + n ≤ m) :
    Says σ (nots f lo n) (a / 2 ^ lo % 2 ^ n = 0) := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_row n lo).mp hx
    exact ((h.bool (by omega)).neg h0).lit
  · unfold Chip.nots
    rw [all_row]
    constructor
    · intro hh
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
      by_cases hi : i < n
      · have := hh i hi
        rw [ev_neg σ h0, h _ (by omega)] at this
        have : ¬a.testBit (lo + i) = true := by rw [← B_eq_zero]; linarith
        rw [Nat.add_comm i lo]; simp [this]
      · simp [hi]
    · intro hh i hi
      have := congrArg (fun x => x.testBit i) hh
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, hi, decide_true, Bool.true_and] at this
      rw [ev_neg σ h0, h _ (by omega), Nat.add_comm lo i, this]; simp [B]

end Says

/-- the value of an AND gate, from what its literals say -/
theorem Says.gate {σ : Val} (h0 : σ 0 = 1) {lits : List Form} {p : Prop} [Decidable p] (h : Says σ lits p) (c : ℤ) :
    evS σ (tAnd lits c) = 2 * (c * B p) := by
  rw [evS_tAnd σ h0 lits c _ h.lit, ev_cst σ h0, B_congr h.iff]; push_cast; ring

/-- the mark of operation `v`, when `u` is the operation -/
theorem Says.mark_at {σ : Val} {u : ℕ} (h : Mark σ u) (v : ℕ) (hv : v < 59) : ev σ (uf v) = B (u = v) := by
  rw [h v hv]; exact B_congr eq_comm

/-- the complement of a literal -/
theorem Says.ev_not {σ : Val} (h0 : σ 0 = 1) {f : Form} {p : Prop} [Decidable p] (h : ev σ f = B p) : ev σ (neg f) = B (¬p) := by
  rw [ev_neg σ h0, h, B_not]

/-- the value that a node defines -/
theorem Says.eqns_get {σ : Val} {ns : List Node} (E : Eqns σ ns) {d : ℕ} {us : List U} (h : (⟨d, us, 0⟩ : Node) ∈ ns) : σ d = evS σ us / 2 := by
  have := E _ h
  simpa [Eqn] using this

/-- in a sum over the values that a small number can have, only the term of its value counts -/
theorem Says.sum_pick (n s : ℕ) (hs : s < n) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℚ) (hf : ∀ t, t < n → f t = 2 * B (P t ∧ s = t)) :
    ∑ t ∈ Finset.range n, f t = 2 * B (P s) := by
  rw [Finset.sum_eq_single s]
  · rw [hf s hs]; congr 1; apply B_congr; simp
  · intro t ht hne
    rw [hf t (Finset.mem_range.mp ht), B_false fun h => hne h.2.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hs) h

end Chip
