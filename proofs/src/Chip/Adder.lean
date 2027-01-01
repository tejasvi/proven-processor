/-
Chip.Adder: what the adders of the processor compute, for all values.

An adder works in two stages.  The first stage looks at each digit (base 16) alone: from the sum of the two digits it makes a generate
bit (the sum is at least 16), a propagate bit (the sum is 15) and the four bits of the sum modulo 16.  The second stage finds out
whether a carry enters a digit (some lower digit generates one and all digits in between propagate it) and flips the digit bits that the
carry changes.  A first stage holds several sums for each digit, one for each mode of the adder; literals choose at most one of them.
-/
import Chip.Sem

open scoped BigOperators

namespace Chip

/-! ### reading single nodes -/

/-- a node whose units add up to twice `q` has the value `q` -/
theorem Eqn.val {σ : Val} {d : ℕ} {us : List U} {q : ℚ} (h : Eqn σ ⟨d, us, 0⟩) (hq : evS σ us = 2 * q) : σ d = q := by
  have h' : σ d = evS σ us / 2 ^ (0 + 1) := h
  rw [h', hq]; norm_num

/-- the equations of a family of node lists are those of its members -/
theorem Eqns.cat {σ : Val} {n : ℕ} {f : ℕ → List Node} : Eqns σ (cat n f) ↔ ∀ k, k < n → Eqns σ (f k) := by
  constructor
  · intro h k hk x hx
    exact h x ((mem_cat n).mpr ⟨k, hk, hx⟩)
  · intro h x hx
    obtain ⟨k, hk, hx⟩ := (mem_cat n).mp hx
    exact h k hk x hx

theorem Eqns.of_mem {σ : Val} {l m : List Node} (h : Eqns σ m) (hl : ∀ x ∈ l, x ∈ m) : Eqns σ l := fun x hx => h x (hl x hx)

/-- the gate `c * AND(lits)` -/
theorem evS_and {σ : Val} (h0 : σ 0 = 1) {lits : List Form} (c : ℤ) (h : ∀ l ∈ lits, Lit (ev σ l)) :
    evS σ (tAnd lits c) = 2 * (c * B (All σ lits)) := by
  rw [evS_tAnd σ h0 _ _ _ h, ev_cst σ h0]; push_cast; ring

theorem evS_and1 {σ : Val} (h0 : σ 0 = 1) {lits : List Form} (h : ∀ l ∈ lits, Lit (ev σ l)) :
    evS σ (tAnd lits) = 2 * B (All σ lits) := by
  rw [evS_and h0 1 h]; push_cast; ring

theorem B_all_append (σ : Val) (l m : List Form) : B (All σ (l ++ m)) = B (All σ l) * B (All σ m) := by
  rw [← B_and]; exact B_congr (all_append σ l m)

theorem B_all_single {σ : Val} {f : Form} {p : Prop} [Decidable p] (h : ev σ f = B p) : B (All σ [f]) = B p := by
  apply B_congr; rw [all_cons, h, B_eq_one]; simp [All]

/-! ### a list of sums of which at most one is chosen -/

/-- one entry of a first stage: its sum is an integer in `[0, hi]`, its literals are integers that are at most one -/
def Entry (σ : Val) (hi : ℕ) (e : Form × List Form) : Prop :=
  (∃ y : ℕ, ev σ e.1 = y ∧ y ≤ hi) ∧ ∀ f ∈ e.2, Lit (ev σ f)

/-- no entry of the list is chosen: every entry has a literal that is not 1 -/
def Idle (σ : Val) (hi : ℕ) (l : List (Form × List Form)) : Prop := ∀ e ∈ l, Entry σ hi e ∧ ¬All σ e.2

/-- exactly one entry of the list is chosen (all its literals are 1), and its sum is `s` -/
def Sel (σ : Val) (hi s : ℕ) (l : List (Form × List Form)) : Prop :=
  ∃ l₁ e l₂, l = l₁ ++ e :: l₂ ∧ Idle σ hi l₁ ∧ Idle σ hi l₂ ∧ Entry σ hi e ∧ All σ e.2 ∧ ev σ e.1 = s

theorem Sel.le {σ : Val} {hi s : ℕ} {l : List (Form × List Form)} (h : Sel σ hi s l) : s ≤ hi := by
  obtain ⟨_, e, _, _, _, _, ⟨⟨y, hy, hy'⟩, _⟩, _, hs⟩ := h
  have : y = s := by rw [hs] at hy; exact_mod_cast hy.symm
  omega

theorem Idle.nil (σ : Val) (hi : ℕ) : Idle σ hi [] := by simp [Idle]

theorem Idle.cons {σ : Val} {hi : ℕ} {e : Form × List Form} {l : List (Form × List Form)} (he : Entry σ hi e) (hn : ¬All σ e.2)
    (h : Idle σ hi l) : Idle σ hi (e :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨he, hn⟩
  · exact h x hx

/-- the first entry is chosen, the others are not -/
theorem Sel.head {σ : Val} {hi s : ℕ} {e : Form × List Form} {l : List (Form × List Form)} (he : Entry σ hi e) (hA : All σ e.2)
    (hs : ev σ e.1 = s) (h : Idle σ hi l) : Sel σ hi s (e :: l) :=
  ⟨[], e, l, rfl, Idle.nil σ hi, h, he, hA, hs⟩

/-- the first entry is not chosen, one of the others is -/
theorem Sel.tail {σ : Val} {hi s : ℕ} {e : Form × List Form} {l : List (Form × List Form)} (he : Entry σ hi e) (hn : ¬All σ e.2)
    (h : Sel σ hi s l) : Sel σ hi s (e :: l) := by
  obtain ⟨l₁, x, l₂, rfl, h1, h2, hx⟩ := h
  exact ⟨e :: l₁, x, l₂, rfl, Idle.cons he hn h1, h2, hx⟩

/-- gates that are off for an entry that is not chosen add up to nothing in an idle list -/
theorem evS_idle {σ : Val} {hi : ℕ} {F : Form × List Form → List U} {v : ℕ → ℚ}
    (hF : ∀ e (y : ℕ), Entry σ hi e → ev σ e.1 = y → y ≤ hi → evS σ (F e) = 2 * (v y * B (All σ e.2)))
    {l : List (Form × List Form)} (h : Idle σ hi l) : evS σ (l.map F).flatten = 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.flatten_cons, evS_append, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    obtain ⟨he, hn⟩ := h e List.mem_cons_self
    obtain ⟨y, hy, hy'⟩ := he.1
    rw [hF e y he hy hy', B_false hn]; ring

/-- if one entry is chosen, the gates give the function of its sum -/
theorem evS_sel {σ : Val} {hi s : ℕ} {F : Form × List Form → List U} {v : ℕ → ℚ}
    (hF : ∀ e (y : ℕ), Entry σ hi e → ev σ e.1 = y → y ≤ hi → evS σ (F e) = 2 * (v y * B (All σ e.2)))
    {l : List (Form × List Form)} (h : Sel σ hi s l) : evS σ (l.map F).flatten = 2 * v s := by
  have hle := h.le
  obtain ⟨l₁, e, l₂, rfl, h1, h2, he, hA, hs⟩ := h
  rw [List.map_append, List.flatten_append, evS_append, evS_idle hF h1, List.map_cons, List.flatten_cons, evS_append, evS_idle hF h2,
    hF e s he hs hle, B_true hA]
  ring

/-! ### the first stage -/

theorem genU_eq (hi : ℤ) (l : List (Form × List Form)) : genU l hi = (l.map fun e => tGe e.1 16 0 hi 1 e.2).flatten := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl

theorem propU_eq (hi : ℤ) (l : List (Form × List Form)) : propU l hi = (l.map fun e => tEq e.1 15 0 hi 1 e.2).flatten := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl

theorem digU_eq (hi b : ℕ) (l : List (Form × List Form)) :
    digU l hi b = (l.map fun e => flips e.1 0 hi (fun θ => θ % 16) hi b e.2).flatten := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl

theorem gen_gate {σ : Val} (h0 : σ 0 = 1) (hi : ℕ) (e : Form × List Form) (y : ℕ) (he : Entry σ hi e) (hy : ev σ e.1 = y) (hy' : y ≤ hi) :
    evS σ (tGe e.1 16 0 hi 1 e.2) = 2 * (B (16 ≤ y) * B (All σ e.2)) := by
  rw [evS_tGe σ h0 e.1 16 0 hi 1 e.2 he.2 (y : ℤ) (by exact_mod_cast hy) (by omega) (by exact_mod_cast hy') (by norm_num), ← B_and]
  rw [Int.cast_one, one_mul]
  congr 1; apply B_congr
  exact and_congr_left' (by omega)

theorem prop_gate {σ : Val} (h0 : σ 0 = 1) (hi : ℕ) (e : Form × List Form) (y : ℕ) (he : Entry σ hi e) (hy : ev σ e.1 = y) (hy' : y ≤ hi) :
    evS σ (tEq e.1 15 0 hi 1 e.2) = 2 * (B (y = 15) * B (All σ e.2)) := by
  rw [evS_tEq σ h0 e.1 15 0 hi 1 e.2 he.2 (y : ℤ) (by exact_mod_cast hy) (by omega) (by exact_mod_cast hy'), ← B_and]
  rw [Int.cast_one, one_mul]
  congr 1; apply B_congr
  exact and_congr_left' (by omega)

theorem dig_gate {σ : Val} (h0 : σ 0 = 1) (hi : ℕ) {b : ℕ} (hb : b < 4) (e : Form × List Form) (y : ℕ) (he : Entry σ hi e)
    (hy : ev σ e.1 = y) (hy' : y ≤ hi) :
    evS σ (flips e.1 0 hi (fun θ => θ % 16) hi b e.2) = 2 * (B (y.testBit b = true) * B (All σ e.2)) := by
  rw [evS_flips σ h0 e.1 hi (fun θ => θ % 16) b e.2 he.2 y hy hy']
  congr 2
  have e1 : y % 16 / 2 ^ b % 2 = y / 2 ^ b % 2 := by
    have := Nat.testBit_mod_two_pow y 4 b
    rw [decide_eq_true hb, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at this
    have hh := decide_eq_decide.mp this
    have a1 := Nat.mod_two_eq_zero_or_one (y % 2 ^ 4 / 2 ^ b)
    have a2 := Nat.mod_two_eq_zero_or_one (y / 2 ^ b)
    rw [show (16 : ℕ) = 2 ^ 4 from rfl]
    omega
  simp only [e1]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ b) with h | h <;> simp [B, h]

/-- first stage, one entry chosen: the generate bit, the propagate bit and the four digit bits of its sum -/
theorem stage1_sel {σ : Val} (h0 : σ 0 = 1) {base hi k s : ℕ} {forms : ℕ → List (Form × List Form)}
    (h : Eqns σ (stage1 base forms hi k)) (hs : Sel σ hi s (forms k)) :
    σ (gId base k) = B (16 ≤ s) ∧ σ (pId base k) = B (s = 15) ∧ ∀ b, b < 4 → σ (dId base k b) = B (s.testBit b = true) := by
  unfold stage1 at h
  refine ⟨?_, ?_, ?_⟩
  · apply Eqn.val (h _ (by simp only [List.mem_cons, true_or]) : Eqn σ ⟨gId base k, genU (forms k) hi, 0⟩)
    rw [genU_eq]; exact evS_sel (gen_gate h0 hi) hs
  · apply Eqn.val (h _ (by simp only [List.mem_cons, true_or, or_true]) : Eqn σ ⟨pId base k, propU (forms k) hi, 0⟩)
    rw [propU_eq]; exact evS_sel (prop_gate h0 hi) hs
  · intro b hb
    have : Eqn σ ⟨dId base k b, digU (forms k) hi b, 0⟩ := by
      apply h
      interval_cases b <;> simp only [List.mem_cons, true_or, or_true]
    apply Eqn.val this
    rw [digU_eq]; exact evS_sel (dig_gate h0 hi hb) hs

/-- first stage, no entry chosen: all six bits are 0 -/
theorem stage1_idle {σ : Val} (h0 : σ 0 = 1) {base hi k : ℕ} {forms : ℕ → List (Form × List Form)}
    (h : Eqns σ (stage1 base forms hi k)) (hs : Idle σ hi (forms k)) :
    σ (gId base k) = 0 ∧ σ (pId base k) = 0 ∧ ∀ b, b < 4 → σ (dId base k b) = 0 := by
  unfold stage1 at h
  refine ⟨?_, ?_, ?_⟩
  · apply Eqn.val (h _ (by simp only [List.mem_cons, true_or]) : Eqn σ ⟨gId base k, genU (forms k) hi, 0⟩)
    rw [genU_eq, evS_idle (gen_gate h0 hi) hs]; ring
  · apply Eqn.val (h _ (by simp only [List.mem_cons, true_or, or_true]) : Eqn σ ⟨pId base k, propU (forms k) hi, 0⟩)
    rw [propU_eq, evS_idle (prop_gate h0 hi) hs]; ring
  · intro b hb
    have : Eqn σ ⟨dId base k b, digU (forms k) hi b, 0⟩ := by
      apply h
      interval_cases b <;> simp only [List.mem_cons, true_or, or_true]
    apply Eqn.val this
    rw [digU_eq, evS_idle (dig_gate h0 hi hb) hs]; ring

/-! ### numbers written with digits that may exceed 15 -/

/-- the number whose digits in base 16 are `s 0, …, s (n - 1)`; a digit may be larger than 15 -/
def num (s : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, s k * 16 ^ k

theorem num_zero (s : ℕ → ℕ) : num s 0 = 0 := by simp [num]
theorem num_succ (s : ℕ → ℕ) (n : ℕ) : num s (n + 1) = num s n + s n * 16 ^ n := by simp [num, Finset.sum_range_succ]

/-- with a lowest digit up to 31 and the others up to 30, at most one is carried into every place -/
theorem num_lt {s : ℕ → ℕ} {n : ℕ} (h31 : ∀ k, k < n → s k ≤ 31) (h30 : ∀ k, 0 < k → k < n → s k ≤ 30) :
    ∀ k, k ≤ n → num s k < 2 * 16 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [num_zero]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    rw [num_succ, pow_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · have := h31 0 (by omega); simp [num_zero] at *; omega
    · have := Nat.mul_le_mul_right (16 ^ k) (h30 k hp (by omega))
      omega

/-- a carry leaves place `k` when its digit is at least 16, or when it is 15 and a carry enters it -/
theorem carry_step {s : ℕ → ℕ} {k : ℕ} (h : num s k < 2 * 16 ^ k) :
    16 ^ (k + 1) ≤ num s (k + 1) ↔ (16 ^ k ≤ num s k ∧ s k = 15) ∨ 16 ≤ s k := by
  rw [num_succ, pow_succ]
  constructor
  · intro hh
    by_contra hn
    have h15 : s k ≤ 15 := by omega
    rcases Nat.lt_or_ge (s k) 15 with hl | hl
    · have := Nat.mul_le_mul_right (16 ^ k) (show s k ≤ 14 by omega); omega
    · have e : s k = 15 := by omega
      have : ¬16 ^ k ≤ num s k := fun x => hn (Or.inl ⟨x, e⟩)
      rw [e] at hh; omega
  · rintro (⟨a, e⟩ | hh)
    · rw [e]; omega
    · have := Nat.mul_le_mul_right (16 ^ k) hh; omega

/-- digit `k` of the sum: the digit sum plus the carry, modulo 16 -/
theorem num_digit (s : ℕ → ℕ) {k n : ℕ} (hk : k < n) : num s n / 16 ^ k % 16 = (num s k / 16 ^ k + s k) % 16 := by
  have hP : 0 < 16 ^ k := by positivity
  induction n, hk using Nat.le_induction with
  | base => rw [num_succ, Nat.add_mul_div_right _ _ hP]
  | succ n hn ih =>
    have e : s n * 16 ^ n = s n * 16 ^ (n - k - 1) * 16 * 16 ^ k := by
      have : 16 ^ n = 16 ^ (n - k - 1) * 16 * 16 ^ k := by
        rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      rw [this]; ring
    rw [num_succ, e, Nat.add_mul_div_right _ _ hP, Nat.add_mul_mod_self_right, ih]

/-- bit `b` of digit `k` of a number -/
theorem testBit_digit (a k : ℕ) {b : ℕ} (hb : b < 4) : a.testBit (4 * k + b) = (a / 16 ^ k % 16).testBit b := by
  rw [show (16 : ℕ) ^ k = 2 ^ (4 * k) by rw [pow_mul]; norm_num, show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, decide_eq_true hb, Bool.true_and, Nat.add_comm]

/-- adding one flips exactly the bits below which all bits are 1 -/
theorem testBit_succ_digit : ∀ s, s < 16 → ∀ b, b < 4 →
    ((s + 1) % 16).testBit b = xor (s.testBit b) (decide (∀ i, i < b → s.testBit i = true)) := by decide

/-- the bits of a digit after the carry, from the bits before it -/
theorem testBit_carry (s c : ℕ) (hc : c ≤ 1) {b : ℕ} (hb : b < 4) :
    ((c + s) % 16).testBit b = true ↔ ¬(s.testBit b = true ↔ (c = 1 ∧ ∀ i, i < b → s.testBit i = true)) := by
  have low : ∀ i, i < 4 → (s % 16).testBit i = s.testBit i := by
    intro i hi
    rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · rw [Nat.zero_add, low b hb]; simp
  · have h1 := testBit_succ_digit (s % 16) (Nat.mod_lt _ (by norm_num)) b hb
    have h2 : (∀ i, i < b → (s % 16).testBit i = true) ↔ ∀ i, i < b → s.testBit i = true :=
      forall_congr' fun i => imp_congr_right fun hi => by rw [low i (by omega)]
    rw [Nat.mod_add_mod, low b hb, Nat.add_comm s 1] at h1
    rw [h1]
    simp only [h2, true_and]
    by_cases p : s.testBit b = true <;> by_cases q : ∀ i, i < b → s.testBit i = true <;> simp [p, q]

/-! ### the second stage -/

section second
variable {σ : Val} {g p : ℕ → Form} {d : ℕ → ℕ → Form} {s : ℕ → ℕ} {n : ℕ}

/-- the literals of a carry source are literals -/
theorem lit_carrySrc (hg : ∀ k, k < n → Lit (ev σ (g k))) (hp : ∀ k, k < n → Lit (ev σ (p k))) {k j : ℕ} (hk : k ≤ n) (hj : j < k) :
    ∀ f ∈ carrySrc g p k j, Lit (ev σ f) := by
  intro f hf
  unfold carrySrc at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hg j (by omega)
  · obtain ⟨i, hi, rfl⟩ := (mem_row _ _).mp hf
    exact hp _ (by omega)

/-- a carry made in place `j` enters place `k + 1` when it enters place `k` and place `k` propagates it -/
theorem all_carrySrc_succ {k j : ℕ} (hj : j < k) : All σ (carrySrc g p (k + 1) j) ↔ All σ (carrySrc g p k j) ∧ ev σ (p k) = 1 := by
  unfold carrySrc
  rw [all_cons, all_cons, all_row, all_row, and_assoc]
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i hi => h i (by omega), ?_⟩, fun h i hi => ?_⟩
  · have := h (k - (j + 1)) (by omega)
    rwa [show j + 1 + (k - (j + 1)) = k by omega] at this
  · rcases Nat.lt_or_ge i (k - (j + 1)) with hi' | hi'
    · exact h.1 i hi'
    · rw [show j + 1 + i = k by omega]; exact h.2

/-- the carry chain: of the sources of a carry into place `k` one is on if the digits below make a number of at least `16 ^ k`, and none
otherwise -/
theorem carry_sum (hg : ∀ k, k < n → ev σ (g k) = B (16 ≤ s k)) (hp : ∀ k, k < n → ev σ (p k) = B (s k = 15))
    (h31 : ∀ k, k < n → s k ≤ 31) (h30 : ∀ k, 0 < k → k < n → s k ≤ 30) :
    ∀ k, k ≤ n → ∑ j ∈ Finset.range k, B (All σ (carrySrc g p k j)) = B (16 ^ k ≤ num s k) := by
  intro k
  induction k with
  | zero => intro _; rw [Finset.sum_range_zero, B_false]; simp [num_zero]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have e1 : ∀ j ∈ Finset.range k, B (All σ (carrySrc g p (k + 1) j)) = B (All σ (carrySrc g p k j)) * B (s k = 15) := by
      intro j hj
      rw [← B_and]; apply B_congr
      rw [all_carrySrc_succ (Finset.mem_range.mp hj), hp k (by omega), B_eq_one]
    have e2 : B (All σ (carrySrc g p (k + 1) k)) = B (16 ≤ s k) := by
      apply B_congr
      unfold carrySrc
      rw [all_cons, hg k (by omega), B_eq_one, Nat.sub_self]
      simp [row, All]
    rw [Finset.sum_range_succ, Finset.sum_congr rfl e1, ← Finset.sum_mul, ih, e2, ← B_and,
      B_congr (carry_step (num_lt h31 h30 k (by omega)))]
    by_cases a : 16 ≤ s k
    · rw [B_true a, B_false (by rintro ⟨_, x⟩; omega), B_true (Or.inr a)]; ring
    · rw [B_false a, add_zero]; apply B_congr; simp [a]

/-- result bit `b` of place `k` is the digit bit, flipped when a carry enters and all lower digit bits are 1 -/
theorem evS_resBit (h0 : σ 0 = 1) {k b : ℕ} {C D L : Prop} [Decidable C] [Decidable D] [Decidable L]
    (hsrc : ∀ j, j < k → ∀ f ∈ carrySrc g p k j, Lit (ev σ f))
    (hC : ∑ j ∈ Finset.range k, B (All σ (carrySrc g p k j)) = B C) (hD : ev σ (d k b) = B D)
    (hl : ∀ i, i < b → Lit (ev σ (d k i))) (hL : (∀ i, i < b → ev σ (d k i) = 1) ↔ L) :
    evS σ (resBit g p d k b) = 2 * B (¬(D ↔ C ∧ L)) := by
  have hlow : B (All σ (row (d k) 0 b)) = B L := by
    apply B_congr; rw [all_row, ← hL]; simp only [Nat.zero_add]
  have hllow : ∀ f ∈ row (d k) 0 b, Lit (ev σ f) := by
    intro f hf; obtain ⟨i, hi, rfl⟩ := (mem_row _ _).mp hf; rw [Nat.zero_add]; exact hl i hi
  have hD' : ev σ (neg (d k b)) = B (¬D) := by rw [ev_neg σ h0, hD, B_not]
  have hterm : ∀ j ∈ Finset.range k, evS σ (tAnd (carrySrc g p k j ++ row (d k) 0 b ++ [neg (d k b)]) ++
      tAnd (carrySrc g p k j ++ row (d k) 0 b ++ [d k b]) (-1)) = B (All σ (carrySrc g p k j)) * (2 * (B L * (1 - 2 * B D))) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [evS_append, evS_and1 h0, evS_and h0, B_all_append, B_all_append, B_all_append, B_all_append, hlow, B_all_single hD,
      B_all_single hD', B_not]
    · push_cast; ring
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact (List.mem_append.mp hf).elim (hsrc j hj f) (hllow f)
      · rw [List.mem_singleton.mp hf, hD]; exact Lit.b _
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact (List.mem_append.mp hf).elim (hsrc j hj f) (hllow f)
      · rw [List.mem_singleton.mp hf, hD']; exact Lit.b _
  unfold resBit
  rw [evS_append, evS_and1 h0 (by simp only [List.mem_singleton, forall_eq]; rw [hD]; exact Lit.b _), B_all_single hD, evS_cat,
    Finset.sum_congr rfl hterm, ← Finset.sum_mul, hC]
  by_cases a1 : C <;> by_cases a2 : D <;> by_cases a3 : L <;> (simp [B, a1, a2, a3]; try norm_num)

/-- the carry out of the top place -/
theorem evS_carryOut (h0 : σ 0 = 1) {C : Prop} [Decidable C] (hsrc : ∀ j, j < n → ∀ f ∈ carrySrc g p n j, Lit (ev σ f))
    (hC : ∑ j ∈ Finset.range n, B (All σ (carrySrc g p n j)) = B C) : evS σ (carryOut g p n) = 2 * B C := by
  unfold carryOut
  rw [evS_cat, Finset.sum_congr rfl (g := fun j => 2 * B (All σ (carrySrc g p n j))) fun j hj => evS_and1 h0 (hsrc j (Finset.mem_range.mp hj)),
    ← Finset.mul_sum, hC]

end second

/-- the equations of a second stage, one for each result bit and one for the carry -/
theorem eqns_stage2 {σ : Val} {base cout n : ℕ} {res : ℕ → ℕ} (h : Eqns σ (stage2 base res cout n)) :
    (∀ k, k < n → ∀ b, b < 4 → Eqn σ ⟨res (4 * k + b), resBit (fun k => dim (gId base k)) (fun k => dim (pId base k))
      (fun k b => dim (dId base k b)) k b, 0⟩) ∧
    Eqn σ ⟨cout, carryOut (fun k => dim (gId base k)) (fun k => dim (pId base k)) n, 0⟩ := by
  unfold stage2 at h
  rw [Eqns.append, Eqns.cat] at h
  refine ⟨fun k hk b hb => ?_, h.2 _ (List.mem_singleton.mpr rfl)⟩
  have := h.1 (4 * k + b) (by omega) _ (List.mem_singleton.mpr rfl)
  rwa [show (4 * k + b) / 4 = k by omega, show (4 * k + b) % 4 = b by omega] at this

/-- the second stage, from the generate, propagate and digit bits of the sums `s 0, …, s (n - 1)`: the bits of the whole sum, and its
carry.  The lowest sum may reach 31, the others 30. -/
theorem stage2_active {σ : Val} (h0 : σ 0 = 1) {base cout n : ℕ} {res : ℕ → ℕ} {s : ℕ → ℕ} (h : Eqns σ (stage2 base res cout n))
    (hg : ∀ k, k < n → σ (gId base k) = B (16 ≤ s k)) (hp : ∀ k, k < n → σ (pId base k) = B (s k = 15))
    (hd : ∀ k, k < n → ∀ b, b < 4 → σ (dId base k b) = B ((s k).testBit b = true))
    (h31 : ∀ k, k < n → s k ≤ 31) (h30 : ∀ k, 0 < k → k < n → s k ≤ 30) :
    (∀ i, i < 4 * n → σ (res i) = B ((∑ k ∈ Finset.range n, s k * 16 ^ k).testBit i = true)) ∧
      σ cout = B (16 ^ n ≤ ∑ k ∈ Finset.range n, s k * 16 ^ k) := by
  change (∀ i, i < 4 * n → σ (res i) = B ((num s n).testBit i = true)) ∧ σ cout = B (16 ^ n ≤ num s n)
  obtain ⟨hr, hc⟩ := eqns_stage2 h
  have hg' : ∀ k, k < n → ev σ (dim (gId base k)) = B (16 ≤ s k) := fun k hk => by rw [ev_dim]; exact hg k hk
  have hp' : ∀ k, k < n → ev σ (dim (pId base k)) = B (s k = 15) := fun k hk => by rw [ev_dim]; exact hp k hk
  have hd' : ∀ k, k < n → ∀ b, b < 4 → ev σ (dim (dId base k b)) = B ((s k).testBit b = true) := fun k hk b hb => by
    rw [ev_dim]; exact hd k hk b hb
  have chain := carry_sum (g := fun k => dim (gId base k)) (p := fun k => dim (pId base k)) hg' hp' h31 h30
  have src : ∀ k, k ≤ n → ∀ j, j < k → ∀ f ∈ carrySrc (fun k => dim (gId base k)) (fun k => dim (pId base k)) k j, Lit (ev σ f) :=
    fun k hk j hj => lit_carrySrc (fun k hk => by rw [hg' k hk]; exact Lit.b _) (fun k hk => by rw [hp' k hk]; exact Lit.b _) hk hj
  refine ⟨fun i hi => ?_, hc.val (evS_carryOut h0 (src n le_rfl) (chain n le_rfl))⟩
  have hk : i / 4 < n := by omega
  have hb : i % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have ei : 4 * (i / 4) + i % 4 = i := Nat.div_add_mod i 4
  have hv := (hr (i / 4) hk (i % 4) hb).val (evS_resBit h0 (src _ hk.le) (chain _ hk.le) (hd' _ hk _ hb)
    (fun j hj => by simp only [hd' _ hk j (by omega)]; exact Lit.b _)
    (L := ∀ j, j < i % 4 → (s (i / 4)).testBit j = true)
    (forall_congr' fun j => imp_congr_right fun hj => by simp only [hd' _ hk j (by omega), B_eq_one]))
  rw [ei] at hv
  rw [hv]; apply B_congr
  have hlt := num_lt h31 h30 (i / 4) hk.le
  have hP : 0 < 16 ^ (i / 4) := by positivity
  have hq : num s (i / 4) / 16 ^ (i / 4) ≤ 1 := by
    have := (Nat.div_lt_iff_lt_mul hP).mpr hlt; omega
  have hq1 : num s (i / 4) / 16 ^ (i / 4) = 1 ↔ 16 ^ (i / 4) ≤ num s (i / 4) := by
    have := Nat.div_pos_iff (a := num s (i / 4)) (b := 16 ^ (i / 4))
    constructor
    · intro e; exact (this.mp (by omega)).2
    · intro e; have := this.mpr ⟨hP, e⟩; omega
  conv_rhs => rw [← ei, testBit_digit _ _ hb, num_digit s hk, testBit_carry _ _ hq hb, hq1]

/-- the second stage when all generate, propagate and digit bits are 0: every result and the carry are 0 -/
theorem stage2_idle {σ : Val} (h0 : σ 0 = 1) {base cout n : ℕ} {res : ℕ → ℕ} (h : Eqns σ (stage2 base res cout n))
    (hg : ∀ k, k < n → σ (gId base k) = 0) (hp : ∀ k, k < n → σ (pId base k) = 0)
    (hd : ∀ k, k < n → ∀ b, b < 4 → σ (dId base k b) = 0) : (∀ i, i < 4 * n → σ (res i) = 0) ∧ σ cout = 0 := by
  have key := stage2_active (s := fun _ => 0) h0 h (fun k hk => by rw [hg k hk, B_false (by norm_num)])
    (fun k hk => by rw [hp k hk, B_false (by norm_num)]) (fun k hk b hb => by rw [hd k hk b hb, B_false (by simp)])
    (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
  simp only [Nat.zero_mul, Finset.sum_const_zero] at key
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [key.1 i hi, B_false (by simp)]
  · rw [key.2, B_false]; have : 0 < 16 ^ n := by positivity
    omega

/-! ### the two stages together -/

/-- an adder of `n` digits in which one entry of every digit is chosen, with the sums `s k`: the result bits are those of the whole sum
and the carry says that it does not fit.  The lowest sum may reach 31, the others 30: then at most one is carried into every place. -/
theorem adder_active {σ : Val} (h0 : σ 0 = 1) {base cout n hi : ℕ} {res : ℕ → ℕ} {forms : ℕ → List (Form × List Form)} {s : ℕ → ℕ}
    (hhi : hi ≤ 31) (h1 : ∀ k, k < n → Eqns σ (stage1 base forms hi k)) (h2 : Eqns σ (stage2 base res cout n))
    (hs : ∀ k, k < n → Sel σ hi (s k) (forms k)) (h30 : ∀ k, 0 < k → k < n → s k ≤ 30) :
    (∀ i, i < 4 * n → σ (res i) = B ((∑ k ∈ Finset.range n, s k * 16 ^ k).testBit i = true)) ∧
      σ cout = B (16 ^ n ≤ ∑ k ∈ Finset.range n, s k * 16 ^ k) :=
  stage2_active h0 h2 (fun k hk => (stage1_sel h0 (h1 k hk) (hs k hk)).1) (fun k hk => (stage1_sel h0 (h1 k hk) (hs k hk)).2.1)
    (fun k hk => (stage1_sel h0 (h1 k hk) (hs k hk)).2.2) (fun k hk => (hs k hk).le.trans hhi) h30

/-- the same for sums of at most 30 -/
theorem adder_active30 {σ : Val} (h0 : σ 0 = 1) {base cout n hi : ℕ} {res : ℕ → ℕ} {forms : ℕ → List (Form × List Form)} {s : ℕ → ℕ}
    (hhi : hi ≤ 30) (h1 : ∀ k, k < n → Eqns σ (stage1 base forms hi k)) (h2 : Eqns σ (stage2 base res cout n))
    (hs : ∀ k, k < n → Sel σ hi (s k) (forms k)) :
    (∀ i, i < 4 * n → σ (res i) = B ((∑ k ∈ Finset.range n, s k * 16 ^ k).testBit i = true)) ∧
      σ cout = B (16 ^ n ≤ ∑ k ∈ Finset.range n, s k * 16 ^ k) :=
  adder_active h0 (by omega) h1 h2 hs fun k _ hk => (hs k hk).le.trans hhi

/-- an adder in which no entry is chosen: all results and the carry are 0 -/
theorem adder_idle {σ : Val} (h0 : σ 0 = 1) {base cout n hi : ℕ} {res : ℕ → ℕ} {forms : ℕ → List (Form × List Form)}
    (h1 : ∀ k, k < n → Eqns σ (stage1 base forms hi k)) (h2 : Eqns σ (stage2 base res cout n))
    (hs : ∀ k, k < n → Idle σ hi (forms k)) : (∀ i, i < 4 * n → σ (res i) = 0) ∧ σ cout = 0 :=
  stage2_idle h0 h2 (fun k hk => (stage1_idle h0 (h1 k hk) (hs k hk)).1) (fun k hk => (stage1_idle h0 (h1 k hk) (hs k hk)).2.1)
    (fun k hk => (stage1_idle h0 (h1 k hk) (hs k hk)).2.2)

/-! ### digits of numbers -/

/-- digit `k` of `a` in base 16 -/
def hex (a k : ℕ) : ℕ := a / 16 ^ k % 16

theorem hex_le (a k : ℕ) : hex a k ≤ 15 := by
  have : a / 16 ^ k % 16 < 16 := Nat.mod_lt _ (by norm_num)
  unfold hex; omega

theorem num_add (s t : ℕ → ℕ) (n : ℕ) : num (fun k => s k + t k) n = num s n + num t n := by
  simp only [num, Nat.add_mul, Finset.sum_add_distrib]

/-- the digits of a number make up the number -/
theorem num_hex (a n : ℕ) : num (hex a) n = a % 16 ^ n := by
  induction n with
  | zero => simp [num_zero, Nat.mod_one]
  | succ n ih => rw [num_succ, ih, hex, pow_succ, Nat.mod_mul, Nat.mul_comm]

/-- the digits subtracted from 15 make up the number subtracted from `16 ^ n - 1` -/
theorem num_hexInv (a n : ℕ) : num (fun k => 15 - hex a k) n + a % 16 ^ n + 1 = 16 ^ n := by
  induction n with
  | zero => simp [num_zero, Nat.mod_one]
  | succ n ih =>
    have h1 := hex_le a n
    have h2 : (15 - hex a n) * 16 ^ n + hex a n * 16 ^ n = 15 * 16 ^ n := by rw [← Nat.add_mul]; congr 1; omega
    have h3 : a % 16 ^ (n + 1) = a % 16 ^ n + hex a n * 16 ^ n := by rw [hex, pow_succ, Nat.mod_mul, Nat.mul_comm]
    rw [num_succ, h3, pow_succ]; omega

/-- a one in the lowest place only -/
theorem num_one {n : ℕ} (hn : 0 < n) : num (fun k => if k = 0 then 1 else 0) n = 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [num]
  | succ n hn ih => rw [num_succ, ih, ite_eq_right (by omega)]; simp

theorem ev_hex {σ : Val} {f : ℕ → Form} {n a : ℕ} (h : Bits σ f n a) (k : ℕ) (hk : 4 * k + 4 ≤ n) : ev σ (nib f k) = (hex a k : ℚ) :=
  ev_nib h k hk

theorem ev_hexInv {σ : Val} (h0 : σ 0 = 1) {f : ℕ → Form} {n a : ℕ} (h : Bits σ f n a) (k : ℕ) (hk : 4 * k + 4 ≤ n) :
    ev σ (nibInv f k) = ((15 - hex a k : ℕ) : ℚ) := ev_nibInv h0 h k hk

theorem ev_carryIn {σ : Val} (h0 : σ 0 = 1) (k : ℕ) : ev σ (carryIn k) = ((if k = 0 then 1 else 0 : ℕ) : ℚ) := by
  unfold carryIn
  by_cases hk : k = 0
  · subst hk; rw [ite_eq_left rfl]; simp [ev_cst σ h0]
  · have : Nat.beq k 0 = false := by
      cases hh : Nat.beq k 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hk
    rw [this, Bool.cond_false, ite_eq_right hk]; simp

/-! ### entries with one literal -/

theorem entry_single {σ : Val} {hi y : ℕ} {z l : Form} (hz : ev σ z = (y : ℚ)) (hy : y ≤ hi) (hl : Lit (ev σ l)) : Entry σ hi (z, [l]) :=
  ⟨⟨y, hz, hy⟩, by simpa using hl⟩

theorem all_single {σ : Val} {f : Form} (h : ev σ f = 1) : All σ [f] := by simpa [All] using h

theorem not_all_single {σ : Val} {f : Form} (h : ev σ f = 0) : ¬All σ [f] := by
  intro hh; have := hh f (List.mem_singleton.mpr rfl); rw [h] at this; norm_num at this

/-- the lowest 32 bits of a number are the bits of its remainder -/
theorem bits_mod {σ : Val} {f : ℕ → Form} {n a : ℕ} (h : ∀ i, i < n → ev σ (f i) = B (a.testBit i = true)) : Bits σ f n (a % 2 ^ n) := by
  intro i hi
  rw [h i hi, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

/-- a row of zeros holds the number 0 -/
theorem bits_zero {σ : Val} {f : ℕ → Form} {n : ℕ} (h : ∀ i, i < n → ev σ (f i) = 0) : Bits σ f n 0 := by
  intro i hi
  rw [h i hi, B_false (by simp)]

/-! ### the main adder -/

/-- the operations that add the constant of the instruction to the first register -/
def opsADDI : List ℕ := [uADDI, uLB, uLH, uLW, uLBU, uLHU, uSB, uSH, uSW, uJALR]
/-- the operations that subtract the second register from the first -/
def opsSUB : List ℕ := [uSUB, uSLT, uSLTU, uBEQ, uBNE, uBLT, uBGE, uBLTU, uBGEU]
/-- the operations that subtract the constant from the first register -/
def opsSUBI : List ℕ := [uSLTI, uSLTIU]

theorem eqns_add1 {σ : Val} (h : Eqns σ nodes10) : ∀ k, k < 8 → Eqns σ (stage1 addBase addForms 31 k) :=
  Eqns.cat.mp (h.of_mem fun x hx => by simp only [nodes10, List.mem_append, hx, true_or, or_true])

theorem eqns_add2 {σ : Val} (h : Eqns σ nodes12) : Eqns σ (stage2 addBase rId coutId 8) :=
  h.of_mem fun x hx => by simp only [nodes12, List.mem_append, hx, true_or, or_true]

/-- the main adder in all its modes: the sums of digits that it chooses decide the result -/
theorem main_adder_aux {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {s : ℕ → ℕ} {t : ℕ}
    (hs : ∀ k, k < 8 → Sel σ 31 (s k) (addForms k)) (h30 : ∀ k, 0 < k → k < 8 → s k ≤ 30) (ht : num s 8 = t) :
    Bits σ rf 32 (t % 2 ^ 32) ∧ σ coutId = B (2 ^ 32 ≤ t) := by
  have key := adder_active h0 (le_refl 31) (eqns_add1 h10) (eqns_add2 h12) hs h30
  change (∀ i, i < 4 * 8 → σ (rId i) = B ((num s 8).testBit i = true)) ∧ σ coutId = B (16 ^ 8 ≤ num s 8) at key
  rw [ht] at key
  exact ⟨bits_mod fun i hi => by unfold rf; rw [ev_dim]; exact key.1 i (by omega), key.2⟩

/-- the digit sum of an adding mode -/
theorem ev_plus {σ : Val} {f g : ℕ → Form} {n x y : ℕ} (hf : Bits σ f n x) (hg : Bits σ g n y) {k : ℕ} (hk : 4 * k + 4 ≤ n) :
    ev σ (nib f k ++ nib g k) = ((hex x k + hex y k : ℕ) : ℚ) := by
  rw [ev_append, ev_hex hf k hk, ev_hex hg k hk, Nat.cast_add]

/-- the digit sum of a subtracting mode: the complement of the digit, and a one in the lowest place -/
theorem ev_minus {σ : Val} (h0 : σ 0 = 1) {f g : ℕ → Form} {n x y : ℕ} (hf : Bits σ f n x) (hg : Bits σ g n y) {k : ℕ} (hk : 4 * k + 4 ≤ n) :
    ev σ (nib f k ++ nibInv g k ++ carryIn k) = ((hex x k + (15 - hex y k) + (if k = 0 then 1 else 0) : ℕ) : ℚ) := by
  rw [ev_append, ev_append, ev_hex hf k hk, ev_hexInv h0 hg k hk, ev_carryIn h0, Nat.cast_add, Nat.cast_add]

theorem entry_plus {σ : Val} {f g : ℕ → Form} {l : Form} {n x y : ℕ} (hf : Bits σ f n x) (hg : Bits σ g n y) (hl : Bool01 σ l) {k : ℕ}
    (hk : 4 * k + 4 ≤ n) {hi : ℕ} (hhi : 30 ≤ hi) : Entry σ hi (nib f k ++ nib g k, [l]) :=
  entry_single (ev_plus hf hg hk) (by have := hex_le x k; have := hex_le y k; omega) hl.lit

theorem entry_minus {σ : Val} (h0 : σ 0 = 1) {f g : ℕ → Form} {l : Form} {n x y : ℕ} (hf : Bits σ f n x) (hg : Bits σ g n y)
    (hl : Bool01 σ l) {k : ℕ} (hk : 4 * k + 4 ≤ n) : Entry σ 31 (nib f k ++ nibInv g k ++ carryIn k, [l]) :=
  entry_single (ev_minus h0 hf hg hk) (by have := hex_le x k; have := hex_le y k; split_ifs <;> omega) hl.lit

/-- the digits of a sum -/
theorem num_plus {n x y : ℕ} (hx : x < 16 ^ n) (hy : y < 16 ^ n) : num (fun k => hex x k + hex y k) n = x + y := by
  rw [num_add, num_hex, num_hex, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- the digits of a difference: the complement of `y` plus one is `16 ^ n - y` -/
theorem num_minus {n x y : ℕ} (hn : 0 < n) (hx : x < 16 ^ n) (hy : y < 16 ^ n) :
    num (fun k => hex x k + (15 - hex y k) + (if k = 0 then 1 else 0)) n = x + (16 ^ n - y) := by
  have h1 := num_hexInv y n
  rw [Nat.mod_eq_of_lt hy] at h1
  rw [num_add (fun k => hex x k + (15 - hex y k)) (fun k => if k = 0 then 1 else 0), num_add, num_hex, num_one hn, Nat.mod_eq_of_lt hx]
  omega

/-- first mode of the main adder: the sum of the two registers -/
theorem adder_ADD {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 1) (e2 : ev σ mdADDI = 0) (e3 : ev σ mdSUB = 0) (e4 : ev σ mdSUBI = 0) :
    Bits σ rf 32 ((a + b) % 2 ^ 32) ∧ σ coutId = B (2 ^ 32 ≤ a + b) := by
  refine main_adder_aux h0 h10 h12 (s := fun k => hex a k + hex b k) (fun k hk => ?_) (fun k _ _ => ?_) (num_plus (n := 8) ha hb)
  · exact Sel.head (entry_plus hA hB (Or.inr e1) (by omega) (by norm_num)) (all_single e1) (ev_plus hA hB (by omega))
      (Idle.cons (entry_plus hA hI (Or.inl e2) (by omega) (by norm_num)) (not_all_single e2)
        (Idle.cons (entry_minus h0 hA hB (Or.inl e3) (by omega)) (not_all_single e3)
          (Idle.cons (entry_minus h0 hA hI (Or.inl e4) (by omega)) (not_all_single e4) (Idle.nil _ _))))
  · have := hex_le a k; have := hex_le b k; omega

/-- second mode of the main adder: the sum of the first register and the constant -/
theorem adder_ADDI {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : ℕ} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 0) (e2 : ev σ mdADDI = 1) (e3 : ev σ mdSUB = 0) (e4 : ev σ mdSUBI = 0) :
    Bits σ rf 32 ((a + c) % 2 ^ 32) ∧ σ coutId = B (2 ^ 32 ≤ a + c) := by
  refine main_adder_aux h0 h10 h12 (s := fun k => hex a k + hex c k) (fun k hk => ?_) (fun k _ _ => ?_) (num_plus (n := 8) ha hc)
  · exact Sel.tail (entry_plus hA hB (Or.inl e1) (by omega) (by norm_num)) (not_all_single e1)
      (Sel.head (entry_plus hA hI (Or.inr e2) (by omega) (by norm_num)) (all_single e2) (ev_plus hA hI (by omega))
        (Idle.cons (entry_minus h0 hA hB (Or.inl e3) (by omega)) (not_all_single e3)
          (Idle.cons (entry_minus h0 hA hI (Or.inl e4) (by omega)) (not_all_single e4) (Idle.nil _ _))))
  · have := hex_le a k; have := hex_le c k; omega

/-- third mode of the main adder: the first register minus the second; the carry says that nothing is borrowed -/
theorem adder_SUB {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 0) (e2 : ev σ mdADDI = 0) (e3 : ev σ mdSUB = 1) (e4 : ev σ mdSUBI = 0) :
    Bits σ rf 32 ((a + (2 ^ 32 - b)) % 2 ^ 32) ∧ σ coutId = B (b ≤ a) := by
  have key := main_adder_aux h0 h10 h12 (s := fun k => hex a k + (15 - hex b k) + (if k = 0 then 1 else 0))
    (t := a + (2 ^ 32 - b)) (fun k hk => ?_) (fun k _ _ => ?_) (num_minus (n := 8) (by norm_num) ha hb)
  · exact ⟨key.1, key.2.trans (B_congr (by omega))⟩
  · exact Sel.tail (entry_plus hA hB (Or.inl e1) (by omega) (by norm_num)) (not_all_single e1)
      (Sel.tail (entry_plus hA hI (Or.inl e2) (by omega) (by norm_num)) (not_all_single e2)
        (Sel.head (entry_minus h0 hA hB (Or.inr e3) (by omega)) (all_single e3) (ev_minus h0 hA hB (by omega))
          (Idle.cons (entry_minus h0 hA hI (Or.inl e4) (by omega)) (not_all_single e4) (Idle.nil _ _))))
  · have := hex_le a k; rw [ite_eq_right (by omega)]; omega

/-- fourth mode of the main adder: the first register minus the constant; the carry says that nothing is borrowed -/
theorem adder_SUBI {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : ℕ} (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 0) (e2 : ev σ mdADDI = 0) (e3 : ev σ mdSUB = 0) (e4 : ev σ mdSUBI = 1) :
    Bits σ rf 32 ((a + (2 ^ 32 - c)) % 2 ^ 32) ∧ σ coutId = B (c ≤ a) := by
  have key := main_adder_aux h0 h10 h12 (s := fun k => hex a k + (15 - hex c k) + (if k = 0 then 1 else 0))
    (t := a + (2 ^ 32 - c)) (fun k hk => ?_) (fun k _ _ => ?_) (num_minus (n := 8) (by norm_num) ha hc)
  · exact ⟨key.1, key.2.trans (B_congr (by omega))⟩
  · exact Sel.tail (entry_plus hA hB (Or.inl e1) (by omega) (by norm_num)) (not_all_single e1)
      (Sel.tail (entry_plus hA hI (Or.inl e2) (by omega) (by norm_num)) (not_all_single e2)
        (Sel.tail (entry_minus h0 hA hB (Or.inl e3) (by omega)) (not_all_single e3)
          (Sel.head (entry_minus h0 hA hI (Or.inr e4) (by omega)) (all_single e4) (ev_minus h0 hA hI (by omega)) (Idle.nil _ _))))
  · have := hex_le a k; rw [ite_eq_right (by omega)]; omega

/-- the main adder when no mode is set: every bit of the result and the carry are 0 -/
theorem adder_none {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a b c : ℕ}
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (e1 : ev σ mdADD = 0) (e2 : ev σ mdADDI = 0) (e3 : ev σ mdSUB = 0) (e4 : ev σ mdSUBI = 0) :
    Bits σ rf 32 0 ∧ σ coutId = 0 := by
  have key := adder_idle h0 (eqns_add1 h10) (eqns_add2 h12) fun k hk =>
    Idle.cons (entry_plus hA hB (Or.inl e1) (by omega) (by norm_num)) (not_all_single e1)
      (Idle.cons (entry_plus hA hI (Or.inl e2) (by omega) (by norm_num)) (not_all_single e2)
        (Idle.cons (entry_minus h0 hA hB (Or.inl e3) (by omega)) (not_all_single e3)
          (Idle.cons (entry_minus h0 hA hI (Or.inl e4) (by omega)) (not_all_single e4) (Idle.nil _ _))))
  exact ⟨bits_zero fun i hi => by unfold rf; rw [ev_dim]; exact key.1 i (by omega), key.2⟩

/-! ### the main adder for one operation -/

theorem ev_mdADD {σ : Val} {u : ℕ} (h : Mark σ u) : ev σ mdADD = B (u = uADD) := by
  unfold mdADD; rw [h uADD (by decide)]; exact B_congr eq_comm
theorem ev_mdADDI {σ : Val} {u : ℕ} (h : Mark σ u) : ev σ mdADDI = B (u ∈ opsADDI) := ev_anyOf h opsADDI (by decide) (by decide)
theorem ev_mdSUB {σ : Val} {u : ℕ} (h : Mark σ u) : ev σ mdSUB = B (u ∈ opsSUB) := ev_anyOf h opsSUB (by decide) (by decide)
theorem ev_mdSUBI {σ : Val} {u : ℕ} (h : Mark σ u) : ev σ mdSUBI = B (u ∈ opsSUBI) := ev_anyOf h opsSUBI (by decide) (by decide)

/-- the operations of the four modes are different ones -/
theorem ops_disjoint : uADD ∉ opsADDI ∧ uADD ∉ opsSUB ∧ uADD ∉ opsSUBI ∧ (∀ u ∈ opsADDI, u ≠ uADD ∧ u ∉ opsSUB ∧ u ∉ opsSUBI) ∧
    (∀ u ∈ opsSUB, u ≠ uADD ∧ u ∉ opsADDI ∧ u ∉ opsSUBI) ∧ ∀ u ∈ opsSUBI, u ≠ uADD ∧ u ∉ opsADDI ∧ u ∉ opsSUB := by decide

/-- ADD -/
theorem adder_uADD {σ : Val} {a b c : ℕ} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ uADD) :
    Bits σ rf 32 ((a + b) % 2 ^ 32) ∧ σ coutId = B (2 ^ 32 ≤ a + b) :=
  adder_ADD h0 h10 h12 ha hb hA hB hI (by rw [ev_mdADD hm, B_true rfl]) (by rw [ev_mdADDI hm, B_false ops_disjoint.1])
    (by rw [ev_mdSUB hm, B_false ops_disjoint.2.1]) (by rw [ev_mdSUBI hm, B_false ops_disjoint.2.2.1])

/-- ADDI, the loads, the stores and JALR -/
theorem adder_opsADDI {σ : Val} {u a b c : ℕ} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12)
    (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ u) (hu : u ∈ opsADDI) :
    Bits σ rf 32 ((a + c) % 2 ^ 32) ∧ σ coutId = B (2 ^ 32 ≤ a + c) :=
  have d := ops_disjoint.2.2.2.1 u hu
  adder_ADDI h0 h10 h12 ha hc hA hB hI (by rw [ev_mdADD hm, B_false d.1]) (by rw [ev_mdADDI hm, B_true hu])
    (by rw [ev_mdSUB hm, B_false d.2.1]) (by rw [ev_mdSUBI hm, B_false d.2.2])

/-- SUB, SLT, SLTU and the branches -/
theorem adder_opsSUB {σ : Val} {u a b c : ℕ} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ u) (hu : u ∈ opsSUB) :
    Bits σ rf 32 ((a + (2 ^ 32 - b)) % 2 ^ 32) ∧ σ coutId = B (b ≤ a) :=
  have d := ops_disjoint.2.2.2.2.1 u hu
  adder_SUB h0 h10 h12 ha hb hA hB hI (by rw [ev_mdADD hm, B_false d.1]) (by rw [ev_mdADDI hm, B_false d.2.1])
    (by rw [ev_mdSUB hm, B_true hu]) (by rw [ev_mdSUBI hm, B_false d.2.2])

/-- SLTI and SLTIU -/
theorem adder_opsSUBI {σ : Val} {u a b c : ℕ} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12)
    (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c) (hm : Mark σ u) (hu : u ∈ opsSUBI) :
    Bits σ rf 32 ((a + (2 ^ 32 - c)) % 2 ^ 32) ∧ σ coutId = B (c ≤ a) :=
  have d := ops_disjoint.2.2.2.2.2 u hu
  adder_SUBI h0 h10 h12 ha hc hA hB hI (by rw [ev_mdADD hm, B_false d.1]) (by rw [ev_mdADDI hm, B_false d.2.1])
    (by rw [ev_mdSUB hm, B_false d.2.2]) (by rw [ev_mdSUBI hm, B_true hu])

/-- every other operation: the result and the carry are 0 -/
theorem adder_others {σ : Val} {u a b c : ℕ} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12)
    (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b)
    (hI : Bits σ imm 32 c) (hm : Mark σ u) (hu : u ∉ uADD :: (opsADDI ++ opsSUB ++ opsSUBI)) : Bits σ rf 32 0 ∧ σ coutId = 0 := by
  simp only [List.mem_cons, List.mem_append, not_or] at hu
  exact adder_none h0 h10 h12 hA hB hI (by rw [ev_mdADD hm, B_false hu.1]) (by rw [ev_mdADDI hm, B_false hu.2.1.1])
    (by rw [ev_mdSUB hm, B_false hu.2.1.2]) (by rw [ev_mdSUBI hm, B_false hu.2.2])

/-! ### the second address adder -/

theorem eqns_ea1 {σ : Val} (h : Eqns σ nodes10) : ∀ k, k < 4 → Eqns σ (stage1 eaBase eaForms 30 k) :=
  Eqns.cat.mp (h.of_mem fun x hx => by simp only [nodes10, List.mem_append, hx, true_or, or_true])

theorem eqns_ea2 {σ : Val} (h : Eqns σ nodes12) : Eqns σ (stage2 eaBase eabId (eabId 16) 4) :=
  h.of_mem fun x hx => by simp only [nodes12, List.mem_append, hx, true_or]

/-- the second address adder serves only the two digit operations BLD and BSCAN: without their marks all its results are 0 -/
theorem ea_idle {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a : ℕ} (hA : Bits σ A 32 a)
    (hj : ∀ j, j < 7 → Bool01 σ (dim (jbinId j))) (e1 : ev σ (uf uBLD) = 0) (e2 : ev σ (uf uBSCAN) = 0) :
    ∀ i, i ≤ 16 → σ (eabId i) = 0 := by
  have hbeq : ∀ i, Nat.blt i 7 = true ↔ i < 7 := fun i => by rw [Nat.blt_eq]
  obtain ⟨x, _, hx⟩ := exists_bits σ notj 16 fun i _ => by
    unfold notj
    cases h : Nat.blt i 7
    · rw [Bool.cond_false]; exact Or.inr (by rw [ev_cst σ h0]; norm_num)
    · rw [Bool.cond_true]; exact (hj i ((hbeq i).mp h)).neg h0
  obtain ⟨y, _, hy⟩ := exists_bits σ jj 16 fun i _ => by
    unfold jj
    cases h : Nat.blt i 7
    · rw [Bool.cond_false]; exact Or.inl (ev_nil σ)
    · rw [Bool.cond_true]; exact hj i ((hbeq i).mp h)
  have hA' : Bits σ A 16 a := hA.mono (by norm_num)
  have key := adder_idle h0 (eqns_ea1 h10) (eqns_ea2 h12) fun k hk =>
    Idle.cons (entry_plus hA' hx (Or.inl e1) (by omega) le_rfl) (not_all_single e1)
      (Idle.cons (entry_plus hA' hy (Or.inl e2) (by omega) le_rfl) (not_all_single e2) (Idle.nil _ _))
  intro i hi
  rcases Nat.lt_or_ge i 16 with h | h
  · exact key.1 i (by omega)
  · rw [show i = 16 by omega]; exact key.2

/-- the same for an operation other than BLD and BSCAN -/
theorem ea_others {σ : Val} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12) {a u : ℕ} (hA : Bits σ A 32 a)
    (hj : ∀ j, j < 7 → Bool01 σ (dim (jbinId j))) (hm : Mark σ u) (h1 : u ≠ uBLD) (h2 : u ≠ uBSCAN) :
    ∀ i, i ≤ 16 → σ (eabId i) = 0 :=
  ea_idle h0 h10 h12 hA hj (by rw [hm uBLD (by decide), B_false (Ne.symm h1)]) (by rw [hm uBSCAN (by decide), B_false (Ne.symm h2)])

/-- the effective address is the result of the main adder as long as the second address adder gives 0 -/
theorem ea_bits {σ : Val} {r : ℕ} (hR : Bits σ rf 32 r) (hE : ∀ i, i ≤ 16 → σ (eabId i) = 0) : Bits σ EA 32 r := by
  intro i hi
  unfold EA
  cases h : Nat.blt i 15
  · rw [Bool.cond_false]; exact hR i hi
  · rw [Bool.cond_true, ev_append, ev_dim, hE i (by rw [Nat.blt_eq] at h; omega), add_zero]; exact hR i hi

/-- the effective address of the loads, the stores and JALR: the first register plus the constant -/
theorem ea_opsADDI {σ : Val} {u a b c : ℕ} (h0 : σ 0 = 1) (h10 : Eqns σ nodes10) (h12 : Eqns σ nodes12)
    (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hA : Bits σ A 32 a) (hB : Bits σ Bf 32 b) (hI : Bits σ imm 32 c)
    (hj : ∀ j, j < 7 → Bool01 σ (dim (jbinId j))) (hm : Mark σ u) (hu : u ∈ opsADDI) : Bits σ EA 32 ((a + c) % 2 ^ 32) := by
  have hd : ∀ v ∈ opsADDI, v ≠ uBLD ∧ v ≠ uBSCAN := by decide
  exact ea_bits (adder_opsADDI h0 h10 h12 ha hc hA hB hI hm hu).1 (ea_others h0 h10 h12 hA hj hm (hd u hu).1 (hd u hu).2)

end Chip
