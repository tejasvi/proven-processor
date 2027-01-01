/-
Sha.Main: the whole program on the plain machine: for every message of at most 55 bytes it stops after 4,733 steps, and its last eight instructions load the digest.
-/
import Sha.Loop3

namespace Sha

open Step32 (Reg Inst State)

/-! ### the start -/

/-- **The start of the program for the message `m`**: the program stands in the code memory and the constants in the read-only data, the first 64 bytes of the memory are the padded message, and the
program counter points to the first word.  Nothing is said about the registers and the other memory. -/
structure Starts (m : List Byte) (s : State) : Prop where
  pc : s.pc = 0x40000
  code : ∀ i w, program[i]? = some w → s.load32 (BitVec.ofNat 32 (0x40000 + 4 * i)) = w
  table : ∀ i w, constants[i]? = some w → s.load32 (BitVec.ofNat 32 (0x20000 + 4 * i)) = w
  block : ∀ n, n < 64 → s.mem (BitVec.ofNat 32 n) = (pad m).getD n 0

theorem can_load {ρ : Reg → Word} {rd rs1 : Reg} {o : BitVec 12} {n : ℕ} (h : get ρ rs1 + sx o = adr n) (h4 : n % 4 = 0) (hn : n < 0x8000 ∨ 0x20000 ≤ n ∧ n < 0x40000) :
    can (.load .word false rd rs1 o) ρ := by
  show (get ρ rs1 + sx o).toNat % 4 = 0 ∧ ((get ρ rs1 + sx o).toNat < 0x8000 ∨ 0x20000 ≤ (get ρ rs1 + sx o).toNat ∧ (get ρ rs1 + sx o).toNat < 0x40000)
  rw [h]; exact load_ok h4 hn

section
variable {l : List Byte}

/-- the first three instructions -/
theorem phase0 {s : State} (pc : s.pc = at' 0) (F : Fixed s.mem) (block : ∀ n, n < 64 → s.mem (adr n) = l.getD n 0) : ∃ t, Step32.run 3 s = some t ∧ Inv1 l 0 t := by
  obtain ⟨ρ, p, m⟩ := s
  simp only at pc F block
  subst pc
  have b := run_seg F.code pre1 0 ρ (by decide +kernel) ⟨trivial, trivial, trivial, trivial⟩
  have e5 : effs m pre1 ρ 5 = adr 0 := by show (0 : Word) + sx 0 = _; decide
  have e6 : effs m pre1 ρ 6 = adr 64 := by show (0 : Word) + sx 0x40 = _; decide
  have e8 : effs m pre1 ρ 8 = adr 0x20000 := by show (0x20#20 ++ 0#12 : Word) = _; decide
  exact ⟨_, b, rfl, F, e5, e6, e8, fun j hj => absurd hj (by omega), fun n _ h => block n h⟩

/-- between the first two loops -/
theorem phase2 {s : State} (I : Inv1 l 16 s) : ∃ t, Step32.run 1 s = some t ∧ Inv2 (wordAt l) 16 t := by
  obtain ⟨ρ, p, m⟩ := s
  obtain ⟨pc, F, h5, h6, h8, old, _⟩ := I
  simp only at pc F h5 h6 h8 old
  rw [ite_eq_right (by omega)] at pc
  subst pc
  have b := run_seg F.code pre2 16 ρ (by decide +kernel) ⟨trivial, trivial⟩
  have e6 : effs m pre2 ρ 6 = adr 256 := by show (0 : Word) + sx 0x100 = _; decide
  exact ⟨_, b, rfl, F, h5, e6, h8, fun j hj => by rw [W_first _ hj]; exact old j hj⟩

theorem H_at {m : Word → Byte} (F : Fixed m) {k : ℕ} (hk : k < 8) : word m (adr (0x20000 + 256 + 4 * k)) = H.getD k 0 := by
  have kl : K.length = 64 := by decide
  have hl : H.length = 8 := by decide
  have := F.table (64 + k) (H.getD k 0) (by
    unfold constants
    rw [List.getElem?_append_right (by omega), kl, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
  rwa [show 0x20000 + 4 * (64 + k) = 0x20000 + 256 + 4 * k by ring] at this

/-- between the last two loops: the starting values -/
theorem phase4 {M : ℕ → Word} {s : State} (I : Inv2 M 64 s) : ∃ t, Step32.run 9 s = some t ∧ Inv3 M 0 t := by
  obtain ⟨ρ, p, m⟩ := s
  obtain ⟨pc, F, h5, h6, h8, old⟩ := I
  simp only at pc F h5 h6 h8 old
  rw [ite_eq_right (by omega)] at pc
  subst pc
  have a : ∀ (o : BitVec 12) (k : ℕ), k < 8 → sx o = adr (256 + 4 * k) → ρ 8 + sx o = adr (0x20000 + 256 + 4 * k) := fun o k hk e => by rw [h8, e, adr_add]; congr 1; omega
  have a0 := a 0x100 0 (by omega) (by decide)
  have a1 := a 0x104 1 (by omega) (by decide)
  have a2 := a 0x108 2 (by omega) (by decide)
  have a3 := a 0x10c 3 (by omega) (by decide)
  have a4 := a 0x110 4 (by omega) (by decide)
  have a5 := a 0x114 5 (by omega) (by decide)
  have a6 := a 0x118 6 (by omega) (by decide)
  have a7 := a 0x11c 7 (by omega) (by decide)
  have c : ∀ (rd : Reg) (o : BitVec 12) (k : ℕ), k < 8 → ρ 8 + sx o = adr (0x20000 + 256 + 4 * k) → can (.load .word false rd 8 o) ρ := fun rd o k hk e =>
    can_load (n := 0x20000 + 256 + 4 * k) e (by omega) (Or.inr (by omega))
  have cs : cans m pre3 ρ := ⟨c 10 _ 0 (by omega) a0, c 11 _ 1 (by omega) a1, c 12 _ 2 (by omega) a2, c 13 _ 3 (by omega) a3, c 14 _ 4 (by omega) a4, c 15 _ 5 (by omega) a5, c 16 _ 6 (by omega) a6,
    c 17 _ 7 (by omega) a7, trivial, trivial⟩
  have b := run_seg F.code pre3 45 ρ (by decide +kernel) cs
  have e5 : effs m pre3 ρ 5 = adr 0 := by show (0 : Word) + sx 0 = _; decide
  have v : vars (effs m pre3 ρ) = start := by
    have : vars (effs m pre3 ρ) = ⟨word m (ρ 8 + sx 0x100), word m (ρ 8 + sx 0x104), word m (ρ 8 + sx 0x108), word m (ρ 8 + sx 0x10c), word m (ρ 8 + sx 0x110), word m (ρ 8 + sx 0x114),
      word m (ρ 8 + sx 0x118), word m (ρ 8 + sx 0x11c)⟩ := rfl
    rw [this, a0, a1, a2, a3, a4, a5, a6, a7, H_at F (by omega), H_at F (by omega), H_at F (by omega), H_at F (by omega), H_at F (by omega), H_at F (by omega), H_at F (by omega), H_at F (by omega)]; rfl
  exact ⟨_, b, rfl, F, e5, h6, h8, old, v⟩

end

/-! ### the digest: add the starting values and store -/

/-- register a0 + j -/
def ra (j : ℕ) : Reg := BitVec.ofNat 5 (10 + j)
theorem ra_ne {i j : ℕ} (hi : i < 8) (hj : j < 8) (h : i ≠ j) : ra i ≠ ra j := by
  unfold ra; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
theorem ra_low {j : ℕ} (hj : j < 8) : ra j ≠ 0 ∧ ra j ≠ 7 ∧ ra j ≠ 8 := by interval_cases j <;> decide

theorem eight_get (v : Eight) (ρ : Reg → Word) (h : vars ρ = v) {j : ℕ} (hj : j < 8) : ρ (ra j) = v.words.getD j 0 := by
  subst h; interval_cases j <;> rfl

/-- After `k` of the eight sums.  `R`: the working variables behind the last round; `D`: the digest. -/
structure Inv4 (R D : ℕ → Word) (k : ℕ) (s : State) : Prop where
  pc : s.pc = at' (103 + 3 * k)
  fixed : Fixed s.mem
  r8 : s.reg 8 = adr 0x20000
  regs : ∀ j, j < 8 → s.reg (ra j) = if j < k then D j else R j
  mem : ∀ j, j < k → word s.mem (adr (256 + 4 * j)) = D j

/-- the three instructions of each sum -/
theorem sums_at : ∀ k, k < 8 → insts[103 + 3 * k]? = some (.load .word false 7 8 (BitVec.ofNat 12 (256 + 4 * k))) ∧ insts[103 + 3 * k + 1]? = some (.op .add (ra k) (ra k) 7) ∧
    insts[103 + 3 * k + 2]? = some (.store .word 0 (ra k) (BitVec.ofNat 12 (256 + 4 * k))) := by decide +kernel
theorem offs_at : ∀ k, k < 8 → sx (BitVec.ofNat 12 (256 + 4 * k)) = adr (256 + 4 * k) := by decide

theorem once4 {R D : ℕ → Word} (hD : ∀ j, j < 8 → D j = H.getD j 0 + R j) (k : ℕ) (s : State) (hk : k < 8) (I : Inv4 R D k s) : ∃ t, Step32.run 3 s = some t ∧ Inv4 R D (k + 1) t := by
  obtain ⟨ρ, pc, m⟩ := s
  obtain ⟨hpc, F, h8, regs, mem⟩ := I
  simp only at hpc F h8 regs mem
  subst hpc
  obtain ⟨i0, i1, i2⟩ := sums_at k hk
  obtain ⟨n0, n7, n8⟩ := ra_low hk
  have off := offs_at k hk
  have ad : get ρ 8 + sx (BitVec.ofNat 12 (256 + 4 * k)) = adr (0x20000 + 256 + 4 * k) := by
    show ρ 8 + _ = _; rw [h8, off, adr_add]; congr 1; omega
  have s0 := step_at F.code i0 ρ
  rw [exec_can (can_load ad (by omega) (Or.inr (by omega))), at_next] at s0
  have e0 : eff m (.load .word false 7 8 (BitVec.ofNat 12 (256 + 4 * k))) ρ = put ρ 7 (H.getD k 0) := by
    show put ρ 7 (word m (get ρ 8 + sx (BitVec.ofNat 12 (256 + 4 * k)))) = _; rw [ad, H_at F hk]
  rw [e0] at s0
  have s1 := step_at F.code i1 (put ρ 7 (H.getD k 0))
  rw [exec_can (i := .op .add (ra k) (ra k) 7) trivial, at_next] at s1
  have rk : ρ (ra k) = R k := by rw [regs k hk, ite_eq_right (by omega)]
  have p7 : ∀ r : Reg, r ≠ 7 → put ρ 7 (H.getD k 0) r = ρ r := fun r h => ite_eq_right h
  have e1 : eff m (.op .add (ra k) (ra k) 7) (put ρ 7 (H.getD k 0)) = put (put ρ 7 (H.getD k 0)) (ra k) (D k) := by
    show put _ (ra k) (get (put ρ 7 (H.getD k 0)) (ra k) + get (put ρ 7 (H.getD k 0)) 7) = _
    rw [get_ne n0, p7 _ n7, rk, hD k hk, BitVec.add_comm]; rfl
  rw [e1] at s1
  have put_same : ∀ (ρ : Reg → Word) (r : Reg) (v : Word), r ≠ 0 → put ρ r v r = v := fun ρ r v h => by unfold put; rw [ite_eq_right h]; exact ite_eq_left rfl
  have put_far : ∀ (ρ : Reg → Word) (r q : Reg) (v : Word), r ≠ 0 → q ≠ r → put ρ r v q = ρ q := fun ρ r q v h h' => by unfold put; rw [ite_eq_right h]; exact ite_eq_right h'
  have s2 := step_at F.code i2 (put (put ρ 7 (H.getD k 0)) (ra k) (D k))
  rw [exec_store (n := 256 + 4 * k) (by show (0 : Word) + sx (BitVec.ofNat 12 (256 + 4 * k)) = _; rw [off]; exact BitVec.zero_add _) (by omega) (by omega), at_next, get_ne n0, put_same _ _ _ n0] at s2
  refine ⟨_, by rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, run_then (run_one s0), run_then (run_one s1), run_one s2], ?_, F.sto (n := 256 + 4 * k) (by omega) _, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · show at' _ = at' _; congr 1
  · show put (put ρ 7 (H.getD k 0)) (ra k) (D k) 8 = _
    rw [put_far _ _ _ _ n0 (Ne.symm n8), p7 _ (by decide)]; exact h8
  · show put (put ρ 7 (H.getD k 0)) (ra k) (D k) (ra j) = _
    by_cases h : j = k
    · rw [h, put_same _ _ _ n0, ite_eq_left (by omega)]
    · rw [put_far _ _ _ _ n0 (ra_ne hj hk h), p7 _ (ra_low hj).2.1, regs j hj]
      by_cases h' : j < k
      · rw [ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h', ite_eq_right (by omega)]
  · show word (sto m (adr (256 + 4 * k)) (D k)) _ = _
    by_cases h : j = k
    · rw [h, word_same _ (by omega)]
    · rw [word_far _ (by omega) (by omega) (by omega)]; exact mem j (by omega)

/-! ### the last eight instructions -/

/-- After `k` of the last eight loads. -/
structure Inv5 (D : ℕ → Word) (k : ℕ) (s : State) : Prop where
  pc : s.pc = at' (127 + k)
  fixed : Fixed s.mem
  mem : ∀ j, j < 8 → word s.mem (adr (256 + 4 * j)) = D j
  regs : ∀ j, j < k → s.reg (ra j) = D j

theorem loads_at : ∀ k, k < 8 → insts[127 + k]? = some (.load .word false (ra k) 0 (BitVec.ofNat 12 (256 + 4 * k))) := by decide +kernel

/-- each of them loads one word of the digest -/
theorem once5 {D : ℕ → Word} {k : ℕ} {s : State} (hk : k < 8) (I : Inv5 D k s) : ∃ t, Step32.step s = .next t ∧ Inv5 D (k + 1) t := by
  obtain ⟨ρ, pc, m⟩ := s
  obtain ⟨hpc, F, mem, regs⟩ := I
  simp only at hpc F mem regs
  subst hpc
  obtain ⟨n0, _, _⟩ := ra_low hk
  have ad : get ρ 0 + sx (BitVec.ofNat 12 (256 + 4 * k)) = adr (256 + 4 * k) := by
    show (0 : Word) + _ = _; rw [offs_at k hk]; exact BitVec.zero_add _
  have s0 := step_at F.code (loads_at k hk) ρ
  rw [exec_can (can_load ad (by omega) (Or.inl (by omega))), at_next] at s0
  have e0 : eff m (.load .word false (ra k) 0 (BitVec.ofNat 12 (256 + 4 * k))) ρ = put ρ (ra k) (D k) := by
    show put ρ (ra k) (word m (get ρ 0 + sx (BitVec.ofNat 12 (256 + 4 * k)))) = _; rw [ad, mem k hk]
  rw [e0] at s0
  refine ⟨_, s0, rfl, F, mem, fun j hj => ?_⟩
  show put ρ (ra k) (D k) (ra j) = _
  unfold put
  rw [ite_eq_right n0]
  by_cases h : j = k
  · rw [h]; exact ite_eq_left rfl
  · exact (ite_eq_right (ra_ne (by omega) hk h)).trans (regs j (by omega))

/-! ### the whole run -/

theorem pad_length {m : List Byte} (h : m.length ≤ 55) : (pad m).length = 64 := by
  unfold pad bytesOf; simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_map, List.length_range]; omega

/-- a message of at most 55 bytes has one block -/
theorem sha256_one {m : List Byte} (h : m.length ≤ 55) : sha256 m = (compress start (wordAt (pad m))).words := by
  unfold sha256
  rw [pad_length h]
  show (compress (blocks (pad m) 0) fun t => wordAt (pad m) (16 * 0 + t)).words = _
  simp only [Nat.mul_zero, Nat.zero_add]; rfl

/-- **The program hashes.**  From a start for a message of at most 55 bytes the machine makes 4,725 steps; then eight more, each of which loads one word of the message's SHA-256 digest into one of the
registers a0 to a7, from the first to the last; then it stops at `ebreak`. -/
theorem hashes {m : List Byte} (hm : m.length ≤ 55) {s : State} (h : Starts m s) :
    ∃ t : ℕ → State, Step32.run 4725 s = some (t 0) ∧ (∀ k, k < 8 → Step32.step (t k) = .next (t (k + 1))) ∧ Step32.step (t 8) = .fault .breakpoint ∧
      (∀ k, k ≤ 8 → (t k).pc = at' (127 + k) ∧ Fixed (t k).mem) ∧ ∀ k, k < 8 → ∀ i, k < i → i ≤ 8 → (t i).reg (ra k) = (sha256 m).getD k 0 := by
  have F : Fixed s.mem := ⟨h.code, h.table⟩
  obtain ⟨s1, r1, I1⟩ := phase0 (l := pad m) (s := s) h.pc F h.block
  obtain ⟨s2, r2, I2⟩ := loop (n := 16) (fun i s hi I => once1 i s hi I) I1 16 le_rfl
  obtain ⟨s3, r3, I3⟩ := phase2 I2
  obtain ⟨s4, r4, I4⟩ := loop (P := fun i s => Inv2 (wordAt (pad m)) (16 + i) s) (n := 48) (fun i s hi I => once2 (16 + i) s (by omega) (by omega) I) I3 48 le_rfl
  obtain ⟨s5, r5, I5⟩ := phase4 I4
  obtain ⟨s6, r6, I6⟩ := loop (n := 64) (fun i s hi I => once3 i s hi I) I5 64 le_rfl
  obtain ⟨R, hR⟩ : ∃ R, R = rounds (wordAt (pad m)) start 64 := ⟨_, rfl⟩
  have hD : ∀ j, j < 8 → (sha256 m).getD j 0 = H.getD j 0 + R.words.getD j 0 := by
    intro j hj
    rw [sha256_one hm, hR]; interval_cases j <;> rfl
  have I7 : Inv4 (fun j => R.words.getD j 0) (fun j => (sha256 m).getD j 0) 0 s6 :=
    ⟨by have := I6.pc; rwa [ite_eq_right (by omega)] at this, I6.fixed, I6.r8, fun j hj => by rw [ite_eq_right (by omega), hR]; exact eight_get _ _ I6.vars hj, fun j hj => absurd hj (by omega)⟩
  obtain ⟨s7, r7, I8⟩ := loop (n := 8) (fun i s hi I => once4 hD i s hi I) I7 8 le_rfl
  have I9 : Inv5 (fun j => (sha256 m).getD j 0) 0 s7 := ⟨I8.pc, I8.fixed, I8.mem, fun j hj => absurd hj (by omega)⟩
  have total : Step32.run 4725 s = some s7 := by
    rw [show (4725 : ℕ) = 3 + (13 * 16 + (1 + (28 * 48 + (9 + (49 * 64 + 3 * 8))))) from rfl, run_then r1, run_then r2, run_then r3, run_then r4, run_then r5, run_then r6, r7]
  -- the last eight steps, one after the other
  have next : ∀ k, ∀ s, Inv5 (fun j => (sha256 m).getD j 0) k s → k < 8 → ∃ t, Step32.step s = .next t ∧ Inv5 (fun j => (sha256 m).getD j 0) (k + 1) t := fun k s I hk => once5 hk I
  let f : ℕ → State → State := fun k s => match Step32.step s with | .next t => t | _ => s
  let t : ℕ → State := fun k => Nat.rec s7 f k
  have inv : ∀ k, k ≤ 8 → Inv5 (fun j => (sha256 m).getD j 0) k (t k) ∧ ∀ j, j < k → Step32.step (t j) = .next (t (j + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨I9, fun j hj => absurd hj (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b⟩ := ih (by omega)
      obtain ⟨u, c, d⟩ := next k (t k) a (by omega)
      have e : t (k + 1) = u := by show f k (t k) = u; show (match Step32.step (t k) with | .next t => t | _ => t k) = u; rw [c]
      refine ⟨by rw [e]; exact d, fun j hj => ?_⟩
      by_cases h : j = k
      · rw [h, c, e]
      · exact b j (by omega)
  refine ⟨t, total, (inv 8 le_rfl).2, ?_, fun k hk => ⟨(inv k hk).1.pc, (inv k hk).1.fixed⟩, fun k hk i hi h8 => (inv i h8).1.regs k hi⟩
  obtain ⟨pc, F8, _, _⟩ := (inv 8 le_rfl).1
  have e : t 8 = ⟨(t 8).reg, at' 135, (t 8).mem⟩ := by rw [← pc]
  rw [e, step_at F8.code (i := 135) (ins := .ebreak) (by decide +kernel)]; rfl

end Sha
