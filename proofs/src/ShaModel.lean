/-
ShaModel: a useful program from end to end.  The published language model, as it runs, computes SHA-256: for every message of at most 55 bytes the last eight numbers that it writes are the digest of
the message.
-/
import RiscvFloat
import Sha.Numbers

namespace Chip

open M (Word Tok)
open Link (OState)
open Sha (sha256 Starts stopAt hash_text hashes)

/-! ### the official model runs the program -/

/-- the official model follows a run of the plain specification -/
theorem official_follows : ∀ (k : ℕ) {σ σ' : Step32.State} {o : OState}, Link.Rel σ o → Step32.run k σ = some σ' →
    ∃ o' : ℕ → OState, o' 0 = o ∧ (∀ i, i < k → OfficialStep (o' i) (o' (i + 1))) ∧ Link.Rel σ' (o' k) := by
  intro k
  induction k with
  | zero => intro σ σ' o R h; cases h; exact ⟨fun _ => o, rfl, fun i hi => absurd hi (by omega), R⟩
  | succ k ih =>
    intro σ σ' o R h
    unfold Step32.run at h
    cases hs : Step32.step σ with
    | next σ1 =>
      rw [hs] at h
      obtain ⟨o1, e, a⟩ := Link.official_step R 0 true (by rw [hs]; intro e; cases e)
      rw [hs] at a
      obtain ⟨o', h0, h1, h2⟩ := ih (show Link.Rel σ1 o1 from a) h
      refine ⟨fun i => if i = 0 then o else o' (i - 1), ite_eq_left rfl, fun i hi => ?_, ?_⟩
      · by_cases h3 : i = 0
        · subst h3
          show OfficialStep o (o' 0)
          rw [h0]; exact ⟨o, Or.inl rfl, 0, true, false, e⟩
        · have := h1 (i - 1) (by omega)
          rw [show i - 1 + 1 = i by omega] at this
          beta_reduce
          rw [ite_eq_right h3, ite_eq_right (by omega), show i + 1 - 1 = i by omega]; exact this
      · beta_reduce; rw [ite_eq_right (by omega), show k + 1 - 1 = k by omega]; exact h2
    | fault f => rw [hs] at h; simp at h
    | outside => rw [hs] at h; simp at h

/-- **The official RISC-V model computes SHA-256 with this program**: from a start for the message `m` it makes 4,733 steps, and then the registers a0 to a7 hold the digest. -/
theorem official_hashes {o : OState} {σ : Step32.State} (R : Link.Rel σ o) {m : List (BitVec 8)} (hm : m.length ≤ 55) (h : Starts m σ) :
    ∃ o' : ℕ → OState, o' 0 = o ∧ (∀ i, i < 4733 → OfficialStep (o' i) (o' (i + 1))) ∧ ∀ k, k < 8 → Link.xval (o' 4733) (Sha.ra k) = (sha256 m).getD k 0 := by
  obtain ⟨t, r0, st, _, _, regs⟩ := hashes hm h
  have r1 : ∀ k, k ≤ 8 → Step32.run (4725 + k) σ = some (t k) := by
    intro k
    induction k with
    | zero => intro _; exact r0
    | succ k ih => intro hk; rw [← Nat.add_assoc, Sha.run_then (ih (by omega)), Sha.run_one (st k (by omega))]
  obtain ⟨o', h0, h1, h2⟩ := official_follows 4733 R (r1 8 le_rfl)
  refine ⟨o', h0, h1, fun k hk => ?_⟩
  rw [h2.x, ← regs k hk 8 (by omega) le_rfl]
  unfold Step32.State.x; rw [ite_eq_right (Sha.ra_low hk).1]

/-! ### the language model runs the program -/

section
variable {A : Arith} {txt : ℕ → ℕ} {W : TailQ txt} {Sm : Sampler} (sampler : SamplerRules Sm 478656 60) {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {F : States}
  (run : Runs A W Sm N ids x c F) {xe : ℕ → ℕ → Col} (before : Before3 txt ids xe c) (go : ids 3 = idOf ⟨M.fGO, 0⟩)
  {E : M.Env} {s0 : M.State} (loaded : StartsFrom E s0 F) (ha : s0.anchor < 65536) (hn : s0.n ≤ 63)
include sampler run before go loaded ha hn

/-- **The published language model computes SHA-256.**

The conditions are those of `published_model_runs_riscv`: the published file as it runs, with every number rounded, any sampler that follows the rules, the start token at position 3, states that hold the
same program, memories and registers as the official state `o`.  The program is that of `Sha.Program`: 136 instruction words in the code memory, the 72 constants of the standard in the read-only data.
The first 64 bytes of the memory are a message `m` of at most 55 bytes, padded as the standard says (`Starts m`).  Nothing else is asked of memory and registers.

Then there is a text `w` of at most 61,540 tokens such that
- from position 4 on the language model says `w`, as far as its run goes;
- `w` ends with the fault record of `ebreak`, the last word of the program: cause 1, its address, the end mark;
- **the last eight numbers that `w` writes are the eight words of the message's SHA-256 digest.** -/
theorem published_model_hashes {o : OState} (start : Shows E s0 o) {m : List (BitVec 8)} (hm : m.length ≤ 55) (program : Starts m (plainOf o)) :
    ∃ w : List Tok, (∀ i t, w[i]? = some t → 4 + i ≤ N → ids (4 + i) = idOf t) ∧ w.length ≤ 61540 ∧ (∃ records, w = records ++ faultToks 1 stopAt) ∧
      ∃ earlier, numbers w = earlier ++ sha256 m := by
  obtain ⟨l, s, K, op, e, len, num⟩ := hash_text hm start.mid.2 ha hn program
  refine ⟨l ++ faultToks 1 stopAt, (run_says sampler run before go loaded ha hn (mustSay_next ha hn K op e)).1, ?_, ⟨l, rfl⟩, num⟩
  rw [List.length_append, faultToks_len]; omega

end

/-! ### every message can be given -/

/-- byte `k` of the memory at the start: the padded message, the constants, the program, and zeros everywhere else -/
def startByte (m : List (BitVec 8)) (k : ℕ) : BitVec 8 :=
  if k < 64 then (Sha.pad m).getD k 0
  else if 0x20000 ≤ k ∧ k < 0x20000 + 4 * 72 then (Sha.constants.getD ((k - 0x20000) / 4) 0).extractLsb' (8 * (k % 4)) 8
  else if 0x40000 ≤ k ∧ k < 0x40000 + 4 * 136 then (Sha.program.getD ((k - 0x40000) / 4) 0).extractLsb' (8 * (k % 4)) 8
  else 0
/-- a start for the message `m`, with zeros in all registers -/
def startFor (m : List (BitVec 8)) : Step32.State := ⟨fun _ => 0, 0x40000, fun a => startByte m a.toNat⟩

theorem startFor_starts (m : List (BitVec 8)) : Starts m (startFor m) := by
  have at_ : ∀ k, k < 2 ^ 32 → (startFor m).mem (Sha.adr k) = startByte m k := fun k hk => by
    show startByte m (Sha.adr k).toNat = _; rw [Sha.adr_toNat hk]
  have cl : Sha.constants.length = 72 := by decide
  -- a word whose four bytes stand in the memory
  have four : ∀ (a : ℕ) (w : Word), a + 4 ≤ 2 ^ 32 → (∀ j, j < 4 → (startFor m).mem (Sha.adr (a + j)) = w.extractLsb' (8 * j) 8) → (startFor m).load32 (BitVec.ofNat 32 a) = w := by
    intro a w _ h
    show Sha.word (startFor m).mem (Sha.adr a) = w
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [Sha.word_adr, h 3 (by omega), h 2 (by omega), h 1 (by omega), h0]; exact Sha.word_bytes w
  refine ⟨rfl, fun i w h => four _ _ ?_ fun j hj => ?_, fun i w h => four _ _ ?_ fun j hj => ?_, fun k hk => ?_⟩
  · have := (List.getElem?_eq_some_iff.mp h).1; rw [Sha.program_length] at this; omega
  · have hi : i < 136 := by rw [← Sha.program_length]; exact (List.getElem?_eq_some_iff.mp h).1
    rw [at_ _ (by omega)]; unfold startByte
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (0x40000 + 4 * i + j - 0x40000) / 4 = i by omega, show (0x40000 + 4 * i + j) % 4 = j by omega,
      List.getD_eq_getElem?_getD, h]; rfl
  · have := (List.getElem?_eq_some_iff.mp h).1; rw [cl] at this; omega
  · have hi : i < 72 := by rw [← cl]; exact (List.getElem?_eq_some_iff.mp h).1
    rw [at_ _ (by omega)]; unfold startByte
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (0x20000 + 4 * i + j - 0x20000) / 4 = i by omega, show (0x20000 + 4 * i + j) % 4 = j by omega,
      List.getD_eq_getElem?_getD, h]; rfl
  · refine (at_ k (by omega)).trans ?_
    unfold startByte; exact ite_eq_left hk

/-- its text buffer is empty -/
theorem startFor_rows (m : List (BitVec 8)) : RowsEmpty (startFor m) := by
  intro i hi _
  have z : ∀ j, j < 4 → (startFor m).mem (Sha.adr (32768 + 4 * i + j)) = 0 := fun j hj => by
    show startByte m (Sha.adr _).toNat = _
    rw [Sha.adr_toNat (by omega)]; unfold startByte
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  show Sha.word (startFor m).mem (Sha.adr (32768 + 4 * i)) = 0
  have h0 := z 0 (by omega)
  rw [Nat.add_zero] at h0
  rw [Sha.word_adr, z 3 (by omega), z 2 (by omega), z 1 (by omega), h0]; rfl

/-- a start in the plain state is a start in the official state that holds the same -/
theorem starts_plainOf {m : List (BitVec 8)} {σ : Step32.State} {o : OState} (R : Link.Rel σ o) (h : Starts m σ) : Starts m (plainOf o) := by
  have mem : ∀ k, k < 0x8000 ∨ (0x20000 ≤ k ∧ k < 0x80000) → (plainOf o).mem (Sha.adr k) = σ.mem (Sha.adr k) := by
    intro k hk
    have t : (Sha.adr k).toNat = k := Sha.adr_toNat (by omega)
    have := R.mem (Sha.adr k) (by
      simp only [Link.isMem, Step32.isRam, Step32.isText, Step32.isRodata, Step32.isCode, t, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
    show (o.mem.get? (Sha.adr k).toNat).getD 0 = _
    rw [this]; rfl
  have word : ∀ k, k + 4 ≤ 0x8000 ∨ (0x20000 ≤ k ∧ k + 4 ≤ 0x80000) → (plainOf o).load32 (BitVec.ofNat 32 k) = σ.load32 (BitVec.ofNat 32 k) := by
    intro k hk
    show Sha.word (plainOf o).mem (Sha.adr k) = Sha.word σ.mem (Sha.adr k)
    rw [Sha.word_adr, Sha.word_adr, mem _ (by omega), mem _ (by omega), mem _ (by omega), mem _ (by omega)]
  have cl : Sha.constants.length = 72 := by decide
  refine ⟨R.pc.trans h.pc, fun i w e => ?_, fun i w e => ?_, fun k hk => ?_⟩
  · have := (List.getElem?_eq_some_iff.mp e).1; rw [Sha.program_length] at this
    rw [word _ (by omega)]; exact h.code i w e
  · have := (List.getElem?_eq_some_iff.mp e).1; rw [cl] at this
    rw [word _ (by omega)]; exact h.table i w e
  · exact (mem k (by omega)).trans (h.block k hk)

/-- **Nothing of this is empty.**  For every message of at most 55 bytes all conditions of `published_model_hashes` hold at the same time: the official model starts up, the program and the message are
written into its state, and there is a run of the language model of any length, as long as the program runs, from states that hold the same. -/
theorem hash_run_exists (txt : ℕ → ℕ) (m : List (BitVec 8)) {o : OState} (full : Link.Full o) (out : Link.VectorOut o) :
    ∃ o0, Link.run Link.officialBoot o = .ok () o0 ∧ Starts m (plainOf (Link.load (startFor m) o0)) ∧
      ∃ (E : M.Env) (s0 : M.State) (W : TailQ txt) (Sm : Sampler) (ids : ℕ → ℕ) (x xe : ℕ → ℕ → Col) (c : Cache) (F : States), Shows E s0 (Link.load (startFor m) o0) ∧ s0.anchor < 65536 ∧
        s0.n ≤ 63 ∧ W.layers.length = 32 ∧ SamplerRules Sm 478656 60 ∧ (∀ N, Runs model W Sm N ids x c F) ∧ Before3 txt ids xe c ∧ ids 3 = idOf ⟨M.fGO, 0⟩ ∧ StartsFrom E s0 F := by
  obtain ⟨o0, e, rest⟩ := published_run_exists txt (startFor m) (by show goodTarget 0x40000 = true; decide) (startFor_rows m) full out
  obtain ⟨o1, e1, b⟩ := Link.boot_good full out
  have : o0 = o1 := by rw [e] at e1; injection e1
  subst this
  exact ⟨o0, e, starts_plainOf (Link.load_rel _ b.good) (startFor_starts m), rest⟩

end Chip

#print axioms Chip.published_model_hashes
#print axioms Chip.official_hashes
#print axioms Chip.hash_run_exists
