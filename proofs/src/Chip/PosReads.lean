/-
Chip.PosReads: at one position every number that the last part reads is one that its gates can work with.
-/
import Chip.PosRes

open scoped BigOperators

namespace Chip

open M (Tok Word)

variable {σ : Val}

namespace PosIn
variable {E : M.Env} {s : M.State} {j : ℕ} (P : PosIn σ E s j)
include P

/-- there is a register to write unless its number is 0 -/
theorem rd_any : ev σ rdAny = B (M.rdOf (word E s) ≠ 0) := by
  have lt : M.rdOf (word E s) < 32 := slot_lt _ 1
  unfold rdAny
  rw [ev_sum_row]
  have term : ∀ i ∈ Finset.range 31, ev σ (d1 rdId (1 + i)) = B (M.rdOf (word E s) = 1 + i) := by
    intro i hi
    have := Finset.mem_range.mp hi
    rw [d1, ev_dim]; exact rd_word P.one P.e8 P.rom (1 + i) (by omega) (by omega)
  rw [Finset.sum_congr rfl term]
  by_cases h : M.rdOf (word E s) = 0
  · rw [B_false (by simpa using h)]
    exact Finset.sum_eq_zero fun i _ => B_false (by omega)
  · rw [B_true h, Finset.sum_eq_single (M.rdOf (word E s) - 1)]
    · exact B_true (by omega)
    · intro i _ hne; exact B_false (by omega)
    · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh

theorem next0 : ev σ digitNext = 0 := by
  unfold digitNext
  rw [ev_sum_row]
  exact Finset.sum_eq_zero fun i hi => by rw [Nat.zero_add]; exact P.digit i (Finset.mem_range.mp hi)

/-- the result values and the two marks of its size are bits, whatever the operation -/
theorem some_res : (∃ v, Res σ v) ∨ ((∀ i, i < 32 → σ (valId i) = 0) ∧ σ fits15Id = 0 ∧ σ fits30Id = 0) := by
  obtain ⟨r, hr, hR, hE⟩ := P.adder
  have V := P.valIn
  have S := P.srcSees hE hr
  have split : ∀ u ∈ baseOps, u ∈ aluOps ∨ (u = uLUI ∨ u = uAUIPC) ∨ u ∈ [uLB, uLH, uLW, uLBU, uLHU] ∨ (u ∈ noSrc ∧ u ∉ [uSLT, uSLTI, uSLTU, uSLTIU]) := by
    decide
  rcases split _ P.op with h | h | h | h
  · obtain ⟨v, _, R⟩ := res_alu P.e10 P.e12 P.e14 P.e20 P.hA P.hB P.hC V S h
    exact Or.inl ⟨_, R⟩
  · have c := res_const (pc := s.pc) P.e20 (upper_word P.one P.e8 P.rom) P.w V S
    rcases h with h | h
    · exact Or.inl ⟨_, c.1 h⟩
    · exact Or.inl ⟨_, c.2 h⟩
  · have hu : ∀ u ∈ [uLB, uLH, uLW, uLBU, uLHU], u ∉ [uSLT, uSLTI, uSLTU, uSLTIU] := by decide
    have ro : ∀ tx : Bool, SrcSees σ (oper E s) false (!tx) tx (decide (r % 2 = 1)) (decide (r / 2 % 2 = 1)) → (∃ d, d < 2 ^ 32 ∧ Bits σ (roF tx) 32 d) →
        (∃ v, Res σ v) ∨ ((∀ i, i < 32 → σ (valId i) = 0) ∧ σ fits15Id = 0 ∧ σ fits30Id = 0) := by
      intro tx S' ⟨d, hd, hb⟩
      by_cases h4 : oper E s = uLW
      · rw [h4] at S' V
        exact Or.inl ⟨d, S'.active V P.e20 (by decide) _ (word_chk tx _ _) (word_src tx) hd hb⟩
      · by_cases h2 : oper E s ∈ [uLH, uLHU] ∧ r % 2 = 1
        · rw [show decide (r % 2 = 1) = true by simp [h2.2]] at S'
          exact Or.inr (res_none V P.e20 (hu _ h) (S'.odd_half tx h2.1))
        · refine Or.inl ⟨_, S'.ro_load tx V P.e20 h ⟨fun hh => absurd hh h4, fun hh => ?_⟩ hd hb⟩
          by_contra hne
          exact h2 ⟨by simpa using hh, by omega⟩
    by_cases a1 : r < 32768
    · obtain ⟨m, hm32, hM⟩ := exists_bits σ Chip.mem 32 P.mem1
      rw [show decide (r < 32768) = true by simp [a1], show decide (131072 ≤ r ∧ r < 262144) = false by simp; omega,
        show decide (32768 ≤ r ∧ r < 34816) = false by simp; omega] at S
      exact Or.inl ⟨_, S.ram_load V P.e20 h (loadVal_lt hm32) (ld_bits_in P.one P.e14 P.e16 P.mark hE hr hM a1)⟩
    · by_cases a2 : 131072 ≤ r ∧ r < 262144
      · rw [show decide (r < 32768) = false by simp; omega, show decide (131072 ≤ r ∧ r < 262144) = true by simp [a2],
          show decide (32768 ≤ r ∧ r < 34816) = false by simp; omega] at S
        exact ro false S (exists_bits σ (d1 dbitId) 32 P.dataBits)
      · by_cases a3 : 32768 ≤ r ∧ r < 34816
        · rw [show decide (r < 32768) = false by simp; omega, show decide (131072 ≤ r ∧ r < 262144) = false by simp; omega,
            show decide (32768 ≤ r ∧ r < 34816) = true by simp [a3]] at S
          exact ro true S (exists_bits σ tmem 32 P.text1)
        · rw [show decide (r < 32768) = false by simp; omega, show decide (131072 ≤ r ∧ r < 262144) = false by simp; omega,
            show decide (32768 ≤ r ∧ r < 34816) = false by simp; omega] at S
          exact Or.inr (res_none V P.e20 (hu _ h) (S.no_memory h))
  · exact Or.inr (res_none V P.e20 h.2 (S.idle h.1))

theorem val_bits : (∀ i, i < 32 → Bool01 σ (dim (valId i))) ∧ Bool01 σ (dim fits15Id) ∧ Bool01 σ (dim fits30Id) := by
  rcases P.some_res with ⟨v, R⟩ | ⟨a, b, c⟩
  · exact ⟨R.val.bool', bool_of_B (by rw [ev_dim]; exact R.s15), bool_of_B (by rw [ev_dim]; exact R.s30)⟩
  · exact ⟨fun i hi => Or.inl (by rw [ev_dim]; exact a i hi), Or.inl (by rw [ev_dim]; exact b), Or.inl (by rw [ev_dim]; exact c)⟩

/-- every number that the last part reads is as it must be -/
theorem reads : ExitReads σ := by
  obtain ⟨r, hr, hR, hE⟩ := P.adder
  obtain ⟨c, hF⟩ := exists_fault (oper E s) r (bad := M.badOf (word E s) = true) (t := Goes E s) (q := OddCall E s) goes_op fun h => h.1
  obtain ⟨f1, f2⟩ := P.fault hE hr hF
  obtain ⟨q, _, hQ⟩ := exists_bits σ Chip.quo 32 P.quo
  obtain ⟨m, _, hM⟩ := exists_bits σ Chip.mem 32 P.mem1
  have hS := spare_bits P.one P.e8 P.rom
  have D : DivIn σ (oper E s) (opA E s).toNat (opB E s).toNat q 8 :=
    ⟨P.one, P.mark, P.hA, P.hB, hQ, fun k hk => by rw [P.digit k hk, B_false (by omega)], (opA E s).isLt, (opB E s).isLt, P.e10, P.e12, P.e14, P.e16,
      P.e18, P.e20⟩
  have base : oper E s ∉ [uBMAC, uBMSB, uBLD, uBPRD] ∧ oper E s ≠ uBPRD ∧ oper E s ≠ uBSCAN := by
    have : ∀ u ∈ baseOps, u ∉ [uBMAC, uBMSB, uBLD, uBPRD] ∧ u ≠ uBPRD ∧ u ≠ uBSCAN := by decide
    exact this _ P.op
  have digs : ∀ p r i, 1 ≤ p → p ≤ 2 → r < 8 → i < 4 → Bool01 σ (digF p r i) := by
    intro p r i h1 h2 hr hi
    rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
    · exact P.dig1 r i hr hi
    · exact P.dig r i hr hi
  have rows := rows_bool P.one P.e10 P.hB P.j
  have dd := ddig_bool P.one P.mark P.e10 P.e12 P.hB base.2.1 hS P.dig
  have bd := bd_idle P.one P.mark P.e10 P.e12 P.e16 P.e18 P.hB P.e14 base.1 hS hE hM (inRam_val P.one P.e14 hE hr) digs P.carry1
  have isd := isdig_idle P.one P.mark P.e16 base.2.2 hE hM
  obtain ⟨vb, v15, v30⟩ := P.val_bits
  obtain ⟨x, tb⟩ : ∃ x, Bits σ (d1 btgtId) 16 x := by
    have hO := boff_word P.one P.e8 P.rom
    by_cases h : oper E s ∈ opsBR
    · exact ⟨_, (btgt_active P.one P.e14 P.e16 (Nat.mod_lt _ (by norm_num)) (boffOf_lt _) P.w hO (by rw [ev_branches P.mark, B_true h])).1⟩
    · exact ⟨_, (btgt_idle P.one P.e14 P.e16 P.w hO (by rw [ev_branches P.mark, B_false h])).1⟩
  have mg := merge_bits P.one P.e16 P.mark hE hM P.regC
  -- single values
  have d : ∀ {v : ℕ}, Bool01 σ (dim v) → σ v = 0 ∨ σ v = 1 := fun h => by unfold Bool01 at h; rwa [ev_dim] at h
  have shift : ∀ {lo hi v : ℕ}, lo ≤ v ∧ v ≤ hi → ∃ i, i ≤ hi - lo ∧ v = lo + i := fun {lo hi v} h =>
    ⟨v - lo, Nat.sub_le_sub_right h.2 lo, (Nat.add_sub_cancel' h.1).symm⟩
  refine ⟨?_, ⟨_, P.mark⟩, bool_of_B P.rd_any, bool_of_B f1, fun b hb => f2.lit hb, Or.inl P.next0, ?_, ?_, fun i _ hi => hE.bool (by omega)⟩
  · intro v hv
    simp only [exitBit, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hv
    rcases hv with (((((((((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
    · rw [Nat.eq_of_beq_eq_true h]; exact d (Or.inl P.tok.1)
    · rw [Nat.eq_of_beq_eq_true h]; exact d (Or.inl P.tok.2.1)
    · rw [Nat.eq_of_beq_eq_true h]; exact d (Or.inl P.tok.2.2)
    · obtain ⟨i, hi, rfl⟩ := shift h; exact d (P.byte1 i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have := d (P.carry1 (4 + i) (by omega) (by omega)); rwa [show 116 + (4 + i) = 120 + i by ring] at this
    · rw [Nat.eq_of_beq_eq_true h]; exact d (bool_of_B (by rw [ev_dim]; exact P.full))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 65 := hi
      exact d (bool_of_B (by rw [ev_dim]; exact P.j i (by omega)))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 2 := hi
      exact d (P.v i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 15 := hi
      exact d (P.w.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 24 := hi
      by_cases i0 : i = 0
      · subst i0; exact d P.s0Bit
      · have := d (P.romBits ((i - 1) / 8 + 1) ((i - 1) % 8) (by omega) (by omega) (by omega))
        have e : rbId ((i - 1) / 8 + 1) ((i - 1) % 8) = s0Id + i := by unfold rbId s0Id; omega
        rwa [e] at this
    · obtain ⟨i, hi, rfl⟩ := shift h; exact d (P.hB.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 6 := hi
      exact d (P.jbin i (by omega))
    · rw [Nat.eq_of_beq_eq_true h]; exact d rows.1
    · rw [Nat.eq_of_beq_eq_true h]; exact d rows.2
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 3 := hi
      exact d (dd i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 3 := hi
      exact d (bool_of_B (by rw [ev_dim]; exact D.k0 (bit := i) (by omega)))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 15 := hi
      exact d (tb.bool' i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 8 := hi
      left
      interval_cases i
      · exact isd
      · exact (bd 0 (by norm_num)).1
      · exact (bd 1 (by norm_num)).1
      · exact (bd 2 (by norm_num)).1
      · exact (bd 3 (by norm_num)).1
      · exact (bd 0 (by norm_num)).2
      · exact (bd 1 (by norm_num)).2
      · exact (bd 2 (by norm_num)).2
      · exact (bd 3 (by norm_num)).2
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 31 := hi
      exact d (mg.bool' i (by omega))
    · rw [Nat.eq_of_beq_eq_true h]; exact d (bool_of_B (by rw [ev_dim]; exact a7one_val P.one P.e10 P.hA (opA E s).isLt))
    · rw [Nat.eq_of_beq_eq_true h]; exact d (bool_of_B (by rw [ev_dim]; exact a7exit_val P.one P.e10 P.hA (opA E s).isLt))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 31 := hi
      exact d (vb i (by omega))
    · obtain ⟨i, hi, rfl⟩ := shift h
      have hi' : i ≤ 2 := hi
      interval_cases i
      · exact d v15
      · exact d v30
      · exact d (bool_of_B (by rw [ev_dim]; exact P.goes))
  · intro b _
    have : ev σ (digitNo b) = 0 := by
      unfold digitNo
      rw [ev_cat]
      apply Finset.sum_eq_zero
      intro k hk
      cases Nat.beq (k / 2 ^ b % 2) 1
      · rfl
      · exact P.digit k (Finset.mem_range.mp hk)
    rw [this]; exact Lit.zero
  · intro b hb
    exact (D.digit_bool hb).lit

/-- what holds at this position, for the last part -/
theorem spot {e c : ℕ} (he : Bits σ EA 32 e) (h32 : e < 2 ^ 32) (hF : FaultIs (oper E s) e (M.badOf (word E s) = true) (Goes E s) (OddCall E s) c) :
    Spot σ (oper E s) j (decide (s.n = 63)) (decide (c < 8)) :=
  { one := P.one, own := P.own, reads := P.reads, mark := P.mark, op := P.ok.1, j := P.j
    full := by rw [P.full]; exact B_congr (by simp)
    flt := by rw [(P.fault he h32 hF).1]; exact B_congr (by simp)
    next := P.next0, tok := P.tok }

end PosIn

end Chip
