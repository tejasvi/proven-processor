import Link.ExecJump

/-!
# Memory: translation, attributes, reading

In machine mode without translation an address is its own physical address; whether an access is allowed is decided by the list of regions.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

/-- The physical address of an address. -/
def pa (a : BitVec 32) : physaddr := .Physaddr (a.setWidth 34)

/-- The three kinds of access that our instructions make. -/
inductive Plain : MemoryAccessType mem_payload → Prop
  | fetch : Plain (.InstructionFetch ())
  | load : Plain (.Load .Data)
  | store : Plain (.Store .Data)

section
variable {s : OState} (h : Good s)
include h

theorem satp_run : run (Functions.satp_mode .Machine) s = .ok .Bare s := by
  unfold Functions.satp_mode
  have e : (Privilege.Machine == Privilege.Machine) = true := rfl
  ev [cE_S h.full, e]

theorem eff_run (acc : MemoryAccessType mem_payload) : run (effectivePrivilege acc (val s mstatus) .Machine) s = .ok .Machine s := by
  unfold effectivePrivilege
  have e : (_get_Mstatus_MPRV (val s mstatus) == 1#1) = false := by rw [h.mprv]; rfl
  ev [e]

theorem senv_run : ∃ v, run (read_senvcfg ()) s = .ok v s := by
  unfold read_senvcfg inVirtualPrivilege
  have e : privLevel_is_virtual .Machine = false := rfl
  ev [run_read h.full, h.priv, e]
  exact ⟨_, rfl⟩

theorem svukte_run (acc : MemoryAccessType mem_payload) : run (is_svukte_qualified acc .Machine .Bare) s = .ok false s := by
  unfold is_svukte_qualified
  obtain ⟨v, hv⟩ := senv_run h
  have e1 : (Privilege.Machine == Privilege.VirtualUser) = false := rfl
  have e2 : (bne SATPMode.Bare SATPMode.Bare) = false := rfl
  ev [run_read h.full, h.priv, hv, e1, e2]

theorem shadow_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) : run (is_shadow_stack_access acc) s = .ok false s := by
  cases ha <;> rfl

theorem translate_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) (a : BitVec 32) :
    run (translateAddr (.Virtaddr a) acc .Machine) s = .ok (.Ok (pa a, .PBMT_PMA, ())) s := by
  unfold translateAddr translate_vs_stage
  have e1 : (Privilege.Machine == Privilege.VirtualSupervisor) = false := rfl
  have e2 : (Privilege.Machine == Privilege.VirtualUser) = false := rfl
  have e3 : (SATPMode.Bare == SATPMode.Bare) = true := rfl
  ev [satp_run h, shadow_run h ha, svukte_run h, e1, e2, e3]
  rfl

end

/-! ## The regions -/

theorem to_bits_nat (w : Nat) (hw : w ≤ 4) : (to_bits (l := 64) w).toNat = w := by
  unfold to_bits
  rw [slice_int, BitVec.toNat_ofInt]
  omega

theorem range_iff (a : BitVec 32) (w b sz : Nat) (hw : w ≤ 4) (hb : b + sz < 2 ^ 40) :
    range_subset (zero_extend (m := 64) (bits_of_physaddr (pa a))) (to_bits (l := 64) w) (BitVec.ofNat 64 b) (BitVec.ofNat 64 sz)
      = decide (b ≤ a.toNat ∧ a.toNat + w ≤ b + sz) := by
  have ha : (zero_extend (m := 64) (bits_of_physaddr (pa a)) : BitVec 64).toNat = a.toNat := by
    show ((a.setWidth 34).setWidth 64).toNat = _
    simp only [BitVec.toNat_setWidth]
    have := a.isLt
    omega
  have hl := a.isLt
  unfold range_subset zopz0zIzJ_u
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, Int.ofNat_le, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, ha, to_bits_nat w hw]
  rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
  constructor
  · intro ⟨h1, h2, h3⟩; omega
  · intro ⟨h1, h2⟩; omega

/-- The region of an aligned access of 1, 2 or 4 bytes. -/
theorem region_of (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) :
    matching_pma_region regions (pa a) w =
      if Step32.isRam a then some { base := 0#64, size := 0x8000#64, attributes := attrs .MainMemory false true true, include_in_device_tree := false }
      else if Step32.isText a || Step32.isGap a then some { base := 0x8000#64, size := 0x1000#64, attributes := attrs .IOMemory false true false, include_in_device_tree := false }
      else if Step32.isRodata a then
        some { base := 0x20000#64, size := 0x20000#64, attributes := attrs .IOMemory false true false, include_in_device_tree := false }
      else if Step32.isCode a then
        some { base := 0x40000#64, size := 0x40000#64, attributes := attrs .IOMemory true false false, include_in_device_tree := false }
      else none := by
  have hw4 : w ≤ 4 := by omega
  unfold matching_pma_region regions
  simp only [matching_pma_region_bits_range]
  rw [range_iff a w 0 0x8000 hw4 (by omega), range_iff a w 0x8000 0x1000 hw4 (by omega), range_iff a w 0x20000 0x20000 hw4 (by omega), range_iff a w 0x40000 0x40000 hw4 (by omega)]
  have h1 : (0 ≤ a.toNat ∧ a.toNat + w ≤ 0 + 0x8000) ↔ Step32.isRam a = true := by
    simp only [Step32.isRam, decide_eq_true_eq]; rcases hw with rfl | rfl | rfl <;> omega
  have h4 : (0x8000 ≤ a.toNat ∧ a.toNat + w ≤ 0x8000 + 0x1000) ↔ (Step32.isText a || Step32.isGap a) = true := by
    simp only [Step32.isText, Step32.isGap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; rcases hw with rfl | rfl | rfl <;> omega
  have h2 : (0x20000 ≤ a.toNat ∧ a.toNat + w ≤ 0x20000 + 0x20000) ↔ Step32.isRodata a = true := by
    simp only [Step32.isRodata, Bool.and_eq_true, decide_eq_true_eq]; rcases hw with rfl | rfl | rfl <;> omega
  have h3 : (0x40000 ≤ a.toNat ∧ a.toNat + w ≤ 0x40000 + 0x40000) ↔ Step32.isCode a = true := by
    simp only [Step32.isCode, Bool.and_eq_true, decide_eq_true_eq]; rcases hw with rfl | rfl | rfl <;> omega
  simp only [decide_eq_true_eq, h1, h2, h3, h4]

/-! ## Permission -/

/-- What the regions allow, for the three kinds of access. -/
def allowed (acc : MemoryAccessType mem_payload) (a : BitVec 32) : Bool :=
  match acc with
  | .InstructionFetch () => Step32.isCode a
  | .Load .Data => Step32.isRam a || Step32.isRodata a || (Step32.isText a || Step32.isGap a)
  | .Store .Data => Step32.isRam a
  | _ => false

/-- The exception of a forbidden access. -/
def accFault : MemoryAccessType mem_payload → ExceptionType
  | .InstructionFetch () => .E_Fetch_Access_Fault ()
  | .Load .Data => .E_Load_Access_Fault ()
  | _ => .E_SAMO_Access_Fault ()

theorem isRam_not (a : BitVec 32) (h : Step32.isRam a = true) : (Step32.isText a || Step32.isGap a) = false ∧ Step32.isRodata a = false ∧ Step32.isCode a = false := by
  simp only [Step32.isRam, Step32.isText, Step32.isGap, Step32.isRodata, Step32.isCode, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at *
  omega

theorem isText_not (a : BitVec 32) (h : (Step32.isText a || Step32.isGap a) = true) : Step32.isRodata a = false ∧ Step32.isCode a = false := by
  simp only [Step32.isText, Step32.isGap, Step32.isRodata, Step32.isCode, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at *
  omega

theorem isRodata_not (a : BitVec 32) (h : Step32.isRodata a = true) : Step32.isCode a = false := by
  simp only [Step32.isRodata, Step32.isCode, Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at *
  omega

theorem isGap_not (a : BitVec 32) (h : Step32.isGap a = true) : (Step32.isRam a || Step32.isRodata a || Step32.isText a) = false := by
  simp only [Step32.isGap, Step32.isRam, Step32.isText, Step32.isRodata, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at *
  omega

theorem aligned_pa (a : BitVec 32) (w : Nat) (hal : a.toNat % w = 0) : is_aligned_paddr (pa a) w = true := by
  unfold is_aligned_paddr pa
  have : (a.setWidth 34).toNat = a.toNat := by
    simp only [BitVec.toNat_setWidth]; have := a.isLt; omega
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, this, beq_iff_eq]
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hal

section
variable {s : OState} (h : Good s)
include h

theorem accfault_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) :
    run (accessFaultFromAccessType acc) s = .ok (accFault acc) s := by
  cases ha <;> rfl

theorem pma_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hal : a.toNat % w = 0) :
    run (pmaCheck (pa a) w acc .PBMT_PMA false) s =
      if allowed acc a then .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s else .ok (.Err (accFault acc)) s := by
  have hr := region_of a w hw hal
  have hm : ∃ b, run (is_mag_applicable_access acc w) s = .ok b s := by cases ha <;> exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := hm
  unfold pmaCheck
  by_cases c1 : Step32.isRam a = true
  · have ⟨c4, c2, c3⟩ := isRam_not a c1
    cases ha <;>
      ev [run_read h.full, h.pma, hr, c1, c2, c3, c4, override_PMA, attrs, allowed, mag_pma_check, hb, aligned_pa a w hal, accfault_run h .fetch,
        accfault_run h .load, accfault_run h .store, accFault]
  · by_cases c4 : (Step32.isText a || Step32.isGap a) = true
    · have ⟨c2, c3⟩ := isText_not a c4
      cases ha <;>
        ev [run_read h.full, h.pma, hr, c1, c2, c3, c4, override_PMA, attrs, allowed, mag_pma_check, hb, aligned_pa a w hal, accfault_run h .fetch,
          accfault_run h .load, accfault_run h .store, accFault]
    · by_cases c2 : Step32.isRodata a = true
      · have c3 := isRodata_not a c2
        cases ha <;>
          ev [run_read h.full, h.pma, hr, c1, c2, c3, c4, override_PMA, attrs, allowed, mag_pma_check, hb, aligned_pa a w hal, accfault_run h .fetch,
            accfault_run h .load, accfault_run h .store, accFault]
      · by_cases c3 : Step32.isCode a = true <;> cases ha <;>
          ev [run_read h.full, h.pma, hr, c1, c2, c3, c4, override_PMA, attrs, allowed, mag_pma_check, hb, aligned_pa a w hal, accfault_run h .fetch,
            accfault_run h .load, accfault_run h .store, accFault]

end

end Link
