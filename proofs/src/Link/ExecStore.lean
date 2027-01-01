import Link.Fetch

/-!
# Stores

An allowed aligned store of 1, 2 or 4 bytes changes exactly these bytes; a misaligned or forbidden one raises the exception and changes nothing.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

/-- The state after writing the `w` low bytes of `v` at `n`, `n + 1`, ... -/
def wbytes (s : OState) (n w : Nat) (v : BitVec (8 * w)) : OState :=
  (List.ofFn (fun i : Fin w => (n + i.val, v.extractLsb' (8 * i.val) 8))).foldl (fun s x => wm s x.1 x.2) s

theorem forM_write (l : List (Nat × BitVec 8)) (s : OState) :
    run (List.forM l (fun x => PreSail.writeByte x.1 x.2)) s = .ok () (l.foldl (fun s x => wm s x.1 x.2) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    show run (PreSail.writeByte x.1 x.2 >>= fun _ => List.forM l (fun x => PreSail.writeByte x.1 x.2)) s = _
    have e : run (PreSail.writeByte x.1 x.2) s = .ok () (wm s x.1 x.2) := rfl
    rw [run_bind, e, bind_ok, ih]; rfl

theorem writeBytes_run (s : OState) (n w : Nat) (v : BitVec (8 * w)) : run (PreSail.writeBytes n v) s = .ok true (wbytes s n w v) := by
  unfold PreSail.writeBytes wbytes
  rw [run_bind]
  have := forM_write (List.ofFn (fun i : Fin w => (n + i.val, v.extractLsb' (8 * i.val) 8))) s
  erw [this]
  rfl

theorem write_ram_run (s : OState) (a : BitVec 32) (w : Nat) (v : BitVec (8 * w)) :
    run (write_ram .Write_plain (pa a) w v ()) s = .ok true (wbytes s a.toNat w v) := by
  unfold write_ram pa LeanRV32DExecutable.ConcurrencyInterfaceV1.sail_mem_write PreSail.sail_mem_write
  have e : (a.setWidth 34).toNat = a.toNat := pa_nat a
  ev [e, writeBytes_run]

theorem Good.wbytes {s : OState} (h : Good s) (n w : Nat) (v : BitVec (8 * w)) : Good (wbytes s n w v) := by
  unfold Link.wbytes
  generalize List.ofFn _ = l
  induction l generalizing s with
  | nil => exact h
  | cons x l ih => exact ih (h.wm x.1 x.2)

theorem val_wbytes (s : OState) (n w : Nat) (v : BitVec (8 * w)) (r : Register) : val (wbytes s n w v) r = val s r := by
  unfold wbytes
  generalize List.ofFn _ = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact ih _

theorem xval_wbytes (s : OState) (n w : Nat) (v : BitVec (8 * w)) (r : BitVec 5) : xval (wbytes s n w v) r = xval s r := by
  unfold xval; rw [val_wbytes]

/-- Cutting out all bits. -/
theorem whole_cut {n : Nat} (v : BitVec (n + 1)) : Sail.BitVec.extractLsb v n 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < n - 0 + 1 := by omega
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.getLsbD_extractLsb', this]

section
variable {s : OState} (h : Good s)
include h

theorem write_ea_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) :
    run (mem_write_ea (pa a) w .Machine (.Store .Data) .PBMT_PMA false false false) s =
      if Step32.isRam a then .ok (.Ok ()) s else .ok (.Err (pa a, .E_SAMO_Access_Fault ())) s := by
  unfold mem_write_ea
  by_cases c : Step32.isRam a = true
  · have c' : allowed (.Store .Data) a = true := c
    ev [prio_run h .store a w hw hal, c, c', split_run h, misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags, pmp_run h]
    simp only [Int.toNat_one]
    rw [until1]
    ev [pmp_run h]
  · have c' : ¬ allowed (.Store .Data) a = true := c
    ev [prio_run h .store a w hw hal, c, c', accFault]

theorem checked_write_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) (v : BitVec (8 * w)) :
    run (checked_mem_write (pa a) w v (.Store .Data) .PBMT_PMA .Machine () false false false) s =
      if Step32.isRam a then .ok (.Ok true) (wbytes s a.toNat w v) else .ok (.Err (pa a, .E_SAMO_Access_Fault ())) s := by
  unfold checked_mem_write
  by_cases c : Step32.isRam a = true
  · have c' : allowed (.Store .Data) a = true := c
    ev [prio_run h .store a w hw hal, c, c', split_run h, misaligned_order, sys_misaligned_order_decreasing, write_kind_of_flags, pmp_run h]
    simp only [Int.toNat_one]
    rw [until1]
    rcases hw with rfl | rfl | rfl
    · ev [pmp_run h, mmio_w_run h, addr_add0, Int.toNat_zero, Int.toNat_one, Int.zero_mul, Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_add, Int.mul_zero,
        Int.sub_self, beq_self_eq_true, Int.toNat_natCast, Int.ofNat_eq_natCast]
      have e : BitVec.setWidth 8 (Sail.BitVec.extractLsb v 7 0) = v := by
        rw [whole_cut (n := 7)]; exact BitVec.setWidth_eq v
      have r := write_ram_run s a 1 v
      rw [← e] at r
      erw [r]
      rw [e]
      rfl
    · ev [pmp_run h, mmio_w_run h, addr_add0, Int.toNat_zero, Int.toNat_one, Int.zero_mul, Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_add, Int.mul_zero,
        Int.sub_self, beq_self_eq_true, Int.toNat_natCast, Int.ofNat_eq_natCast]
      have e : BitVec.setWidth 16 (Sail.BitVec.extractLsb v 15 0) = v := by
        rw [whole_cut (n := 15)]; exact BitVec.setWidth_eq v
      have r := write_ram_run s a 2 v
      rw [← e] at r
      erw [r]
      rw [e]
      rfl
    · ev [pmp_run h, mmio_w_run h, addr_add0, Int.toNat_zero, Int.toNat_one, Int.zero_mul, Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_add, Int.mul_zero,
        Int.sub_self, beq_self_eq_true, Int.toNat_natCast, Int.ofNat_eq_natCast]
      have e : BitVec.setWidth 32 (Sail.BitVec.extractLsb v 31 0) = v := by
        rw [whole_cut (n := 31)]; exact BitVec.setWidth_eq v
      have r := write_ram_run s a 4 v
      rw [← e] at r
      erw [r]
      rw [e]
      rfl
  · have c' : ¬ allowed (.Store .Data) a = true := c
    ev [prio_run h .store a w hw hal, c, c', accFault]

theorem write_value_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) (v : BitVec (8 * w)) :
    run (mem_write_value (pa a) w v .Machine (.Store .Data) .PBMT_PMA false false false) s =
      if Step32.isRam a then .ok (.Ok true) (wbytes s a.toNat w v) else .ok (.Err (pa a, .E_SAMO_Access_Fault ())) s := by
  unfold mem_write_value mem_write_value_priv_meta
  have r := checked_write_run h a w hw hal v
  by_cases c : Step32.isRam a = true
  · rw [ite_eq_left c] at r ⊢
    rw [run_bind]; erw [r]; rfl
  · rw [ite_eq_right c] at r ⊢
    rw [run_bind]; erw [r]; rfl

theorem write_addr_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (v : BitVec (8 * w)) :
    run (vmem_write_addr (.Virtaddr a) w v (.Store .Data) info false false false) s =
      if a.toNat % w ≠ 0 then .ok (.Err (.Trap (.Machine, ctx (.E_SAMO_Addr_Align ()) a, val s PC))) s
      else if Step32.isRam a then .ok (.Ok true) (wbytes s a.toNat w v)
      else .ok (.Err (.Trap (.Machine, ctx (.E_SAMO_Access_Fault ()) a, val s PC))) s := by
  unfold vmem_write_addr
  have e : info.eff_privilege = .Machine := rfl
  have e1 : (false == is_store_conditional (MemoryAccessType.Store mem_payload.Data)) = true := rfl
  have e2 : plat_misaligned_exception (.Store .Data) false = some .AlignmentException := rfl
  by_cases hal : a.toNat % w = 0
  · have ea := write_ea_run h a w hw hal
    have vv := write_value_run h a w hw hal v
    ev [e, e1, aligned_va, hal, decide_true, bits_of_virtaddr, split_page_run h a w hw hal, virt_no, satp_run h, bare_ne, sys_misaligned_order_decreasing,
        ne_eq, not_true_eq_false, translate_run h .store]
    have vv' : run (mem_write_value (pa a) (if (false && (decide ((0 : Int) > 0) && !false)) = true then (w : Int) else (w : Int)).toNat
        (BitVec.setWidth (8 * (if (false && (decide ((0 : Int) > 0) && !false)) = true then (w : Int) else (w : Int)).toNat) (Sail.BitVec.extractLsb v ((8 * (if (false && (decide ((0 : Int) > 0) && !false)) = true then (w : Int) else (w : Int))) - 1).toNat 0))
        .Machine (.Store .Data) .PBMT_PMA false false false) s =
      if Step32.isRam a then .ok (.Ok true) (wbytes s a.toNat w v) else .ok (.Err (pa a, .E_SAMO_Access_Fault ())) s := by
      rcases hw with rfl | rfl | rfl
      · show run (mem_write_value (pa a) 1 (BitVec.setWidth 8 (Sail.BitVec.extractLsb v 7 0)) .Machine (.Store .Data) .PBMT_PMA false false false) s = _
        have ev : BitVec.setWidth 8 (Sail.BitVec.extractLsb v 7 0) = v := by
          rw [whole_cut (n := 7)]; exact BitVec.setWidth_eq v
        rw [ev]; exact vv
      · show run (mem_write_value (pa a) 2 (BitVec.setWidth 16 (Sail.BitVec.extractLsb v 15 0)) .Machine (.Store .Data) .PBMT_PMA false false false) s = _
        have ev : BitVec.setWidth 16 (Sail.BitVec.extractLsb v 15 0) = v := by
          rw [whole_cut (n := 15)]; exact BitVec.setWidth_eq v
        rw [ev]; exact vv
      · show run (mem_write_value (pa a) 4 (BitVec.setWidth 32 (Sail.BitVec.extractLsb v 31 0)) .Machine (.Store .Data) .PBMT_PMA false false false) s = _
        have ev : BitVec.setWidth 32 (Sail.BitVec.extractLsb v 31 0) = v := by
          rw [whole_cut (n := 31)]; exact BitVec.setWidth_eq v
        rw [ev]; exact vv
    by_cases c : Step32.isRam a = true
    · ev [ea, vv', c, ite_self, Int.toNat_natCast]
    · ev [ea, c, ite_self, same_vaddr, bits_of_virtaddr, memexc_run h, Int.toNat_natCast]
  · ev [e, e1, e2, aligned_va, hal, decide_false, bits_of_virtaddr, memexc_run h, ne_eq, not_false_eq_true]

theorem vmem_write_run (r : BitVec 5) (off : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (v : BitVec (8 * w)) :
    run (vmem_write (rg r) off w v (.Store .Data) false false false) s =
      if (xval s r + off).toNat % w ≠ 0 then .ok (.Err (.Trap (.Machine, ctx (.E_SAMO_Addr_Align ()) (xval s r + off), val s PC))) s
      else if Step32.isRam (xval s r + off) then .ok (.Ok true) (wbytes s (xval s r + off).toNat w v)
      else .ok (.Err (.Trap (.Machine, ctx (.E_SAMO_Access_Fault ()) (xval s r + off), val s PC))) s := by
  unfold vmem_write vmem_write_explicit
  ev [info_run h .store, addr_run h]
  rw [write_addr_run h (xval s r + off) w hw v]
  split
  · rfl
  · split <;> rfl

omit h in
theorem low_cut {m : Nat} (x : BitVec m) (n : Nat) : x.extractLsb' 0 n = x.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hj]

omit h in
theorem get_ins (m : Std.ExtHashMap Nat (BitVec 8)) (k n : Nat) (x : BitVec 8) : (m.insert k x).get? n = if k = n then some x else m.get? n := by
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  simp only [beq_iff_eq]

omit h in
theorem cut_byte (v : BitVec 32) (w i : Nat) (hi : i < w) (hw : w ≤ 4) : (v.setWidth (8 * w)).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have : 8 * i + j < 8 * w := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, this]

omit h in
/-- The bytes of a store on the two sides. -/
theorem store_rel {σ : Step32.State} (hm : MemRel σ.mem s) (wd : Step32.Width) (a v : BitVec 32) (hal : a.toNat % wd.bytes = 0)
    (hr : Step32.isRam a = true) : MemRel (σ.store wd a v).mem (wbytes s a.toNat wd.bytes (v.setWidth (8 * wd.bytes))) := by
  intro b hb
  have hl := isMem_lt b hb
  have ha : a.toNat < 0x8000 := by simpa [Step32.isRam] using hr
  have ne (i : Nat) (hi : i < 4) : (a + BitVec.ofNat 32 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have key (i : Nat) (hi : i < 4) : (a.toNat + i = b.toNat) ↔ b = a + BitVec.ofNat 32 i := by
    rw [← ne i hi, BitVec.toNat_inj]; exact eq_comm
  have k0 : (a.toNat = b.toNat) ↔ b = a := by rw [BitVec.toNat_inj]; exact eq_comm
  have hb' := hm b hb
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have ne1 : ¬ a + 1#32 = a := by intro e; have := ne 1 (by omega); rw [e] at this; omega
  have ne2 : ¬ a + 2#32 = a := by intro e; have := ne 2 (by omega); rw [e] at this; omega
  have ne3 : ¬ a + 3#32 = a := by intro e; have := ne 3 (by omega); rw [e] at this; omega
  have ne21 : ¬ a + 2#32 = a + 1#32 := by intro e; have := ne 2 (by omega); rw [e, ne 1 (by omega)] at this; omega
  have ne31 : ¬ a + 3#32 = a + 1#32 := by intro e; have := ne 3 (by omega); rw [e, ne 1 (by omega)] at this; omega
  have ne32 : ¬ a + 3#32 = a + 2#32 := by intro e; have := ne 3 (by omega); rw [e, ne 2 (by omega)] at this; omega
  cases wd
  · show ((s.mem.insert (a.toNat + 8 * 0) (((v.setWidth (8 * 1)).extractLsb' (8 * 0) 8))).get? b.toNat) = _
    rw [cut_byte v 1 0 (by omega) (by omega)]
    simp only [get_ins, Nat.mul_zero, Nat.add_zero, k0, Step32.State.store]
    by_cases c0 : b = a
    · simp [c0]
    · simp only [c0, hb', ite_false]; simp
  · show (((s.mem.insert (a.toNat + 0) (((v.setWidth (8 * 2)).extractLsb' (8 * 0) 8))).insert (a.toNat + 1)
      (((v.setWidth (8 * 2)).extractLsb' (8 * 1) 8))).get? b.toNat) = _
    rw [cut_byte v 2 0 (by omega) (by omega), cut_byte v 2 1 (by omega) (by omega)]
    simp only [get_ins, Nat.mul_zero, Nat.add_zero, k0, k1, Step32.State.store]
    by_cases c0 : b = a
    · subst c0
      have : ¬ b = b + 1#32 := fun e => ne1 e.symm
      simp [this]
    · by_cases c1 : b = a + 1#32
      · subst c1; simp [ne1]
      · simp only [c0, c1, hb', ite_false]; simp [c1]
  · show (((((s.mem.insert (a.toNat + 0) (((v.setWidth (8 * 4)).extractLsb' (8 * 0) 8))).insert (a.toNat + 1)
      (((v.setWidth (8 * 4)).extractLsb' (8 * 1) 8))).insert (a.toNat + 2) (((v.setWidth (8 * 4)).extractLsb' (8 * 2) 8))).insert (a.toNat + 3)
      (((v.setWidth (8 * 4)).extractLsb' (8 * 3) 8))).get? b.toNat) = _
    rw [cut_byte v 4 0 (by omega) (by omega), cut_byte v 4 1 (by omega) (by omega), cut_byte v 4 2 (by omega) (by omega),
      cut_byte v 4 3 (by omega) (by omega)]
    simp only [get_ins, Nat.mul_zero, Nat.add_zero, k0, k1, k2, k3, Step32.State.store]
    by_cases c0 : b = a
    · subst c0
      have e1 : ¬ b = b + 1#32 := fun e => ne1 e.symm
      have e2 : ¬ b = b + 2#32 := fun e => ne2 e.symm
      have e3 : ¬ b = b + 3#32 := fun e => ne3 e.symm
      simp [e1, e2, e3]
    · by_cases c1 : b = a + 1#32
      · subst c1
        have e2 : ¬ a + 1#32 = a + 2#32 := fun e => ne21 e.symm
        have e3 : ¬ a + 1#32 = a + 3#32 := fun e => ne31 e.symm
        simp [ne1, e2, e3]
      · by_cases c2 : b = a + 2#32
        · subst c2
          have e3 : ¬ a + 2#32 = a + 3#32 := fun e => ne32 e.symm
          simp [ne2, ne21, e3]
        · by_cases c3 : b = a + 3#32
          · subst c3; simp [ne3, ne31, ne32]
          · simp only [c0, c1, c2, c3, hb', ite_false]; simp [c1, c2, c3]

theorem exec_store (wd : Step32.Width) (r1 r2 : BitVec 5) (imm : BitVec 12) :
    run (execute (.STORE (imm, rg r2, rg r1, wd.bytes))) s =
      let a := xval s r1 + imm.signExtend 32
      if !Step32.aligned wd a then .ok (.Trap (.Machine, ctx (.E_SAMO_Addr_Align ()) a, val s PC)) s
      else if Step32.isRam a then .ok (.Retire_Success ()) (wbytes s a.toNat wd.bytes ((xval s r2).setWidth (8 * wd.bytes)))
      else .ok (.Trap (.Machine, ctx (.E_SAMO_Access_Fault ()) a, val s PC)) s := by
  have hw : wd.bytes = 1 ∨ wd.bytes = 2 ∨ wd.bytes = 4 := by cases wd <;> simp [Step32.Width.bytes]
  have hx : decide (wd.bytes ≤ Functions.xlen_bytes) = true := by cases wd <;> rfl
  have vr := vmem_write_run h r1 (imm.signExtend 32) wd.bytes hw ((xval s r2).setWidth (8 * wd.bytes))
  have dv : BitVec.setWidth (8 * wd.bytes) (Sail.BitVec.extractLsb (xval s r2) (((wd.bytes : Int) * 8) - 1).toNat 0) = (xval s r2).setWidth (8 * wd.bytes) := by
    cases wd
    · show BitVec.setWidth 8 (BitVec.extractLsb' 0 8 (xval s r2)) = BitVec.setWidth 8 (xval s r2)
      rw [BitVec.setWidth_eq]; exact low_cut _ _
    · show BitVec.setWidth 16 (BitVec.extractLsb' 0 16 (xval s r2)) = BitVec.setWidth 16 (xval s r2)
      rw [BitVec.setWidth_eq]; exact low_cut _ _
    · show BitVec.setWidth 32 (BitVec.extractLsb' 0 32 (xval s r2)) = BitVec.setWidth 32 (xval s r2)
      rw [BitVec.setWidth_eq]; exact low_cut _ _
  show run (execute_STORE imm (rg r2) (rg r1) wd.bytes) s = _
  by_cases hal : (xval s r1 + imm.signExtend 32).toNat % wd.bytes = 0
  · have al : Step32.aligned wd (xval s r1 + imm.signExtend 32) = true := decide_eq_true hal
    by_cases c : Step32.isRam (xval s r1 + imm.signExtend 32) = true
    · ev [execute_STORE, hx, rX_run h.full, sign_extend, Sail.BitVec.signExtend, dv, vr, hal, c, al, RETIRE_SUCCESS, ne_eq, not_true_eq_false]
    · ev [execute_STORE, hx, rX_run h.full, sign_extend, Sail.BitVec.signExtend, dv, vr, hal, c, al, ne_eq, not_true_eq_false]
  · have al : Step32.aligned wd (xval s r1 + imm.signExtend 32) = false := decide_eq_false hal
    ev [execute_STORE, hx, rX_run h.full, sign_extend, Sail.BitVec.signExtend, dv, vr, hal, al, ne_eq, not_false_eq_true]

end

end Link
