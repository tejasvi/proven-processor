import Link.Mem

/-!
# Reading memory

`mem_read_run`: an allowed aligned read of 1, 2 or 4 bytes gives the bytes of the memory, lowest first; a forbidden one gives the access fault.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

attribute [local congr] bind_congr' bindE_congr'

/-- A loop with one turn. -/
theorem until1 {ε α : Type} (cond : α → SailME ε Bool) (x : α) (f : α → SailME ε α) (s : OState) :
    runE (untilFuelM 1 cond x f) s =
      Res.bindE (runE (f x) s) (fun y s' => Res.bindE (runE (cond y) s') (fun _ s'' => .ok (.ok y) s'')) := by
  unfold untilFuelM untilFuelM.go
  rw [runE_bind]
  congr 1
  funext y s'
  rw [runE_bind]
  congr 1
  funext b s''
  cases b <;> rfl

section
variable {s : OState} (h : Good s)
include h

theorem pmp_run (x : physaddr) (w : Nat) (acc : MemoryAccessType mem_payload) (p : Privilege) : run (pmpCheck x w acc p) s = .ok none s := by
  unfold pmpCheck
  have e : (sys_pmp_count == 0) = true := rfl
  ev [e]

theorem prio_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hal : a.toNat % w = 0) :
    run (check_pma_with_pmp_priority acc .PBMT_PMA .Machine (pa a) w false) s =
      if allowed acc a then .ok (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) s else .ok (.Err (accFault acc)) s := by
  unfold check_pma_with_pmp_priority
  by_cases c : allowed acc a = true
  · ev [pma_run h ha a w hw hal, c]
  · ev [pma_run h ha a w hw hal, c, pmp_run h]

theorem split_run (a : BitVec 32) (w : Nat) : run (split_misaligned (pa a) w 0 .CannotSplit) s = .ok (1, (w : Int)) s := by
  unfold split_misaligned pa
  have e : (Splittability.CannotSplit == Splittability.CannotSplit) = true := rfl
  ev [e]

theorem clint_run (x : physaddr) (w : Nat) : run (within_clint x w) s = .ok false s := by
  cases x; unfold within_clint plat_have_clint; ev []
theorem sig_run (x : physaddr) (w : Nat) : run (within_sig x w) s = .ok false s := by
  cases x; unfold within_sig plat_have_sig; ev []
theorem htif_run (x : physaddr) (w : Nat) : run (within_htif_writable x w) s = .ok false s := by
  cases x; unfold within_htif_writable; ev [run_read h.full, h.htif]
theorem mmio_r_run (x : physaddr) (w : Nat) : run (within_mmio_readable x w) s = .ok false s := by
  unfold within_mmio_readable within_htif_readable get_config_rvfi
  ev [clint_run h, sig_run h, htif_run h]
theorem mmio_w_run (x : physaddr) (w : Nat) : run (within_mmio_writable x w) s = .ok false s := by
  unfold within_mmio_writable get_config_rvfi
  ev [clint_run h, sig_run h, htif_run h]

end

/-- One byte. -/
theorem byte_run (s : OState) (n : Nat) (b : BitVec 8) (hb : s.mem.get? n = some b) : run (PreSail.readByte n) s = .ok b s := by
  unfold PreSail.readByte
  have hg : run (get : SailM OState) s = .ok s s := rfl
  rw [run_bind, hg, bind_ok, hb]
  rfl

theorem bytes1 (s : OState) (n : Nat) (b0 : BitVec 8) (h0 : s.mem.get? n = some b0) :
    run (PreSail.readBytes 1 n) s = .ok (b0, none) s := by
  show run (PreSail.readByte n >>= fun b => pure (b, none)) s = _
  rw [run_bind, byte_run s n b0 h0]; rfl

theorem bytes2 (s : OState) (n : Nat) (b0 b1 : BitVec 8) (h0 : s.mem.get? n = some b0) (h1 : s.mem.get? (n + 1) = some b1) :
    run (PreSail.readBytes 2 n) s = .ok (b1 ++ b0, none) s := by
  show run (PreSail.readByte n >>= fun b => PreSail.readBytes 1 (n + 1) >>= fun x => pure (x.1.append b, x.2)) s = _
  rw [run_bind, byte_run s n b0 h0, bind_ok, run_bind, bytes1 s (n + 1) b1 h1]; rfl

theorem bytes3 (s : OState) (n : Nat) (b0 b1 b2 : BitVec 8) (h0 : s.mem.get? n = some b0) (h1 : s.mem.get? (n + 1) = some b1)
    (h2 : s.mem.get? (n + 2) = some b2) : run (PreSail.readBytes 3 n) s = .ok (b2 ++ b1 ++ b0, none) s := by
  show run (PreSail.readByte n >>= fun b => PreSail.readBytes 2 (n + 1) >>= fun x => pure (x.1.append b, x.2)) s = _
  rw [run_bind, byte_run s n b0 h0, bind_ok, run_bind, bytes2 s (n + 1) b1 b2 h1 h2]; rfl

theorem bytes4 (s : OState) (n : Nat) (b0 b1 b2 b3 : BitVec 8) (h0 : s.mem.get? n = some b0) (h1 : s.mem.get? (n + 1) = some b1)
    (h2 : s.mem.get? (n + 2) = some b2) (h3 : s.mem.get? (n + 3) = some b3) :
    run (PreSail.readBytes 4 n) s = .ok (b3 ++ b2 ++ b1 ++ b0, none) s := by
  show run (PreSail.readByte n >>= fun b => PreSail.readBytes 3 (n + 1) >>= fun x => pure (x.1.append b, x.2)) s = _
  rw [run_bind, byte_run s n b0 h0, bind_ok, run_bind, bytes3 s (n + 1) b1 b2 b3 h1 h2 h3]; rfl

theorem pa_nat (a : BitVec 32) : (bits_of_physaddr (pa a)).toNat = a.toNat := by
  show (a.setWidth 34).toNat = _
  simp only [BitVec.toNat_setWidth]; have := a.isLt; omega

/-- The official memory read of `w` bytes, once the bytes are known. -/
theorem ram_run (s : OState) (a : BitVec 32) (w : Nat) (v : BitVec (8 * w)) (hv : run (PreSail.readBytes w a.toNat) s = .ok (v, none) s) :
    run (read_ram .Read_plain (pa a) w false) s = .ok (v, ()) s := by
  unfold read_ram pa LeanRV32DExecutable.ConcurrencyInterfaceV1.sail_mem_read PreSail.sail_mem_read
  have e : (a.setWidth 34).toNat = a.toNat := pa_nat a
  ev [e, hv]

/-- Overwriting all bits. -/
theorem whole {n : Nat} (x v : BitVec (n + 1)) : Sail.BitVec.updateSubrange x n 0 v = v := by
  unfold Sail.BitVec.updateSubrange Sail.BitVec.updateSubrange'
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < n - 0 + 1 := by omega
  simp [hi, this]

theorem addr_add0 (a : BitVec 32) : physaddr.Physaddr (BitVec.addInt (bits_of_physaddr (pa a)) 0) = pa a := by
  unfold BitVec.addInt pa bits_of_physaddr
  simp

section
variable {s : OState} (h : Good s)
include h

theorem checked_read_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hal : a.toNat % w = 0) (v : BitVec (8 * w)) (hv : allowed acc a = true → run (PreSail.readBytes w a.toNat) s = .ok (v, none) s) :
    run (checked_mem_read acc .PBMT_PMA .Machine (pa a) w false false false false) s =
      if allowed acc a then .ok (.Ok (v, ())) s else .ok (.Err (pa a, accFault acc)) s := by
  unfold checked_mem_read
  by_cases c : allowed acc a = true
  · have hv := ram_run s a w v (hv c)
    ev [prio_run h ha a w hw hal, c, split_run h, misaligned_order, sys_misaligned_order_decreasing, read_kind_of_flags, pmp_run h]
    rcases hw with rfl | rfl | rfl
    · simp only [Int.toNat_one]
      rw [until1]
      ev [pmp_run h, mmio_r_run h, hv, addr_add0, Int.toNat_zero, Int.toNat_one, Int.zero_mul, Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_add, Int.mul_zero,
        Int.sub_self, beq_self_eq_true, Int.toNat_natCast, Int.ofNat_eq_natCast]
      refine congrArg (fun x => EStateM.Result.ok (Result.Ok (x, ())) s) ?_
      show BitVec.setWidth 8 (BitVec.setWidth 8 (BitVec.setWidth 8 (Sail.BitVec.updateSubrange (BitVec.setWidth 8 (zeros (n := 8))) 7 0 (BitVec.setWidth 8 v)))) = v
      simp only [BitVec.setWidth_eq]
      exact whole (n := 7) _ _
    · simp only [Int.toNat_one]
      rw [until1]
      ev [pmp_run h, mmio_r_run h, hv, addr_add0, Int.toNat_zero, Int.toNat_one, Int.zero_mul, Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_add, Int.mul_zero,
        Int.sub_self, beq_self_eq_true, Int.toNat_natCast, Int.ofNat_eq_natCast]
      refine congrArg (fun x => EStateM.Result.ok (Result.Ok (x, ())) s) ?_
      show BitVec.setWidth 16 (BitVec.setWidth 16 (BitVec.setWidth 16 (Sail.BitVec.updateSubrange (BitVec.setWidth 16 (zeros (n := 16))) 15 0 (BitVec.setWidth 16 v)))) = v
      simp only [BitVec.setWidth_eq]
      exact whole (n := 15) _ _
    · simp only [Int.toNat_one]
      rw [until1]
      ev [pmp_run h, mmio_r_run h, hv, addr_add0, Int.toNat_zero, Int.toNat_one, Int.zero_mul, Int.natCast_zero, Int.natCast_one, Int.mul_one, Int.zero_add, Int.mul_zero,
        Int.sub_self, beq_self_eq_true, Int.toNat_natCast, Int.ofNat_eq_natCast]
      refine congrArg (fun x => EStateM.Result.ok (Result.Ok (x, ())) s) ?_
      show BitVec.setWidth 32 (BitVec.setWidth 32 (BitVec.setWidth 32 (Sail.BitVec.updateSubrange (BitVec.setWidth 32 (zeros (n := 32))) 31 0 (BitVec.setWidth 32 v)))) = v
      simp only [BitVec.setWidth_eq]
      exact whole (n := 31) _ _
  · ev [prio_run h ha a w hw hal, c]

theorem mem_read_run {acc : MemoryAccessType mem_payload} (ha : Plain acc) (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4)
    (hal : a.toNat % w = 0) (v : BitVec (8 * w)) (hv : allowed acc a = true → run (PreSail.readBytes w a.toNat) s = .ok (v, none) s) :
    run (mem_read acc .PBMT_PMA .Machine (pa a) w false false false) s =
      if allowed acc a then .ok (.Ok v) s else .ok (.Err (pa a, accFault acc)) s := by
  unfold mem_read mem_read_priv_meta
  by_cases c : allowed acc a = true
  · ev [checked_read_run h ha a w hw hal v hv, c, MemoryOpResult_drop_meta]
  · ev [checked_read_run h ha a w hw hal v hv, c, MemoryOpResult_drop_meta]

omit h in
theorem mvs : (Privilege.Machine == Privilege.VirtualSupervisor) = false := rfl
omit h in
theorem mvu : (Privilege.Machine == Privilege.VirtualUser) = false := rfl
omit h in
theorem bare_eq : (SATPMode.Bare == SATPMode.Bare) = true := rfl
omit h in
theorem bare_ne : (bne SATPMode.Bare SATPMode.Bare) = false := rfl
omit h in
theorem virt_no : privLevel_is_virtual .Machine = false := rfl

/-- The access information in machine mode. -/
def info : AccessInfo := { eff_privilege := .Machine, pmlen := 0, as_guest := false }

omit h in
theorem transform_id (a : BitVec 32) : pm_transform_PA (.Virtaddr a) (Int.toNat 0) = .Virtaddr a := by
  unfold pm_transform_PA
  show virtaddr.Virtaddr ((a.extractLsb' 0 32).setWidth 32) = _
  rw [BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb', hi]

theorem info_run {acc : MemoryAccessType mem_payload} (_ha : Plain acc) : run (default_access_info acc) s = .ok info s := by
  unfold default_access_info
  have pm : run (get_pmlen acc .Machine) s = .ok 0 s := by
    unfold get_pmlen is_pmm_applicable
    have e : (Functions.xlen == 64) = false := rfl
    ev [e]
  ev [run_read h.full, h.priv, eff_run h, pm]
  rfl

theorem addr_run (r : BitVec 5) (off : BitVec 32) (acc : MemoryAccessType mem_payload) (w : Nat) :
    run (get_transformed_data_addr (rg r) off acc info w) s = .ok (.Ext_DataAddr_OK (.Virtaddr (xval s r + off))) s := by
  unfold get_transformed_data_addr ext_data_get_addr transform_effective_address info
  ev [rX_run h.full, satp_run h, mvs, mvu, bare_eq, transform_id]

theorem memexc_run (e : ExceptionType) (a : BitVec 32) : run (memory_exception e a info) s = .ok (.Trap (.Machine, ctx e a, val s PC)) s := by
  unfold memory_exception
  rw [trap_run h]; rfl

omit h in
theorem aligned_va (a : BitVec 32) (w : Nat) : is_aligned_vaddr (.Virtaddr a) w = decide (a.toNat % w = 0) := by
  unfold is_aligned_vaddr
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _)]
  by_cases c : a.toNat % w = 0
  · have : ((a.toNat : Int) % (w : Int)) = 0 := by exact_mod_cast c
    simp [c, this]
  · have : ¬ ((a.toNat : Int) % (w : Int)) = 0 := by exact_mod_cast c
    simp [c, this]

omit h in
theorem low_zero (a : BitVec 32) (k : Nat) (hk : k < 32) (hal : a.toNat % 2 ^ k = 0) : a &&& BitVec.ofNat 32 (2 ^ k - 1) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  have h2 : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, hal]
  rfl

omit h in
/-- An aligned access of 1, 2 or 4 bytes stays inside a page. -/
theorem same_page (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) :
    (a &&& 0xFFFFF000#32) = (BitVec.subInt (BitVec.addInt a (w : Int)) 1 &&& 0xFFFFF000#32) := by
  have key (c : BitVec 32) (h0 : a &&& c = 0#32) (hc : c &&& 0xFFFFF000#32 = 0#32) : (a &&& 0xFFFFF000#32) = ((a + c) &&& 0xFFFFF000#32) := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0, BitVec.and_or_distrib_right, hc, BitVec.or_zero]
  have e (n m : BitVec 32) : a + n - m = a + (n - m) := by rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  unfold BitVec.subInt BitVec.addInt
  rcases hw with rfl | rfl | rfl
  · rw [e]; exact key _ (low_zero a 0 (by omega) (by omega)) (by decide)
  · rw [e]; exact key _ (low_zero a 1 (by omega) (by omega)) (by decide)
  · rw [e]; exact key _ (low_zero a 2 (by omega) (by omega)) (by decide)

theorem split_page_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) :
    run (split_on_page_boundary a w) s = .ok ((w : Int), 0) s := by
  unfold split_on_page_boundary
  have m : (Sail.BitVec.updateSubrange ((ones (n := (Sail.BitVec.length a))) : (BitVec 32)) ((Functions.pagesize_bits : Int) - 1).toNat 0
      (zeros (n := ((12 - 1) - (0 - 1) : Int).toNat))) = 0xFFFFF000#32 := by
    show Sail.BitVec.updateSubrange (ones (n := 32)) 11 0 (zeros (n := 12)) = _
    decide
  have e : ((a &&& 0xFFFFF000#32) == (BitVec.subInt (BitVec.addInt a (w : Int)) 1 &&& 0xFFFFF000#32)) = true := by
    rw [beq_iff_eq]; exact same_page a w hw hal
  show run (if ((a &&& _) == (_ &&& _)) = true then _ else _) s = _
  erw [m]
  ev [e]

omit h in
theorem same_vaddr (a : BitVec 32) : offset_virtaddr_by (.Virtaddr a) (pa a) (pa a) = .Virtaddr a := by
  unfold offset_virtaddr_by pa
  simp only [BitVec.sub_self]
  congr 1
  show a + (0#34).extractLsb' 0 32 = a
  simp

theorem read_value_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (hal : a.toNat % w = 0) (v : BitVec (8 * w))
    (hv : allowed (.Load .Data) a = true → run (PreSail.readBytes w a.toNat) s = .ok (v, none) s) :
    run (translate_and_read_value (.Virtaddr a) w (.Load .Data) info false false false) s =
      if allowed (.Load .Data) a then .ok (.Ok (pa a, v)) s
      else .ok (.Err (.Trap (.Machine, ctx (.E_Load_Access_Fault ()) a, val s PC))) s := by
  unfold translate_and_read_value
  have e : info.eff_privilege = .Machine := rfl
  by_cases c : allowed (.Load .Data) a = true
  · ev [e, translate_run h .load, mem_read_run h .load a w hw hal v hv, c]
  · ev [e, translate_run h .load, mem_read_run h .load a w hw hal v hv, c, same_vaddr, bits_of_virtaddr, memexc_run h, accFault]

theorem read_addr_run (a : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (v : BitVec (8 * w))
    (hv : a.toNat % w = 0 → allowed (.Load .Data) a = true → run (PreSail.readBytes w a.toNat) s = .ok (v, none) s) :
    run (vmem_read_addr (.Virtaddr a) w (.Load .Data) info false false false) s =
      if a.toNat % w ≠ 0 then .ok (.Err (.Trap (.Machine, ctx (.E_Load_Addr_Align ()) a, val s PC))) s
      else if allowed (.Load .Data) a then .ok (.Ok v) s
      else .ok (.Err (.Trap (.Machine, ctx (.E_Load_Access_Fault ()) a, val s PC))) s := by
  unfold vmem_read_addr
  have e : info.eff_privilege = .Machine := rfl
  have e1 : (false == is_load_reserved (MemoryAccessType.Load mem_payload.Data)) = true := rfl
  have e2 : plat_misaligned_exception (.Load .Data) false = some .AlignmentException := rfl
  by_cases hal : a.toNat % w = 0
  · have rv := read_value_run h a w hw hal v (hv hal)
    ev [e, e1, aligned_va, hal, decide_true, bits_of_virtaddr, split_page_run h a w hw hal, virt_no, satp_run h, bare_ne, sys_misaligned_order_decreasing,
        ne_eq, not_true_eq_false]
    have rv' : run (translate_and_read_value (.Virtaddr a)
        (if (false && (decide ((0 : Int) > 0) && !false)) = true then (w : Int) else (w : Int)).toNat (.Load .Data) info false false false) s =
      if allowed (.Load .Data) a then .ok (.Ok (pa a, v)) s
      else .ok (.Err (.Trap (.Machine, ctx (.E_Load_Access_Fault ()) a, val s PC))) s := rv
    by_cases c : allowed (.Load .Data) a = true
    · ev [rv', c, ite_self]
      refine congrArg (fun x => EStateM.Result.ok (Result.Ok x) s) ?_
      rcases hw with rfl | rfl | rfl
      · show Sail.BitVec.updateSubrange (zeros (n := 8)) 7 0 (BitVec.setWidth 8 v) = v
        rw [BitVec.setWidth_eq]; exact whole (n := 7) _ _
      · show Sail.BitVec.updateSubrange (zeros (n := 16)) 15 0 (BitVec.setWidth 16 v) = v
        rw [BitVec.setWidth_eq]; exact whole (n := 15) _ _
      · show Sail.BitVec.updateSubrange (zeros (n := 32)) 31 0 (BitVec.setWidth 32 v) = v
        rw [BitVec.setWidth_eq]; exact whole (n := 31) _ _
    · ev [rv', c, ite_self]
  · ev [e, e1, e2, aligned_va, hal, decide_false, bits_of_virtaddr, memexc_run h, ne_eq, not_false_eq_true]

/-- The value a load brings, as the official model writes it. -/
theorem vmem_read_run (r : BitVec 5) (off : BitVec 32) (w : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4) (v : BitVec (8 * w))
    (hv : (xval s r + off).toNat % w = 0 → allowed (.Load .Data) (xval s r + off) = true →
      run (PreSail.readBytes w (xval s r + off).toNat) s = .ok (v, none) s) :
    run (vmem_read (rg r) off w (.Load .Data) false false false) s =
      if (xval s r + off).toNat % w ≠ 0 then .ok (.Err (.Trap (.Machine, ctx (.E_Load_Addr_Align ()) (xval s r + off), val s PC))) s
      else if allowed (.Load .Data) (xval s r + off) then .ok (.Ok v) s
      else .ok (.Err (.Trap (.Machine, ctx (.E_Load_Access_Fault ()) (xval s r + off), val s PC))) s := by
  unfold vmem_read vmem_read_explicit
  ev [info_run h .load, addr_run h]
  have := read_addr_run h (xval s r + off) w hw v hv
  rw [this]
  split
  · rfl
  · split <;> rfl

end

end Link
