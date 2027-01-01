import Link.Basic

/-!
# The states we talk about

`Good s`: the official model is in machine mode, active, with interrupts off, extension M on, a plain (direct) trap vector outside the code memory, and has the memory
map of our configuration.
Every step keeps this.  All other privileged registers may hold anything.
-/

open LeanRV32DExecutable LeanRV32DExecutable.Functions
open Sail Sail.ConcurrencyInterfaceV1
open Register

namespace Link

/-- The attributes that all four regions share. -/
def attrs (kind : MemoryRegionType) (x r w : Bool) : PMA :=
  { mem_type := kind, cacheable := false, coherent := true, executable := x, readable := r, writable := w,
    read_idempotent := true, write_idempotent := true,
    misaligned_exceptions := { load_store := some .AlignmentException, vector := some .AccessFault, amo := .AccessFault, lrsc := .AccessFault },
    atomic_support := .AMONone, reservability := .RsrvNone, supports_cbo_zero := false, supports_pte_read := false,
    supports_pte_write := false, misaligned_atomicity_granule_size_exp := 0, vector_misaligned_atomicity_granule_size_exp := 0 }

/-- The memory map, as the configuration file gives it to the official model:
- 0x00000 to 0x07FFF, 32 KB of RAM: loads and stores;
- 0x08000 to 0x08FFF, the page with the text buffer: loads only.  The buffer is its first half, 2 KB; only the host writes it, between two runs.  The second half is empty: it is here because the
  official model takes only regions of whole pages, 4 KB;
- 0x20000 to 0x3FFFF, 128 KB of read-only data: loads only;
- 0x40000 to 0x7FFFF, 256 KB of code: instruction fetch only.
Every other address raises the access fault of the manual, for loads, stores and fetches. -/
def regions : List PMA_Region :=
  [ { base := 0#64, size := 0x8000#64, attributes := attrs .MainMemory false true true, include_in_device_tree := false },
    { base := 0x8000#64, size := 0x1000#64, attributes := attrs .IOMemory false true false, include_in_device_tree := false },
    { base := 0x20000#64, size := 0x20000#64, attributes := attrs .IOMemory false true false, include_in_device_tree := false },
    { base := 0x40000#64, size := 0x40000#64, attributes := attrs .IOMemory true false false, include_in_device_tree := false } ]

structure Good (s : OState) : Prop where
  full : Full s
  priv : val s cur_privilege = .Machine
  misaM : _get_Misa_M (val s misa) = 1#1
  mie : _get_Mstatus_MIE (val s mstatus) = 0#1
  mprv : _get_Mstatus_MPRV (val s mstatus) = 0#1
  active : val s hart_state = .HART_ACTIVE ()
  elp : val s Register.elp = 0#1
  htif : val s htif_tohost_base = none
  pma : val s pma_regions = regions
  tvec : trapVectorMode_forwards (_get_Mtvec_Mode (val s mtvec)) = .TV_Direct
  /-- the trap vector lies outside the code memory -/
  tout : Step32.isCode (_get_Mtvec_Base (val s mtvec) ++ 0b00#2) = false

/-- The registers that `Good` looks at. -/
def fixed : Register → Bool
  | .cur_privilege | .misa | .mstatus | .hart_state | .elp | .htif_tohost_base | .pma_regions | .mtvec => true
  | _ => false

theorem Good.wr {s : OState} (h : Good s) {r : Register} (v : RegisterType r) (hr : fixed r = false) : Good (wr s r v) := by
  have ne (q : Register) (hq : fixed q = true) : r ≠ q := by rintro rfl; simp [hr] at hq
  constructor
  · exact h.full.wr r v
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.priv
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.misaM
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.mie
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.mprv
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.active
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.elp
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.htif
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.pma
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.tvec
  · rw [val_wr_ne s v (ne _ rfl)]; exact h.tout

theorem Good.wm {s : OState} (h : Good s) (a : Nat) (b : BitVec 8) : Good (wm s a b) :=
  ⟨h.full, h.priv, h.misaM, h.mie, h.mprv, h.active, h.elp, h.htif, h.pma, h.tvec, h.tout⟩

end Link
