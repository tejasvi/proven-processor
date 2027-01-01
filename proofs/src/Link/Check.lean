import Link.Boot

/-!
# The official start-up, part 2: the model's own check of its configuration

`init_model` first asks `config_is_valid`; `valid_run`: the answer is yes for our configuration.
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

theorem cv1 : check_privs () = true := by rfl
theorem cv2 : check_tvecs () = true := by rfl
theorem cv3 : check_mstatus_fields () = true := by rfl
theorem cv4 : check_physaddr_bits () = true := by rfl
theorem cv5 : check_vlen_elen () = true := by rfl
theorem cv6 : check_vext_config () = true := by
  unfold check_vext_config
  simp [hartSupports, vector_support_ge, vector_support_level, num_of_vector_support, Functions.elen_exp, Functions.not]
theorem cv7 : check_pmp () = true := by rfl
theorem cv8 : check_extension_param_constraints () = true := by rfl
theorem cv9 : check_version_constraints () = true := by rfl
theorem cv10 : check_stateen_config () = true := by rfl
theorem cm1 {s : OState} : run (check_mmu_config ()) s = .ok true s := by rfl
theorem cpma : check_pma_regions regions (zeros (n := 64)) (zeros (n := 64))
      { zama16b := false
        ziccamoa := false
        ziccamoc := false
        ziccif := true
        zicclsm := false
        ziccrse := false
        ssccptr := false
        svadu := false } false = true := by rfl
theorem cne : (regions == []) = false := by rfl
theorem cw1 {s : OState} (h : Full s) (hp : val s pma_regions = regions) (n : String) (k : Option MemoryRegionType) (a b : BitVec 64) :
    ∃ x, run (within_configured_pma_memory n k a b) s = .ok x s := by
  unfold within_configured_pma_memory
  ev [run_read h, hp]
  split
  · exact ⟨_, rfl⟩
  · split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
theorem ct1 {s : OState} : run (to_bits_checked (l := 64) 33554432) s = .ok 33554432#64 s := by rfl
theorem ct2 {s : OState} : run (to_bits_checked (l := 64) 49152) s = .ok 49152#64 s := by rfl
theorem ct3 {s : OState} : run (to_bits_checked (l := 64) 201326592) s = .ok 201326592#64 s := by rfl
theorem cm2 {s : OState} (h : Full s) (hp : val s pma_regions = regions) : run (check_mem_layout ()) s = .ok true s := by
  obtain ⟨x1, w1a⟩ := cw1 h hp "CLINT (platform.clint)" (some .IOMemory) 33554432#64 49152#64
  obtain ⟨x2, w1b⟩ := cw1 h hp "simple interrupt generator (platform.simple_interrupt_generator)" (some .IOMemory) 201326592#64 (zero_extend (m := 64) plat_sig_size)
  unfold check_mem_layout
  ev [run_read h, hp, cne, cpma, ct1, ct2, ct3, w1a, w1b]
theorem cm3 {s : OState} : run (check_mmio_devices ()) s = .ok true s := by rfl
theorem cm4 {s : OState} : run (check_misc_extension_dependencies ()) s = .ok true s := by rfl

theorem valid_run {s : OState} (h : Full s) (hp : val s pma_regions = regions) : run (config_is_valid ()) s = .ok true s := by
  unfold config_is_valid
  ev [cv1, cv2, cv3, cv4, cv5, cv6, cv7, cv8, cv9, cv10, cm1, cm2 h hp, cm3, cm4]

end Link
