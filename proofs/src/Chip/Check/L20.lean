/-
Chip.Check.L20: the kernel checks that the stored numbers of feed-forward part 20 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored20 : chkNodes (T0.own 20) T0.slot T0.old nodes20 (ff 20) = true := by decide +kernel
theorem ids20 : chkIds T0 20 0 nodes20 = true := by decide +kernel
theorem outs20 : chkOuts T0 20 (ff 20) = true := by decide +kernel

end Chip.Check
