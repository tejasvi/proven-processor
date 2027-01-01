/-
Chip.Check.L12: the kernel checks that the stored numbers of feed-forward part 12 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored12 : chkNodes (T0.own 12) T0.slot T0.old nodes12 (ff 12) = true := by decide +kernel
theorem ids12 : chkIds T0 12 0 nodes12 = true := by decide +kernel
theorem outs12 : chkOuts T0 12 (ff 12) = true := by decide +kernel

end Chip.Check
