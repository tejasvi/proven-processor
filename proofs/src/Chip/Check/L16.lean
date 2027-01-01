/-
Chip.Check.L16: the kernel checks that the stored numbers of feed-forward part 16 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored16 : chkNodes (T0.own 16) T0.slot T0.old nodes16 (ff 16) = true := by decide +kernel
theorem ids16 : chkIds T0 16 0 nodes16 = true := by decide +kernel
theorem outs16 : chkOuts T0 16 (ff 16) = true := by decide +kernel

end Chip.Check
