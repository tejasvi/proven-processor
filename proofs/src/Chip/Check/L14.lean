/-
Chip.Check.L14: the kernel checks that the stored numbers of feed-forward part 14 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored14 : chkNodes (T0.own 14) T0.slot T0.old nodes14 (ff 14) = true := by decide +kernel
theorem ids14 : chkIds T0 14 0 nodes14 = true := by decide +kernel
theorem outs14 : chkOuts T0 14 (ff 14) = true := by decide +kernel

end Chip.Check
