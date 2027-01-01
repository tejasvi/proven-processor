/-
Chip.Check.L18: the kernel checks that the stored numbers of feed-forward part 18 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored18 : chkNodes (T0.own 18) T0.slot T0.old nodes18 (ff 18) = true := by decide +kernel
theorem ids18 : chkIds T0 18 0 nodes18 = true := by decide +kernel
theorem outs18 : chkOuts T0 18 (ff 18) = true := by decide +kernel

end Chip.Check
