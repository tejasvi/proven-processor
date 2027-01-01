/-
Chip.Check.L4: the kernel checks that the stored numbers of feed-forward part 4 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored4 : chkNodes (T0.own 4) T0.slot T0.old nodes4 (ff 4) = true := by decide +kernel
theorem ids4 : chkIds T0 4 0 nodes4 = true := by decide +kernel
theorem outs4 : chkOuts T0 4 (ff 4) = true := by decide +kernel

end Chip.Check
