/-
Chip.Check.L10: the kernel checks that the stored numbers of feed-forward part 10 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored10 : chkNodes (T0.own 10) T0.slot T0.old nodes10 (ff 10) = true := by decide +kernel
theorem ids10 : chkIds T0 10 0 nodes10 = true := by decide +kernel
theorem outs10 : chkOuts T0 10 (ff 10) = true := by decide +kernel

end Chip.Check
