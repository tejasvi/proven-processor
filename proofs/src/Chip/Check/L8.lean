/-
Chip.Check.L8: the kernel checks that the stored numbers of feed-forward part 8 are the units of its nodes.
-/
import Chip.Circuit

namespace Chip.Check

theorem stored8 : chkNodes (T0.own 8) T0.slot T0.old nodes8 (ff 8) = true := by decide +kernel
theorem ids8 : chkIds T0 8 0 nodes8 = true := by decide +kernel
theorem outs8 : chkOuts T0 8 (ff 8) = true := by decide +kernel

end Chip.Check
