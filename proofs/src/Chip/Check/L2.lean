/-
Chip.Check.L2: the kernel checks that the stored numbers of feed-forward part 2 are the units of its nodes and, behind them, the pairs that empty the
columns of the token's own code.
-/
import Chip.NetTrace

namespace Chip.Check

theorem stored2 : chkNodes (T0.own 2) T0.slot T0.old nodes2 front2 = true := by decide +kernel
theorem ids2 : chkIds T0 2 0 nodes2 = true := by decide +kernel
theorem outs2 : chkOuts T0 2 front2 = true := by decide +kernel
theorem clear2 : chkPairs 194 back2 = true := by decide +kernel
theorem clear2_length : back2.length = 42 := by decide +kernel

end Chip.Check
