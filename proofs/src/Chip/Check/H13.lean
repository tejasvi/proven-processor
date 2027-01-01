/-
Chip.Check.H13: the kernel checks that the stored numbers of attention part 13 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads13 : chkHeads (T0.own 13) T0.slot Chip.heads13 Data.hlits13 = true := by decide +kernel

end Chip.Check
