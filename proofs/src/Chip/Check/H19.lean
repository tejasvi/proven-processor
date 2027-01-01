/-
Chip.Check.H19: the kernel checks that the stored numbers of attention part 19 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads19 : chkHeads (T0.own 19) T0.slot Chip.heads19 Data.hlits19 = true := by decide +kernel

end Chip.Check
