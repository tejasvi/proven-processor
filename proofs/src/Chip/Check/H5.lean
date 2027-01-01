/-
Chip.Check.H5: the kernel checks that the stored numbers of attention part 5 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads5 : chkHeads (T0.own 5) T0.slot Chip.heads5 Data.hlits5 = true := by decide +kernel

end Chip.Check
