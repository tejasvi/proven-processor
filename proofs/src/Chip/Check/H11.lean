/-
Chip.Check.H11: the kernel checks that the stored numbers of attention part 11 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads11 : chkHeads (T0.own 11) T0.slot Chip.heads11 Data.hlits11 = true := by decide +kernel

end Chip.Check
