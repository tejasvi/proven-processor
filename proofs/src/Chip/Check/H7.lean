/-
Chip.Check.H7: the kernel checks that the stored numbers of attention part 7 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads7 : chkHeads (T0.own 7) T0.slot Chip.heads7 Data.hlits7 = true := by decide +kernel

end Chip.Check
