/-
Chip.Check.H9: the kernel checks that the stored numbers of attention part 9 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads9 : chkHeads (T0.own 9) T0.slot Chip.heads9 Data.hlits9 = true := by decide +kernel

end Chip.Check
