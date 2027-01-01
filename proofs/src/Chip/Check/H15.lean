/-
Chip.Check.H15: the kernel checks that the stored numbers of attention part 15 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads15 : chkHeads (T0.own 15) T0.slot Chip.heads15 Data.hlits15 = true := by decide +kernel

end Chip.Check
