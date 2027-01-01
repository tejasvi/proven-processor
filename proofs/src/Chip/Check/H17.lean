/-
Chip.Check.H17: the kernel checks that the stored numbers of attention part 17 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads17 : chkHeads (T0.own 17) T0.slot Chip.heads17 Data.hlits17 = true := by decide +kernel

end Chip.Check
