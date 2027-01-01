/-
Chip.Check.H3: the kernel checks that the stored numbers of attention part 3 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads3 : chkHeads (T0.own 3) T0.slot Chip.heads3 Data.hlits3 = true := by decide +kernel

end Chip.Check
