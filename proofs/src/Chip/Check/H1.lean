/-
Chip.Check.H1: the kernel checks that the stored numbers of attention part 1 are the rows of its named heads.
-/
import Chip.Circuit
import Chip.Data.HAll

namespace Chip.Check

theorem heads1 : chkHeads (T0.own 1) T0.slot Chip.heads1 Data.hlits1 = true := by decide +kernel

end Chip.Check
