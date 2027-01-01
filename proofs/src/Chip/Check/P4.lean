/-
Chip.Check.P4: the check of feed-forward part 4 for the machine's arithmetic, by the kernel.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem part4 : partOK 4 (upC 4) = true := by decide +kernel

end Chip.Check
