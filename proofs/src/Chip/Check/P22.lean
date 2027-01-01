/-
Chip.Check.P22: the check of feed-forward part 22 for the machine's arithmetic, by the kernel.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem part22 : partOK 22 (upC 22) = true := by decide +kernel

end Chip.Check
