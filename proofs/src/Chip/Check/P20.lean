/-
Chip.Check.P20: the check of feed-forward part 20 for the machine's arithmetic, by the kernel.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem part20 : partOK 20 (upC 20) = true := by decide +kernel

end Chip.Check
