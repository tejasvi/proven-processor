/-
Chip.Check.P2: the check of feed-forward part 2 for the machine's arithmetic, by the kernel.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem part2 : partOK 2 (upC 2) = true := by decide +kernel

end Chip.Check
