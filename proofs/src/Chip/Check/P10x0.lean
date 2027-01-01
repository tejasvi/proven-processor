/-
Chip.Check.P10x0: the kernel checks units 0 to 1499 of feed-forward part 10 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p10_0 : pieceOK 10 (upC 10) 500 0 = true := by decide +kernel
theorem p10_1 : pieceOK 10 (upC 10) 500 1 = true := by decide +kernel
theorem p10_2 : pieceOK 10 (upC 10) 500 2 = true := by decide +kernel

end Chip.Check
