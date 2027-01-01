/-
Chip.Check.P10x3: the kernel checks units 4500 to 5999 of feed-forward part 10 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p10_9 : pieceOK 10 (upC 10) 500 9 = true := by decide +kernel
theorem p10_10 : pieceOK 10 (upC 10) 500 10 = true := by decide +kernel
theorem p10_11 : pieceOK 10 (upC 10) 500 11 = true := by decide +kernel

end Chip.Check
