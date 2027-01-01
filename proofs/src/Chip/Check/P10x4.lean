/-
Chip.Check.P10x4: the kernel checks units 6000 to 7499 of feed-forward part 10 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p10_12 : pieceOK 10 (upC 10) 500 12 = true := by decide +kernel
theorem p10_13 : pieceOK 10 (upC 10) 500 13 = true := by decide +kernel
theorem p10_14 : pieceOK 10 (upC 10) 500 14 = true := by decide +kernel

end Chip.Check
