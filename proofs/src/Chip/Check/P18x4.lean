/-
Chip.Check.P18x4: the kernel checks units 6000 to 7499 of feed-forward part 18 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p18_12 : pieceOK 18 (upC 18) 500 12 = true := by decide +kernel
theorem p18_13 : pieceOK 18 (upC 18) 500 13 = true := by decide +kernel
theorem p18_14 : pieceOK 18 (upC 18) 500 14 = true := by decide +kernel

end Chip.Check
