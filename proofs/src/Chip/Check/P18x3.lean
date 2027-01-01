/-
Chip.Check.P18x3: the kernel checks units 4500 to 5999 of feed-forward part 18 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p18_9 : pieceOK 18 (upC 18) 500 9 = true := by decide +kernel
theorem p18_10 : pieceOK 18 (upC 18) 500 10 = true := by decide +kernel
theorem p18_11 : pieceOK 18 (upC 18) 500 11 = true := by decide +kernel

end Chip.Check
