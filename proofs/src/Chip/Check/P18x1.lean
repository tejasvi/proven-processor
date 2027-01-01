/-
Chip.Check.P18x1: the kernel checks units 1500 to 2999 of feed-forward part 18 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p18_3 : pieceOK 18 (upC 18) 500 3 = true := by decide +kernel
theorem p18_4 : pieceOK 18 (upC 18) 500 4 = true := by decide +kernel
theorem p18_5 : pieceOK 18 (upC 18) 500 5 = true := by decide +kernel

end Chip.Check
