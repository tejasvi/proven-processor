/-
Chip.Check.P14x1: the kernel checks units 1500 to 2999 of feed-forward part 14 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p14_3 : pieceOK 14 (upC 14) 500 3 = true := by decide +kernel
theorem p14_4 : pieceOK 14 (upC 14) 500 4 = true := by decide +kernel
theorem p14_5 : pieceOK 14 (upC 14) 500 5 = true := by decide +kernel

end Chip.Check
