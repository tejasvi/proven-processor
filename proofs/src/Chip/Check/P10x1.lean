/-
Chip.Check.P10x1: the kernel checks units 1500 to 2999 of feed-forward part 10 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p10_3 : pieceOK 10 (upC 10) 500 3 = true := by decide +kernel
theorem p10_4 : pieceOK 10 (upC 10) 500 4 = true := by decide +kernel
theorem p10_5 : pieceOK 10 (upC 10) 500 5 = true := by decide +kernel

end Chip.Check
