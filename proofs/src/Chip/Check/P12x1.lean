/-
Chip.Check.P12x1: the kernel checks units 1500 to 2999 of feed-forward part 12 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p12_3 : pieceOK 12 (upC 12) 500 3 = true := by decide +kernel
theorem p12_4 : pieceOK 12 (upC 12) 500 4 = true := by decide +kernel
theorem p12_5 : pieceOK 12 (upC 12) 500 5 = true := by decide +kernel

end Chip.Check
