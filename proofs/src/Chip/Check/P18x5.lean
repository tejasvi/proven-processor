/-
Chip.Check.P18x5: the kernel checks units 7500 to 8557 of feed-forward part 18 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p18_15 : pieceOK 18 (upC 18) 500 15 = true := by decide +kernel
theorem p18_16 : pieceOK 18 (upC 18) 500 16 = true := by decide +kernel
theorem p18_17 : pieceOK 18 (upC 18) 500 17 = true := by decide +kernel

end Chip.Check
