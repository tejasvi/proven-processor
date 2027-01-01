/-
Chip.Check.P10x5: the kernel checks units 7500 to 8024 of feed-forward part 10 for the machine's arithmetic.
-/
import Chip.FloatParts
import Chip.Corr

namespace Chip.Check

theorem p10_15 : pieceOK 10 (upC 10) 500 15 = true := by decide +kernel
theorem p10_16 : pieceOK 10 (upC 10) 500 16 = true := by decide +kernel

end Chip.Check
