/-
Chip.Check.A15: the kernel checks every stored row of attention part 15: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA15 : partA 15 = true := by decide +kernel
theorem outsA15 : outsB 15 = true := by decide +kernel

end Chip.Check
