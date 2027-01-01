/-
Chip.Check.A7: the kernel checks every stored row of attention part 7: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA7 : partA 7 = true := by decide +kernel
theorem outsA7 : outsB 7 = true := by decide +kernel

end Chip.Check
