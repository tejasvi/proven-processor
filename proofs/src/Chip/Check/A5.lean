/-
Chip.Check.A5: the kernel checks every stored row of attention part 5: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA5 : partA 5 = true := by decide +kernel
theorem outsA5 : outsB 5 = true := by decide +kernel

end Chip.Check
