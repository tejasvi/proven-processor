/-
Chip.Check.A19: the kernel checks every stored row of attention part 19: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA19 : partA 19 = true := by decide +kernel
theorem outsA19 : outsB 19 = true := by decide +kernel

end Chip.Check
