/-
Chip.Check.A11: the kernel checks every stored row of attention part 11: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA11 : partA 11 = true := by decide +kernel
theorem outsA11 : outsB 11 = true := by decide +kernel

end Chip.Check
