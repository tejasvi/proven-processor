/-
Chip.Check.A21: the kernel checks every stored row of attention part 21: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA21 : partA 21 = true := by decide +kernel
theorem outsA21 : outsB 21 = true := by decide +kernel

end Chip.Check
