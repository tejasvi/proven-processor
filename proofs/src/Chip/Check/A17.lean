/-
Chip.Check.A17: the kernel checks every stored row of attention part 17: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA17 : partA 17 = true := by decide +kernel
theorem outsA17 : outsB 17 = true := by decide +kernel

end Chip.Check
