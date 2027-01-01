/-
Chip.Check.A9: the kernel checks every stored row of attention part 9: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA9 : partA 9 = true := by decide +kernel
theorem outsA9 : outsB 9 = true := by decide +kernel

end Chip.Check
