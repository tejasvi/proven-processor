/-
Chip.Check.A1: the kernel checks every stored row of attention part 1: its sum is exact in 32 bits, its value short, its place a new one, and the output rows write the columns they may write.
-/
import Chip.FloatChk

namespace Chip.Check

theorem rowsA1 : partA 1 = true := by decide +kernel
theorem outsA1 : outsB 1 = true := by decide +kernel

end Chip.Check
