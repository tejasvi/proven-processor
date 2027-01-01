/-
Chip.Ranges: the range of every value, as a table, and the ranges of the columns before each part.
-/
import Chip.FloatList
import Chip.Circuit
import Chip.NetTrace
import Chip.Data.Ranges

namespace Chip

/-- a column holds a number in its range, or, where the table gives no usable range, a power of one half -/
def Ranged (y : ℚ) (r : Rng) : Prop := (r.k ≤ KM → In y r) ∧ (¬r.k ≤ KM → Halving y)

/-- the range of value `v`; a value that does not exist (an empty column) is 0 -/
def rgV (v : ℕ) : Rng :=
  if v < Data.rangeN then
    let x := (Data.rangeT >>> (32 * v)) % 4294967296
    ⟨(x % 4096 : ℕ) - 512, (x / 4096 % 4096 : ℕ) - 512, x / 16777216⟩
  else ⟨0, 0, 0⟩

/-- the range of column `s` before part `l` -/
def rgC (l s : ℕ) : Rng := if s < 62 then ⟨2 ^ 40, 2 ^ 40, 0⟩ else rgV (T0.own l s)

end Chip
