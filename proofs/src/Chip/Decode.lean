/-
Chip.Decode: how the stored units are packed into large numbers.  Every unit is a run of 16-bit words, lowest first: output column,
output pattern, length of the up row, length of the gate row, then the (column, pattern) pairs of both rows.
-/
import Chip.Raw

namespace Chip

/-- `n` pairs of 16-bit words -/
def pairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, x => (x % 65536, x / 65536 % 65536) :: pairs n (x / 4294967296)

/-- `n` stored units -/
def unitsOf : ℕ → ℕ → List Raw
  | 0, _ => []
  | n + 1, x =>
    let nu := x / 4294967296 % 65536
    let ng := x / 281474976710656 % 65536
    ⟨x % 65536, x / 65536 % 65536, pairs nu (x / 18446744073709551616), pairs ng (x / 2 ^ (64 + 32 * nu))⟩ ::
      unitsOf n (x / 2 ^ (64 + 32 * (nu + ng)))

/-- the stored units of a list of literals -/
def unpack : List (ℕ × ℕ) → List Raw
  | [] => []
  | (n, x) :: l => unitsOf n x ++ unpack l

end Chip
