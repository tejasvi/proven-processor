/-
Chip.Data.All: the stored units of each feed-forward part, in file order (generated).
-/
import Chip.Decode
import Chip.Data.Tables
import Chip.Data.R2_0
import Chip.Data.R4_0
import Chip.Data.R4_1
import Chip.Data.R8_0
import Chip.Data.R8_1
import Chip.Data.R8_2
import Chip.Data.R8_3
import Chip.Data.R8_4
import Chip.Data.R10_0
import Chip.Data.R10_1
import Chip.Data.R10_2
import Chip.Data.R10_3
import Chip.Data.R10_4
import Chip.Data.R10_5
import Chip.Data.R10_6
import Chip.Data.R10_7
import Chip.Data.R12_0
import Chip.Data.R12_1
import Chip.Data.R12_2
import Chip.Data.R12_3
import Chip.Data.R12_4
import Chip.Data.R12_5
import Chip.Data.R12_6
import Chip.Data.R14_0
import Chip.Data.R14_1
import Chip.Data.R14_2
import Chip.Data.R14_3
import Chip.Data.R16_0
import Chip.Data.R16_1
import Chip.Data.R16_2
import Chip.Data.R16_3
import Chip.Data.R16_4
import Chip.Data.R16_5
import Chip.Data.R16_6
import Chip.Data.R16_7
import Chip.Data.R16_8
import Chip.Data.R18_0
import Chip.Data.R18_1
import Chip.Data.R18_2
import Chip.Data.R18_3
import Chip.Data.R18_4
import Chip.Data.R18_5
import Chip.Data.R18_6
import Chip.Data.R18_7
import Chip.Data.R18_8
import Chip.Data.R20_0
import Chip.Data.R20_1
import Chip.Data.R22_0
import Chip.Data.R22_1

namespace Chip.Data

/-- the 357 stored units of feed-forward part 2 -/
def lits2 : List (ℕ × ℕ) := R2_0

/-- the 1615 stored units of feed-forward part 4 -/
def lits4 : List (ℕ × ℕ) := R4_0 ++ R4_1

/-- the 4159 stored units of feed-forward part 8 -/
def lits8 : List (ℕ × ℕ) := R8_0 ++ R8_1 ++ R8_2 ++ R8_3 ++ R8_4

/-- the 8025 stored units of feed-forward part 10 -/
def lits10 : List (ℕ × ℕ) := R10_0 ++ R10_1 ++ R10_2 ++ R10_3 ++ R10_4 ++ R10_5 ++ R10_6 ++ R10_7

/-- the 6992 stored units of feed-forward part 12 -/
def lits12 : List (ℕ × ℕ) := R12_0 ++ R12_1 ++ R12_2 ++ R12_3 ++ R12_4 ++ R12_5 ++ R12_6

/-- the 3896 stored units of feed-forward part 14 -/
def lits14 : List (ℕ × ℕ) := R14_0 ++ R14_1 ++ R14_2 ++ R14_3

/-- the 8307 stored units of feed-forward part 16 -/
def lits16 : List (ℕ × ℕ) := R16_0 ++ R16_1 ++ R16_2 ++ R16_3 ++ R16_4 ++ R16_5 ++ R16_6 ++ R16_7 ++ R16_8

/-- the 8558 stored units of feed-forward part 18 -/
def lits18 : List (ℕ × ℕ) := R18_0 ++ R18_1 ++ R18_2 ++ R18_3 ++ R18_4 ++ R18_5 ++ R18_6 ++ R18_7 ++ R18_8

/-- the 1407 stored units of feed-forward part 20 -/
def lits20 : List (ℕ × ℕ) := R20_0 ++ R20_1

/-- the 1754 stored units of feed-forward part 22 -/
def lits22 : List (ℕ × ℕ) := R22_0 ++ R22_1

end Chip.Data
