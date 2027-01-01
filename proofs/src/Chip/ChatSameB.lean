/-
Chip.ChatSameB: the queries and output gates of the heads read only values that two positions with the same tables share (see Chip.ChatSame), each from an earlier part; and every value has its source.
-/
import Chip.ChatSame

namespace Chip

theorem knownH5 : heads5.all (knownH 5) = true := by decide +kernel
theorem knownH7 : heads7.all (knownH 7) = true := by decide +kernel
theorem knownH9 : heads9.all (knownH 9) = true := by decide +kernel
theorem knownH11 : heads11.all (knownH 11) = true := by decide +kernel
theorem knownH13 : heads13.all (knownH 13) = true := by decide +kernel
theorem knownH15 : heads15.all (knownH 15) = true := by decide +kernel
theorem knownH17 : heads17.all (knownH 17) = true := by decide +kernel
theorem knownH19 : heads19.all (knownH 19) = true := by decide +kernel

/-- a value that no token and no attention part gives is made by the feed-forward part in front of its level -/
def sourceIn (l : ℕ) (ds : List Node) : Bool := let m := madeMask ds; (List.range 2954).all fun v => sourceOk v || !Nat.beq (T0.level v) (l + 1) || Nat.testBit m v
theorem source2 : sourceIn 2 nodes2 = true := by decide +kernel
theorem source4 : sourceIn 4 nodes4 = true := by decide +kernel
theorem source8 : sourceIn 8 nodes8 = true := by decide +kernel
theorem source10 : sourceIn 10 nodes10 = true := by decide +kernel
theorem source12 : sourceIn 12 nodes12 = true := by decide +kernel
theorem source14 : sourceIn 14 nodes14 = true := by decide +kernel
theorem source16 : sourceIn 16 nodes16 = true := by decide +kernel
theorem source18 : sourceIn 18 nodes18 = true := by decide +kernel
theorem source20 : sourceIn 20 nodes20 = true := by decide +kernel
/-- the levels that occur -/
theorem source_level : ((List.range 2954).all fun v => sourceOk v || ([3, 5, 9, 11, 13, 15, 17, 19, 21] : List ℕ).any (Nat.beq (T0.level v))) = true := by decide +kernel

end Chip
