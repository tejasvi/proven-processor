/-
Sha.Decoded: the decoded instructions of the program, cut into the pieces that the proof takes together.  (Written by a script from the text of the program; the last theorem says that they are the
decoded words of `Sha.Program`.)  Registers: 5, 6, 7 are t0, t1, t2; 8 is s0; 10 to 17 are a0 to a7; 28 to 31 are t3 to t6.
-/
import Sha.Straight

namespace Sha

open Step32 (Inst)

/-- words 0 to 2: before the first loop -/
def pre1 : List Inst := [
  .lui 8 0x20, .opImm .add 5 0 0x0, .opImm .add 6 0 0x40]

/-- words 3 to 12: one word of the block, without the store -/
def body1 : List Inst := [
  .load .byte true 7 5 0x0, .load .byte true 28 5 0x1, .load .byte true 29 5 0x2, .load .byte true 30 5 0x3, .shiftImm .sll 7 7 24,
  .shiftImm .sll 28 28 16, .shiftImm .sll 29 29 8, .op .or 7 7 28, .op .or 7 7 29, .op .or 7 7 30]

/-- words 13 to 15: store it and go on -/
def end1 : List Inst := [
  .store .word 5 7 0x0, .opImm .add 5 5 0x4, .branch .ne 5 6 0x1fd0]

/-- words 16 to 16: between the loops -/
def pre2 : List Inst := [
  .opImm .add 6 0 0x100]

/-- words 17 to 41: one word of the schedule, without the store -/
def body2 : List Inst := [
  .load .word false 7 5 0xff8, .shiftImm .srl 28 7 17, .shiftImm .sll 29 7 15, .op .or 28 28 29, .shiftImm .srl 29 7 19,
  .shiftImm .sll 30 7 13, .op .or 29 29 30, .op .xor 28 28 29, .shiftImm .srl 29 7 10, .op .xor 28 28 29,
  .load .word false 7 5 0xfe4, .op .add 28 28 7, .load .word false 7 5 0xfc4, .shiftImm .srl 29 7 7, .shiftImm .sll 30 7 25,
  .op .or 29 29 30, .shiftImm .srl 30 7 18, .shiftImm .sll 31 7 14, .op .or 30 30 31, .op .xor 29 29 30,
  .shiftImm .srl 30 7 3, .op .xor 29 29 30, .op .add 28 28 29, .load .word false 7 5 0xfc0, .op .add 28 28 7]

/-- words 42 to 44: store it and go on -/
def end2 : List Inst := [
  .store .word 5 28 0x0, .opImm .add 5 5 0x4, .branch .ne 5 6 0x1f94]

/-- words 45 to 53: the starting values -/
def pre3 : List Inst := [
  .load .word false 10 8 0x100, .load .word false 11 8 0x104, .load .word false 12 8 0x108, .load .word false 13 8 0x10c, .load .word false 14 8 0x110,
  .load .word false 15 8 0x114, .load .word false 16 8 0x118, .load .word false 17 8 0x11c, .opImm .add 5 0 0x0]

/-- words 54 to 101: one round, and the next address -/
def body3 : List Inst := [
  .shiftImm .srl 7 14 6, .shiftImm .sll 28 14 26, .op .or 7 7 28, .shiftImm .srl 28 14 11, .shiftImm .sll 29 14 21,
  .op .or 28 28 29, .op .xor 7 7 28, .shiftImm .srl 28 14 25, .shiftImm .sll 29 14 7, .op .or 28 28 29,
  .op .xor 7 7 28, .op .add 7 17 7, .op .and 28 14 15, .opImm .xor 29 14 0xfff, .op .and 29 29 16,
  .op .xor 28 28 29, .op .add 7 7 28, .op .add 28 8 5, .load .word false 28 28 0x0, .op .add 7 7 28,
  .load .word false 28 5 0x0, .op .add 7 7 28, .shiftImm .srl 28 10 2, .shiftImm .sll 29 10 30, .op .or 28 28 29,
  .shiftImm .srl 29 10 13, .shiftImm .sll 30 10 19, .op .or 29 29 30, .op .xor 28 28 29, .shiftImm .srl 29 10 22,
  .shiftImm .sll 30 10 10, .op .or 29 29 30, .op .xor 28 28 29, .op .and 29 10 11, .op .and 30 10 12,
  .op .xor 29 29 30, .op .and 30 11 12, .op .xor 29 29 30, .op .add 28 28 29, .opImm .add 17 16 0x0,
  .opImm .add 16 15 0x0, .opImm .add 15 14 0x0, .op .add 14 13 7, .opImm .add 13 12 0x0, .opImm .add 12 11 0x0,
  .opImm .add 11 10 0x0, .op .add 10 7 28, .opImm .add 5 5 0x4]

/-- words 102 to 102: go on -/
def end3 : List Inst := [
  .branch .ne 5 6 0x1f40]

/-- words 103 to 126: the digest: add, store -/
def sums : List Inst := [
  .load .word false 7 8 0x100, .op .add 10 10 7, .store .word 0 10 0x100, .load .word false 7 8 0x104, .op .add 11 11 7,
  .store .word 0 11 0x104, .load .word false 7 8 0x108, .op .add 12 12 7, .store .word 0 12 0x108, .load .word false 7 8 0x10c,
  .op .add 13 13 7, .store .word 0 13 0x10c, .load .word false 7 8 0x110, .op .add 14 14 7, .store .word 0 14 0x110,
  .load .word false 7 8 0x114, .op .add 15 15 7, .store .word 0 15 0x114, .load .word false 7 8 0x118, .op .add 16 16 7,
  .store .word 0 16 0x118, .load .word false 7 8 0x11c, .op .add 17 17 7, .store .word 0 17 0x11c]

/-- words 127 to 134: load the digest -/
def loads : List Inst := [
  .load .word false 10 0 0x100, .load .word false 11 0 0x104, .load .word false 12 0 0x108, .load .word false 13 0 0x10c, .load .word false 14 0 0x110,
  .load .word false 15 0 0x114, .load .word false 16 0 0x118, .load .word false 17 0 0x11c]

/-- words 135 to 135: stop -/
def last : List Inst := [
  .ebreak]

/-- these pieces, one after the other, are the decoded program -/
theorem decoded : insts = pre1 ++ body1 ++ end1 ++ pre2 ++ body2 ++ end2 ++ pre3 ++ body3 ++ end3 ++ sums ++ loads ++ last := by decide +kernel

end Sha
