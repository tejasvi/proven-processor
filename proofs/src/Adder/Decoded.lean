/-
Adder.Decoded: the decoded instructions of the program, one name for each word.  (Written by a script from the words.  That they are the decoded words of `Adder.Program` is checked by the kernel wherever a path uses them.)
-/
import Adder.Path

namespace Adder

open Step32 (Inst)

abbrev w0 : Inst := .opImm .add 17 0 0x5d
abbrev w1 : Inst := .ecall
abbrev w2 : Inst := .opImm .add 17 0 0x1
abbrev w3 : Inst := .opImm .add 10 0 0xa
abbrev w4 : Inst := .ecall
abbrev w5 : Inst := .opImm .add 10 0 0x100
abbrev w6 : Inst := .ecall
abbrev w7 : Inst := .opImm .add 10 0 0xa
abbrev w8 : Inst := .ecall
abbrev w9 : Inst := .lui 5 0x8
abbrev w10 : Inst := .opImm .add 6 5 0x510
abbrev w11 : Inst := .opImm .add 5 5 0x10
abbrev w12 : Inst := .opImm .add 7 0 0x0
abbrev w13 : Inst := .opImm .add 28 0 0x2
abbrev w14 : Inst := .opImm .add 10 0 0x0
abbrev w15 : Inst := .branch .ne 10 0 0x14
abbrev w16 : Inst := .branch .eq 5 6 0x108
abbrev w17 : Inst := .load .word false 10 5 0x0
abbrev w18 : Inst := .opImm .add 5 5 0x4
abbrev w19 : Inst := .jal 0 0x1ffff0
abbrev w20 : Inst := .opImm .and 12 10 0xff
abbrev w21 : Inst := .shiftImm .srl 10 10 8
abbrev w22 : Inst := .branch .eq 12 0 0x1fe4
abbrev w23 : Inst := .branch .eq 28 0 0x14
abbrev w24 : Inst := .opImm .add 12 12 0xfc2
abbrev w25 : Inst := .branch .ne 12 0 0x1fd8
abbrev w26 : Inst := .opImm .add 28 28 0xfff
abbrev w27 : Inst := .jal 0 0x1fffd0
abbrev w28 : Inst := .opImm .add 13 12 0xfc4
abbrev w29 : Inst := .branch .eq 13 0 0x14
abbrev w30 : Inst := .store .word 7 12 0x0
abbrev w31 : Inst := .store .word 7 0 0x4
abbrev w32 : Inst := .opImm .add 7 7 0x8
abbrev w33 : Inst := .jal 0 0x1fffb8
abbrev w34 : Inst := .opImm .add 28 7 0x0
abbrev w35 : Inst := .opImm .add 29 0 0x0
abbrev w36 : Inst := .opImm .add 11 0 0x0
abbrev w37 : Inst := .opImm .add 14 0 0xa
abbrev w38 : Inst := .opImm .add 15 0 0x2
abbrev w39 : Inst := .branch .eq 28 0 0x60
abbrev w40 : Inst := .opImm .add 28 28 0xff8
abbrev w41 : Inst := .load .word false 12 28 0x0
abbrev w42 : Inst := .opImm .add 13 12 0xfd0
abbrev w43 : Inst := .branch .ltu 13 14 0x34
abbrev w44 : Inst := .opImm .add 13 12 0xfd5
abbrev w45 : Inst := .branch .eq 13 0 0x1c
abbrev w46 : Inst := .opImm .add 13 12 0xfe0
abbrev w47 : Inst := .branch .eq 13 0 0x8
abbrev w48 : Inst := .branch .ne 12 14 0x88
abbrev w49 : Inst := .branch .eq 11 0 0x1fd8
abbrev w50 : Inst := .opImm .add 11 0 0x2
abbrev w51 : Inst := .jal 0 0x1fffd0
abbrev w52 : Inst := .branch .eq 11 0 0x78
abbrev w53 : Inst := .opImm .add 11 0 0x0
abbrev w54 : Inst := .opImm .add 29 0 0x0
abbrev w55 : Inst := .jal 0 0x1fffc0
abbrev w56 : Inst := .branch .eq 11 15 0x68
abbrev w57 : Inst := .opImm .add 11 0 0x1
abbrev w58 : Inst := .load .word false 10 29 0x4
abbrev w59 : Inst := .op .add 10 10 13
abbrev w60 : Inst := .store .word 29 10 0x4
abbrev w61 : Inst := .opImm .add 29 29 0x8
abbrev w62 : Inst := .jal 0 0x1fffa4
abbrev w63 : Inst := .branch .eq 11 0 0x4c
abbrev w64 : Inst := .opImm .add 11 0 0x0
abbrev w65 : Inst := .load .word false 10 28 0x4
abbrev w66 : Inst := .op .add 10 10 11
abbrev w67 : Inst := .op .divu 11 10 14
abbrev w68 : Inst := .op .remu 10 10 14
abbrev w69 : Inst := .store .word 28 10 0x4
abbrev w70 : Inst := .opImm .add 28 28 0x8
abbrev w71 : Inst := .branch .ne 28 7 0x1fe8
abbrev w72 : Inst := .opImm .add 28 28 0xff8
abbrev w73 : Inst := .load .word false 10 28 0x4
abbrev w74 : Inst := .branch .ne 10 0 0x8
abbrev w75 : Inst := .branch .ne 28 0 0x1ff4
abbrev w76 : Inst := .opImm .add 10 10 0x30
abbrev w77 : Inst := .ecall
abbrev w78 : Inst := .branch .eq 28 0 0x34
abbrev w79 : Inst := .opImm .add 28 28 0xff8
abbrev w80 : Inst := .load .word false 10 28 0x4
abbrev w81 : Inst := .jal 0 0x1fffec
abbrev w82 : Inst := .opImm .add 10 0 0x65
abbrev w83 : Inst := .ecall
abbrev w84 : Inst := .opImm .add 10 0 0x72
abbrev w85 : Inst := .ecall
abbrev w86 : Inst := .ecall
abbrev w87 : Inst := .opImm .add 10 0 0x6f
abbrev w88 : Inst := .ecall
abbrev w89 : Inst := .opImm .add 10 0 0x72
abbrev w90 : Inst := .ecall
abbrev w91 : Inst := .opImm .add 10 0 0xa
abbrev w92 : Inst := .ecall
abbrev w93 : Inst := .opImm .add 10 0 0x101
abbrev w94 : Inst := .ecall
abbrev w95 : Inst := .opImm .add 10 0 0xa
abbrev w96 : Inst := .ecall
abbrev w97 : Inst := .opImm .add 10 0 0x102
abbrev w98 : Inst := .ecall
abbrev w99 : Inst := .opImm .add 10 0 0xa
abbrev w100 : Inst := .ecall
abbrev w101 : Inst := .ecall
abbrev w102 : Inst := .opImm .add 10 0 0x103
abbrev w103 : Inst := .ecall
abbrev w104 : Inst := .opImm .add 10 0 0xa
abbrev w105 : Inst := .ecall
abbrev w106 : Inst := .jal 0 0x1ffe58

end Adder
