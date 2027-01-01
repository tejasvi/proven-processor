/-
Adder.Program: a program for the chat.  It adds.  The text of a tool call names an expression, and the user reads its value, or "error" if it is no plain sum.
The expression is what stands behind the second '>' up to the next '<'.  A plain sum: numbers of decimal digits with plus signs between them; blanks and line ends may stand around a number.
Each word stands beside its text in the usual assembler notation.  Registers: t0, t1, t2 are x5, x6, x7; a0 to a5 are x10 to x15; a7 is x17; t3, t4 are x28, x29.
-/
import Step32

namespace Adder

/-- the program, 107 words; its first word stands at address 0x40000 -/
def program : List Step32.Word := [
  0x05d00893, --   0  start: li a7, 93
  0x00000073, --   1         ecall                 # wait for the next tool call
  0x00100893, --   2         li a7, 1              # from now on ecall prints the character in a0
  0x00a00513, --   3         li a0, 10
  0x00000073, --   4         ecall
  0x10000513, --   5         li a0, 256            # <tool_response>
  0x00000073, --   6         ecall
  0x00a00513, --   7         li a0, 10
  0x00000073, --   8         ecall
  -- 1. find the expression, and write its characters into the cells 0, 1, 2, ...  A cell has two words: a character, and a number that is 0 for now.
  0x000082b7, --   9         lui t0, 8             # the text buffer stands at 0x8000, a row of 16 bytes for each token, filled up with zeros
  0x51028313, --  10         addi t1, t0, 1296     # the address behind its last row, row 80
  0x01028293, --  11         addi t0, t0, 16       # the first row is row 1
  0x00000393, --  12         li t2, 0              # the address of the next cell
  0x00200e13, --  13         li t3, 2              # so many '>' have to come
  0x00000513, --  14         li a0, 0              # what is left of the word that is being read, its next character at the bottom
  0x00051a63, --  15  read:  bnez a0, char
  0x10628463, --  16         beq t0, t1, error     # no '<' up to the end
  0x0002a503, --  17         lw a0, 0(t0)
  0x00428293, --  18         addi t0, t0, 4
  0xff1ff06f, --  19         j read
  0x0ff57613, --  20  char:  andi a2, a0, 255      # one character
  0x00855513, --  21         srli a0, a0, 8
  0xfe0602e3, --  22         beqz a2, read
  0x000e0a63, --  23         beqz t3, expr
  0xfc260613, --  24         addi a2, a2, -62      # '>'
  0xfc061ce3, --  25         bnez a2, read
  0xfffe0e13, --  26         addi t3, t3, -1
  0xfd1ff06f, --  27         j read
  0xfc460693, --  28  expr:  addi a3, a2, -60      # '<'
  0x00068a63, --  29         beqz a3, add
  0x00c3a023, --  30         sw a2, 0(t2)
  0x0003a223, --  31         sw zero, 4(t2)
  0x00838393, --  32         addi t2, t2, 8
  0xfb9ff06f, --  33         j read
  -- 2. from the last character to the first: add every digit to the number of the cell that belongs to its place
  0x00038e13, --  34  add:   mv t3, t2             # the cell of the character that was read last
  0x00000e93, --  35         li t4, 0              # the cell of the units
  0x00000593, --  36         li a1, 0              # 0: a number has to come, 1: a number is being read, 2: a number was read and blanks
  0x00a00713, --  37         li a4, 10
  0x00200793, --  38         li a5, 2
  0x060e0063, --  39  next:  beqz t3, done
  0xff8e0e13, --  40         addi t3, t3, -8
  0x000e2603, --  41         lw a2, 0(t3)
  0xfd060693, --  42         addi a3, a2, -48
  0x02e6ea63, --  43         bltu a3, a4, digit
  0xfd560693, --  44         addi a3, a2, -43      # '+'
  0x00068e63, --  45         beqz a3, plus
  0xfe060693, --  46         addi a3, a2, -32      # a blank
  0x00068463, --  47         beqz a3, blank
  0x08e61463, --  48         bne a2, a4, error     # a line end is 10 too
  0xfc058ce3, --  49  blank: beqz a1, next
  0x00200593, --  50         li a1, 2
  0xfd1ff06f, --  51         j next
  0x06058c63, --  52  plus:  beqz a1, error
  0x00000593, --  53         li a1, 0
  0x00000e93, --  54         li t4, 0              # the next digit is a unit again
  0xfc1ff06f, --  55         j next
  0x06f58463, --  56  digit: beq a1, a5, error     # two numbers without a plus sign
  0x00100593, --  57         li a1, 1
  0x004ea503, --  58         lw a0, 4(t4)
  0x00d50533, --  59         add a0, a0, a3
  0x00aea223, --  60         sw a0, 4(t4)
  0x008e8e93, --  61         addi t4, t4, 8
  0xfa5ff06f, --  62         j next
  0x04058663, --  63  done:  beqz a1, error
  -- 3. from the units on: one digit stays in each cell, the rest goes on to the next
  0x00000593, --  64         li a1, 0
  0x004e2503, --  65  carry: lw a0, 4(t3)
  0x00b50533, --  66         add a0, a0, a1
  0x02e555b3, --  67         divu a1, a0, a4
  0x02e57533, --  68         remu a0, a0, a4
  0x00ae2223, --  69         sw a0, 4(t3)
  0x008e0e13, --  70         addi t3, t3, 8
  0xfe7e14e3, --  71         bne t3, t2, carry
  -- 4. print the digits from the top, without zeros in front; the last one is always printed
  0xff8e0e13, --  72  skip:  addi t3, t3, -8
  0x004e2503, --  73         lw a0, 4(t3)
  0x00051463, --  74         bnez a0, print
  0xfe0e1ae3, --  75         bnez t3, skip
  0x03050513, --  76  print: addi a0, a0, 48
  0x00000073, --  77         ecall
  0x020e0a63, --  78         beqz t3, end
  0xff8e0e13, --  79         addi t3, t3, -8
  0x004e2503, --  80         lw a0, 4(t3)
  0xfedff06f, --  81         j print
  0x06500513, --  82  error: li a0, 101            # e
  0x00000073, --  83         ecall
  0x07200513, --  84         li a0, 114            # r
  0x00000073, --  85         ecall
  0x00000073, --  86         ecall
  0x06f00513, --  87         li a0, 111            # o
  0x00000073, --  88         ecall
  0x07200513, --  89         li a0, 114            # r
  0x00000073, --  90         ecall
  0x00a00513, --  91  end:   li a0, 10
  0x00000073, --  92         ecall
  0x10100513, --  93         li a0, 257            # </tool_response>
  0x00000073, --  94         ecall
  0x00a00513, --  95         li a0, 10
  0x00000073, --  96         ecall
  0x10200513, --  97         li a0, 258            # <think>
  0x00000073, --  98         ecall
  0x00a00513, --  99         li a0, 10
  0x00000073, -- 100         ecall
  0x00000073, -- 101         ecall
  0x10300513, -- 102         li a0, 259            # </think>
  0x00000073, -- 103         ecall
  0x00a00513, -- 104         li a0, 10
  0x00000073, -- 105         ecall
  0xe59ff06f] -- 106         j start

end Adder
