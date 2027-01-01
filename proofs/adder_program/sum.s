# sum.s   a program for the chat: it adds.  The text of a tool call names an expression, and the user reads its value, or "error" if it is no plain sum.
# The expression is what stands behind the second '>' up to the next '<'.  A plain sum: numbers of decimal digits with plus signs between them; blanks and line ends may stand around a number.

start:  li   a7, 93
        ecall                    # wait for the next tool call
        li   a7, 1               # from now on ecall prints the character in a0
        li   a0, 10
        ecall
        li   a0, 256             # <tool_response>
        ecall
        li   a0, 10
        ecall

# 1. find the expression, and write its characters into the cells 0, 1, 2, ...  A cell has two words: a character, and a number that is 0 for now.
        lui  t0, 8               # the text buffer stands at 0x8000, a row of 16 bytes for each token, filled up with zeros
        addi t1, t0, 1296        # the address behind its last row, row 80
        addi t0, t0, 16          # the first row is row 1
        li   t2, 0               # the address of the next cell
        li   t3, 2               # so many '>' have to come
        li   a0, 0               # what is left of the word that is being read, its next character at the bottom
read:   bnez a0, char
        beq  t0, t1, error       # no '<' up to the end
        lw   a0, 0(t0)
        addi t0, t0, 4
        j    read
char:   andi a2, a0, 255         # one character
        srli a0, a0, 8
        beqz a2, read
        beqz t3, expr
        addi a2, a2, -62         # '>'
        bnez a2, read
        addi t3, t3, -1
        j    read
expr:   addi a3, a2, -60         # '<'
        beqz a3, add
        sw   a2, 0(t2)
        sw   zero, 4(t2)
        addi t2, t2, 8
        j    read

# 2. from the last character to the first: add every digit to the number of the cell that belongs to its place
add:    mv   t3, t2              # the cell of the character that was read last
        li   t4, 0               # the cell of the units
        li   a1, 0               # 0: a number has to come, 1: a number is being read, 2: a number was read and blanks
        li   a4, 10
        li   a5, 2
next:   beqz t3, done
        addi t3, t3, -8
        lw   a2, 0(t3)
        addi a3, a2, -48
        bltu a3, a4, digit
        addi a3, a2, -43         # '+'
        beqz a3, plus
        addi a3, a2, -32         # a blank
        beqz a3, blank
        bne  a2, a4, error       # a line end is 10 too
blank:  beqz a1, next
        li   a1, 2
        j    next
plus:   beqz a1, error
        li   a1, 0
        li   t4, 0               # the next digit is a unit again
        j    next
digit:  beq  a1, a5, error       # two numbers without a plus sign
        li   a1, 1
        lw   a0, 4(t4)
        add  a0, a0, a3
        sw   a0, 4(t4)
        addi t4, t4, 8
        j    next
done:   beqz a1, error

# 3. from the units on: one digit stays in each cell, the rest goes on to the next
        li   a1, 0
carry:  lw   a0, 4(t3)
        add  a0, a0, a1
        divu a1, a0, a4
        remu a0, a0, a4
        sw   a0, 4(t3)
        addi t3, t3, 8
        bne  t3, t2, carry

# 4. print the digits from the top, without zeros in front; the last one is always printed
skip:   addi t3, t3, -8
        lw   a0, 4(t3)
        bnez a0, print
        bnez t3, skip
print:  addi a0, a0, 48
        ecall
        beqz t3, end
        addi t3, t3, -8
        lw   a0, 4(t3)
        j    print

error:  li   a0, 101             # e
        ecall
        li   a0, 114             # r
        ecall
        ecall
        li   a0, 111             # o
        ecall
        li   a0, 114             # r
        ecall

end:    li   a0, 10
        ecall
        li   a0, 257             # </tool_response>
        ecall
        li   a0, 10
        ecall
        li   a0, 258             # <think>
        ecall
        li   a0, 10
        ecall
        ecall
        li   a0, 259             # </think>
        ecall
        li   a0, 10
        ecall
        j    start
