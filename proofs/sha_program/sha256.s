# SHA-256 of one block, in RV32I.
# memory       0 ..  63   the block: the message, padded as the standard says
#             64 .. 255   the rest of the message schedule
#            256 .. 287   the digest
# constants  0x20000      K[0] .. K[63], then the eight starting values H[0] .. H[7]
# a0 .. a7                the working variables a .. h
        lui   s0, 0x20          # s0 = 0x20000, the constants
        addi  t0, zero, 0       # t0 = 4 t
        addi  t1, zero, 64
swap:   lbu   t2, 0(t0)         # word t of the block, the highest byte first
        lbu   t3, 1(t0)
        lbu   t4, 2(t0)
        lbu   t5, 3(t0)
        slli  t2, t2, 24
        slli  t3, t3, 16
        slli  t4, t4, 8
        or    t2, t2, t3
        or    t2, t2, t4
        or    t2, t2, t5
        sw    t2, 0(t0)         # W[t]
        addi  t0, t0, 4
        bne   t0, t1, swap
        addi  t1, zero, 256
sched:  lw    t2, -8(t0)        # s1(W[t-2])
        srli  t3, t2, 17
        slli  t4, t2, 15
        or    t3, t3, t4
        srli  t4, t2, 19
        slli  t5, t2, 13
        or    t4, t4, t5
        xor   t3, t3, t4
        srli  t4, t2, 10
        xor   t3, t3, t4
        lw    t2, -28(t0)       # + W[t-7]
        add   t3, t3, t2
        lw    t2, -60(t0)       # + s0(W[t-15])
        srli  t4, t2, 7
        slli  t5, t2, 25
        or    t4, t4, t5
        srli  t5, t2, 18
        slli  t6, t2, 14
        or    t5, t5, t6
        xor   t4, t4, t5
        srli  t5, t2, 3
        xor   t4, t4, t5
        add   t3, t3, t4
        lw    t2, -64(t0)       # + W[t-16]
        add   t3, t3, t2
        sw    t3, 0(t0)         # W[t]
        addi  t0, t0, 4
        bne   t0, t1, sched
        lw    a0, 256(s0)       # the starting values
        lw    a1, 260(s0)
        lw    a2, 264(s0)
        lw    a3, 268(s0)
        lw    a4, 272(s0)
        lw    a5, 276(s0)
        lw    a6, 280(s0)
        lw    a7, 284(s0)
        addi  t0, zero, 0
round:  srli  t2, a4, 6         # S1(e)
        slli  t3, a4, 26
        or    t2, t2, t3
        srli  t3, a4, 11
        slli  t4, a4, 21
        or    t3, t3, t4
        xor   t2, t2, t3
        srli  t3, a4, 25
        slli  t4, a4, 7
        or    t3, t3, t4
        xor   t2, t2, t3
        add   t2, a7, t2        # h + S1(e)
        and   t3, a4, a5        # + Ch(e, f, g)
        xori  t4, a4, -1
        and   t4, t4, a6
        xor   t3, t3, t4
        add   t2, t2, t3
        add   t3, s0, t0        # + K[t]
        lw    t3, 0(t3)
        add   t2, t2, t3
        lw    t3, 0(t0)         # + W[t]
        add   t2, t2, t3        # t2 = T1
        srli  t3, a0, 2         # S0(a)
        slli  t4, a0, 30
        or    t3, t3, t4
        srli  t4, a0, 13
        slli  t5, a0, 19
        or    t4, t4, t5
        xor   t3, t3, t4
        srli  t4, a0, 22
        slli  t5, a0, 10
        or    t4, t4, t5
        xor   t3, t3, t4
        and   t4, a0, a1        # + Maj(a, b, c)
        and   t5, a0, a2
        xor   t4, t4, t5
        and   t5, a1, a2
        xor   t4, t4, t5
        add   t3, t3, t4        # t3 = T2
        addi  a7, a6, 0         # h = g
        addi  a6, a5, 0         # g = f
        addi  a5, a4, 0         # f = e
        add   a4, a3, t2        # e = d + T1
        addi  a3, a2, 0         # d = c
        addi  a2, a1, 0         # c = b
        addi  a1, a0, 0         # b = a
        add   a0, t2, t3        # a = T1 + T2
        addi  t0, t0, 4
        bne   t0, t1, round
        lw    t2, 256(s0)       # the digest: the starting values are added
        add   a0, a0, t2
        sw    a0, 256(zero)
        lw    t2, 260(s0)
        add   a1, a1, t2
        sw    a1, 260(zero)
        lw    t2, 264(s0)
        add   a2, a2, t2
        sw    a2, 264(zero)
        lw    t2, 268(s0)
        add   a3, a3, t2
        sw    a3, 268(zero)
        lw    t2, 272(s0)
        add   a4, a4, t2
        sw    a4, 272(zero)
        lw    t2, 276(s0)
        add   a5, a5, t2
        sw    a5, 276(zero)
        lw    t2, 280(s0)
        add   a6, a6, t2
        sw    a6, 280(zero)
        lw    t2, 284(s0)
        add   a7, a7, t2
        sw    a7, 284(zero)
        lw    a0, 256(zero)     # the last eight values are the digest
        lw    a1, 260(zero)
        lw    a2, 264(zero)
        lw    a3, 268(zero)
        lw    a4, 272(zero)
        lw    a5, 276(zero)
        lw    a6, 280(zero)
        lw    a7, 284(zero)
        ebreak
