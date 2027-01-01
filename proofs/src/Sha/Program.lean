/-
Sha.Program: a program in RV32I that hashes one block with SHA-256.  Each word stands beside its text in the usual assembler notation.

Memory: bytes 0 to 63 hold the block, the message padded as the standard says; 64 to 255 take the rest of the message schedule, 256 to 287 the digest.  The read-only data at 0x20000 holds the 64
constants `K` and behind them the eight starting values `H`.  The registers a0 to a7 are the standard's working variables a to h.  The program stops at `ebreak`; its last eight instructions load the
digest into the registers a0 to a7.
-/
import Step32
import Sha.Spec

namespace Sha

/-- the program; its first word stands at address 0x40000 -/
def program : List Word := [
  0x00020437, --   0         lui s0, 0x20               # s0 = 0x20000, the constants
  0x00000293, --   1         addi t0, zero, 0           # t0 = 4 t
  0x04000313, --   2         addi t1, zero, 64
  0x0002c383, --   3  swap:  lbu t2, 0(t0)              # word t of the block, the highest byte first
  0x0012ce03, --   4         lbu t3, 1(t0)
  0x0022ce83, --   5         lbu t4, 2(t0)
  0x0032cf03, --   6         lbu t5, 3(t0)
  0x01839393, --   7         slli t2, t2, 24
  0x010e1e13, --   8         slli t3, t3, 16
  0x008e9e93, --   9         slli t4, t4, 8
  0x01c3e3b3, --  10         or t2, t2, t3
  0x01d3e3b3, --  11         or t2, t2, t4
  0x01e3e3b3, --  12         or t2, t2, t5
  0x0072a023, --  13         sw t2, 0(t0)               # W[t]
  0x00428293, --  14         addi t0, t0, 4
  0xfc6298e3, --  15         bne t0, t1, swap
  0x10000313, --  16         addi t1, zero, 256
  0xff82a383, --  17  sched: lw t2, -8(t0)              # s1(W[t-2])
  0x0113de13, --  18         srli t3, t2, 17
  0x00f39e93, --  19         slli t4, t2, 15
  0x01de6e33, --  20         or t3, t3, t4
  0x0133de93, --  21         srli t4, t2, 19
  0x00d39f13, --  22         slli t5, t2, 13
  0x01eeeeb3, --  23         or t4, t4, t5
  0x01de4e33, --  24         xor t3, t3, t4
  0x00a3de93, --  25         srli t4, t2, 10
  0x01de4e33, --  26         xor t3, t3, t4
  0xfe42a383, --  27         lw t2, -28(t0)             # + W[t-7]
  0x007e0e33, --  28         add t3, t3, t2
  0xfc42a383, --  29         lw t2, -60(t0)             # + s0(W[t-15])
  0x0073de93, --  30         srli t4, t2, 7
  0x01939f13, --  31         slli t5, t2, 25
  0x01eeeeb3, --  32         or t4, t4, t5
  0x0123df13, --  33         srli t5, t2, 18
  0x00e39f93, --  34         slli t6, t2, 14
  0x01ff6f33, --  35         or t5, t5, t6
  0x01eeceb3, --  36         xor t4, t4, t5
  0x0033df13, --  37         srli t5, t2, 3
  0x01eeceb3, --  38         xor t4, t4, t5
  0x01de0e33, --  39         add t3, t3, t4
  0xfc02a383, --  40         lw t2, -64(t0)             # + W[t-16]
  0x007e0e33, --  41         add t3, t3, t2
  0x01c2a023, --  42         sw t3, 0(t0)               # W[t]
  0x00428293, --  43         addi t0, t0, 4
  0xf8629ae3, --  44         bne t0, t1, sched
  0x10042503, --  45         lw a0, 256(s0)             # the starting values
  0x10442583, --  46         lw a1, 260(s0)
  0x10842603, --  47         lw a2, 264(s0)
  0x10c42683, --  48         lw a3, 268(s0)
  0x11042703, --  49         lw a4, 272(s0)
  0x11442783, --  50         lw a5, 276(s0)
  0x11842803, --  51         lw a6, 280(s0)
  0x11c42883, --  52         lw a7, 284(s0)
  0x00000293, --  53         addi t0, zero, 0
  0x00675393, --  54  round: srli t2, a4, 6             # S1(e)
  0x01a71e13, --  55         slli t3, a4, 26
  0x01c3e3b3, --  56         or t2, t2, t3
  0x00b75e13, --  57         srli t3, a4, 11
  0x01571e93, --  58         slli t4, a4, 21
  0x01de6e33, --  59         or t3, t3, t4
  0x01c3c3b3, --  60         xor t2, t2, t3
  0x01975e13, --  61         srli t3, a4, 25
  0x00771e93, --  62         slli t4, a4, 7
  0x01de6e33, --  63         or t3, t3, t4
  0x01c3c3b3, --  64         xor t2, t2, t3
  0x007883b3, --  65         add t2, a7, t2             # h + S1(e)
  0x00f77e33, --  66         and t3, a4, a5             # + Ch(e, f, g)
  0xfff74e93, --  67         xori t4, a4, -1
  0x010efeb3, --  68         and t4, t4, a6
  0x01de4e33, --  69         xor t3, t3, t4
  0x01c383b3, --  70         add t2, t2, t3
  0x00540e33, --  71         add t3, s0, t0             # + K[t]
  0x000e2e03, --  72         lw t3, 0(t3)
  0x01c383b3, --  73         add t2, t2, t3
  0x0002ae03, --  74         lw t3, 0(t0)               # + W[t]
  0x01c383b3, --  75         add t2, t2, t3             # t2 = T1
  0x00255e13, --  76         srli t3, a0, 2             # S0(a)
  0x01e51e93, --  77         slli t4, a0, 30
  0x01de6e33, --  78         or t3, t3, t4
  0x00d55e93, --  79         srli t4, a0, 13
  0x01351f13, --  80         slli t5, a0, 19
  0x01eeeeb3, --  81         or t4, t4, t5
  0x01de4e33, --  82         xor t3, t3, t4
  0x01655e93, --  83         srli t4, a0, 22
  0x00a51f13, --  84         slli t5, a0, 10
  0x01eeeeb3, --  85         or t4, t4, t5
  0x01de4e33, --  86         xor t3, t3, t4
  0x00b57eb3, --  87         and t4, a0, a1             # + Maj(a, b, c)
  0x00c57f33, --  88         and t5, a0, a2
  0x01eeceb3, --  89         xor t4, t4, t5
  0x00c5ff33, --  90         and t5, a1, a2
  0x01eeceb3, --  91         xor t4, t4, t5
  0x01de0e33, --  92         add t3, t3, t4             # t3 = T2
  0x00080893, --  93         addi a7, a6, 0             # h = g
  0x00078813, --  94         addi a6, a5, 0             # g = f
  0x00070793, --  95         addi a5, a4, 0             # f = e
  0x00768733, --  96         add a4, a3, t2             # e = d + T1
  0x00060693, --  97         addi a3, a2, 0             # d = c
  0x00058613, --  98         addi a2, a1, 0             # c = b
  0x00050593, --  99         addi a1, a0, 0             # b = a
  0x01c38533, -- 100         add a0, t2, t3             # a = T1 + T2
  0x00428293, -- 101         addi t0, t0, 4
  0xf46290e3, -- 102         bne t0, t1, round
  0x10042383, -- 103         lw t2, 256(s0)             # the digest: the starting values are added
  0x00750533, -- 104         add a0, a0, t2
  0x10a02023, -- 105         sw a0, 256(zero)
  0x10442383, -- 106         lw t2, 260(s0)
  0x007585b3, -- 107         add a1, a1, t2
  0x10b02223, -- 108         sw a1, 260(zero)
  0x10842383, -- 109         lw t2, 264(s0)
  0x00760633, -- 110         add a2, a2, t2
  0x10c02423, -- 111         sw a2, 264(zero)
  0x10c42383, -- 112         lw t2, 268(s0)
  0x007686b3, -- 113         add a3, a3, t2
  0x10d02623, -- 114         sw a3, 268(zero)
  0x11042383, -- 115         lw t2, 272(s0)
  0x00770733, -- 116         add a4, a4, t2
  0x10e02823, -- 117         sw a4, 272(zero)
  0x11442383, -- 118         lw t2, 276(s0)
  0x007787b3, -- 119         add a5, a5, t2
  0x10f02a23, -- 120         sw a5, 276(zero)
  0x11842383, -- 121         lw t2, 280(s0)
  0x00780833, -- 122         add a6, a6, t2
  0x11002c23, -- 123         sw a6, 280(zero)
  0x11c42383, -- 124         lw t2, 284(s0)
  0x007888b3, -- 125         add a7, a7, t2
  0x11102e23, -- 126         sw a7, 284(zero)
  0x10002503, -- 127         lw a0, 256(zero)           # the last eight values are the digest
  0x10402583, -- 128         lw a1, 260(zero)
  0x10802603, -- 129         lw a2, 264(zero)
  0x10c02683, -- 130         lw a3, 268(zero)
  0x11002703, -- 131         lw a4, 272(zero)
  0x11402783, -- 132         lw a5, 276(zero)
  0x11802803, -- 133         lw a6, 280(zero)
  0x11c02883, -- 134         lw a7, 284(zero)
  0x00100073  -- 135         ebreak
]

/-- the read-only data, from address 0x20000 on -/
def constants : List Word := K ++ H

end Sha
