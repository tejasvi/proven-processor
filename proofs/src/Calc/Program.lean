/-
Calc.Program: the calculator for the chat program in plain RISC-V instructions, 2734 words.  It is the author's calculator, compiled from the author's source, with the six instructions of the machine's own written out in ordinary
ones (calc/bn.h).  The words are those of the file calc-bridge-plain.elf; beside each stands what a disassembler says.  The first word stands at address 0x40000; the rest of the code memory is empty.
-/
import Step32

namespace Calc

/-- the program -/
def program : List Step32.Word := [
  -- _start
  0x21800213, -- 40000  li tp,536
  0x18d010ef, -- 40004  jal 41990 <main>
  0x20d020ef, -- 40008  jal 42a14 <exit>
  0x0000006f, -- 4000c  j 4000c <_start+0xc>
  -- bn_mac
  0x00b55793, -- 40010  srli a5,a0,0xb
  0x00757613, -- 40014  andi a2,a0,7
  0x00355713, -- 40018  srli a4,a0,0x3
  0x00961613, -- 4001c  slli a2,a2,0x9
  0x1fc7f793, -- 40020  andi a5,a5,508
  0x00777713, -- 40024  andi a4,a4,7
  0x38800693, -- 40028  li a3,904
  0x01455593, -- 4002c  srli a1,a0,0x14
  0x00c787b3, -- 40030  add a5,a5,a2
  0x00971713, -- 40034  slli a4,a4,0x9
  0x00555613, -- 40038  srli a2,a0,0x5
  0x04057513, -- 4003c  andi a0,a0,64
  0x00f5f593, -- 40040  andi a1,a1,15
  0x00d787b3, -- 40044  add a5,a5,a3
  0x00d70733, -- 40048  add a4,a4,a3
  0x0fc67613, -- 4004c  andi a2,a2,252
  0x04051063, -- 40050  bnez a0,40090 <bn_mac+0x80>
  0x0a060063, -- 40054  beqz a2,400f4 <bn_mac+0xe4>
  0x00c78633, -- 40058  add a2,a5,a2
  0x00a00813, -- 4005c  li a6,10
  0x00072683, -- 40060  lw a3,0(a4)
  0x0007a883, -- 40064  lw a7,0(a5)
  0x00478793, -- 40068  addi a5,a5,4
  0x02d586b3, -- 4006c  mul a3,a1,a3
  0x00470713, -- 40070  addi a4,a4,4
  0x011686b3, -- 40074  add a3,a3,a7
  0x00a68533, -- 40078  add a0,a3,a0
  0x030576b3, -- 4007c  remu a3,a0,a6
  0xfed7ae23, -- 40080  sw a3,-4(a5)
  0x03055533, -- 40084  divu a0,a0,a6
  0xfcc79ce3, -- 40088  bne a5,a2,40060 <bn_mac+0x50>
  0x00008067, -- 4008c  ret
  0x02059663, -- 40090  bnez a1,400bc <bn_mac+0xac>
  0x06060063, -- 40094  beqz a2,400f4 <bn_mac+0xe4>
  0xff010113, -- 40098  addi sp,sp,-16
  0x00000593, -- 4009c  li a1,0
  0x00078513, -- 400a0  mv a0,a5
  0x00112623, -- 400a4  sw ra,12(sp)
  0x091020ef, -- 400a8  jal 42938 <memset>
  0x00c12083, -- 400ac  lw ra,12(sp)
  0x00000513, -- 400b0  li a0,0
  0x01010113, -- 400b4  addi sp,sp,16
  0x00008067, -- 400b8  ret
  0x00c788b3, -- 400bc  add a7,a5,a2
  0x00000513, -- 400c0  li a0,0
  0x00a00813, -- 400c4  li a6,10
  0x02060663, -- 400c8  beqz a2,400f4 <bn_mac+0xe4>
  0x00072683, -- 400cc  lw a3,0(a4)
  0x00478793, -- 400d0  addi a5,a5,4
  0x00470713, -- 400d4  addi a4,a4,4
  0x02d586b3, -- 400d8  mul a3,a1,a3
  0x00a68533, -- 400dc  add a0,a3,a0
  0x030576b3, -- 400e0  remu a3,a0,a6
  0xfed7ae23, -- 400e4  sw a3,-4(a5)
  0x03055533, -- 400e8  divu a0,a0,a6
  0xfef890e3, -- 400ec  bne a7,a5,400cc <bn_mac+0xbc>
  0x00008067, -- 400f0  ret
  0x00000513, -- 400f4  li a0,0
  0x00008067, -- 400f8  ret
  -- bn_msb
  0x00b55713, -- 400fc  srli a4,a0,0xb
  0x00757813, -- 40100  andi a6,a0,7
  0x00355613, -- 40104  srli a2,a0,0x3
  0x1fc77713, -- 40108  andi a4,a4,508
  0x00981813, -- 4010c  slli a6,a6,0x9
  0x00767613, -- 40110  andi a2,a2,7
  0x00555793, -- 40114  srli a5,a0,0x5
  0x38800693, -- 40118  li a3,904
  0x01455593, -- 4011c  srli a1,a0,0x14
  0x01070733, -- 40120  add a4,a4,a6
  0x00961613, -- 40124  slli a2,a2,0x9
  0x0fc7f513, -- 40128  andi a0,a5,252
  0x00f5f593, -- 4012c  andi a1,a1,15
  0x00d70733, -- 40130  add a4,a4,a3
  0x00d60633, -- 40134  add a2,a2,a3
  0x04050463, -- 40138  beqz a0,40180 <bn_msb+0x84>
  0x00a70333, -- 4013c  add t1,a4,a0
  0x00a00813, -- 40140  li a6,10
  0x00000513, -- 40144  li a0,0
  0x00900893, -- 40148  li a7,9
  0x00062683, -- 4014c  lw a3,0(a2)
  0x00072783, -- 40150  lw a5,0(a4)
  0x00470713, -- 40154  addi a4,a4,4
  0x02d586b3, -- 40158  mul a3,a1,a3
  0x05a78793, -- 4015c  addi a5,a5,90
  0x00460613, -- 40160  addi a2,a2,4
  0x40d787b3, -- 40164  sub a5,a5,a3
  0x40a78533, -- 40168  sub a0,a5,a0
  0x030577b3, -- 4016c  remu a5,a0,a6
  0x03055533, -- 40170  divu a0,a0,a6
  0xfef72e23, -- 40174  sw a5,-4(a4)
  0x40a88533, -- 40178  sub a0,a7,a0
  0xfc6718e3, -- 4017c  bne a4,t1,4014c <bn_msb+0x50>
  0x00008067, -- 40180  ret
  -- bn_ld
  0x00b5d793, -- 40184  srli a5,a1,0xb
  0x0075f713, -- 40188  andi a4,a1,7
  0x00971713, -- 4018c  slli a4,a4,0x9
  0x1fc7f793, -- 40190  andi a5,a5,508
  0x00e787b3, -- 40194  add a5,a5,a4
  0x0055d693, -- 40198  srli a3,a1,0x5
  0x38800713, -- 4019c  li a4,904
  0x00e787b3, -- 401a0  add a5,a5,a4
  0x0fc6f693, -- 401a4  andi a3,a3,252
  0x00d786b3, -- 401a8  add a3,a5,a3
  0x00d78e63, -- 401ac  beq a5,a3,401c8 <bn_ld+0x44>
  0xfff54703, -- 401b0  lbu a4,-1(a0)
  0x00478793, -- 401b4  addi a5,a5,4
  0xfff50513, -- 401b8  addi a0,a0,-1
  0xfd070713, -- 401bc  addi a4,a4,-48
  0xfee7ae23, -- 401c0  sw a4,-4(a5)
  0xfef696e3, -- 401c4  bne a3,a5,401b0 <bn_ld+0x2c>
  0x00008067, -- 401c8  ret
  -- bn_scan
  0x00050713, -- 401cc  mv a4,a0
  0x00900693, -- 401d0  li a3,9
  0x00000513, -- 401d4  li a0,0
  0x03f00613, -- 401d8  li a2,63
  0x00c0006f, -- 401dc  j 401e8 <bn_scan+0x1c>
  0x00150513, -- 401e0  addi a0,a0,1
  0x00c50a63, -- 401e4  beq a0,a2,401f8 <bn_scan+0x2c>
  0x00a707b3, -- 401e8  add a5,a4,a0
  0x0007c783, -- 401ec  lbu a5,0(a5)
  0xfd078793, -- 401f0  addi a5,a5,-48
  0xfef6f6e3, -- 401f4  bgeu a3,a5,401e0 <bn_scan+0x14>
  0x00008067, -- 401f8  ret
  -- bn_print
  0x38800793, -- 401fc  li a5,904
  0x00951513, -- 40200  slli a0,a0,0x9
  0x00f50733, -- 40204  add a4,a0,a5
  0x00259693, -- 40208  slli a3,a1,0x2
  0x20e5c7b3, -- 4020c  sh2add a5,a1,a4
  0x02068463, -- 40210  beqz a3,40238 <bn_print+0x3c>
  0xffc7a503, -- 40214  lw a0,-4(a5)
  0x00000593, -- 40218  li a1,0
  0xffc78793, -- 4021c  addi a5,a5,-4
  0x03050513, -- 40220  addi a0,a0,48
  0x0ff57513, -- 40224  zext.b a0,a0
  0x00000613, -- 40228  li a2,0
  0x00100893, -- 4022c  li a7,1
  0x00000073, -- 40230  ecall
  0xfef710e3, -- 40234  bne a4,a5,40214 <bn_print+0x18>
  0x00008067, -- 40238  ret
  -- alloc
  0x000015b7, -- 4023c  lui a1,0x1
  0x38c5a683, -- 40240  lw a3,908(a1) # 138c <used>
  0xfd010113, -- 40244  addi sp,sp,-48
  0x03212023, -- 40248  sw s2,32(sp)
  0x01312e23, -- 4024c  sw s3,28(sp)
  0x02112623, -- 40250  sw ra,44(sp)
  0x0016f993, -- 40254  andi s3,a3,1
  0x00050913, -- 40258  mv s2,a0
  0x0e098e63, -- 4025c  beqz s3,40358 <alloc+0x11c>
  0x00000793, -- 40260  li a5,0
  0x00700613, -- 40264  li a2,7
  0x0080006f, -- 40268  j 40270 <alloc+0x34>
  0x02070c63, -- 4026c  beqz a4,402a4 <alloc+0x68>
  0x00178793, -- 40270  addi a5,a5,1
  0x00f6d733, -- 40274  srl a4,a3,a5
  0x00177713, -- 40278  andi a4,a4,1
  0xfec798e3, -- 4027c  bne a5,a2,4026c <alloc+0x30>
  0x02c12083, -- 40280  lw ra,44(sp)
  0x000017b7, -- 40284  lui a5,0x1
  0x00200713, -- 40288  li a4,2
  0x38e7a423, -- 4028c  sw a4,904(a5) # 1388 <err>
  0x01c12983, -- 40290  lw s3,28(sp)
  0x01091513, -- 40294  slli a0,s2,0x10
  0x02012903, -- 40298  lw s2,32(sp)
  0x03010113, -- 4029c  addi sp,sp,48
  0x00008067, -- 402a0  ret
  0x00100713, -- 402a4  li a4,1
  0x02812423, -- 402a8  sw s0,40(sp)
  0x02912223, -- 402ac  sw s1,36(sp)
  0x01412c23, -- 402b0  sw s4,24(sp)
  0x01512a23, -- 402b4  sw s5,20(sp)
  0x01612823, -- 402b8  sw s6,16(sp)
  0x01712623, -- 402bc  sw s7,12(sp)
  0x00f71733, -- 402c0  sll a4,a4,a5
  0x00078993, -- 402c4  mv s3,a5
  0x21800a13, -- 402c8  li s4,536
  0x2147c633, -- 402cc  sh2add a2,a5,s4
  0x00062a83, -- 402d0  lw s5,0(a2)
  0x00e6e6b3, -- 402d4  or a3,a3,a4
  0x38d5a623, -- 402d8  sw a3,908(a1)
  0x00279413, -- 402dc  slli s0,a5,0x2
  0x00000493, -- 402e0  li s1,0
  0x03f00b93, -- 402e4  li s7,63
  0x2139eb33, -- 402e8  sh3add s6,s3,s3
  0x020a8863, -- 402ec  beqz s5,4031c <alloc+0xe0>
  0x409a87b3, -- 402f0  sub a5,s5,s1
  0x00d49713, -- 402f4  slli a4,s1,0xd
  0x00fbf463, -- 402f8  bgeu s7,a5,40300 <alloc+0xc4>
  0x03f00793, -- 402fc  li a5,63
  0x00779793, -- 40300  slli a5,a5,0x7
  0x0167e7b3, -- 40304  or a5,a5,s6
  0x00e7e7b3, -- 40308  or a5,a5,a4
  0x0407e513, -- 4030c  ori a0,a5,64
  0x03f48493, -- 40310  addi s1,s1,63
  0xcfdff0ef, -- 40314  jal 40010 <bn_mac>
  0xfd54ece3, -- 40318  bltu s1,s5,402f0 <alloc+0xb4>
  0x008a07b3, -- 4031c  add a5,s4,s0
  0x02c12083, -- 40320  lw ra,44(sp)
  0x02812403, -- 40324  lw s0,40(sp)
  0x01091913, -- 40328  slli s2,s2,0x10
  0x0007a023, -- 4032c  sw zero,0(a5)
  0x01396533, -- 40330  or a0,s2,s3
  0x02412483, -- 40334  lw s1,36(sp)
  0x01812a03, -- 40338  lw s4,24(sp)
  0x01412a83, -- 4033c  lw s5,20(sp)
  0x01012b03, -- 40340  lw s6,16(sp)
  0x00c12b83, -- 40344  lw s7,12(sp)
  0x02012903, -- 40348  lw s2,32(sp)
  0x01c12983, -- 4034c  lw s3,28(sp)
  0x03010113, -- 40350  addi sp,sp,48
  0x00008067, -- 40354  ret
  0x02812423, -- 40358  sw s0,40(sp)
  0x02912223, -- 4035c  sw s1,36(sp)
  0x01412c23, -- 40360  sw s4,24(sp)
  0x01512a23, -- 40364  sw s5,20(sp)
  0x01612823, -- 40368  sw s6,16(sp)
  0x01712623, -- 4036c  sw s7,12(sp)
  0x00100713, -- 40370  li a4,1
  0x00000793, -- 40374  li a5,0
  0xf51ff06f, -- 40378  j 402c8 <alloc+0x8c>
  -- trim
  0x01055713, -- 4037c  srli a4,a0,0x10
  0x00100813, -- 40380  li a6,1
  0x00757893, -- 40384  andi a7,a0,7
  0x38800593, -- 40388  li a1,904
  0x0100006f, -- 4038c  j 4039c <trim+0x20>
  0x0007a783, -- 40390  lw a5,0(a5)
  0x04079a63, -- 40394  bnez a5,403e8 <trim+0x6c>
  0x00068713, -- 40398  mv a4,a3
  0xfff70693, -- 4039c  addi a3,a4,-1
  0x07f6f613, -- 403a0  andi a2,a3,127
  0x00789793, -- 403a4  slli a5,a7,0x7
  0x00c787b3, -- 403a8  add a5,a5,a2
  0x20b7c7b3, -- 403ac  sh2add a5,a5,a1
  0xfee840e3, -- 403b0  blt a6,a4,40390 <trim+0x14>
  0x01051513, -- 403b4  slli a0,a0,0x10
  0x01055513, -- 403b8  srli a0,a0,0x10
  0x01071793, -- 403bc  slli a5,a4,0x10
  0x00a7e533, -- 403c0  or a0,a5,a0
  0x03071a63, -- 403c4  bne a4,a6,403f8 <trim+0x7c>
  0x00757713, -- 403c8  andi a4,a0,7
  0x00971713, -- 403cc  slli a4,a4,0x9
  0x38800793, -- 403d0  li a5,904
  0x00e787b3, -- 403d4  add a5,a5,a4
  0x0007a783, -- 403d8  lw a5,0(a5)
  0x00079e63, -- 403dc  bnez a5,403f8 <trim+0x7c>
  0xeff57513, -- 403e0  andi a0,a0,-257
  0x00008067, -- 403e4  ret
  0x01051513, -- 403e8  slli a0,a0,0x10
  0x01055513, -- 403ec  srli a0,a0,0x10
  0x01071713, -- 403f0  slli a4,a4,0x10
  0x00a76533, -- 403f4  or a0,a4,a0
  0x00008067, -- 403f8  ret
  -- cmp_mag
  0x01055793, -- 403fc  srli a5,a0,0x10
  0x0105d713, -- 40400  srli a4,a1,0x10
  0x00e78a63, -- 40404  beq a5,a4,40418 <cmp_mag+0x1c>
  0x00e7b533, -- 40408  sltu a0,a5,a4
  0x40a00533, -- 4040c  neg a0,a0
  0x00156513, -- 40410  ori a0,a0,1
  0x00008067, -- 40414  ret
  0xfff78693, -- 40418  addi a3,a5,-1
  0x04078c63, -- 4041c  beqz a5,40474 <cmp_mag+0x78>
  0x0075f593, -- 40420  andi a1,a1,7
  0x00757513, -- 40424  andi a0,a0,7
  0x38800613, -- 40428  li a2,904
  0xfff00313, -- 4042c  li t1,-1
  0x0080006f, -- 40430  j 40438 <cmp_mag+0x3c>
  0x04668063, -- 40434  beq a3,t1,40474 <cmp_mag+0x78>
  0x07f6f893, -- 40438  andi a7,a3,127
  0x00751713, -- 4043c  slli a4,a0,0x7
  0x00759793, -- 40440  slli a5,a1,0x7
  0x01170733, -- 40444  add a4,a4,a7
  0x011787b3, -- 40448  add a5,a5,a7
  0x20c74733, -- 4044c  sh2add a4,a4,a2
  0x20c7c7b3, -- 40450  sh2add a5,a5,a2
  0x00072703, -- 40454  lw a4,0(a4)
  0x0007a783, -- 40458  lw a5,0(a5)
  0xfff68693, -- 4045c  addi a3,a3,-1
  0xfce78ae3, -- 40460  beq a5,a4,40434 <cmp_mag+0x38>
  0x00f72533, -- 40464  slt a0,a4,a5
  0x40a00533, -- 40468  neg a0,a0
  0x00156513, -- 4046c  ori a0,a0,1
  0x00008067, -- 40470  ret
  0x00000513, -- 40474  li a0,0
  0x00008067, -- 40478  ret
  -- add_mag
  0xfe010113, -- 4047c  addi sp,sp,-32
  0x00912a23, -- 40480  sw s1,20(sp)
  0x01212823, -- 40484  sw s2,16(sp)
  0x00112e23, -- 40488  sw ra,28(sp)
  0x00812c23, -- 4048c  sw s0,24(sp)
  0x01312623, -- 40490  sw s3,12(sp)
  0x01055793, -- 40494  srli a5,a0,0x10
  0x0105d493, -- 40498  srli s1,a1,0x10
  0x00050913, -- 4049c  mv s2,a0
  0x00f4f463, -- 404a0  bgeu s1,a5,404a8 <add_mag+0x2c>
  0x00078493, -- 404a4  mv s1,a5
  0x00148993, -- 404a8  addi s3,s1,1
  0x03e00793, -- 404ac  li a5,62
  0x0137f863, -- 404b0  bgeu a5,s3,404c0 <add_mag+0x44>
  0x000017b7, -- 404b4  lui a5,0x1
  0x00100713, -- 404b8  li a4,1
  0x38e7a423, -- 404bc  sw a4,904(a5) # 1388 <err>
  0x00797413, -- 404c0  andi s0,s2,7
  0x00359593, -- 404c4  slli a1,a1,0x3
  0x00799793, -- 404c8  slli a5,s3,0x7
  0x0087e7b3, -- 404cc  or a5,a5,s0
  0x0385f593, -- 404d0  andi a1,a1,56
  0x00f5e5b3, -- 404d4  or a1,a1,a5
  0x00100537, -- 404d8  lui a0,0x100
  0x00a5e533, -- 404dc  or a0,a1,a0
  0xb31ff0ef, -- 404e0  jal 40010 <bn_mac>
  0x21800793, -- 404e4  li a5,536
  0x20f447b3, -- 404e8  sh2add a5,s0,a5
  0x0007a703, -- 404ec  lw a4,0(a5)
  0x01377463, -- 404f0  bgeu a4,s3,404f8 <add_mag+0x7c>
  0x0137a023, -- 404f4  sw s3,0(a5)
  0x07f4f713, -- 404f8  andi a4,s1,127
  0x00741413, -- 404fc  slli s0,s0,0x7
  0x38800793, -- 40500  li a5,904
  0x00e40433, -- 40504  add s0,s0,a4
  0x20f44433, -- 40508  sh2add s0,s0,a5
  0x00042783, -- 4050c  lw a5,0(s0)
  0x00078463, -- 40510  beqz a5,40518 <add_mag+0x9c>
  0x00098493, -- 40514  mv s1,s3
  0x01c12083, -- 40518  lw ra,28(sp)
  0x01812403, -- 4051c  lw s0,24(sp)
  0x01091513, -- 40520  slli a0,s2,0x10
  0x01049493, -- 40524  slli s1,s1,0x10
  0x01055513, -- 40528  srli a0,a0,0x10
  0x01012903, -- 4052c  lw s2,16(sp)
  0x00c12983, -- 40530  lw s3,12(sp)
  0x00956533, -- 40534  or a0,a0,s1
  0x01412483, -- 40538  lw s1,20(sp)
  0x02010113, -- 4053c  addi sp,sp,32
  0x00008067, -- 40540  ret
  -- mul
  0xfd010113, -- 40544  addi sp,sp,-48
  0x02812423, -- 40548  sw s0,40(sp)
  0x02912223, -- 4054c  sw s1,36(sp)
  0x01312e23, -- 40550  sw s3,28(sp)
  0x01712623, -- 40554  sw s7,12(sp)
  0x02112623, -- 40558  sw ra,44(sp)
  0x01412c23, -- 4055c  sw s4,24(sp)
  0x01512a23, -- 40560  sw s5,20(sp)
  0x01055b93, -- 40564  srli s7,a0,0x10
  0x0105d413, -- 40568  srli s0,a1,0x10
  0x00050993, -- 4056c  mv s3,a0
  0x00058493, -- 40570  mv s1,a1
  0x008bec63, -- 40574  bltu s7,s0,4058c <mul+0x48>
  0x00040713, -- 40578  mv a4,s0
  0x00050493, -- 4057c  mv s1,a0
  0x000b8413, -- 40580  mv s0,s7
  0x00058993, -- 40584  mv s3,a1
  0x00070b93, -- 40588  mv s7,a4
  0x01740ab3, -- 4058c  add s5,s0,s7
  0x000a8513, -- 40590  mv a0,s5
  0xca9ff0ef, -- 40594  jal 4023c <alloc>
  0x03e00793, -- 40598  li a5,62
  0x00050a13, -- 4059c  mv s4,a0
  0x0d57ca63, -- 405a0  blt a5,s5,40674 <mul+0x130>
  0x03212023, -- 405a4  sw s2,32(sp)
  0x00349913, -- 405a8  slli s2,s1,0x3
  0x01612823, -- 405ac  sw s6,16(sp)
  0x03897913, -- 405b0  andi s2,s2,56
  0x00757b13, -- 405b4  andi s6,a0,7
  0x00140413, -- 405b8  addi s0,s0,1
  0x01696933, -- 405bc  or s2,s2,s6
  0x00741413, -- 405c0  slli s0,s0,0x7
  0x00896933, -- 405c4  or s2,s2,s0
  0x060b8063, -- 405c8  beqz s7,40628 <mul+0xe4>
  0x01812423, -- 405cc  sw s8,8(sp)
  0x01912223, -- 405d0  sw s9,4(sp)
  0x00000413, -- 405d4  li s0,0
  0x0079fc93, -- 405d8  andi s9,s3,7
  0x38800c13, -- 405dc  li s8,904
  0x00c0006f, -- 405e0  j 405ec <mul+0xa8>
  0x00140413, -- 405e4  addi s0,s0,1
  0x028b8c63, -- 405e8  beq s7,s0,40620 <mul+0xdc>
  0x00d41513, -- 405ec  slli a0,s0,0xd
  0x00d55713, -- 405f0  srli a4,a0,0xd
  0x007c9793, -- 405f4  slli a5,s9,0x7
  0x00e787b3, -- 405f8  add a5,a5,a4
  0x2187c7b3, -- 405fc  sh2add a5,a5,s8
  0x0007a783, -- 40600  lw a5,0(a5)
  0xfe0780e3, -- 40604  beqz a5,405e4 <mul+0xa0>
  0x01479793, -- 40608  slli a5,a5,0x14
  0x00a96533, -- 4060c  or a0,s2,a0
  0x00f56533, -- 40610  or a0,a0,a5
  0x00140413, -- 40614  addi s0,s0,1
  0x9f9ff0ef, -- 40618  jal 40010 <bn_mac>
  0xfc8b98e3, -- 4061c  bne s7,s0,405ec <mul+0xa8>
  0x00812c03, -- 40620  lw s8,8(sp)
  0x00412c83, -- 40624  lw s9,4(sp)
  0x21800793, -- 40628  li a5,536
  0x20fb4b33, -- 4062c  sh2add s6,s6,a5
  0x000b2783, -- 40630  lw a5,0(s6)
  0x0157f463, -- 40634  bgeu a5,s5,4063c <mul+0xf8>
  0x015b2023, -- 40638  sw s5,0(s6)
  0x0134c533, -- 4063c  xor a0,s1,s3
  0x02812403, -- 40640  lw s0,40(sp)
  0x10057513, -- 40644  andi a0,a0,256
  0x02012903, -- 40648  lw s2,32(sp)
  0x01012b03, -- 4064c  lw s6,16(sp)
  0x02c12083, -- 40650  lw ra,44(sp)
  0x02412483, -- 40654  lw s1,36(sp)
  0x01c12983, -- 40658  lw s3,28(sp)
  0x01412a83, -- 4065c  lw s5,20(sp)
  0x00c12b83, -- 40660  lw s7,12(sp)
  0x01456533, -- 40664  or a0,a0,s4
  0x01812a03, -- 40668  lw s4,24(sp)
  0x03010113, -- 4066c  addi sp,sp,48
  0xd0dff06f, -- 40670  j 4037c <trim>
  0x02c12083, -- 40674  lw ra,44(sp)
  0x02812403, -- 40678  lw s0,40(sp)
  0x000017b7, -- 4067c  lui a5,0x1
  0x00100713, -- 40680  li a4,1
  0x38e7a423, -- 40684  sw a4,904(a5) # 1388 <err>
  0x02412483, -- 40688  lw s1,36(sp)
  0x01c12983, -- 4068c  lw s3,28(sp)
  0x01812a03, -- 40690  lw s4,24(sp)
  0x01412a83, -- 40694  lw s5,20(sp)
  0x00c12b83, -- 40698  lw s7,12(sp)
  0x03010113, -- 4069c  addi sp,sp,48
  0x00008067, -- 406a0  ret
  -- divmod
  0xf9010113, -- 406a4  addi sp,sp,-112
  0x06912223, -- 406a8  sw s1,100(sp)
  0x05412c23, -- 406ac  sw s4,88(sp)
  0x05512a23, -- 406b0  sw s5,84(sp)
  0x06112623, -- 406b4  sw ra,108(sp)
  0x06812423, -- 406b8  sw s0,104(sp)
  0x0105da13, -- 406bc  srli s4,a1,0x10
  0x00100793, -- 406c0  li a5,1
  0x00058a93, -- 406c4  mv s5,a1
  0x00050493, -- 406c8  mv s1,a0
  0x26fa0863, -- 406cc  beq s4,a5,4093c <divmod+0x298>
  0x000017b7, -- 406d0  lui a5,0x1
  0x3887a783, -- 406d4  lw a5,904(a5) # 1388 <err>
  0x28079263, -- 406d8  bnez a5,4095c <divmod+0x2b8>
  0x000a8593, -- 406dc  mv a1,s5
  0x00048513, -- 406e0  mv a0,s1
  0xd19ff0ef, -- 406e4  jal 403fc <cmp_mag>
  0x26054a63, -- 406e8  bltz a0,4095c <divmod+0x2b8>
  0x05912223, -- 406ec  sw s9,68(sp)
  0x0104dc93, -- 406f0  srli s9,s1,0x10
  0x414c8433, -- 406f4  sub s0,s9,s4
  0x00140793, -- 406f8  addi a5,s0,1
  0x00078513, -- 406fc  mv a0,a5
  0x05312e23, -- 40700  sw s3,92(sp)
  0x05812423, -- 40704  sw s8,72(sp)
  0x00f12c23, -- 40708  sw a5,24(sp)
  0xb31ff0ef, -- 4070c  jal 4023c <alloc>
  0x007af793, -- 40710  andi a5,s5,7
  0xfffa0693, -- 40714  addi a3,s4,-1
  0x07f6f693, -- 40718  andi a3,a3,127
  0x00779713, -- 4071c  slli a4,a5,0x7
  0x00d70733, -- 40720  add a4,a4,a3
  0x38800993, -- 40724  li s3,904
  0x00100693, -- 40728  li a3,1
  0x00a12823, -- 4072c  sw a0,16(sp)
  0x21374733, -- 40730  sh2add a4,a4,s3
  0x0074f493, -- 40734  andi s1,s1,7
  0x00072c03, -- 40738  lw s8,0(a4)
  0x0346f263, -- 4073c  bgeu a3,s4,40760 <divmod+0xbc>
  0xffea0713, -- 40740  addi a4,s4,-2
  0x07f77713, -- 40744  andi a4,a4,127
  0x00779793, -- 40748  slli a5,a5,0x7
  0x00e787b3, -- 4074c  add a5,a5,a4
  0x2137c7b3, -- 40750  sh2add a5,a5,s3
  0x0007a783, -- 40754  lw a5,0(a5)
  0x218c4c33, -- 40758  sh2add s8,s8,s8
  0x20fc2c33, -- 4075c  sh1add s8,s8,a5
  0x003a9713, -- 40760  slli a4,s5,0x3
  0x03877713, -- 40764  andi a4,a4,56
  0x001a0793, -- 40768  addi a5,s4,1
  0x00976733, -- 4076c  or a4,a4,s1
  0x00779793, -- 40770  slli a5,a5,0x7
  0x00f766b3, -- 40774  or a3,a4,a5
  0x01012783, -- 40778  lw a5,16(sp)
  0x00100737, -- 4077c  lui a4,0x100
  0x00e6e733, -- 40780  or a4,a3,a4
  0x0ff7f793, -- 40784  zext.b a5,a5
  0x0f87e793, -- 40788  ori a5,a5,248
  0x00d12223, -- 4078c  sw a3,4(sp)
  0x00e12e23, -- 40790  sw a4,28(sp)
  0x00f12a23, -- 40794  sw a5,20(sp)
  0x12044a63, -- 40798  bltz s0,408cc <divmod+0x228>
  0x05712623, -- 4079c  sw s7,76(sp)
  0x00080bb7, -- 407a0  lui s7,0x80
  0xfffb8b93, -- 407a4  addi s7,s7,-1 # 7ffff <__libc_fini_array+0x3d5bb>
  0x41400733, -- 407a8  neg a4,s4
  0xffea0793, -- 407ac  addi a5,s4,-2
  0x00dc9c93, -- 407b0  slli s9,s9,0xd
  0x017a0bb3, -- 407b4  add s7,s4,s7
  0x00d71713, -- 407b8  slli a4,a4,0xd
  0x00f037b3, -- 407bc  snez a5,a5
  0x07212023, -- 407c0  sw s2,96(sp)
  0x03b12e23, -- 407c4  sw s11,60(sp)
  0x05612823, -- 407c8  sw s6,80(sp)
  0x05a12023, -- 407cc  sw s10,64(sp)
  0x00db9b93, -- 407d0  slli s7,s7,0xd
  0x00e12423, -- 407d4  sw a4,8(sp)
  0x009ce933, -- 407d8  or s2,s9,s1
  0xffffedb7, -- 407dc  lui s11,0xffffe
  0x00f12623, -- 407e0  sw a5,12(sp)
  0x000c8413, -- 407e4  mv s0,s9
  0x01bc8cb3, -- 407e8  add s9,s9,s11
  0x00090713, -- 407ec  mv a4,s2
  0x009ce933, -- 407f0  or s2,s9,s1
  0x00777793, -- 407f4  andi a5,a4,7
  0x00d75613, -- 407f8  srli a2,a4,0xd
  0x00d95593, -- 407fc  srli a1,s2,0xd
  0x00797713, -- 40800  andi a4,s2,7
  0x07f67613, -- 40804  andi a2,a2,127
  0x00779793, -- 40808  slli a5,a5,0x7
  0x07f5f593, -- 4080c  andi a1,a1,127
  0x00771713, -- 40810  slli a4,a4,0x7
  0x00c787b3, -- 40814  add a5,a5,a2
  0x00b70733, -- 40818  add a4,a4,a1
  0x2137c7b3, -- 4081c  sh2add a5,a5,s3
  0x21374733, -- 40820  sh2add a4,a4,s3
  0x0007a783, -- 40824  lw a5,0(a5)
  0x00072703, -- 40828  lw a4,0(a4) # 100000 <__libc_fini_array+0xbd5bc>
  0x20f7c7b3, -- 4082c  sh2add a5,a5,a5
  0x20e7a7b3, -- 40830  sh1add a5,a5,a4
  0x00100713, -- 40834  li a4,1
  0x03477e63, -- 40838  bgeu a4,s4,40874 <divmod+0x1d0>
  0xffffc737, -- 4083c  lui a4,0xffffc
  0x00e40733, -- 40840  add a4,s0,a4
  0x00976733, -- 40844  or a4,a4,s1
  0x00777613, -- 40848  andi a2,a4,7
  0x00d75713, -- 4084c  srli a4,a4,0xd
  0x07f77713, -- 40850  andi a4,a4,127
  0x00761613, -- 40854  slli a2,a2,0x7
  0x00e60733, -- 40858  add a4,a2,a4
  0x21374733, -- 4085c  sh2add a4,a4,s3
  0x00072703, -- 40860  lw a4,0(a4) # ffffc000 <__libc_fini_array+0xfffb95bc>
  0x20f7c7b3, -- 40864  sh2add a5,a5,a5
  0x20e7a7b3, -- 40868  sh1add a5,a5,a4
  0x00c12703, -- 4086c  lw a4,12(sp)
  0x00e787b3, -- 40870  add a5,a5,a4
  0x0387cd33, -- 40874  div s10,a5,s8
  0x00900793, -- 40878  li a5,9
  0x11a7c863, -- 4087c  blt a5,s10,4098c <divmod+0x2e8>
  0x014d1b13, -- 40880  slli s6,s10,0x14
  0x020d0863, -- 40884  beqz s10,408b4 <divmod+0x210>
  0x00812783, -- 40888  lw a5,8(sp)
  0x00f40433, -- 4088c  add s0,s0,a5
  0x00412783, -- 40890  lw a5,4(sp)
  0x0087e533, -- 40894  or a0,a5,s0
  0x01656533, -- 40898  or a0,a0,s6
  0x861ff0ef, -- 4089c  jal 400fc <bn_msb>
  0x10051863, -- 408a0  bnez a0,409b0 <divmod+0x30c>
  0x01412783, -- 408a4  lw a5,20(sp)
  0x0087e533, -- 408a8  or a0,a5,s0
  0x01656533, -- 408ac  or a0,a0,s6
  0xf60ff0ef, -- 408b0  jal 40010 <bn_mac>
  0xf37c98e3, -- 408b4  bne s9,s7,407e4 <divmod+0x140>
  0x06012903, -- 408b8  lw s2,96(sp)
  0x05012b03, -- 408bc  lw s6,80(sp)
  0x04c12b83, -- 408c0  lw s7,76(sp)
  0x04012d03, -- 408c4  lw s10,64(sp)
  0x03c12d83, -- 408c8  lw s11,60(sp)
  0x01012783, -- 408cc  lw a5,16(sp)
  0x21800713, -- 408d0  li a4,536
  0x0077f793, -- 408d4  andi a5,a5,7
  0x20e7c7b3, -- 408d8  sh2add a5,a5,a4
  0x01812683, -- 408dc  lw a3,24(sp)
  0x0007a703, -- 408e0  lw a4,0(a5)
  0x00d77663, -- 408e4  bgeu a4,a3,408f0 <divmod+0x24c>
  0x01812703, -- 408e8  lw a4,24(sp)
  0x00e7a023, -- 408ec  sw a4,0(a5)
  0x01012503, -- 408f0  lw a0,16(sp)
  0xa89ff0ef, -- 408f4  jal 4037c <trim>
  0xffff07b7, -- 408f8  lui a5,0xffff0
  0x00fafab3, -- 408fc  and s5,s5,a5
  0x00050413, -- 40900  mv s0,a0
  0x009ae533, -- 40904  or a0,s5,s1
  0xa75ff0ef, -- 40908  jal 4037c <trim>
  0x06c12083, -- 4090c  lw ra,108(sp)
  0x00050593, -- 40910  mv a1,a0
  0x00040513, -- 40914  mv a0,s0
  0x06812403, -- 40918  lw s0,104(sp)
  0x05c12983, -- 4091c  lw s3,92(sp)
  0x04812c03, -- 40920  lw s8,72(sp)
  0x04412c83, -- 40924  lw s9,68(sp)
  0x06412483, -- 40928  lw s1,100(sp)
  0x05812a03, -- 4092c  lw s4,88(sp)
  0x05412a83, -- 40930  lw s5,84(sp)
  0x07010113, -- 40934  addi sp,sp,112
  0x00008067, -- 40938  ret
  0x0075f713, -- 4093c  andi a4,a1,7
  0x00971713, -- 40940  slli a4,a4,0x9
  0x38800793, -- 40944  li a5,904
  0x00e787b3, -- 40948  add a5,a5,a4
  0x0007a783, -- 4094c  lw a5,0(a5) # ffff0000 <__libc_fini_array+0xfffad5bc>
  0xd80790e3, -- 40950  bnez a5,406d0 <divmod+0x2c>
  0x000017b7, -- 40954  lui a5,0x1
  0x3947a423, -- 40958  sw s4,904(a5) # 1388 <err>
  0x00100513, -- 4095c  li a0,1
  0x8ddff0ef, -- 40960  jal 4023c <alloc>
  0x00050413, -- 40964  mv s0,a0
  0x06c12083, -- 40968  lw ra,108(sp)
  0x00040513, -- 4096c  mv a0,s0
  0x06812403, -- 40970  lw s0,104(sp)
  0x05812a03, -- 40974  lw s4,88(sp)
  0x05412a83, -- 40978  lw s5,84(sp)
  0xeff4f593, -- 4097c  andi a1,s1,-257
  0x06412483, -- 40980  lw s1,100(sp)
  0x07010113, -- 40984  addi sp,sp,112
  0x00008067, -- 40988  ret
  0x00812783, -- 4098c  lw a5,8(sp)
  0x00900b37, -- 40990  lui s6,0x900
  0x00900d13, -- 40994  li s10,9
  0x00f40433, -- 40998  add s0,s0,a5
  0x00412783, -- 4099c  lw a5,4(sp)
  0x0087e533, -- 409a0  or a0,a5,s0
  0x01656533, -- 409a4  or a0,a0,s6
  0xf54ff0ef, -- 409a8  jal 400fc <bn_msb>
  0xee050ce3, -- 409ac  beqz a0,408a4 <divmod+0x200>
  0x01c12783, -- 409b0  lw a5,28(sp)
  0x0087eb33, -- 409b4  or s6,a5,s0
  0x0080006f, -- 409b8  j 409c0 <divmod+0x31c>
  0x01a05a63, -- 409bc  blez s10,409d0 <divmod+0x32c>
  0x000b0513, -- 409c0  mv a0,s6
  0xfffd0d13, -- 409c4  addi s10,s10,-1
  0xe48ff0ef, -- 409c8  jal 40010 <bn_mac>
  0xfe0508e3, -- 409cc  beqz a0,409bc <divmod+0x318>
  0xee0d02e3, -- 409d0  beqz s10,408b4 <divmod+0x210>
  0x014d1b13, -- 409d4  slli s6,s10,0x14
  0xecdff06f, -- 409d8  j 408a4 <divmod+0x200>
  -- gcd
  0xfd010113, -- 409dc  addi sp,sp,-48
  0x01412c23, -- 409e0  sw s4,24(sp)
  0x00001a37, -- 409e4  lui s4,0x1
  0x388a2783, -- 409e8  lw a5,904(s4) # 1388 <err>
  0x02112623, -- 409ec  sw ra,44(sp)
  0x03212023, -- 409f0  sw s2,32(sp)
  0xeff57693, -- 409f4  andi a3,a0,-257
  0x0c079863, -- 409f8  bnez a5,40ac8 <gcd+0xec>
  0x02812423, -- 409fc  sw s0,40(sp)
  0xeff5f413, -- 40a00  andi s0,a1,-257
  0x02912223, -- 40a04  sw s1,36(sp)
  0x01312e23, -- 40a08  sw s3,28(sp)
  0x00100993, -- 40a0c  li s3,1
  0x01045793, -- 40a10  srli a5,s0,0x10
  0x00001937, -- 40a14  lui s2,0x1
  0x38800493, -- 40a18  li s1,904
  0x00040593, -- 40a1c  mv a1,s0
  0x00068513, -- 40a20  mv a0,a3
  0x05378063, -- 40a24  beq a5,s3,40a64 <gcd+0x88>
  0xc7dff0ef, -- 40a28  jal 406a4 <divmod>
  0x38c92683, -- 40a2c  lw a3,908(s2) # 138c <used>
  0x00757793, -- 40a30  andi a5,a0,7
  0x00f997b3, -- 40a34  sll a5,s3,a5
  0xfff7c793, -- 40a38  not a5,a5
  0x388a2703, -- 40a3c  lw a4,904(s4)
  0x00d7f7b3, -- 40a40  and a5,a5,a3
  0x38f92623, -- 40a44  sw a5,908(s2)
  0x00040693, -- 40a48  mv a3,s0
  0x06071463, -- 40a4c  bnez a4,40ab4 <gcd+0xd8>
  0x00058413, -- 40a50  mv s0,a1
  0x01045793, -- 40a54  srli a5,s0,0x10
  0x00040593, -- 40a58  mv a1,s0
  0x00068513, -- 40a5c  mv a0,a3
  0xfd3794e3, -- 40a60  bne a5,s3,40a28 <gcd+0x4c>
  0x00747713, -- 40a64  andi a4,s0,7
  0x00971793, -- 40a68  slli a5,a4,0x9
  0x00f487b3, -- 40a6c  add a5,s1,a5
  0x0007a783, -- 40a70  lw a5,0(a5)
  0xfa079ae3, -- 40a74  bnez a5,40a28 <gcd+0x4c>
  0x38c92783, -- 40a78  lw a5,908(s2)
  0x02812403, -- 40a7c  lw s0,40(sp)
  0x02412483, -- 40a80  lw s1,36(sp)
  0x01c12983, -- 40a84  lw s3,28(sp)
  0x00100613, -- 40a88  li a2,1
  0x00e61733, -- 40a8c  sll a4,a2,a4
  0x02c12083, -- 40a90  lw ra,44(sp)
  0xfff74713, -- 40a94  not a4,a4
  0x00f777b3, -- 40a98  and a5,a4,a5
  0x38f92623, -- 40a9c  sw a5,908(s2)
  0x01812a03, -- 40aa0  lw s4,24(sp)
  0x02012903, -- 40aa4  lw s2,32(sp)
  0x00068513, -- 40aa8  mv a0,a3
  0x03010113, -- 40aac  addi sp,sp,48
  0x00008067, -- 40ab0  ret
  0x02812403, -- 40ab4  lw s0,40(sp)
  0x02412483, -- 40ab8  lw s1,36(sp)
  0x01c12983, -- 40abc  lw s3,28(sp)
  0x0075f713, -- 40ac0  andi a4,a1,7
  0xfc5ff06f, -- 40ac4  j 40a88 <gcd+0xac>
  0x00001937, -- 40ac8  lui s2,0x1
  0x38c92783, -- 40acc  lw a5,908(s2) # 138c <used>
  0x0075f713, -- 40ad0  andi a4,a1,7
  0xfb5ff06f, -- 40ad4  j 40a88 <gcd+0xac>
  -- power
  0xfe010113, -- 40ad8  addi sp,sp,-32
  0x00912a23, -- 40adc  sw s1,20(sp)
  0x0105d793, -- 40ae0  srli a5,a1,0x10
  0x00112e23, -- 40ae4  sw ra,28(sp)
  0x00812c23, -- 40ae8  sw s0,24(sp)
  0x01212823, -- 40aec  sw s2,16(sp)
  0x01312623, -- 40af0  sw s3,12(sp)
  0x01512223, -- 40af4  sw s5,4(sp)
  0x1005f693, -- 40af8  andi a3,a1,256
  0x00050493, -- 40afc  mv s1,a0
  0xfff78713, -- 40b00  addi a4,a5,-1
  0x16069263, -- 40b04  bnez a3,40c68 <power+0x190>
  0x00300693, -- 40b08  li a3,3
  0x16f6ea63, -- 40b0c  bltu a3,a5,40c80 <power+0x1a8>
  0x000019b7, -- 40b10  lui s3,0x1
  0xfff00793, -- 40b14  li a5,-1
  0x38c9a683, -- 40b18  lw a3,908(s3) # 138c <used>
  0x18f70663, -- 40b1c  beq a4,a5,40ca8 <power+0x1d0>
  0x00001ab7, -- 40b20  lui s5,0x1
  0x388aa403, -- 40b24  lw s0,904(s5) # 1388 <err>
  0x01412423, -- 40b28  sw s4,8(sp)
  0x0075f593, -- 40b2c  andi a1,a1,7
  0x16041863, -- 40b30  bnez s0,40ca0 <power+0x1c8>
  0x38800613, -- 40b34  li a2,904
  0xfff00513, -- 40b38  li a0,-1
  0x07f77693, -- 40b3c  andi a3,a4,127
  0x00759793, -- 40b40  slli a5,a1,0x7
  0x00d787b3, -- 40b44  add a5,a5,a3
  0x20c7c7b3, -- 40b48  sh2add a5,a5,a2
  0x0007a783, -- 40b4c  lw a5,0(a5)
  0xfff70713, -- 40b50  addi a4,a4,-1
  0x20844433, -- 40b54  sh2add s0,s0,s0
  0x20f42433, -- 40b58  sh1add s0,s0,a5
  0xfea710e3, -- 40b5c  bne a4,a0,40b3c <power+0x64>
  0x38c9a783, -- 40b60  lw a5,908(s3)
  0x00100a13, -- 40b64  li s4,1
  0x00ba15b3, -- 40b68  sll a1,s4,a1
  0xfff5c593, -- 40b6c  not a1,a1
  0x00f5f5b3, -- 40b70  and a1,a1,a5
  0x00100513, -- 40b74  li a0,1
  0x38b9a623, -- 40b78  sw a1,908(s3)
  0xec0ff0ef, -- 40b7c  jal 4023c <alloc>
  0x001007b7, -- 40b80  lui a5,0x100
  0x0f878793, -- 40b84  addi a5,a5,248 # 1000f8 <__libc_fini_array+0xbd6b4>
  0x00050913, -- 40b88  mv s2,a0
  0x0ff57513, -- 40b8c  zext.b a0,a0
  0x00f56533, -- 40b90  or a0,a0,a5
  0xc7cff0ef, -- 40b94  jal 40010 <bn_mac>
  0x21800713, -- 40b98  li a4,536
  0x00797793, -- 40b9c  andi a5,s2,7
  0x20e7c7b3, -- 40ba0  sh2add a5,a5,a4
  0x0007a703, -- 40ba4  lw a4,0(a5)
  0x0c070863, -- 40ba8  beqz a4,40c78 <power+0x1a0>
  0x00100a13, -- 40bac  li s4,1
  0x00040e63, -- 40bb0  beqz s0,40bcc <power+0xf4>
  0x388aa783, -- 40bb4  lw a5,904(s5)
  0x00147713, -- 40bb8  andi a4,s0,1
  0x00079863, -- 40bbc  bnez a5,40bcc <power+0xf4>
  0x06071e63, -- 40bc0  bnez a4,40c3c <power+0x164>
  0x40145413, -- 40bc4  srai s0,s0,0x1
  0x04041463, -- 40bc8  bnez s0,40c10 <power+0x138>
  0x00812a03, -- 40bcc  lw s4,8(sp)
  0x38c9a703, -- 40bd0  lw a4,908(s3)
  0x0074f493, -- 40bd4  andi s1,s1,7
  0x00100793, -- 40bd8  li a5,1
  0x009797b3, -- 40bdc  sll a5,a5,s1
  0x01c12083, -- 40be0  lw ra,28(sp)
  0x01812403, -- 40be4  lw s0,24(sp)
  0xfff7c793, -- 40be8  not a5,a5
  0x00e7f7b3, -- 40bec  and a5,a5,a4
  0x38f9a623, -- 40bf0  sw a5,908(s3)
  0x01412483, -- 40bf4  lw s1,20(sp)
  0x00c12983, -- 40bf8  lw s3,12(sp)
  0x00412a83, -- 40bfc  lw s5,4(sp)
  0x00090513, -- 40c00  mv a0,s2
  0x01012903, -- 40c04  lw s2,16(sp)
  0x02010113, -- 40c08  addi sp,sp,32
  0x00008067, -- 40c0c  ret
  0x00048593, -- 40c10  mv a1,s1
  0x00048513, -- 40c14  mv a0,s1
  0x92dff0ef, -- 40c18  jal 40544 <mul>
  0x38c9a783, -- 40c1c  lw a5,908(s3)
  0x0074f493, -- 40c20  andi s1,s1,7
  0x009a14b3, -- 40c24  sll s1,s4,s1
  0xfff4c493, -- 40c28  not s1,s1
  0x00f4f4b3, -- 40c2c  and s1,s1,a5
  0x3899a623, -- 40c30  sw s1,908(s3)
  0x00050493, -- 40c34  mv s1,a0
  0xf7dff06f, -- 40c38  j 40bb4 <power+0xdc>
  0x00090513, -- 40c3c  mv a0,s2
  0x00048593, -- 40c40  mv a1,s1
  0x901ff0ef, -- 40c44  jal 40544 <mul>
  0x38c9a783, -- 40c48  lw a5,908(s3)
  0x00797913, -- 40c4c  andi s2,s2,7
  0x012a1933, -- 40c50  sll s2,s4,s2
  0xfff94913, -- 40c54  not s2,s2
  0x00f97933, -- 40c58  and s2,s2,a5
  0x3929a623, -- 40c5c  sw s2,908(s3)
  0x00050913, -- 40c60  mv s2,a0
  0xf61ff06f, -- 40c64  j 40bc4 <power+0xec>
  0x000017b7, -- 40c68  lui a5,0x1
  0x00100693, -- 40c6c  li a3,1
  0x38d7a423, -- 40c70  sw a3,904(a5) # 1388 <err>
  0xe9dff06f, -- 40c74  j 40b10 <power+0x38>
  0x0147a023, -- 40c78  sw s4,0(a5)
  0xf31ff06f, -- 40c7c  j 40bac <power+0xd4>
  0x00001ab7, -- 40c80  lui s5,0x1
  0x00100793, -- 40c84  li a5,1
  0x01412423, -- 40c88  sw s4,8(sp)
  0x38faa423, -- 40c8c  sw a5,904(s5) # 1388 <err>
  0x00100413, -- 40c90  li s0,1
  0x000019b7, -- 40c94  lui s3,0x1
  0x0075f593, -- 40c98  andi a1,a1,7
  0xe8040ce3, -- 40c9c  beqz s0,40b34 <power+0x5c>
  0x00000413, -- 40ca0  li s0,0
  0xebdff06f, -- 40ca4  j 40b60 <power+0x88>
  0x0075f793, -- 40ca8  andi a5,a1,7
  0x00100413, -- 40cac  li s0,1
  0x00f417b3, -- 40cb0  sll a5,s0,a5
  0xfff7c793, -- 40cb4  not a5,a5
  0x00d7f7b3, -- 40cb8  and a5,a5,a3
  0x00100513, -- 40cbc  li a0,1
  0x38f9a623, -- 40cc0  sw a5,908(s3) # 138c <used>
  0xd78ff0ef, -- 40cc4  jal 4023c <alloc>
  0x001007b7, -- 40cc8  lui a5,0x100
  0x0f878793, -- 40ccc  addi a5,a5,248 # 1000f8 <__libc_fini_array+0xbd6b4>
  0x00050913, -- 40cd0  mv s2,a0
  0x0ff57513, -- 40cd4  zext.b a0,a0
  0x00f56533, -- 40cd8  or a0,a0,a5
  0xb34ff0ef, -- 40cdc  jal 40010 <bn_mac>
  0x21800713, -- 40ce0  li a4,536
  0x00797793, -- 40ce4  andi a5,s2,7
  0x20e7c7b3, -- 40ce8  sh2add a5,a5,a4
  0x0007a703, -- 40cec  lw a4,0(a5)
  0xee0710e3, -- 40cf0  bnez a4,40bd0 <power+0xf8>
  0x0087a023, -- 40cf4  sw s0,0(a5)
  0xed9ff06f, -- 40cf8  j 40bd0 <power+0xf8>
  -- copy_of
  0xff010113, -- 40cfc  addi sp,sp,-16
  0x01212023, -- 40d00  sw s2,0(sp)
  0x01055913, -- 40d04  srli s2,a0,0x10
  0x00812423, -- 40d08  sw s0,8(sp)
  0x00050413, -- 40d0c  mv s0,a0
  0x00090513, -- 40d10  mv a0,s2
  0x00112623, -- 40d14  sw ra,12(sp)
  0x00912223, -- 40d18  sw s1,4(sp)
  0xd20ff0ef, -- 40d1c  jal 4023c <alloc>
  0x00341793, -- 40d20  slli a5,s0,0x3
  0x00791713, -- 40d24  slli a4,s2,0x7
  0x0387f793, -- 40d28  andi a5,a5,56
  0x00757493, -- 40d2c  andi s1,a0,7
  0x00e7e7b3, -- 40d30  or a5,a5,a4
  0x00100537, -- 40d34  lui a0,0x100
  0x0097e7b3, -- 40d38  or a5,a5,s1
  0x04050513, -- 40d3c  addi a0,a0,64 # 100040 <__libc_fini_array+0xbd5fc>
  0x00a7e533, -- 40d40  or a0,a5,a0
  0xaccff0ef, -- 40d44  jal 40010 <bn_mac>
  0x21800793, -- 40d48  li a5,536
  0x20f4c7b3, -- 40d4c  sh2add a5,s1,a5
  0x0007a703, -- 40d50  lw a4,0(a5)
  0x01277463, -- 40d54  bgeu a4,s2,40d5c <copy_of+0x60>
  0x0127a023, -- 40d58  sw s2,0(a5)
  0xffff07b7, -- 40d5c  lui a5,0xffff0
  0x10078793, -- 40d60  addi a5,a5,256 # ffff0100 <__libc_fini_array+0xfffad6bc>
  0x00c12083, -- 40d64  lw ra,12(sp)
  0x00f47533, -- 40d68  and a0,s0,a5
  0x00812403, -- 40d6c  lw s0,8(sp)
  0x00012903, -- 40d70  lw s2,0(sp)
  0x00956533, -- 40d74  or a0,a0,s1
  0x00412483, -- 40d78  lw s1,4(sp)
  0x01010113, -- 40d7c  addi sp,sp,16
  0x00008067, -- 40d80  ret
  -- reduce
  0xfd010113, -- 40d84  addi sp,sp,-48
  0x000017b7, -- 40d88  lui a5,0x1
  0x02912223, -- 40d8c  sw s1,36(sp)
  0x3887a703, -- 40d90  lw a4,904(a5) # 1388 <err>
  0x03212023, -- 40d94  sw s2,32(sp)
  0x01612823, -- 40d98  sw s6,16(sp)
  0x02112623, -- 40d9c  sw ra,44(sp)
  0x21800493, -- 40da0  li s1,536
  0x209547b3, -- 40da4  sh2add a5,a0,s1
  0x0a07a023, -- 40da8  sw zero,160(a5)
  0x0207a903, -- 40dac  lw s2,32(a5)
  0x0607ab03, -- 40db0  lw s6,96(a5)
  0x0e071a63, -- 40db4  bnez a4,40ea8 <reduce+0x124>
  0x01312e23, -- 40db8  sw s3,28(sp)
  0x01095793, -- 40dbc  srli a5,s2,0x10
  0x00100713, -- 40dc0  li a4,1
  0x00251993, -- 40dc4  slli s3,a0,0x2
  0x0ee78c63, -- 40dc8  beq a5,a4,40ec0 <reduce+0x13c>
  0x00090513, -- 40dcc  mv a0,s2
  0x02812423, -- 40dd0  sw s0,40(sp)
  0x01412c23, -- 40dd4  sw s4,24(sp)
  0x01512a23, -- 40dd8  sw s5,20(sp)
  0xf21ff0ef, -- 40ddc  jal 40cfc <copy_of>
  0x00050413, -- 40de0  mv s0,a0
  0x000b0513, -- 40de4  mv a0,s6
  0xf15ff0ef, -- 40de8  jal 40cfc <copy_of>
  0x00050593, -- 40dec  mv a1,a0
  0x00040513, -- 40df0  mv a0,s0
  0xbe9ff0ef, -- 40df4  jal 409dc <gcd>
  0x00050413, -- 40df8  mv s0,a0
  0x00050593, -- 40dfc  mv a1,a0
  0xeff97513, -- 40e00  andi a0,s2,-257
  0x8a1ff0ef, -- 40e04  jal 406a4 <divmod>
  0x00001a37, -- 40e08  lui s4,0x1
  0x38ca2603, -- 40e0c  lw a2,908(s4) # 138c <used>
  0x00100a93, -- 40e10  li s5,1
  0x0075f793, -- 40e14  andi a5,a1,7
  0x00fa97b3, -- 40e18  sll a5,s5,a5
  0xfff7c793, -- 40e1c  not a5,a5
  0x00058713, -- 40e20  mv a4,a1
  0x00050693, -- 40e24  mv a3,a0
  0x00c7f7b3, -- 40e28  and a5,a5,a2
  0x00040593, -- 40e2c  mv a1,s0
  0x000b0513, -- 40e30  mv a0,s6
  0x00d12023, -- 40e34  sw a3,0(sp)
  0x00e12223, -- 40e38  sw a4,4(sp)
  0x38fa2623, -- 40e3c  sw a5,908(s4)
  0x865ff0ef, -- 40e40  jal 406a4 <divmod>
  0x38ca2703, -- 40e44  lw a4,908(s4)
  0x0075f793, -- 40e48  andi a5,a1,7
  0x00fa97b3, -- 40e4c  sll a5,s5,a5
  0xfff7c793, -- 40e50  not a5,a5
  0x00e7f7b3, -- 40e54  and a5,a5,a4
  0x00747413, -- 40e58  andi s0,s0,7
  0x00012703, -- 40e5c  lw a4,0(sp)
  0x008a9433, -- 40e60  sll s0,s5,s0
  0xfff44413, -- 40e64  not s0,s0
  0x10097913, -- 40e68  andi s2,s2,256
  0x01276733, -- 40e6c  or a4,a4,s2
  0x0087f7b3, -- 40e70  and a5,a5,s0
  0x013486b3, -- 40e74  add a3,s1,s3
  0x02e6a023, -- 40e78  sw a4,32(a3)
  0x38fa2623, -- 40e7c  sw a5,908(s4)
  0x01055713, -- 40e80  srli a4,a0,0x10
  0x09570663, -- 40e84  beq a4,s5,40f10 <reduce+0x18c>
  0x013484b3, -- 40e88  add s1,s1,s3
  0x02812403, -- 40e8c  lw s0,40(sp)
  0x01c12983, -- 40e90  lw s3,28(sp)
  0x01812a03, -- 40e94  lw s4,24(sp)
  0x01412a83, -- 40e98  lw s5,20(sp)
  0x00100793, -- 40e9c  li a5,1
  0x06a4a023, -- 40ea0  sw a0,96(s1)
  0x0af4a023, -- 40ea4  sw a5,160(s1)
  0x02c12083, -- 40ea8  lw ra,44(sp)
  0x02412483, -- 40eac  lw s1,36(sp)
  0x02012903, -- 40eb0  lw s2,32(sp)
  0x01012b03, -- 40eb4  lw s6,16(sp)
  0x03010113, -- 40eb8  addi sp,sp,48
  0x00008067, -- 40ebc  ret
  0x00797693, -- 40ec0  andi a3,s2,7
  0x00969693, -- 40ec4  slli a3,a3,0x9
  0x38800713, -- 40ec8  li a4,904
  0x00d70733, -- 40ecc  add a4,a4,a3
  0x00072703, -- 40ed0  lw a4,0(a4)
  0xee071ce3, -- 40ed4  bnez a4,40dcc <reduce+0x48>
  0x00001737, -- 40ed8  lui a4,0x1
  0x38c72683, -- 40edc  lw a3,908(a4) # 138c <used>
  0x007b7b13, -- 40ee0  andi s6,s6,7
  0x016797b3, -- 40ee4  sll a5,a5,s6
  0x02c12083, -- 40ee8  lw ra,44(sp)
  0xfff7c793, -- 40eec  not a5,a5
  0x00d7f7b3, -- 40ef0  and a5,a5,a3
  0x38f72623, -- 40ef4  sw a5,908(a4)
  0x01c12983, -- 40ef8  lw s3,28(sp)
  0x02412483, -- 40efc  lw s1,36(sp)
  0x02012903, -- 40f00  lw s2,32(sp)
  0x01012b03, -- 40f04  lw s6,16(sp)
  0x03010113, -- 40f08  addi sp,sp,48
  0x00008067, -- 40f0c  ret
  0x00757613, -- 40f10  andi a2,a0,7
  0x00961593, -- 40f14  slli a1,a2,0x9
  0x38800693, -- 40f18  li a3,904
  0x00b686b3, -- 40f1c  add a3,a3,a1
  0x0006a683, -- 40f20  lw a3,0(a3)
  0xf6e692e3, -- 40f24  bne a3,a4,40e88 <reduce+0x104>
  0x00c696b3, -- 40f28  sll a3,a3,a2
  0xfff6c693, -- 40f2c  not a3,a3
  0x00f6f7b3, -- 40f30  and a5,a3,a5
  0x38fa2623, -- 40f34  sw a5,908(s4)
  0x02812403, -- 40f38  lw s0,40(sp)
  0x01c12983, -- 40f3c  lw s3,28(sp)
  0x01812a03, -- 40f40  lw s4,24(sp)
  0x01412a83, -- 40f44  lw s5,20(sp)
  0xf61ff06f, -- 40f48  j 40ea8 <reduce+0x124>
  -- shift
  0xfe010113, -- 40f4c  addi sp,sp,-32
  0x01312623, -- 40f50  sw s3,12(sp)
  0x01055993, -- 40f54  srli s3,a0,0x10
  0x00812c23, -- 40f58  sw s0,24(sp)
  0x01212823, -- 40f5c  sw s2,16(sp)
  0x00112e23, -- 40f60  sw ra,28(sp)
  0x00b98933, -- 40f64  add s2,s3,a1
  0x03e00793, -- 40f68  li a5,62
  0x00050413, -- 40f6c  mv s0,a0
  0x0327d463, -- 40f70  bge a5,s2,40f98 <shift+0x4c>
  0x01c12083, -- 40f74  lw ra,28(sp)
  0x01812403, -- 40f78  lw s0,24(sp)
  0x000017b7, -- 40f7c  lui a5,0x1
  0x00100713, -- 40f80  li a4,1
  0x38e7a423, -- 40f84  sw a4,904(a5) # 1388 <err>
  0x01012903, -- 40f88  lw s2,16(sp)
  0x00c12983, -- 40f8c  lw s3,12(sp)
  0x02010113, -- 40f90  addi sp,sp,32
  0x00008067, -- 40f94  ret
  0x00090513, -- 40f98  mv a0,s2
  0x00912a23, -- 40f9c  sw s1,20(sp)
  0x01412423, -- 40fa0  sw s4,8(sp)
  0x00058493, -- 40fa4  mv s1,a1
  0xa94ff0ef, -- 40fa8  jal 4023c <alloc>
  0x00757a13, -- 40fac  andi s4,a0,7
  0x00341793, -- 40fb0  slli a5,s0,0x3
  0x00d49493, -- 40fb4  slli s1,s1,0xd
  0x0387f793, -- 40fb8  andi a5,a5,56
  0x0144e4b3, -- 40fbc  or s1,s1,s4
  0x0097e7b3, -- 40fc0  or a5,a5,s1
  0x00799993, -- 40fc4  slli s3,s3,0x7
  0x00100537, -- 40fc8  lui a0,0x100
  0x0137e7b3, -- 40fcc  or a5,a5,s3
  0x04050513, -- 40fd0  addi a0,a0,64 # 100040 <__libc_fini_array+0xbd5fc>
  0x00a7e533, -- 40fd4  or a0,a5,a0
  0x838ff0ef, -- 40fd8  jal 40010 <bn_mac>
  0x21800793, -- 40fdc  li a5,536
  0x20fa47b3, -- 40fe0  sh2add a5,s4,a5
  0x0007a703, -- 40fe4  lw a4,0(a5)
  0x01277463, -- 40fe8  bgeu a4,s2,40ff0 <shift+0xa4>
  0x0127a023, -- 40fec  sw s2,0(a5)
  0x00001737, -- 40ff0  lui a4,0x1
  0x38c72683, -- 40ff4  lw a3,908(a4) # 138c <used>
  0x00747613, -- 40ff8  andi a2,s0,7
  0x01091913, -- 40ffc  slli s2,s2,0x10
  0x00100793, -- 41000  li a5,1
  0x10047413, -- 41004  andi s0,s0,256
  0x01246433, -- 41008  or s0,s0,s2
  0x00c797b3, -- 4100c  sll a5,a5,a2
  0x01446533, -- 41010  or a0,s0,s4
  0x01c12083, -- 41014  lw ra,28(sp)
  0x01812403, -- 41018  lw s0,24(sp)
  0xfff7c793, -- 4101c  not a5,a5
  0x00d7f7b3, -- 41020  and a5,a5,a3
  0x38f72623, -- 41024  sw a5,908(a4)
  0x01412483, -- 41028  lw s1,20(sp)
  0x00812a03, -- 4102c  lw s4,8(sp)
  0x01012903, -- 41030  lw s2,16(sp)
  0x00c12983, -- 41034  lw s3,12(sp)
  0x02010113, -- 41038  addi sp,sp,32
  0x00008067, -- 4103c  ret
  -- add
  0xfe010113, -- 41040  addi sp,sp,-32
  0x00b547b3, -- 41044  xor a5,a0,a1
  0x01212823, -- 41048  sw s2,16(sp)
  0x01312623, -- 4104c  sw s3,12(sp)
  0x01412423, -- 41050  sw s4,8(sp)
  0x000019b7, -- 41054  lui s3,0x1
  0x00112e23, -- 41058  sw ra,28(sp)
  0x1007f793, -- 4105c  andi a5,a5,256
  0x38c9a903, -- 41060  lw s2,908(s3) # 138c <used>
  0x0075fa13, -- 41064  andi s4,a1,7
  0x0c078063, -- 41068  beqz a5,41128 <add+0xe8>
  0x00812c23, -- 4106c  sw s0,24(sp)
  0x00912a23, -- 41070  sw s1,20(sp)
  0x01512223, -- 41074  sw s5,4(sp)
  0x00050493, -- 41078  mv s1,a0
  0x00058413, -- 4107c  mv s0,a1
  0xb7cff0ef, -- 41080  jal 403fc <cmp_mag>
  0x0074fa93, -- 41084  andi s5,s1,7
  0x06054463, -- 41088  bltz a0,410f0 <add+0xb0>
  0x00341413, -- 4108c  slli s0,s0,0x3
  0x03847413, -- 41090  andi s0,s0,56
  0x0104d793, -- 41094  srli a5,s1,0x10
  0x00779793, -- 41098  slli a5,a5,0x7
  0x01546433, -- 4109c  or s0,s0,s5
  0x00f46433, -- 410a0  or s0,s0,a5
  0x00100537, -- 410a4  lui a0,0x100
  0x00a46533, -- 410a8  or a0,s0,a0
  0x850ff0ef, -- 410ac  jal 400fc <bn_msb>
  0x00048513, -- 410b0  mv a0,s1
  0xac8ff0ef, -- 410b4  jal 4037c <trim>
  0x00100793, -- 410b8  li a5,1
  0x014797b3, -- 410bc  sll a5,a5,s4
  0x01812403, -- 410c0  lw s0,24(sp)
  0x01c12083, -- 410c4  lw ra,28(sp)
  0xfff7c793, -- 410c8  not a5,a5
  0x0127f933, -- 410cc  and s2,a5,s2
  0x3929a623, -- 410d0  sw s2,908(s3)
  0x01412483, -- 410d4  lw s1,20(sp)
  0x00412a83, -- 410d8  lw s5,4(sp)
  0x01012903, -- 410dc  lw s2,16(sp)
  0x00c12983, -- 410e0  lw s3,12(sp)
  0x00812a03, -- 410e4  lw s4,8(sp)
  0x02010113, -- 410e8  addi sp,sp,32
  0x00008067, -- 410ec  ret
  0x00349493, -- 410f0  slli s1,s1,0x3
  0x0384f493, -- 410f4  andi s1,s1,56
  0x01045793, -- 410f8  srli a5,s0,0x10
  0x00779793, -- 410fc  slli a5,a5,0x7
  0x0144e4b3, -- 41100  or s1,s1,s4
  0x00f4e4b3, -- 41104  or s1,s1,a5
  0x00100537, -- 41108  lui a0,0x100
  0x00a4e533, -- 4110c  or a0,s1,a0
  0xfedfe0ef, -- 41110  jal 400fc <bn_msb>
  0x00040513, -- 41114  mv a0,s0
  0xa64ff0ef, -- 41118  jal 4037c <trim>
  0x00100793, -- 4111c  li a5,1
  0x015797b3, -- 41120  sll a5,a5,s5
  0xf9dff06f, -- 41124  j 410c0 <add+0x80>
  0xb54ff0ef, -- 41128  jal 4047c <add_mag>
  0x00100793, -- 4112c  li a5,1
  0x014797b3, -- 41130  sll a5,a5,s4
  0x01c12083, -- 41134  lw ra,28(sp)
  0xfff7c793, -- 41138  not a5,a5
  0x0127f933, -- 4113c  and s2,a5,s2
  0x3929a623, -- 41140  sw s2,908(s3)
  0x00812a03, -- 41144  lw s4,8(sp)
  0x01012903, -- 41148  lw s2,16(sp)
  0x00c12983, -- 4114c  lw s3,12(sp)
  0x02010113, -- 41150  addi sp,sp,32
  0x00008067, -- 41154  ret
  -- frac_op
  0xfd010113, -- 41158  addi sp,sp,-48
  0x02812423, -- 4115c  sw s0,40(sp)
  0x02912223, -- 41160  sw s1,36(sp)
  0x03212023, -- 41164  sw s2,32(sp)
  0x01312e23, -- 41168  sw s3,28(sp)
  0x01412c23, -- 4116c  sw s4,24(sp)
  0x01512a23, -- 41170  sw s5,20(sp)
  0x01712623, -- 41174  sw s7,12(sp)
  0x02112623, -- 41178  sw ra,44(sp)
  0x01612823, -- 4117c  sw s6,16(sp)
  0x02a00313, -- 41180  li t1,42
  0x00058a13, -- 41184  mv s4,a1
  0x00060993, -- 41188  mv s3,a2
  0x00068493, -- 4118c  mv s1,a3
  0x00070b93, -- 41190  mv s7,a4
  0x00078413, -- 41194  mv s0,a5
  0x00080a93, -- 41198  mv s5,a6
  0x00088913, -- 4119c  mv s2,a7
  0x0a650263, -- 411a0  beq a0,t1,41244 <frac_op+0xec>
  0x06400793, -- 411a4  li a5,100
  0x00050b13, -- 411a8  mv s6,a0
  0x06f50263, -- 411ac  beq a0,a5,41210 <frac_op+0xb8>
  0x0e089663, -- 411b0  bnez a7,4129c <frac_op+0x144>
  0x22071263, -- 411b4  bnez a4,413d8 <frac_op+0x280>
  0x02d00793, -- 411b8  li a5,45
  0x12fb0463, -- 411bc  beq s6,a5,412e4 <frac_op+0x18c>
  0x00040593, -- 411c0  mv a1,s0
  0x00098513, -- 411c4  mv a0,s3
  0xe79ff0ef, -- 411c8  jal 41040 <add>
  0x00050413, -- 411cc  mv s0,a0
  0x21800793, -- 411d0  li a5,536
  0x20fa45b3, -- 411d4  sh2add a1,s4,a5
  0x0285a023, -- 411d8  sw s0,32(a1)
  0x02812403, -- 411dc  lw s0,40(sp)
  0x02c12083, -- 411e0  lw ra,44(sp)
  0x02412483, -- 411e4  lw s1,36(sp)
  0x02012903, -- 411e8  lw s2,32(sp)
  0x01c12983, -- 411ec  lw s3,28(sp)
  0x01012b03, -- 411f0  lw s6,16(sp)
  0x00c12b83, -- 411f4  lw s7,12(sp)
  0x0755a023, -- 411f8  sw s5,96(a1)
  0x000a0513, -- 411fc  mv a0,s4
  0x01412a83, -- 41200  lw s5,20(sp)
  0x01812a03, -- 41204  lw s4,24(sp)
  0x03010113, -- 41208  addi sp,sp,48
  0xb79ff06f, -- 4120c  j 40d84 <reduce>
  0x01045793, -- 41210  srli a5,s0,0x10
  0x00100713, -- 41214  li a4,1
  0x0ee78a63, -- 41218  beq a5,a4,4130c <frac_op+0x1b4>
  0x10091a63, -- 4121c  bnez s2,41330 <frac_op+0x1d8>
  0x140b9a63, -- 41220  bnez s7,41374 <frac_op+0x21c>
  0x10047793, -- 41224  andi a5,s0,256
  0x0c078863, -- 41228  beqz a5,412f8 <frac_op+0x1a0>
  0x0109d793, -- 4122c  srli a5,s3,0x10
  0x00100713, -- 41230  li a4,1
  0xeff47a93, -- 41234  andi s5,s0,-257
  0x24e78463, -- 41238  beq a5,a4,41480 <frac_op+0x328>
  0x1009c413, -- 4123c  xori s0,s3,256
  0xf91ff06f, -- 41240  j 411d0 <frac_op+0x78>
  0x00078593, -- 41244  mv a1,a5
  0x00060513, -- 41248  mv a0,a2
  0x01812423, -- 4124c  sw s8,8(sp)
  0xaf4ff0ef, -- 41250  jal 40544 <mul>
  0x00001c37, -- 41254  lui s8,0x1
  0x38cc2783, -- 41258  lw a5,908(s8) # 138c <used>
  0x00100b13, -- 4125c  li s6,1
  0x00747413, -- 41260  andi s0,s0,7
  0x008b1433, -- 41264  sll s0,s6,s0
  0x0079f993, -- 41268  andi s3,s3,7
  0xfff44413, -- 4126c  not s0,s0
  0x013b19b3, -- 41270  sll s3,s6,s3
  0x00f47633, -- 41274  and a2,s0,a5
  0xfff9c993, -- 41278  not s3,s3
  0x01367633, -- 4127c  and a2,a2,s3
  0x38cc2623, -- 41280  sw a2,908(s8)
  0x00050413, -- 41284  mv s0,a0
  0x060b8e63, -- 41288  beqz s7,41304 <frac_op+0x1ac>
  0x20091a63, -- 4128c  bnez s2,414a0 <frac_op+0x348>
  0x00812c03, -- 41290  lw s8,8(sp)
  0x00048a93, -- 41294  mv s5,s1
  0xf39ff06f, -- 41298  j 411d0 <frac_op+0x78>
  0x00080593, -- 4129c  mv a1,a6
  0x00060513, -- 412a0  mv a0,a2
  0x01812423, -- 412a4  sw s8,8(sp)
  0x00001937, -- 412a8  lui s2,0x1
  0xa98ff0ef, -- 412ac  jal 40544 <mul>
  0x38c92703, -- 412b0  lw a4,908(s2) # 138c <used>
  0x0079f793, -- 412b4  andi a5,s3,7
  0x00100993, -- 412b8  li s3,1
  0x00f997b3, -- 412bc  sll a5,s3,a5
  0xfff7c793, -- 412c0  not a5,a5
  0x00e7f7b3, -- 412c4  and a5,a5,a4
  0x38f92623, -- 412c8  sw a5,908(s2)
  0x00050c13, -- 412cc  mv s8,a0
  0x140b9063, -- 412d0  bnez s7,41410 <frac_op+0x2b8>
  0x02d00793, -- 412d4  li a5,45
  0x00812c03, -- 412d8  lw s8,8(sp)
  0x00050993, -- 412dc  mv s3,a0
  0xeefb10e3, -- 412e0  bne s6,a5,411c0 <frac_op+0x68>
  0x01045793, -- 412e4  srli a5,s0,0x10
  0x00100713, -- 412e8  li a4,1
  0x0ce78663, -- 412ec  beq a5,a4,413b8 <frac_op+0x260>
  0x10044413, -- 412f0  xori s0,s0,256
  0xecdff06f, -- 412f4  j 411c0 <frac_op+0x68>
  0x00040a93, -- 412f8  mv s5,s0
  0x00098413, -- 412fc  mv s0,s3
  0xed1ff06f, -- 41300  j 411d0 <frac_op+0x78>
  0x00812c03, -- 41304  lw s8,8(sp)
  0xec9ff06f, -- 41308  j 411d0 <frac_op+0x78>
  0x00747693, -- 4130c  andi a3,s0,7
  0x00969693, -- 41310  slli a3,a3,0x9
  0x38800713, -- 41314  li a4,904
  0x00d70733, -- 41318  add a4,a4,a3
  0x00072703, -- 4131c  lw a4,0(a4)
  0xee071ee3, -- 41320  bnez a4,4121c <frac_op+0xc4>
  0x00001737, -- 41324  lui a4,0x1
  0x38f72423, -- 41328  sw a5,904(a4) # 1388 <err>
  0xee090ae3, -- 4132c  beqz s2,41220 <frac_op+0xc8>
  0x00098513, -- 41330  mv a0,s3
  0x000a8593, -- 41334  mv a1,s5
  0xa0cff0ef, -- 41338  jal 40544 <mul>
  0x000016b7, -- 4133c  lui a3,0x1
  0x38c6a603, -- 41340  lw a2,908(a3) # 138c <used>
  0x00100713, -- 41344  li a4,1
  0x007af793, -- 41348  andi a5,s5,7
  0x0079f993, -- 4134c  andi s3,s3,7
  0x00f717b3, -- 41350  sll a5,a4,a5
  0xfff7c793, -- 41354  not a5,a5
  0x01371733, -- 41358  sll a4,a4,s3
  0x00c7f7b3, -- 4135c  and a5,a5,a2
  0xfff74713, -- 41360  not a4,a4
  0x00e7f7b3, -- 41364  and a5,a5,a4
  0x38f6a623, -- 41368  sw a5,908(a3)
  0x00050993, -- 4136c  mv s3,a0
  0xea0b8ae3, -- 41370  beqz s7,41224 <frac_op+0xcc>
  0x00040593, -- 41374  mv a1,s0
  0x00048513, -- 41378  mv a0,s1
  0x9c8ff0ef, -- 4137c  jal 40544 <mul>
  0x000016b7, -- 41380  lui a3,0x1
  0x38c6a603, -- 41384  lw a2,908(a3) # 138c <used>
  0x00100713, -- 41388  li a4,1
  0x0074f793, -- 4138c  andi a5,s1,7
  0x00747413, -- 41390  andi s0,s0,7
  0x00f717b3, -- 41394  sll a5,a4,a5
  0xfff7c793, -- 41398  not a5,a5
  0x00871733, -- 4139c  sll a4,a4,s0
  0x00c7f7b3, -- 413a0  and a5,a5,a2
  0xfff74713, -- 413a4  not a4,a4
  0x00e7f7b3, -- 413a8  and a5,a5,a4
  0x38f6a623, -- 413ac  sw a5,908(a3)
  0x00050413, -- 413b0  mv s0,a0
  0xe71ff06f, -- 413b4  j 41224 <frac_op+0xcc>
  0x00747713, -- 413b8  andi a4,s0,7
  0x00971713, -- 413bc  slli a4,a4,0x9
  0x38800793, -- 413c0  li a5,904
  0x00e787b3, -- 413c4  add a5,a5,a4
  0x0007a783, -- 413c8  lw a5,0(a5)
  0xde078ae3, -- 413cc  beqz a5,411c0 <frac_op+0x68>
  0x10044413, -- 413d0  xori s0,s0,256
  0xdedff06f, -- 413d4  j 411c0 <frac_op+0x68>
  0x00068593, -- 413d8  mv a1,a3
  0x00040513, -- 413dc  mv a0,s0
  0x964ff0ef, -- 413e0  jal 40544 <mul>
  0x00001737, -- 413e4  lui a4,0x1
  0x38c72683, -- 413e8  lw a3,908(a4) # 138c <used>
  0x00747413, -- 413ec  andi s0,s0,7
  0x00100793, -- 413f0  li a5,1
  0x008797b3, -- 413f4  sll a5,a5,s0
  0xfff7c793, -- 413f8  not a5,a5
  0x00d7f7b3, -- 413fc  and a5,a5,a3
  0x38f72623, -- 41400  sw a5,908(a4)
  0x00050413, -- 41404  mv s0,a0
  0x00048a93, -- 41408  mv s5,s1
  0xdadff06f, -- 4140c  j 411b8 <frac_op+0x60>
  0x00048593, -- 41410  mv a1,s1
  0x00040513, -- 41414  mv a0,s0
  0x92cff0ef, -- 41418  jal 40544 <mul>
  0x38c92683, -- 4141c  lw a3,908(s2)
  0x00747793, -- 41420  andi a5,s0,7
  0x00f997b3, -- 41424  sll a5,s3,a5
  0xfff7c793, -- 41428  not a5,a5
  0x00050713, -- 4142c  mv a4,a0
  0x00d7f7b3, -- 41430  and a5,a5,a3
  0x000a8593, -- 41434  mv a1,s5
  0x00048513, -- 41438  mv a0,s1
  0x00070413, -- 4143c  mv s0,a4
  0x38f92623, -- 41440  sw a5,908(s2)
  0x900ff0ef, -- 41444  jal 40544 <mul>
  0x38c92703, -- 41448  lw a4,908(s2)
  0x0074f793, -- 4144c  andi a5,s1,7
  0x007af813, -- 41450  andi a6,s5,7
  0x00f997b3, -- 41454  sll a5,s3,a5
  0xfff7c793, -- 41458  not a5,a5
  0x010999b3, -- 4145c  sll s3,s3,a6
  0xfff9c993, -- 41460  not s3,s3
  0x00e7f7b3, -- 41464  and a5,a5,a4
  0x0137f7b3, -- 41468  and a5,a5,s3
  0x38f92623, -- 4146c  sw a5,908(s2)
  0x000c0993, -- 41470  mv s3,s8
  0x00050a93, -- 41474  mv s5,a0
  0x00812c03, -- 41478  lw s8,8(sp)
  0xd3dff06f, -- 4147c  j 411b8 <frac_op+0x60>
  0x0079f713, -- 41480  andi a4,s3,7
  0x00971713, -- 41484  slli a4,a4,0x9
  0x38800793, -- 41488  li a5,904
  0x00e787b3, -- 4148c  add a5,a5,a4
  0x0007a783, -- 41490  lw a5,0(a5)
  0x00098413, -- 41494  mv s0,s3
  0xd2078ce3, -- 41498  beqz a5,411d0 <frac_op+0x78>
  0xda1ff06f, -- 4149c  j 4123c <frac_op+0xe4>
  0x000a8593, -- 414a0  mv a1,s5
  0x00048513, -- 414a4  mv a0,s1
  0x89cff0ef, -- 414a8  jal 40544 <mul>
  0x38cc2703, -- 414ac  lw a4,908(s8)
  0x0074f793, -- 414b0  andi a5,s1,7
  0x007af813, -- 414b4  andi a6,s5,7
  0x00fb17b3, -- 414b8  sll a5,s6,a5
  0xfff7c793, -- 414bc  not a5,a5
  0x010b1b33, -- 414c0  sll s6,s6,a6
  0x00e7f7b3, -- 414c4  and a5,a5,a4
  0xfffb4b13, -- 414c8  not s6,s6
  0x0167f7b3, -- 414cc  and a5,a5,s6
  0x38fc2623, -- 414d0  sw a5,908(s8)
  0x00050a93, -- 414d4  mv s5,a0
  0x00812c03, -- 414d8  lw s8,8(sp)
  0xcf5ff06f, -- 414dc  j 411d0 <frac_op+0x78>
  -- divide
  0xfc010113, -- 414e0  addi sp,sp,-64
  0x02812c23, -- 414e4  sw s0,56(sp)
  0x02912a23, -- 414e8  sw s1,52(sp)
  0x03212823, -- 414ec  sw s2,48(sp)
  0x03312623, -- 414f0  sw s3,44(sp)
  0x03412423, -- 414f4  sw s4,40(sp)
  0x03512223, -- 414f8  sw s5,36(sp)
  0x03612023, -- 414fc  sw s6,32(sp)
  0x0085d993, -- 41500  srli s3,a1,0x8
  0x00855493, -- 41504  srli s1,a0,0x8
  0x02112e23, -- 41508  sw ra,60(sp)
  0x00058b13, -- 4150c  mv s6,a1
  0x00060a13, -- 41510  mv s4,a2
  0x990ff0ef, -- 41514  jal 406a4 <divmod>
  0x0019f913, -- 41518  andi s2,s3,1
  0x0014f793, -- 4151c  andi a5,s1,1
  0x00058413, -- 41520  mv s0,a1
  0x00050a93, -- 41524  mv s5,a0
  0x15278663, -- 41528  beq a5,s2,41674 <divide+0x194>
  0x01712e23, -- 4152c  sw s7,28(sp)
  0x0105d793, -- 41530  srli a5,a1,0x10
  0x00100713, -- 41534  li a4,1
  0x0075fb93, -- 41538  andi s7,a1,7
  0x12e78063, -- 4153c  beq a5,a4,4165c <divide+0x17c>
  0x000105b7, -- 41540  lui a1,0x10
  0x00758593, -- 41544  addi a1,a1,7 # 10007 <__heap_end+0x9007>
  0x000a8513, -- 41548  mv a0,s5
  0xf31fe0ef, -- 4154c  jal 4047c <add_mag>
  0x010b5793, -- 41550  srli a5,s6,0x10
  0x00341413, -- 41554  slli s0,s0,0x3
  0x00779793, -- 41558  slli a5,a5,0x7
  0x03847413, -- 4155c  andi s0,s0,56
  0x00f46433, -- 41560  or s0,s0,a5
  0x007b7793, -- 41564  andi a5,s6,7
  0x00f46433, -- 41568  or s0,s0,a5
  0x00050a93, -- 4156c  mv s5,a0
  0x00100537, -- 41570  lui a0,0x100
  0x00a46533, -- 41574  or a0,s0,a0
  0xb85fe0ef, -- 41578  jal 400fc <bn_msb>
  0xeffb7b13, -- 4157c  andi s6,s6,-257
  0x000b0513, -- 41580  mv a0,s6
  0xdf9fe0ef, -- 41584  jal 4037c <trim>
  0x00001637, -- 41588  lui a2,0x1
  0x38c62703, -- 4158c  lw a4,908(a2) # 138c <used>
  0x00100793, -- 41590  li a5,1
  0x017797b3, -- 41594  sll a5,a5,s7
  0x01c12b83, -- 41598  lw s7,28(sp)
  0xfff7c793, -- 4159c  not a5,a5
  0x00050413, -- 415a0  mv s0,a0
  0x00e7f7b3, -- 415a4  and a5,a5,a4
  0x040a0e63, -- 415a8  beqz s4,41604 <divide+0x124>
  0x007af693, -- 415ac  andi a3,s5,7
  0x00100713, -- 415b0  li a4,1
  0x00d71733, -- 415b4  sll a4,a4,a3
  0xfff74713, -- 415b8  not a4,a4
  0x00f777b3, -- 415bc  and a5,a4,a5
  0xeff47693, -- 415c0  andi a3,s0,-257
  0x00891513, -- 415c4  slli a0,s2,0x8
  0x38f62623, -- 415c8  sw a5,908(a2)
  0x0106d713, -- 415cc  srli a4,a3,0x10
  0x00100793, -- 415d0  li a5,1
  0x00d56533, -- 415d4  or a0,a0,a3
  0x06f70263, -- 415d8  beq a4,a5,4163c <divide+0x15c>
  0x03c12083, -- 415dc  lw ra,60(sp)
  0x03812403, -- 415e0  lw s0,56(sp)
  0x03412483, -- 415e4  lw s1,52(sp)
  0x03012903, -- 415e8  lw s2,48(sp)
  0x02c12983, -- 415ec  lw s3,44(sp)
  0x02812a03, -- 415f0  lw s4,40(sp)
  0x02412a83, -- 415f4  lw s5,36(sp)
  0x02012b03, -- 415f8  lw s6,32(sp)
  0x04010113, -- 415fc  addi sp,sp,64
  0x00008067, -- 41600  ret
  0x00747413, -- 41604  andi s0,s0,7
  0x00100693, -- 41608  li a3,1
  0x008696b3, -- 4160c  sll a3,a3,s0
  0xfff6c693, -- 41610  not a3,a3
  0x0134c733, -- 41614  xor a4,s1,s3
  0x00f6f7b3, -- 41618  and a5,a3,a5
  0x00871713, -- 4161c  slli a4,a4,0x8
  0xeffaf693, -- 41620  andi a3,s5,-257
  0x10077513, -- 41624  andi a0,a4,256
  0x38f62623, -- 41628  sw a5,908(a2)
  0x0106d713, -- 4162c  srli a4,a3,0x10
  0x00100793, -- 41630  li a5,1
  0x00d56533, -- 41634  or a0,a0,a3
  0xfaf712e3, -- 41638  bne a4,a5,415dc <divide+0xfc>
  0x00757713, -- 4163c  andi a4,a0,7
  0x00971713, -- 41640  slli a4,a4,0x9
  0x38800793, -- 41644  li a5,904
  0x00e787b3, -- 41648  add a5,a5,a4
  0x0007a783, -- 4164c  lw a5,0(a5)
  0xf80796e3, -- 41650  bnez a5,415dc <divide+0xfc>
  0xeff57513, -- 41654  andi a0,a0,-257
  0xf85ff06f, -- 41658  j 415dc <divide+0xfc>
  0x009b9713, -- 4165c  slli a4,s7,0x9
  0x38800793, -- 41660  li a5,904
  0x00e787b3, -- 41664  add a5,a5,a4
  0x0007a783, -- 41668  lw a5,0(a5)
  0xec079ae3, -- 4166c  bnez a5,41540 <divide+0x60>
  0x01c12b83, -- 41670  lw s7,28(sp)
  0x00001637, -- 41674  lui a2,0x1
  0x38c62703, -- 41678  lw a4,908(a2) # 138c <used>
  0x007b7593, -- 4167c  andi a1,s6,7
  0x00100793, -- 41680  li a5,1
  0x00b797b3, -- 41684  sll a5,a5,a1
  0xfff7c793, -- 41688  not a5,a5
  0x00e7f7b3, -- 4168c  and a5,a5,a4
  0xf19ff06f, -- 41690  j 415a8 <divide+0xc8>
  -- apply.part.0
  0xfd010113, -- 41694  addi sp,sp,-48
  0x02812423, -- 41698  sw s0,40(sp)
  0x21800413, -- 4169c  li s0,536
  0x01712623, -- 416a0  sw s7,12(sp)
  0xfff58b93, -- 416a4  addi s7,a1,-1
  0xffe58593, -- 416a8  addi a1,a1,-2
  0x2085c6b3, -- 416ac  sh2add a3,a1,s0
  0x02912223, -- 416b0  sw s1,36(sp)
  0x03212023, -- 416b4  sw s2,32(sp)
  0x01312e23, -- 416b8  sw s3,28(sp)
  0x01412c23, -- 416bc  sw s4,24(sp)
  0x01512a23, -- 416c0  sw s5,20(sp)
  0x01612823, -- 416c4  sw s6,16(sp)
  0x02112623, -- 416c8  sw ra,44(sp)
  0x06400613, -- 416cc  li a2,100
  0x208bc7b3, -- 416d0  sh2add a5,s7,s0
  0x0e06aa03, -- 416d4  lw s4,224(a3)
  0x0a06a703, -- 416d8  lw a4,160(a3)
  0x0206a983, -- 416dc  lw s3,32(a3)
  0x0e07ab03, -- 416e0  lw s6,224(a5)
  0x0a07a883, -- 416e4  lw a7,160(a5)
  0x0207aa83, -- 416e8  lw s5,32(a5)
  0x00050493, -- 416ec  mv s1,a0
  0x002b9693, -- 416f0  slli a3,s7,0x2
  0x00259913, -- 416f4  slli s2,a1,0x2
  0x06c50863, -- 416f8  beq a0,a2,41768 <apply.part.0+0xd4>
  0x00e8e7b3, -- 416fc  or a5,a7,a4
  0x08078263, -- 41700  beqz a5,41784 <apply.part.0+0xf0>
  0xfd650793, -- 41704  addi a5,a0,-42 # fffd6 <__libc_fini_array+0xbd592>
  0x00100613, -- 41708  li a2,1
  0x04f67e63, -- 4170c  bgeu a2,a5,41768 <apply.part.0+0xd4>
  0x02d00793, -- 41710  li a5,45
  0x04f50a63, -- 41714  beq a0,a5,41768 <apply.part.0+0xd4>
  0x000017b7, -- 41718  lui a5,0x1
  0x38c7a423, -- 4171c  sw a2,904(a5) # 1388 <err>
  0x000a0b13, -- 41720  mv s6,s4
  0x012407b3, -- 41724  add a5,s0,s2
  0x0a07a023, -- 41728  sw zero,160(a5)
  0x0337a023, -- 4172c  sw s3,32(a5)
  0x01240933, -- 41730  add s2,s0,s2
  0x02c12083, -- 41734  lw ra,44(sp)
  0x02812403, -- 41738  lw s0,40(sp)
  0x0f692023, -- 4173c  sw s6,224(s2)
  0x02412483, -- 41740  lw s1,36(sp)
  0x02012903, -- 41744  lw s2,32(sp)
  0x01c12983, -- 41748  lw s3,28(sp)
  0x01812a03, -- 4174c  lw s4,24(sp)
  0x01412a83, -- 41750  lw s5,20(sp)
  0x01012b03, -- 41754  lw s6,16(sp)
  0x000b8513, -- 41758  mv a0,s7
  0x00c12b83, -- 4175c  lw s7,12(sp)
  0x03010113, -- 41760  addi sp,sp,48
  0x00008067, -- 41764  ret
  0x014b6b33, -- 41768  or s6,s6,s4
  0x000017b7, -- 4176c  lui a5,0x1
  0x040b0863, -- 41770  beqz s6,417c0 <apply.part.0+0x12c>
  0x00100713, -- 41774  li a4,1
  0x38e7a423, -- 41778  sw a4,904(a5) # 1388 <err>
  0x000a0b13, -- 4177c  mv s6,s4
  0xfa5ff06f, -- 41780  j 41724 <apply.part.0+0x90>
  0x00001737, -- 41784  lui a4,0x1
  0x38872783, -- 41788  lw a5,904(a4) # 1388 <err>
  0xf8079ae3, -- 4178c  bnez a5,41720 <apply.part.0+0x8c>
  0x02b00793, -- 41790  li a5,43
  0x04f50c63, -- 41794  beq a0,a5,417ec <apply.part.0+0x158>
  0x02d00793, -- 41798  li a5,45
  0x08f50463, -- 4179c  beq a0,a5,41824 <apply.part.0+0x190>
  0x02a00793, -- 417a0  li a5,42
  0x10f50e63, -- 417a4  beq a0,a5,418c0 <apply.part.0+0x22c>
  0x014b6b33, -- 417a8  or s6,s6,s4
  0x0a0b0663, -- 417ac  beqz s6,41858 <apply.part.0+0x1c4>
  0x00100793, -- 417b0  li a5,1
  0x38f72423, -- 417b4  sw a5,904(a4)
  0x000a0b13, -- 417b8  mv s6,s4
  0xf69ff06f, -- 417bc  j 41724 <apply.part.0+0x90>
  0x3887a783, -- 417c0  lw a5,904(a5)
  0xf60790e3, -- 417c4  bnez a5,41724 <apply.part.0+0x90>
  0x00d406b3, -- 417c8  add a3,s0,a3
  0x012407b3, -- 417cc  add a5,s0,s2
  0x0606a803, -- 417d0  lw a6,96(a3)
  0x0607a683, -- 417d4  lw a3,96(a5)
  0x00098613, -- 417d8  mv a2,s3
  0x000a8793, -- 417dc  mv a5,s5
  0x00048513, -- 417e0  mv a0,s1
  0x975ff0ef, -- 417e4  jal 41158 <frac_op>
  0xf49ff06f, -- 417e8  j 41730 <apply.part.0+0x9c>
  0x056a4c63, -- 417ec  blt s4,s6,41844 <apply.part.0+0x1b0>
  0x0b4b5a63, -- 417f0  bge s6,s4,418a4 <apply.part.0+0x210>
  0x416a05b3, -- 417f4  sub a1,s4,s6
  0x000a8513, -- 417f8  mv a0,s5
  0xf50ff0ef, -- 417fc  jal 40f4c <shift>
  0x00050a93, -- 41800  mv s5,a0
  0x000a0b13, -- 41804  mv s6,s4
  0x02d00793, -- 41808  li a5,45
  0x02f48263, -- 4180c  beq s1,a5,41830 <apply.part.0+0x19c>
  0x00098513, -- 41810  mv a0,s3
  0x000a8593, -- 41814  mv a1,s5
  0x829ff0ef, -- 41818  jal 41040 <add>
  0x00050993, -- 4181c  mv s3,a0
  0xf05ff06f, -- 41820  j 41724 <apply.part.0+0x90>
  0x036a4063, -- 41824  blt s4,s6,41844 <apply.part.0+0x1b0>
  0xfd4b46e3, -- 41828  blt s6,s4,417f4 <apply.part.0+0x160>
  0x000a0b13, -- 4182c  mv s6,s4
  0x010ad793, -- 41830  srli a5,s5,0x10
  0x00100713, -- 41834  li a4,1
  0x04e78663, -- 41838  beq a5,a4,41884 <apply.part.0+0x1f0>
  0x100aca93, -- 4183c  xori s5,s5,256
  0xfd1ff06f, -- 41840  j 41810 <apply.part.0+0x17c>
  0x00098513, -- 41844  mv a0,s3
  0x414b05b3, -- 41848  sub a1,s6,s4
  0xf00ff0ef, -- 4184c  jal 40f4c <shift>
  0x00050993, -- 41850  mv s3,a0
  0xfb5ff06f, -- 41854  j 41808 <apply.part.0+0x174>
  0x05e00793, -- 41858  li a5,94
  0x0af50463, -- 4185c  beq a0,a5,41904 <apply.part.0+0x270>
  0x06700793, -- 41860  li a5,103
  0x04f50463, -- 41864  beq a0,a5,418ac <apply.part.0+0x218>
  0xfdb50613, -- 41868  addi a2,a0,-37
  0x00163613, -- 4186c  seqz a2,a2
  0x00098513, -- 41870  mv a0,s3
  0x000a8593, -- 41874  mv a1,s5
  0xc69ff0ef, -- 41878  jal 414e0 <divide>
  0x00050993, -- 4187c  mv s3,a0
  0xea5ff06f, -- 41880  j 41724 <apply.part.0+0x90>
  0x007af713, -- 41884  andi a4,s5,7
  0x00971713, -- 41888  slli a4,a4,0x9
  0x38800793, -- 4188c  li a5,904
  0x00e787b3, -- 41890  add a5,a5,a4
  0x0007a783, -- 41894  lw a5,0(a5)
  0xf6078ce3, -- 41898  beqz a5,41810 <apply.part.0+0x17c>
  0x100aca93, -- 4189c  xori s5,s5,256
  0xf71ff06f, -- 418a0  j 41810 <apply.part.0+0x17c>
  0x000a0b13, -- 418a4  mv s6,s4
  0xf69ff06f, -- 418a8  j 41810 <apply.part.0+0x17c>
  0x00098513, -- 418ac  mv a0,s3
  0x000a8593, -- 418b0  mv a1,s5
  0x928ff0ef, -- 418b4  jal 409dc <gcd>
  0x00050993, -- 418b8  mv s3,a0
  0xe69ff06f, -- 418bc  j 41724 <apply.part.0+0x90>
  0x000a8593, -- 418c0  mv a1,s5
  0x00098513, -- 418c4  mv a0,s3
  0xc7dfe0ef, -- 418c8  jal 40544 <mul>
  0x000016b7, -- 418cc  lui a3,0x1
  0x0079f993, -- 418d0  andi s3,s3,7
  0x00100713, -- 418d4  li a4,1
  0x007afa93, -- 418d8  andi s5,s5,7
  0x013717b3, -- 418dc  sll a5,a4,s3
  0x38c6a603, -- 418e0  lw a2,908(a3) # 138c <used>
  0x01571733, -- 418e4  sll a4,a4,s5
  0x00e7e7b3, -- 418e8  or a5,a5,a4
  0xfff7c793, -- 418ec  not a5,a5
  0x00c7f7b3, -- 418f0  and a5,a5,a2
  0x38f6a623, -- 418f4  sw a5,908(a3)
  0x014b0b33, -- 418f8  add s6,s6,s4
  0x00050993, -- 418fc  mv s3,a0
  0xe25ff06f, -- 41900  j 41724 <apply.part.0+0x90>
  0x00098513, -- 41904  mv a0,s3
  0x000a8593, -- 41908  mv a1,s5
  0x9ccff0ef, -- 4190c  jal 40ad8 <power>
  0x00050993, -- 41910  mv s3,a0
  0xe11ff06f, -- 41914  j 41724 <apply.part.0+0x90>
  -- apply
  0x06e00713, -- 41918  li a4,110
  0x00058793, -- 4191c  mv a5,a1
  0x00e50863, -- 41920  beq a0,a4,41930 <apply+0x18>
  0x00100713, -- 41924  li a4,1
  0x02b75e63, -- 41928  bge a4,a1,41964 <apply+0x4c>
  0xd69ff06f, -- 4192c  j 41694 <apply.part.0>
  0xfff58693, -- 41930  addi a3,a1,-1
  0x21800713, -- 41934  li a4,536
  0x20e6c633, -- 41938  sh2add a2,a3,a4
  0x02062603, -- 4193c  lw a2,32(a2)
  0x00100593, -- 41940  li a1,1
  0x00269693, -- 41944  slli a3,a3,0x2
  0x01065513, -- 41948  srli a0,a2,0x10
  0x02b50463, -- 4194c  beq a0,a1,41974 <apply+0x5c>
  0x10064613, -- 41950  xori a2,a2,256
  0x00d70733, -- 41954  add a4,a4,a3
  0x02c72023, -- 41958  sw a2,32(a4)
  0x00078513, -- 4195c  mv a0,a5
  0x00008067, -- 41960  ret
  0x000016b7, -- 41964  lui a3,0x1
  0x38e6a423, -- 41968  sw a4,904(a3) # 1388 <err>
  0x00078513, -- 4196c  mv a0,a5
  0x00008067, -- 41970  ret
  0x00767513, -- 41974  andi a0,a2,7
  0x00951513, -- 41978  slli a0,a0,0x9
  0x38800593, -- 4197c  li a1,904
  0x00a585b3, -- 41980  add a1,a1,a0
  0x0005a583, -- 41984  lw a1,0(a1)
  0xfc0586e3, -- 41988  beqz a1,41954 <apply+0x3c>
  0xfc5ff06f, -- 4198c  j 41950 <apply+0x38>
  -- main
  0xf8010113, -- 41990  addi sp,sp,-128
  0x07512223, -- 41994  sw s5,100(sp)
  0x10000a93, -- 41998  li s5,256
  0x000207b7, -- 4199c  lui a5,0x20
  0x00878793, -- 419a0  addi a5,a5,8 # 20008 <__heap_end+0x19008>
  0x02f12a23, -- 419a4  sw a5,52(sp)
  0x000207b7, -- 419a8  lui a5,0x20
  0x00078793, -- 419ac  mv a5,a5
  0x02f12423, -- 419b0  sw a5,40(sp)
  0x21800793, -- 419b4  li a5,536
  0x00f12e23, -- 419b8  sw a5,28(sp)
  0x38800793, -- 419bc  li a5,904
  0x02f12223, -- 419c0  sw a5,36(sp)
  0x33800793, -- 419c4  li a5,824
  0x02f12c23, -- 419c8  sw a5,56(sp)
  0x000207b7, -- 419cc  lui a5,0x20
  0x04478793, -- 419d0  addi a5,a5,68 # 20044 <__heap_end+0x19044>
  0x00002eb7, -- 419d4  lui t4,0x2
  0x02f12623, -- 419d8  sw a5,44(sp)
  0x000207b7, -- 419dc  lui a5,0x20
  0x07212823, -- 419e0  sw s2,112(sp)
  0x02478793, -- 419e4  addi a5,a5,36 # 20024 <__heap_end+0x19024>
  0xfc0e8e93, -- 419e8  addi t4,t4,-64 # 1fc0 <__heap_start+0xc30>
  0x06812c23, -- 419ec  sw s0,120(sp)
  0x06912a23, -- 419f0  sw s1,116(sp)
  0x05812c23, -- 419f4  sw s8,88(sp)
  0x05a12823, -- 419f8  sw s10,80(sp)
  0x05b12623, -- 419fc  sw s11,76(sp)
  0x06112e23, -- 41a00  sw ra,124(sp)
  0x07312623, -- 41a04  sw s3,108(sp)
  0x07412423, -- 41a08  sw s4,104(sp)
  0x07612023, -- 41a0c  sw s6,96(sp)
  0x05712e23, -- 41a10  sw s7,92(sp)
  0x05912a23, -- 41a14  sw s9,84(sp)
  0x00001d37, -- 41a18  lui s10,0x1
  0x37800913, -- 41a1c  li s2,888
  0x02f12e23, -- 41a20  sw a5,60(sp)
  0x00100413, -- 41a24  li s0,1
  0x03c00c13, -- 41a28  li s8,60
  0x00a00d93, -- 41a2c  li s11,10
  0x000e8493, -- 41a30  mv s1,t4
  0x00000513, -- 41a34  li a0,0
  0x00000593, -- 41a38  li a1,0
  0x00000613, -- 41a3c  li a2,0
  0x05d00893, -- 41a40  li a7,93
  0x00000073, -- 41a44  ecall
  0x000085b7, -- 41a48  lui a1,0x8
  0x02058593, -- 41a4c  addi a1,a1,32 # 8020 <__heap_end+0x1020>
  0x00000813, -- 41a50  li a6,0
  0x00100893, -- 41a54  li a7,1
  0x0fe00513, -- 41a58  li a0,254
  0x05100313, -- 41a5c  li t1,81
  0xff05c703, -- 41a60  lbu a4,-16(a1)
  0x0ff77793, -- 41a64  zext.b a5,a4
  0x04070263, -- 41a68  beqz a4,41aac <main+0x11c>
  0xff158713, -- 41a6c  addi a4,a1,-15
  0x0ec45a63, -- 41a70  bge s0,a2,41b64 <main+0x1d4>
  0x11878063, -- 41a74  beq a5,s8,41b74 <main+0x1e4>
  0x01b78a63, -- 41a78  beq a5,s11,41a8c <main+0xfc>
  0x01054863, -- 41a7c  blt a0,a6,41a8c <main+0xfc>
  0x010a86b3, -- 41a80  add a3,s5,a6
  0x00f68023, -- 41a84  sb a5,0(a3)
  0x00180813, -- 41a88  addi a6,a6,1
  0x00e58a63, -- 41a8c  beq a1,a4,41aa0 <main+0x110>
  0x00074683, -- 41a90  lbu a3,0(a4)
  0x00170713, -- 41a94  addi a4,a4,1
  0x0ff6f793, -- 41a98  zext.b a5,a3
  0xfc069ae3, -- 41a9c  bnez a3,41a70 <main+0xe0>
  0x00188893, -- 41aa0  addi a7,a7,1
  0x01058593, -- 41aa4  addi a1,a1,16
  0xfa689ce3, -- 41aa8  bne a7,t1,41a60 <main+0xd0>
  0x010a87b3, -- 41aac  add a5,s5,a6
  0x00078023, -- 41ab0  sb zero,0(a5)
  0x3cc454e3, -- 41ab4  bge s0,a2,4267c <main+0xcec>
  0x05100793, -- 41ab8  li a5,81
  0x3af88ce3, -- 41abc  beq a7,a5,42674 <main+0xce4>
  0x00a00513, -- 41ac0  li a0,10
  0x00000593, -- 41ac4  li a1,0
  0x00000613, -- 41ac8  li a2,0
  0x00100893, -- 41acc  li a7,1
  0x00000073, -- 41ad0  ecall
  0x10000513, -- 41ad4  li a0,256
  0x00000073, -- 41ad8  ecall
  0x00a00513, -- 41adc  li a0,10
  0x00000073, -- 41ae0  ecall
  0x08085e63, -- 41ae4  bgez a6,41b80 <main+0x1f0>
  0xffe00713, -- 41ae8  li a4,-2
  0x02812783, -- 41aec  lw a5,40(sp)
  0x06e80663, -- 41af0  beq a6,a4,41b5c <main+0x1cc>
  0x06500513, -- 41af4  li a0,101
  0x00000593, -- 41af8  li a1,0
  0x00000613, -- 41afc  li a2,0
  0x00100893, -- 41b00  li a7,1
  0x00000073, -- 41b04  ecall
  0x0017c503, -- 41b08  lbu a0,1(a5)
  0x00178793, -- 41b0c  addi a5,a5,1
  0xfe0514e3, -- 41b10  bnez a0,41af8 <main+0x168>
  0x10100513, -- 41b14  li a0,257
  0x00000593, -- 41b18  li a1,0
  0x00000613, -- 41b1c  li a2,0
  0x00100893, -- 41b20  li a7,1
  0x00000073, -- 41b24  ecall
  0x00a00513, -- 41b28  li a0,10
  0x00000073, -- 41b2c  ecall
  0x10200513, -- 41b30  li a0,258
  0x00000073, -- 41b34  ecall
  0x00a00513, -- 41b38  li a0,10
  0x00000073, -- 41b3c  ecall
  0x00a00513, -- 41b40  li a0,10
  0x00000073, -- 41b44  ecall
  0x10300513, -- 41b48  li a0,259
  0x00000073, -- 41b4c  ecall
  0x00a00513, -- 41b50  li a0,10
  0x00000073, -- 41b54  ecall
  0xeddff06f, -- 41b58  j 41a34 <main+0xa4>
  0x03412783, -- 41b5c  lw a5,52(sp)
  0xf95ff06f, -- 41b60  j 41af4 <main+0x164>
  0xfc278793, -- 41b64  addi a5,a5,-62
  0x0017b793, -- 41b68  seqz a5,a5
  0x00f60633, -- 41b6c  add a2,a2,a5
  0xf1dff06f, -- 41b70  j 41a8c <main+0xfc>
  0x010a87b3, -- 41b74  add a5,s5,a6
  0x00078023, -- 41b78  sb zero,0(a5)
  0xf45ff06f, -- 41b7c  j 41ac0 <main+0x130>
  0x01c12a03, -- 41b80  lw s4,28(sp)
  0x000017b7, -- 41b84  lui a5,0x1
  0x3807a623, -- 41b88  sw zero,908(a5) # 138c <used>
  0x380d2423, -- 41b8c  sw zero,904(s10) # 1388 <err>
  0x00000993, -- 41b90  li s3,0
  0x03f00b13, -- 41b94  li s6,63
  0x0099e533, -- 41b98  or a0,s3,s1
  0xc74fe0ef, -- 41b9c  jal 40010 <bn_mac>
  0x00998993, -- 41ba0  addi s3,s3,9
  0x000a2023, -- 41ba4  sw zero,0(s4)
  0x004a0a13, -- 41ba8  addi s4,s4,4
  0xff6996e3, -- 41bac  bne s3,s6,41b98 <main+0x208>
  0x20100513, -- 41bb0  li a0,513
  0x08700593, -- 41bb4  li a1,135
  0xdccfe0ef, -- 41bb8  jal 40184 <bn_ld>
  0x10000513, -- 41bbc  li a0,256
  0xe0cfe0ef, -- 41bc0  jal 401cc <bn_scan>
  0x00050993, -- 41bc4  mv s3,a0
  0x06050063, -- 41bc8  beqz a0,41c28 <main+0x298>
  0x03e00793, -- 41bcc  li a5,62
  0x04a7cc63, -- 41bd0  blt a5,a0,41c28 <main+0x298>
  0x00aa8cb3, -- 41bd4  add s9,s5,a0
  0x000ccb03, -- 41bd8  lbu s6,0(s9)
  0x02a00793, -- 41bdc  li a5,42
  0x10fb04e3, -- 41be0  beq s6,a5,424e8 <main+0xb58>
  0x02f00713, -- 41be4  li a4,47
  0x00100793, -- 41be8  li a5,1
  0x16eb02e3, -- 41bec  beq s6,a4,42550 <main+0xbc0>
  0x00fc8bb3, -- 41bf0  add s7,s9,a5
  0x000b8513, -- 41bf4  mv a0,s7
  0xdd4fe0ef, -- 41bf8  jal 401cc <bn_scan>
  0x00050a13, -- 41bfc  mv s4,a0
  0x02050463, -- 41c00  beqz a0,41c28 <main+0x298>
  0x03e00793, -- 41c04  li a5,62
  0x02a7c063, -- 41c08  blt a5,a0,41c28 <main+0x298>
  0x00ab8bb3, -- 41c0c  add s7,s7,a0
  0x000bc783, -- 41c10  lbu a5,0(s7)
  0x00079a63, -- 41c14  bnez a5,41c28 <main+0x298>
  0x02d00793, -- 41c18  li a5,45
  0x1767c6e3, -- 41c1c  blt a5,s6,42588 <main+0xbf8>
  0x02400793, -- 41c20  li a5,36
  0x2367cce3, -- 41c24  blt a5,s6,4265c <main+0xccc>
  0x000ac683, -- 41c28  lbu a3,0(s5)
  0x00100f13, -- 41c2c  li t5,1
  0x10000a93, -- 41c30  li s5,256
  0x00048e13, -- 41c34  mv t3,s1
  0x00000993, -- 41c38  li s3,0
  0x00000813, -- 41c3c  li a6,0
  0x10000893, -- 41c40  li a7,256
  0x06700b13, -- 41c44  li s6,103
  0x06400b93, -- 41c48  li s7,100
  0x05e00c93, -- 41c4c  li s9,94
  0x000a8313, -- 41c50  mv t1,s5
  0x000f0493, -- 41c54  mv s1,t5
  0x02000793, -- 41c58  li a5,32
  0x00e00713, -- 41c5c  li a4,14
  0x06f68063, -- 41c60  beq a3,a5,41cc0 <main+0x330>
  0x07075463, -- 41c64  bge a4,a6,41ccc <main+0x33c>
  0x00100793, -- 41c68  li a5,1
  0x00030a93, -- 41c6c  mv s5,t1
  0x000e0493, -- 41c70  mv s1,t3
  0x38fd2423, -- 41c74  sw a5,904(s10)
  0x02812783, -- 41c78  lw a5,40(sp)
  0x06500513, -- 41c7c  li a0,101
  0x00000593, -- 41c80  li a1,0
  0x00000613, -- 41c84  li a2,0
  0x00100893, -- 41c88  li a7,1
  0x00000073, -- 41c8c  ecall
  0x0017c503, -- 41c90  lbu a0,1(a5)
  0x00178793, -- 41c94  addi a5,a5,1
  0xfe0514e3, -- 41c98  bnez a0,41c80 <main+0x2f0>
  0xe79ff06f, -- 41c9c  j 41b14 <main+0x184>
  0x00c12883, -- 41ca0  lw a7,12(sp)
  0x01012483, -- 41ca4  lw s1,16(sp)
  0x00050813, -- 41ca8  mv a6,a0
  0x000a8313, -- 41cac  mv t1,s5
  0x00098e13, -- 41cb0  mv t3,s3
  0x00100793, -- 41cb4  li a5,1
  0x38fd2423, -- 41cb8  sw a5,904(s10)
  0x00000993, -- 41cbc  li s3,0
  0x0018c683, -- 41cc0  lbu a3,1(a7)
  0x00188893, -- 41cc4  addi a7,a7,1
  0xf91ff06f, -- 41cc8  j 41c58 <main+0x2c8>
  0x00e00593, -- 41ccc  li a1,14
  0x02d00613, -- 41cd0  li a2,45
  0x02000513, -- 41cd4  li a0,32
  0x03900f13, -- 41cd8  li t5,57
  0x02800e93, -- 41cdc  li t4,40
  0xf935c4e3, -- 41ce0  blt a1,s3,41c68 <main+0x2d8>
  0x388d2783, -- 41ce4  lw a5,904(s10)
  0x18079ee3, -- 41ce8  bnez a5,42684 <main+0xcf4>
  0x02048863, -- 41cec  beqz s1,41d1c <main+0x38c>
  0x3ec68e63, -- 41cf0  beq a3,a2,420ec <main+0x75c>
  0x20d66263, -- 41cf4  bltu a2,a3,41ef8 <main+0x568>
  0x41d68663, -- 41cf8  beq a3,t4,42104 <main+0x774>
  0x02b00793, -- 41cfc  li a5,43
  0x36f69c63, -- 41d00  bne a3,a5,42078 <main+0x6e8>
  0x0018c683, -- 41d04  lbu a3,1(a7)
  0x00188893, -- 41d08  addi a7,a7,1
  0xfca69ae3, -- 41d0c  bne a3,a0,41ce0 <main+0x350>
  0x0018c683, -- 41d10  lbu a3,1(a7)
  0x00188893, -- 41d14  addi a7,a7,1
  0xf41ff06f, -- 41d18  j 41c58 <main+0x2c8>
  0x02900793, -- 41d1c  li a5,41
  0x40f68863, -- 41d20  beq a3,a5,42130 <main+0x7a0>
  0x02c00793, -- 41d24  li a5,44
  0x40f68463, -- 41d28  beq a3,a5,42130 <main+0x7a0>
  0x48068e63, -- 41d2c  beqz a3,421c8 <main+0x838>
  0x02a00793, -- 41d30  li a5,42
  0x34f68e63, -- 41d34  beq a3,a5,42090 <main+0x700>
  0x02f00793, -- 41d38  li a5,47
  0x5ed7e263, -- 41d3c  bltu a5,a3,42320 <main+0x990>
  0x02400793, -- 41d40  li a5,36
  0x02d7f063, -- 41d44  bgeu a5,a3,41d64 <main+0x3d4>
  0xfdb68793, -- 41d48  addi a5,a3,-37
  0x0ff7f793, -- 41d4c  zext.b a5,a5
  0x00fdea63, -- 41d50  bltu s11,a5,41d64 <main+0x3d4>
  0x02c12603, -- 41d54  lw a2,44(sp)
  0x20c7c7b3, -- 41d58  sh2add a5,a5,a2
  0x0007a783, -- 41d5c  lw a5,0(a5)
  0x00078067, -- 41d60  jr a5
  0x00100793, -- 41d64  li a5,1
  0x38fd2423, -- 41d68  sw a5,904(s10)
  0xef9ff06f, -- 41d6c  j 41c64 <main+0x2d4>
  0x0018c703, -- 41d70  lbu a4,1(a7)
  0x02f00793, -- 41d74  li a5,47
  0x70f70263, -- 41d78  beq a4,a5,4247c <main+0xaec>
  0x00100793, -- 41d7c  li a5,1
  0x02f12023, -- 41d80  sw a5,32(sp)
  0x06400693, -- 41d84  li a3,100
  0x06400493, -- 41d88  li s1,100
  0x00200a13, -- 41d8c  li s4,2
  0x08098063, -- 41d90  beqz s3,41e10 <main+0x480>
  0x00098a93, -- 41d94  mv s5,s3
  0x01112623, -- 41d98  sw a7,12(sp)
  0x02800993, -- 41d9c  li s3,40
  0x00080593, -- 41da0  mv a1,a6
  0x00d12823, -- 41da4  sw a3,16(sp)
  0x00612a23, -- 41da8  sw t1,20(sp)
  0x01c12c23, -- 41dac  sw t3,24(sp)
  0x015906b3, -- 41db0  add a3,s2,s5
  0xfff6c503, -- 41db4  lbu a0,-1(a3)
  0x000a8713, -- 41db8  mv a4,s5
  0x11350863, -- 41dbc  beq a0,s3,41ecc <main+0x53c>
  0x11650663, -- 41dc0  beq a0,s6,41ecc <main+0x53c>
  0x03750063, -- 41dc4  beq a0,s7,41de4 <main+0x454>
  0x0eabe663, -- 41dc8  bltu s7,a0,41eb4 <main+0x524>
  0x11950e63, -- 41dcc  beq a0,s9,41ee8 <main+0x558>
  0x06ace463, -- 41dd0  bltu s9,a0,41e38 <main+0x4a8>
  0x02500693, -- 41dd4  li a3,37
  0x00d50663, -- 41dd8  beq a0,a3,41de4 <main+0x454>
  0x02a00693, -- 41ddc  li a3,42
  0x04d51c63, -- 41de0  bne a0,a3,41e38 <main+0x4a8>
  0x00200693, -- 41de4  li a3,2
  0x048a1a63, -- 41de8  bne s4,s0,41e3c <main+0x4ac>
  0xb2dff0ef, -- 41dec  jal 41918 <apply>
  0xfffa8a93, -- 41df0  addi s5,s5,-1
  0x00050593, -- 41df4  mv a1,a0
  0xfa0a9ce3, -- 41df8  bnez s5,41db0 <main+0x420>
  0x00c12883, -- 41dfc  lw a7,12(sp)
  0x01012683, -- 41e00  lw a3,16(sp)
  0x01412303, -- 41e04  lw t1,20(sp)
  0x01812e03, -- 41e08  lw t3,24(sp)
  0x00050813, -- 41e0c  mv a6,a0
  0x00000713, -- 41e10  li a4,0
  0x00100993, -- 41e14  li s3,1
  0x01c12783, -- 41e18  lw a5,28(sp)
  0x00100493, -- 41e1c  li s1,1
  0x00e78733, -- 41e20  add a4,a5,a4
  0x02012783, -- 41e24  lw a5,32(sp)
  0x16d70023, -- 41e28  sb a3,352(a4)
  0x00f888b3, -- 41e2c  add a7,a7,a5
  0x0008c683, -- 41e30  lbu a3,0(a7)
  0xe25ff06f, -- 41e34  j 41c58 <main+0x2c8>
  0x00100693, -- 41e38  li a3,1
  0x00da1463, -- 41e3c  bne s4,a3,41e44 <main+0x4b4>
  0xfb9496e3, -- 41e40  bne s1,s9,41dec <main+0x45c>
  0x00c12883, -- 41e44  lw a7,12(sp)
  0x01012683, -- 41e48  lw a3,16(sp)
  0x01412303, -- 41e4c  lw t1,20(sp)
  0x01812e03, -- 41e50  lw t3,24(sp)
  0x00058813, -- 41e54  mv a6,a1
  0x001a8993, -- 41e58  addi s3,s5,1
  0xfbdff06f, -- 41e5c  j 41e18 <main+0x488>
  0x00100793, -- 41e60  li a5,1
  0x02f12023, -- 41e64  sw a5,32(sp)
  0x02500493, -- 41e68  li s1,37
  0x00200a13, -- 41e6c  li s4,2
  0xf21ff06f, -- 41e70  j 41d90 <main+0x400>
  0x00100793, -- 41e74  li a5,1
  0x02f12023, -- 41e78  sw a5,32(sp)
  0x02b00493, -- 41e7c  li s1,43
  0x00100a13, -- 41e80  li s4,1
  0xf0dff06f, -- 41e84  j 41d90 <main+0x400>
  0x00100793, -- 41e88  li a5,1
  0x02f12023, -- 41e8c  sw a5,32(sp)
  0x02a00693, -- 41e90  li a3,42
  0x02a00493, -- 41e94  li s1,42
  0x00200a13, -- 41e98  li s4,2
  0xef5ff06f, -- 41e9c  j 41d90 <main+0x400>
  0x00100793, -- 41ea0  li a5,1
  0x02f12023, -- 41ea4  sw a5,32(sp)
  0x02d00493, -- 41ea8  li s1,45
  0x00100a13, -- 41eac  li s4,1
  0xee1ff06f, -- 41eb0  j 41d90 <main+0x400>
  0x06600793, -- 41eb4  li a5,102
  0xf2f506e3, -- 41eb8  beq a0,a5,41de4 <main+0x454>
  0x06e00793, -- 41ebc  li a5,110
  0xf6f51ce3, -- 41ec0  bne a0,a5,41e38 <main+0x4a8>
  0x00200793, -- 41ec4  li a5,2
  0xf347d2e3, -- 41ec8  bge a5,s4,41dec <main+0x45c>
  0x00c12883, -- 41ecc  lw a7,12(sp)
  0x01012683, -- 41ed0  lw a3,16(sp)
  0x01412303, -- 41ed4  lw t1,20(sp)
  0x01812e03, -- 41ed8  lw t3,24(sp)
  0x00058813, -- 41edc  mv a6,a1
  0x00170993, -- 41ee0  addi s3,a4,1
  0xf35ff06f, -- 41ee4  j 41e18 <main+0x488>
  0x00400693, -- 41ee8  li a3,4
  0xf0da10e3, -- 41eec  bne s4,a3,41dec <main+0x45c>
  0xef949ee3, -- 41ef0  bne s1,s9,41dec <main+0x45c>
  0xf51ff06f, -- 41ef4  j 41e44 <main+0x4b4>
  0x16df6863, -- 41ef8  bltu t5,a3,42068 <main+0x6d8>
  0x02f00793, -- 41efc  li a5,47
  0x16d7fc63, -- 41f00  bgeu a5,a3,42078 <main+0x6e8>
  0x00088513, -- 41f04  mv a0,a7
  0x01012c23, -- 41f08  sw a6,24(sp)
  0x00612a23, -- 41f0c  sw t1,20(sp)
  0x01c12823, -- 41f10  sw t3,16(sp)
  0x01112623, -- 41f14  sw a7,12(sp)
  0xab4fe0ef, -- 41f18  jal 401cc <bn_scan>
  0x00c12883, -- 41f1c  lw a7,12(sp)
  0x02e00713, -- 41f20  li a4,46
  0x01012e03, -- 41f24  lw t3,16(sp)
  0x00a887b3, -- 41f28  add a5,a7,a0
  0x0007c683, -- 41f2c  lbu a3,0(a5)
  0x01412303, -- 41f30  lw t1,20(sp)
  0x01812803, -- 41f34  lw a6,24(sp)
  0x00050493, -- 41f38  mv s1,a0
  0x00050a13, -- 41f3c  mv s4,a0
  0x00e69a63, -- 41f40  bne a3,a4,41f54 <main+0x5c4>
  0x0017c703, -- 41f44  lbu a4,1(a5)
  0x00900693, -- 41f48  li a3,9
  0xfd070713, -- 41f4c  addi a4,a4,-48
  0x3ee6f663, -- 41f50  bgeu a3,a4,4233c <main+0x9ac>
  0x00048513, -- 41f54  mv a0,s1
  0x01c12c23, -- 41f58  sw t3,24(sp)
  0x00612a23, -- 41f5c  sw t1,20(sp)
  0x01012823, -- 41f60  sw a6,16(sp)
  0x00f12623, -- 41f64  sw a5,12(sp)
  0xad4fe0ef, -- 41f68  jal 4023c <alloc>
  0x03e00693, -- 41f6c  li a3,62
  0x00c12783, -- 41f70  lw a5,12(sp)
  0x01012803, -- 41f74  lw a6,16(sp)
  0x01412303, -- 41f78  lw t1,20(sp)
  0x01812e03, -- 41f7c  lw t3,24(sp)
  0x00050713, -- 41f80  mv a4,a0
  0x0096d663, -- 41f84  bge a3,s1,41f90 <main+0x600>
  0x00100693, -- 41f88  li a3,1
  0x38dd2423, -- 41f8c  sw a3,904(s10)
  0x00078893, -- 41f90  mv a7,a5
  0x02012823, -- 41f94  sw zero,48(sp)
  0x00777a93, -- 41f98  andi s5,a4,7
  0x00749593, -- 41f9c  slli a1,s1,0x7
  0x00078513, -- 41fa0  mv a0,a5
  0x0155e5b3, -- 41fa4  or a1,a1,s5
  0x03c12023, -- 41fa8  sw t3,32(sp)
  0x00612c23, -- 41fac  sw t1,24(sp)
  0x01012a23, -- 41fb0  sw a6,20(sp)
  0x01112823, -- 41fb4  sw a7,16(sp)
  0x00e12623, -- 41fb8  sw a4,12(sp)
  0x9c8fe0ef, -- 41fbc  jal 40184 <bn_ld>
  0x01c12783, -- 41fc0  lw a5,28(sp)
  0x00c12703, -- 41fc4  lw a4,12(sp)
  0x01012883, -- 41fc8  lw a7,16(sp)
  0x20fac7b3, -- 41fcc  sh2add a5,s5,a5
  0x0007a683, -- 41fd0  lw a3,0(a5)
  0x01412803, -- 41fd4  lw a6,20(sp)
  0x01812303, -- 41fd8  lw t1,24(sp)
  0x02012e03, -- 41fdc  lw t3,32(sp)
  0x0096f463, -- 41fe0  bgeu a3,s1,41fe8 <main+0x658>
  0x0097a023, -- 41fe4  sw s1,0(a5)
  0xfffa0693, -- 41fe8  addi a3,s4,-1
  0x07f6f693, -- 41fec  andi a3,a3,127
  0x007a9793, -- 41ff0  slli a5,s5,0x7
  0x00d787b3, -- 41ff4  add a5,a5,a3
  0x02412683, -- 41ff8  lw a3,36(sp)
  0x03012603, -- 41ffc  lw a2,48(sp)
  0x00281493, -- 42000  slli s1,a6,0x2
  0x20d7c7b3, -- 42004  sh2add a5,a5,a3
  0x0007a683, -- 42008  lw a3,0(a5)
  0x01c12783, -- 4200c  lw a5,28(sp)
  0x20f847b3, -- 42010  sh2add a5,a6,a5
  0x0ec7a023, -- 42014  sw a2,224(a5)
  0x0a07a023, -- 42018  sw zero,160(a5)
  0x02069863, -- 4201c  bnez a3,4204c <main+0x6bc>
  0x00070513, -- 42020  mv a0,a4
  0x01c12c23, -- 42024  sw t3,24(sp)
  0x00612a23, -- 42028  sw t1,20(sp)
  0x01012823, -- 4202c  sw a6,16(sp)
  0x01112623, -- 42030  sw a7,12(sp)
  0xb48fe0ef, -- 42034  jal 4037c <trim>
  0x01812e03, -- 42038  lw t3,24(sp)
  0x01412303, -- 4203c  lw t1,20(sp)
  0x01012803, -- 42040  lw a6,16(sp)
  0x00c12883, -- 42044  lw a7,12(sp)
  0x00050713, -- 42048  mv a4,a0
  0x01c12783, -- 4204c  lw a5,28(sp)
  0x0008c683, -- 42050  lbu a3,0(a7)
  0x00180813, -- 42054  addi a6,a6,1
  0x009784b3, -- 42058  add s1,a5,s1
  0x02e4a023, -- 4205c  sw a4,32(s1)
  0x00000493, -- 42060  li s1,0
  0xbf5ff06f, -- 42064  j 41c58 <main+0x2c8>
  0x01669863, -- 42068  bne a3,s6,42078 <main+0x6e8>
  0x0018cf83, -- 4206c  lbu t6,1(a7)
  0x06300793, -- 42070  li a5,99
  0x02ff8c63, -- 42074  beq t6,a5,420ac <main+0x71c>
  0x00100793, -- 42078  li a5,1
  0x38fd2423, -- 4207c  sw a5,904(s10)
  0xc6a690e3, -- 42080  bne a3,a0,41ce0 <main+0x350>
  0x0018c683, -- 42084  lbu a3,1(a7)
  0x00188893, -- 42088  addi a7,a7,1
  0xbcdff06f, -- 4208c  j 41c58 <main+0x2c8>
  0x0018c783, -- 42090  lbu a5,1(a7)
  0x3ad78c63, -- 42094  beq a5,a3,4244c <main+0xabc>
  0x00100793, -- 42098  li a5,1
  0x02f12023, -- 4209c  sw a5,32(sp)
  0x02a00493, -- 420a0  li s1,42
  0x00200a13, -- 420a4  li s4,2
  0xce9ff06f, -- 420a8  j 41d90 <main+0x400>
  0x0028cf83, -- 420ac  lbu t6,2(a7)
  0x06400793, -- 420b0  li a5,100
  0xfcff92e3, -- 420b4  bne t6,a5,42078 <main+0x6e8>
  0x0038cf83, -- 420b8  lbu t6,3(a7)
  0x02800793, -- 420bc  li a5,40
  0xfaff9ce3, -- 420c0  bne t6,a5,42078 <main+0x6e8>
  0x01c12783, -- 420c4  lw a5,28(sp)
  0x0048c683, -- 420c8  lbu a3,4(a7)
  0x06700f93, -- 420cc  li t6,103
  0x013787b3, -- 420d0  add a5,a5,s3
  0x17f78023, -- 420d4  sb t6,352(a5)
  0x02000793, -- 420d8  li a5,32
  0x00198993, -- 420dc  addi s3,s3,1
  0x00488893, -- 420e0  addi a7,a7,4
  0xbef69ee3, -- 420e4  bne a3,a5,41ce0 <main+0x350>
  0xbd9ff06f, -- 420e8  j 41cc0 <main+0x330>
  0x01c12783, -- 420ec  lw a5,28(sp)
  0x06e00693, -- 420f0  li a3,110
  0x013787b3, -- 420f4  add a5,a5,s3
  0x16d78023, -- 420f8  sb a3,352(a5)
  0x00198993, -- 420fc  addi s3,s3,1
  0xc05ff06f, -- 42100  j 41d04 <main+0x374>
  0x01c12783, -- 42104  lw a5,28(sp)
  0x00188893, -- 42108  addi a7,a7,1
  0x013787b3, -- 4210c  add a5,a5,s3
  0x16d78023, -- 42110  sb a3,352(a5)
  0x0008c683, -- 42114  lbu a3,0(a7)
  0x02000793, -- 42118  li a5,32
  0x00198993, -- 4211c  addi s3,s3,1
  0xbcf690e3, -- 42120  bne a3,a5,41ce0 <main+0x350>
  0x0018c683, -- 42124  lbu a3,1(a7)
  0x00188893, -- 42128  addi a7,a7,1
  0xb2dff06f, -- 4212c  j 41c58 <main+0x2c8>
  0xb80982e3, -- 42130  beqz s3,41cb4 <main+0x324>
  0x00912823, -- 42134  sw s1,16(sp)
  0x02800a13, -- 42138  li s4,40
  0x00098493, -- 4213c  mv s1,s3
  0x01112623, -- 42140  sw a7,12(sp)
  0x00080593, -- 42144  mv a1,a6
  0x00d12a23, -- 42148  sw a3,20(sp)
  0x00030a93, -- 4214c  mv s5,t1
  0x000e0993, -- 42150  mv s3,t3
  0x0180006f, -- 42154  j 4216c <main+0x7dc>
  0x03650063, -- 42158  beq a0,s6,42178 <main+0x7e8>
  0xfbcff0ef, -- 4215c  jal 41918 <apply>
  0xfff48493, -- 42160  addi s1,s1,-1
  0x00050593, -- 42164  mv a1,a0
  0xb2048ce3, -- 42168  beqz s1,41ca0 <main+0x310>
  0x00990733, -- 4216c  add a4,s2,s1
  0xfff74503, -- 42170  lbu a0,-1(a4)
  0xff4512e3, -- 42174  bne a0,s4,42158 <main+0x7c8>
  0x01c12703, -- 42178  lw a4,28(sp)
  0x00098e13, -- 4217c  mv t3,s3
  0x01412683, -- 42180  lw a3,20(sp)
  0x00048993, -- 42184  mv s3,s1
  0xfff98793, -- 42188  addi a5,s3,-1
  0x00f70733, -- 4218c  add a4,a4,a5
  0x02900613, -- 42190  li a2,41
  0x00c12883, -- 42194  lw a7,12(sp)
  0x01012483, -- 42198  lw s1,16(sp)
  0x16074703, -- 4219c  lbu a4,352(a4)
  0x00058813, -- 421a0  mv a6,a1
  0x000a8313, -- 421a4  mv t1,s5
  0x2ec68663, -- 421a8  beq a3,a2,42494 <main+0xb04>
  0x06700793, -- 421ac  li a5,103
  0x32f70463, -- 421b0  beq a4,a5,424d8 <main+0xb48>
  0x00100793, -- 421b4  li a5,1
  0x38fd2423, -- 421b8  sw a5,904(s10)
  0x0018c683, -- 421bc  lbu a3,1(a7)
  0x00188893, -- 421c0  addi a7,a7,1
  0xa95ff06f, -- 421c4  j 41c58 <main+0x2c8>
  0x00030a93, -- 421c8  mv s5,t1
  0x000e0493, -- 421cc  mv s1,t3
  0x02800a13, -- 421d0  li s4,40
  0x06700b13, -- 421d4  li s6,103
  0x00080593, -- 421d8  mv a1,a6
  0x38098263, -- 421dc  beqz s3,42560 <main+0xbd0>
  0x013907b3, -- 421e0  add a5,s2,s3
  0xfff7c503, -- 421e4  lbu a0,-1(a5)
  0x01450463, -- 421e8  beq a0,s4,421f0 <main+0x860>
  0x03651063, -- 421ec  bne a0,s6,4220c <main+0x87c>
  0x00100793, -- 421f0  li a5,1
  0x38fd2423, -- 421f4  sw a5,904(s10)
  0x388d2783, -- 421f8  lw a5,904(s10)
  0x00200713, -- 421fc  li a4,2
  0xa6e79ce3, -- 42200  bne a5,a4,41c78 <main+0x2e8>
  0x03c12783, -- 42204  lw a5,60(sp)
  0xa75ff06f, -- 42208  j 41c7c <main+0x2ec>
  0xf0cff0ef, -- 4220c  jal 41918 <apply>
  0x388d2783, -- 42210  lw a5,904(s10)
  0x00050593, -- 42214  mv a1,a0
  0xfe0790e3, -- 42218  bnez a5,421f8 <main+0x868>
  0xfff98993, -- 4221c  addi s3,s3,-1
  0xfc0990e3, -- 42220  bnez s3,421e0 <main+0x850>
  0xfc851ae3, -- 42224  bne a0,s0,421f8 <main+0x868>
  0x01c12783, -- 42228  lw a5,28(sp)
  0x0207a303, -- 4222c  lw t1,32(a5)
  0x0e07a803, -- 42230  lw a6,224(a5)
  0x10037793, -- 42234  andi a5,t1,256
  0x01035693, -- 42238  srli a3,t1,0x10
  0x00078c63, -- 4223c  beqz a5,42254 <main+0x8c4>
  0x02d00513, -- 42240  li a0,45
  0x00000593, -- 42244  li a1,0
  0x00000613, -- 42248  li a2,0
  0x00100893, -- 4224c  li a7,1
  0x00000073, -- 42250  ecall
  0x2a080c63, -- 42254  beqz a6,4250c <main+0xb7c>
  0x2b005463, -- 42258  blez a6,42500 <main+0xb70>
  0x00737613, -- 4225c  andi a2,t1,7
  0x00000713, -- 42260  li a4,0
  0x00c0006f, -- 42264  j 42270 <main+0x8e0>
  0x00170713, -- 42268  addi a4,a4,1
  0x02e80063, -- 4226c  beq a6,a4,4228c <main+0x8fc>
  0x07f77593, -- 42270  andi a1,a4,127
  0x00761793, -- 42274  slli a5,a2,0x7
  0x00b787b3, -- 42278  add a5,a5,a1
  0x02412583, -- 4227c  lw a1,36(sp)
  0x20b7c7b3, -- 42280  sh2add a5,a5,a1
  0x0007a783, -- 42284  lw a5,0(a5)
  0xfe0780e3, -- 42288  beqz a5,42268 <main+0x8d8>
  0x26d84c63, -- 4228c  blt a6,a3,42504 <main+0xb74>
  0x03000513, -- 42290  li a0,48
  0x00000593, -- 42294  li a1,0
  0x00000613, -- 42298  li a2,0
  0x00100893, -- 4229c  li a7,1
  0x00000073, -- 422a0  ecall
  0xfff80793, -- 422a4  addi a5,a6,-1
  0xfff80813, -- 422a8  addi a6,a6,-1
  0xfff70e13, -- 422ac  addi t3,a4,-1
  0x00737313, -- 422b0  andi t1,t1,7
  0x04e7c463, -- 422b4  blt a5,a4,422fc <main+0x96c>
  0x1b078663, -- 422b8  beq a5,a6,42464 <main+0xad4>
  0x03000513, -- 422bc  li a0,48
  0x02d7d263, -- 422c0  bge a5,a3,422e4 <main+0x954>
  0x07f7f613, -- 422c4  andi a2,a5,127
  0x00731713, -- 422c8  slli a4,t1,0x7
  0x00c70733, -- 422cc  add a4,a4,a2
  0x02412603, -- 422d0  lw a2,36(sp)
  0x20c74733, -- 422d4  sh2add a4,a4,a2
  0x00072503, -- 422d8  lw a0,0(a4)
  0x03050513, -- 422dc  addi a0,a0,48
  0x0ff57513, -- 422e0  zext.b a0,a0
  0x00000593, -- 422e4  li a1,0
  0x00000613, -- 422e8  li a2,0
  0x00100893, -- 422ec  li a7,1
  0x00000073, -- 422f0  ecall
  0xfff78793, -- 422f4  addi a5,a5,-1
  0xfdc790e3, -- 422f8  bne a5,t3,422b8 <main+0x928>
  0x01c12783, -- 422fc  lw a5,28(sp)
  0x0a07a783, -- 42300  lw a5,160(a5)
  0x22079063, -- 42304  bnez a5,42524 <main+0xb94>
  0x00a00513, -- 42308  li a0,10
  0x00000593, -- 4230c  li a1,0
  0x00000613, -- 42310  li a2,0
  0x00100893, -- 42314  li a7,1
  0x00000073, -- 42318  ecall
  0xff8ff06f, -- 4231c  j 41b14 <main+0x184>
  0x05e00793, -- 42320  li a5,94
  0xa4f690e3, -- 42324  bne a3,a5,41d64 <main+0x3d4>
  0x00100793, -- 42328  li a5,1
  0x02f12023, -- 4232c  sw a5,32(sp)
  0x05e00493, -- 42330  li s1,94
  0x00400a13, -- 42334  li s4,4
  0xa59ff06f, -- 42338  j 41d90 <main+0x400>
  0x00178a13, -- 4233c  addi s4,a5,1
  0x000a0513, -- 42340  mv a0,s4
  0x03c12023, -- 42344  sw t3,32(sp)
  0x00612c23, -- 42348  sw t1,24(sp)
  0x01012a23, -- 4234c  sw a6,20(sp)
  0x00f12823, -- 42350  sw a5,16(sp)
  0xe79fd0ef, -- 42354  jal 401cc <bn_scan>
  0x00a48733, -- 42358  add a4,s1,a0
  0x03e00693, -- 4235c  li a3,62
  0x02a12823, -- 42360  sw a0,48(sp)
  0x01012783, -- 42364  lw a5,16(sp)
  0x01412803, -- 42368  lw a6,20(sp)
  0x01812303, -- 4236c  lw t1,24(sp)
  0x02012e03, -- 42370  lw t3,32(sp)
  0x00c12883, -- 42374  lw a7,12(sp)
  0x00050a93, -- 42378  mv s5,a0
  0x8ee6c6e3, -- 4237c  blt a3,a4,41c68 <main+0x2d8>
  0x02905e63, -- 42380  blez s1,423bc <main+0xa2c>
  0x03812503, -- 42384  lw a0,56(sp)
  0x00048613, -- 42388  mv a2,s1
  0x00088593, -- 4238c  mv a1,a7
  0x03c12023, -- 42390  sw t3,32(sp)
  0x00612c23, -- 42394  sw t1,24(sp)
  0x01012a23, -- 42398  sw a6,20(sp)
  0x00e12823, -- 4239c  sw a4,16(sp)
  0x00f12623, -- 423a0  sw a5,12(sp)
  0x324000ef, -- 423a4  jal 426c8 <memcpy>
  0x02012e03, -- 423a8  lw t3,32(sp)
  0x01812303, -- 423ac  lw t1,24(sp)
  0x01412803, -- 423b0  lw a6,20(sp)
  0x01012703, -- 423b4  lw a4,16(sp)
  0x00c12783, -- 423b8  lw a5,12(sp)
  0x05505063, -- 423bc  blez s5,423fc <main+0xa6c>
  0x00f12623, -- 423c0  sw a5,12(sp)
  0x03812783, -- 423c4  lw a5,56(sp)
  0x000a8613, -- 423c8  mv a2,s5
  0x000a0593, -- 423cc  mv a1,s4
  0x00978533, -- 423d0  add a0,a5,s1
  0x03c12023, -- 423d4  sw t3,32(sp)
  0x00612c23, -- 423d8  sw t1,24(sp)
  0x01012a23, -- 423dc  sw a6,20(sp)
  0x00e12823, -- 423e0  sw a4,16(sp)
  0x2e4000ef, -- 423e4  jal 426c8 <memcpy>
  0x02012e03, -- 423e8  lw t3,32(sp)
  0x01812303, -- 423ec  lw t1,24(sp)
  0x01412803, -- 423f0  lw a6,20(sp)
  0x01012703, -- 423f4  lw a4,16(sp)
  0x00c12783, -- 423f8  lw a5,12(sp)
  0x001a8a93, -- 423fc  addi s5,s5,1
  0x015788b3, -- 42400  add a7,a5,s5
  0x03812783, -- 42404  lw a5,56(sp)
  0x00070513, -- 42408  mv a0,a4
  0x00070493, -- 4240c  mv s1,a4
  0x00e787b3, -- 42410  add a5,a5,a4
  0x03c12023, -- 42414  sw t3,32(sp)
  0x00612c23, -- 42418  sw t1,24(sp)
  0x01012a23, -- 4241c  sw a6,20(sp)
  0x01112823, -- 42420  sw a7,16(sp)
  0x00f12623, -- 42424  sw a5,12(sp)
  0xe15fd0ef, -- 42428  jal 4023c <alloc>
  0x00c12783, -- 4242c  lw a5,12(sp)
  0x01012883, -- 42430  lw a7,16(sp)
  0x01412803, -- 42434  lw a6,20(sp)
  0x01812303, -- 42438  lw t1,24(sp)
  0x02012e03, -- 4243c  lw t3,32(sp)
  0x00050713, -- 42440  mv a4,a0
  0x00048a13, -- 42444  mv s4,s1
  0xb51ff06f, -- 42448  j 41f98 <main+0x608>
  0x00200793, -- 4244c  li a5,2
  0x02f12023, -- 42450  sw a5,32(sp)
  0x05e00693, -- 42454  li a3,94
  0x05e00493, -- 42458  li s1,94
  0x00400a13, -- 4245c  li s4,4
  0x931ff06f, -- 42460  j 41d90 <main+0x400>
  0x02e00513, -- 42464  li a0,46
  0x00000593, -- 42468  li a1,0
  0x00000613, -- 4246c  li a2,0
  0x00100893, -- 42470  li a7,1
  0x00000073, -- 42474  ecall
  0xe45ff06f, -- 42478  j 422bc <main+0x92c>
  0x00200793, -- 4247c  li a5,2
  0x02f12023, -- 42480  sw a5,32(sp)
  0x06600693, -- 42484  li a3,102
  0x06600493, -- 42488  li s1,102
  0x00200a13, -- 4248c  li s4,2
  0x901ff06f, -- 42490  j 41d90 <main+0x400>
  0x06700693, -- 42494  li a3,103
  0x00078993, -- 42498  mv s3,a5
  0x82d712e3, -- 4249c  bne a4,a3,41cc0 <main+0x330>
  0x0d045c63, -- 424a0  bge s0,a6,42578 <main+0xbe8>
  0x00080593, -- 424a4  mv a1,a6
  0x06700513, -- 424a8  li a0,103
  0x01c12a23, -- 424ac  sw t3,20(sp)
  0x00612823, -- 424b0  sw t1,16(sp)
  0x01112623, -- 424b4  sw a7,12(sp)
  0x9dcff0ef, -- 424b8  jal 41694 <apply.part.0>
  0x00c12883, -- 424bc  lw a7,12(sp)
  0x01012303, -- 424c0  lw t1,16(sp)
  0x01412e03, -- 424c4  lw t3,20(sp)
  0x0018c683, -- 424c8  lbu a3,1(a7)
  0x00050813, -- 424cc  mv a6,a0
  0x00188893, -- 424d0  addi a7,a7,1
  0xf84ff06f, -- 424d4  j 41c58 <main+0x2c8>
  0x0018c683, -- 424d8  lbu a3,1(a7)
  0x00100493, -- 424dc  li s1,1
  0x00188893, -- 424e0  addi a7,a7,1
  0xf74ff06f, -- 424e4  j 41c58 <main+0x2c8>
  0x001cc703, -- 424e8  lbu a4,1(s9)
  0x00100793, -- 424ec  li a5,1
  0xf1671063, -- 424f0  bne a4,s6,41bf0 <main+0x260>
  0x00200793, -- 424f4  li a5,2
  0x05e00b13, -- 424f8  li s6,94
  0xef4ff06f, -- 424fc  j 41bf0 <main+0x260>
  0x00000713, -- 42500  li a4,0
  0xfff68793, -- 42504  addi a5,a3,-1
  0xda1ff06f, -- 42508  j 422a8 <main+0x918>
  0x00068593, -- 4250c  mv a1,a3
  0x00737513, -- 42510  andi a0,t1,7
  0xce9fd0ef, -- 42514  jal 401fc <bn_print>
  0x01c12783, -- 42518  lw a5,28(sp)
  0x0a07a783, -- 4251c  lw a5,160(a5)
  0xde0784e3, -- 42520  beqz a5,42308 <main+0x978>
  0x02f00513, -- 42524  li a0,47
  0x00000593, -- 42528  li a1,0
  0x00000613, -- 4252c  li a2,0
  0x00100893, -- 42530  li a7,1
  0x00000073, -- 42534  ecall
  0x01c12783, -- 42538  lw a5,28(sp)
  0x0607a503, -- 4253c  lw a0,96(a5)
  0x01055593, -- 42540  srli a1,a0,0x10
  0x00757513, -- 42544  andi a0,a0,7
  0xcb5fd0ef, -- 42548  jal 401fc <bn_print>
  0xdbdff06f, -- 4254c  j 42308 <main+0x978>
  0x001cc703, -- 42550  lbu a4,1(s9)
  0x01670c63, -- 42554  beq a4,s6,4256c <main+0xbdc>
  0x06400b13, -- 42558  li s6,100
  0xe94ff06f, -- 4255c  j 41bf0 <main+0x260>
  0xcc8804e3, -- 42560  beq a6,s0,42228 <main+0x898>
  0x02812783, -- 42564  lw a5,40(sp)
  0xf14ff06f, -- 42568  j 41c7c <main+0x2ec>
  0x00200793, -- 4256c  li a5,2
  0x06600b13, -- 42570  li s6,102
  0xe7cff06f, -- 42574  j 41bf0 <main+0x260>
  0x388d2423, -- 42578  sw s0,904(s10)
  0x0018c683, -- 4257c  lbu a3,1(a7)
  0x00188893, -- 42580  addi a7,a7,1
  0xed4ff06f, -- 42584  j 41c58 <main+0x2c8>
  0xfa2b0713, -- 42588  addi a4,s6,-94 # 8fffa2 <__libc_fini_array+0x8bd55e>
  0x00800793, -- 4258c  li a5,8
  0xe8e7ec63, -- 42590  bltu a5,a4,41c28 <main+0x298>
  0x14100793, -- 42594  li a5,321
  0x00e7d7b3, -- 42598  srl a5,a5,a4
  0x0017f793, -- 4259c  andi a5,a5,1
  0xe8078463, -- 425a0  beqz a5,41c28 <main+0x298>
  0x00799593, -- 425a4  slli a1,s3,0x7
  0x000c8513, -- 425a8  mv a0,s9
  0xbd9fd0ef, -- 425ac  jal 40184 <bn_ld>
  0x007a1593, -- 425b0  slli a1,s4,0x7
  0x000b8513, -- 425b4  mv a0,s7
  0x0015e593, -- 425b8  ori a1,a1,1
  0xbc9fd0ef, -- 425bc  jal 40184 <bn_ld>
  0x02412703, -- 425c0  lw a4,36(sp)
  0xfff98793, -- 425c4  addi a5,s3,-1
  0x07f7f793, -- 425c8  andi a5,a5,127
  0x20e7c7b3, -- 425cc  sh2add a5,a5,a4
  0x000016b7, -- 425d0  lui a3,0x1
  0x00300713, -- 425d4  li a4,3
  0x38e6a623, -- 425d8  sw a4,908(a3) # 138c <used>
  0x01c12703, -- 425dc  lw a4,28(sp)
  0x0007a783, -- 425e0  lw a5,0(a5)
  0x01099513, -- 425e4  slli a0,s3,0x10
  0x01372023, -- 425e8  sw s3,0(a4)
  0x01472223, -- 425ec  sw s4,4(a4)
  0x00079463, -- 425f0  bnez a5,425f8 <main+0xc68>
  0xd89fd0ef, -- 425f4  jal 4037c <trim>
  0x02412703, -- 425f8  lw a4,36(sp)
  0xfffa0793, -- 425fc  addi a5,s4,-1
  0x01c12683, -- 42600  lw a3,28(sp)
  0x07f7f793, -- 42604  andi a5,a5,127
  0x20e7c7b3, -- 42608  sh2add a5,a5,a4
  0x2007a703, -- 4260c  lw a4,512(a5)
  0x02a6a023, -- 42610  sw a0,32(a3)
  0x010a1793, -- 42614  slli a5,s4,0x10
  0x0017e793, -- 42618  ori a5,a5,1
  0x00071863, -- 4261c  bnez a4,4262c <main+0xc9c>
  0x00078513, -- 42620  mv a0,a5
  0xd59fd0ef, -- 42624  jal 4037c <trim>
  0x00050793, -- 42628  mv a5,a0
  0x01c12703, -- 4262c  lw a4,28(sp)
  0x00200593, -- 42630  li a1,2
  0x000b0513, -- 42634  mv a0,s6
  0x02f72223, -- 42638  sw a5,36(a4)
  0x0e072223, -- 4263c  sw zero,228(a4)
  0x0e072023, -- 42640  sw zero,224(a4)
  0x0a072223, -- 42644  sw zero,164(a4)
  0x0a072023, -- 42648  sw zero,160(a4)
  0x848ff0ef, -- 4264c  jal 41694 <apply.part.0>
  0x388d2783, -- 42650  lw a5,904(s10)
  0xbc078ae3, -- 42654  beqz a5,42228 <main+0x898>
  0xba5ff06f, -- 42658  j 421fc <main+0x86c>
  0xfdbb0713, -- 4265c  addi a4,s6,-37
  0x16100793, -- 42660  li a5,353
  0x00e7d7b3, -- 42664  srl a5,a5,a4
  0x0017f793, -- 42668  andi a5,a5,1
  0xda078e63, -- 4266c  beqz a5,41c28 <main+0x298>
  0xf35ff06f, -- 42670  j 425a4 <main+0xc14>
  0xffe00813, -- 42674  li a6,-2
  0xc48ff06f, -- 42678  j 41ac0 <main+0x130>
  0xfff00813, -- 4267c  li a6,-1
  0xc40ff06f, -- 42680  j 41ac0 <main+0x130>
  0x00030a93, -- 42684  mv s5,t1
  0x000e0493, -- 42688  mv s1,t3
  0xb71ff06f, -- 4268c  j 421fc <main+0x86c>
  -- rv_putc
  0x00050793, -- 42690  mv a5,a0
  0x00000593, -- 42694  li a1,0
  0x00000613, -- 42698  li a2,0
  0x00100893, -- 4269c  li a7,1
  0x00000073, -- 426a0  ecall
  0x00078513, -- 426a4  mv a0,a5
  0x00008067, -- 426a8  ret
  -- _exit
  0x00050793, -- 426ac  mv a5,a0
  0x00078513, -- 426b0  mv a0,a5
  0x00000593, -- 426b4  li a1,0
  0x00000613, -- 426b8  li a2,0
  0x05d00893, -- 426bc  li a7,93
  0x00000073, -- 426c0  ecall
  0xfedff06f, -- 426c4  j 426b0 <_exit+0x4>
  -- memcpy
  0x00a5c7b3, -- 426c8  xor a5,a1,a0
  0x0037f793, -- 426cc  andi a5,a5,3
  0x00c508b3, -- 426d0  add a7,a0,a2
  0x08079e63, -- 426d4  bnez a5,42770 <memcpy+0xa8>
  0x00300793, -- 426d8  li a5,3
  0x08c7fa63, -- 426dc  bgeu a5,a2,42770 <memcpy+0xa8>
  0x00357793, -- 426e0  andi a5,a0,3
  0x00050713, -- 426e4  mv a4,a0
  0x04079a63, -- 426e8  bnez a5,4273c <memcpy+0x74>
  0xffc8f613, -- 426ec  andi a2,a7,-4
  0x40e606b3, -- 426f0  sub a3,a2,a4
  0x02000793, -- 426f4  li a5,32
  0x10d7c463, -- 426f8  blt a5,a3,42800 <memcpy+0x138>
  0x00058693, -- 426fc  mv a3,a1
  0x00070793, -- 42700  mv a5,a4
  0x02c77863, -- 42704  bgeu a4,a2,42734 <memcpy+0x6c>
  0x0006a803, -- 42708  lw a6,0(a3)
  0x00478793, -- 4270c  addi a5,a5,4
  0x00468693, -- 42710  addi a3,a3,4
  0xff07ae23, -- 42714  sw a6,-4(a5)
  0xfec7e8e3, -- 42718  bltu a5,a2,42708 <memcpy+0x40>
  0xfff60793, -- 4271c  addi a5,a2,-1
  0x40e787b3, -- 42720  sub a5,a5,a4
  0xffc7f793, -- 42724  andi a5,a5,-4
  0x00478793, -- 42728  addi a5,a5,4
  0x00f70733, -- 4272c  add a4,a4,a5
  0x00f585b3, -- 42730  add a1,a1,a5
  0x05176263, -- 42734  bltu a4,a7,42778 <memcpy+0xb0>
  0x00008067, -- 42738  ret
  0x0005c683, -- 4273c  lbu a3,0(a1)
  0x00170713, -- 42740  addi a4,a4,1
  0x00377793, -- 42744  andi a5,a4,3
  0xfed70fa3, -- 42748  sb a3,-1(a4)
  0x00158593, -- 4274c  addi a1,a1,1
  0xf8078ee3, -- 42750  beqz a5,426ec <memcpy+0x24>
  0x0005c683, -- 42754  lbu a3,0(a1)
  0x00170713, -- 42758  addi a4,a4,1
  0x00377793, -- 4275c  andi a5,a4,3
  0xfed70fa3, -- 42760  sb a3,-1(a4)
  0x00158593, -- 42764  addi a1,a1,1
  0xfc079ae3, -- 42768  bnez a5,4273c <memcpy+0x74>
  0xf81ff06f, -- 4276c  j 426ec <memcpy+0x24>
  0x00050713, -- 42770  mv a4,a0
  0x13157c63, -- 42774  bgeu a0,a7,428ac <memcpy+0x1e4>
  0x40e88833, -- 42778  sub a6,a7,a4
  0xfff80613, -- 4277c  addi a2,a6,-1
  0x00500693, -- 42780  li a3,5
  0x00070793, -- 42784  mv a5,a4
  0x00c6f863, -- 42788  bgeu a3,a2,42798 <memcpy+0xd0>
  0x00b766b3, -- 4278c  or a3,a4,a1
  0x0036f693, -- 42790  andi a3,a3,3
  0x00068e63, -- 42794  beqz a3,427b0 <memcpy+0xe8>
  0x0005c783, -- 42798  lbu a5,0(a1)
  0x00170713, -- 4279c  addi a4,a4,1
  0x00158593, -- 427a0  addi a1,a1,1
  0xfef70fa3, -- 427a4  sb a5,-1(a4)
  0xfee898e3, -- 427a8  bne a7,a4,42798 <memcpy+0xd0>
  0x00008067, -- 427ac  ret
  0xffc87313, -- 427b0  andi t1,a6,-4
  0x00658633, -- 427b4  add a2,a1,t1
  0x0005a683, -- 427b8  lw a3,0(a1)
  0x00458593, -- 427bc  addi a1,a1,4
  0x00478793, -- 427c0  addi a5,a5,4
  0xfed7ae23, -- 427c4  sw a3,-4(a5)
  0xfeb618e3, -- 427c8  bne a2,a1,427b8 <memcpy+0xf0>
  0x00670733, -- 427cc  add a4,a4,t1
  0xf66804e3, -- 427d0  beq a6,t1,42738 <memcpy+0x70>
  0x00064683, -- 427d4  lbu a3,0(a2)
  0x00170793, -- 427d8  addi a5,a4,1
  0x00d70023, -- 427dc  sb a3,0(a4)
  0xf517fce3, -- 427e0  bgeu a5,a7,42738 <memcpy+0x70>
  0x00164683, -- 427e4  lbu a3,1(a2)
  0x00270793, -- 427e8  addi a5,a4,2
  0x00d700a3, -- 427ec  sb a3,1(a4)
  0xf517f4e3, -- 427f0  bgeu a5,a7,42738 <memcpy+0x70>
  0x00264783, -- 427f4  lbu a5,2(a2)
  0x00f70123, -- 427f8  sb a5,2(a4)
  0x00008067, -- 427fc  ret
  0xff010113, -- 42800  addi sp,sp,-16
  0x00812623, -- 42804  sw s0,12(sp)
  0x02000413, -- 42808  li s0,32
  0x0005a383, -- 4280c  lw t2,0(a1)
  0x0045a283, -- 42810  lw t0,4(a1)
  0x0085af83, -- 42814  lw t6,8(a1)
  0x00c5af03, -- 42818  lw t5,12(a1)
  0x0105ae83, -- 4281c  lw t4,16(a1)
  0x0145ae03, -- 42820  lw t3,20(a1)
  0x0185a303, -- 42824  lw t1,24(a1)
  0x01c5a803, -- 42828  lw a6,28(a1)
  0x0205a683, -- 4282c  lw a3,32(a1)
  0x02470713, -- 42830  addi a4,a4,36
  0x40e607b3, -- 42834  sub a5,a2,a4
  0xfc772e23, -- 42838  sw t2,-36(a4)
  0xfe572023, -- 4283c  sw t0,-32(a4)
  0xfff72223, -- 42840  sw t6,-28(a4)
  0xffe72423, -- 42844  sw t5,-24(a4)
  0xffd72623, -- 42848  sw t4,-20(a4)
  0xffc72823, -- 4284c  sw t3,-16(a4)
  0xfe672a23, -- 42850  sw t1,-12(a4)
  0xff072c23, -- 42854  sw a6,-8(a4)
  0xfed72e23, -- 42858  sw a3,-4(a4)
  0x02458593, -- 4285c  addi a1,a1,36
  0xfaf446e3, -- 42860  blt s0,a5,4280c <memcpy+0x144>
  0x00058693, -- 42864  mv a3,a1
  0x00070793, -- 42868  mv a5,a4
  0x02c77863, -- 4286c  bgeu a4,a2,4289c <memcpy+0x1d4>
  0x0006a803, -- 42870  lw a6,0(a3)
  0x00478793, -- 42874  addi a5,a5,4
  0x00468693, -- 42878  addi a3,a3,4
  0xff07ae23, -- 4287c  sw a6,-4(a5)
  0xfec7e8e3, -- 42880  bltu a5,a2,42870 <memcpy+0x1a8>
  0xfff60793, -- 42884  addi a5,a2,-1
  0x40e787b3, -- 42888  sub a5,a5,a4
  0xffc7f793, -- 4288c  andi a5,a5,-4
  0x00478793, -- 42890  addi a5,a5,4
  0x00f70733, -- 42894  add a4,a4,a5
  0x00f585b3, -- 42898  add a1,a1,a5
  0x01176a63, -- 4289c  bltu a4,a7,428b0 <memcpy+0x1e8>
  0x00c12403, -- 428a0  lw s0,12(sp)
  0x01010113, -- 428a4  addi sp,sp,16
  0x00008067, -- 428a8  ret
  0x00008067, -- 428ac  ret
  0x40e88833, -- 428b0  sub a6,a7,a4
  0xfff80613, -- 428b4  addi a2,a6,-1
  0x00500693, -- 428b8  li a3,5
  0x00070793, -- 428bc  mv a5,a4
  0x00c6f863, -- 428c0  bgeu a3,a2,428d0 <memcpy+0x208>
  0x00b766b3, -- 428c4  or a3,a4,a1
  0x0036f693, -- 428c8  andi a3,a3,3
  0x00068e63, -- 428cc  beqz a3,428e8 <memcpy+0x220>
  0x0005c783, -- 428d0  lbu a5,0(a1)
  0x00170713, -- 428d4  addi a4,a4,1
  0x00158593, -- 428d8  addi a1,a1,1
  0xfef70fa3, -- 428dc  sb a5,-1(a4)
  0xfee898e3, -- 428e0  bne a7,a4,428d0 <memcpy+0x208>
  0xfbdff06f, -- 428e4  j 428a0 <memcpy+0x1d8>
  0xffc87313, -- 428e8  andi t1,a6,-4
  0x00658633, -- 428ec  add a2,a1,t1
  0x0005a683, -- 428f0  lw a3,0(a1)
  0x00458593, -- 428f4  addi a1,a1,4
  0x00478793, -- 428f8  addi a5,a5,4
  0xfed7ae23, -- 428fc  sw a3,-4(a5)
  0xfeb618e3, -- 42900  bne a2,a1,428f0 <memcpy+0x228>
  0x00670733, -- 42904  add a4,a4,t1
  0xf8680ce3, -- 42908  beq a6,t1,428a0 <memcpy+0x1d8>
  0x00064683, -- 4290c  lbu a3,0(a2)
  0x00170793, -- 42910  addi a5,a4,1
  0x00d70023, -- 42914  sb a3,0(a4)
  0xf917f4e3, -- 42918  bgeu a5,a7,428a0 <memcpy+0x1d8>
  0x00164683, -- 4291c  lbu a3,1(a2)
  0x00270793, -- 42920  addi a5,a4,2
  0x00d700a3, -- 42924  sb a3,1(a4)
  0xf717fce3, -- 42928  bgeu a5,a7,428a0 <memcpy+0x1d8>
  0x00264783, -- 4292c  lbu a5,2(a2)
  0x00f70123, -- 42930  sb a5,2(a4)
  0xf6dff06f, -- 42934  j 428a0 <memcpy+0x1d8>
  -- memset
  0x00f00313, -- 42938  li t1,15
  0x00050713, -- 4293c  mv a4,a0
  0x02c37e63, -- 42940  bgeu t1,a2,4297c <memset+0x44>
  0x00f77793, -- 42944  andi a5,a4,15
  0x0a079063, -- 42948  bnez a5,429e8 <memset+0xb0>
  0x08059263, -- 4294c  bnez a1,429d0 <memset+0x98>
  0xff067693, -- 42950  andi a3,a2,-16
  0x00f67613, -- 42954  andi a2,a2,15
  0x00e686b3, -- 42958  add a3,a3,a4
  0x00b72023, -- 4295c  sw a1,0(a4)
  0x00b72223, -- 42960  sw a1,4(a4)
  0x00b72423, -- 42964  sw a1,8(a4)
  0x00b72623, -- 42968  sw a1,12(a4)
  0x01070713, -- 4296c  addi a4,a4,16
  0xfed766e3, -- 42970  bltu a4,a3,4295c <memset+0x24>
  0x00061463, -- 42974  bnez a2,4297c <memset+0x44>
  0x00008067, -- 42978  ret
  0x40c306b3, -- 4297c  sub a3,t1,a2
  0x00269693, -- 42980  slli a3,a3,0x2
  0x00000297, -- 42984  auipc t0,0x0
  0x005686b3, -- 42988  add a3,a3,t0
  0x00c68067, -- 4298c  jr 12(a3)
  0x00b70723, -- 42990  sb a1,14(a4)
  0x00b706a3, -- 42994  sb a1,13(a4)
  0x00b70623, -- 42998  sb a1,12(a4)
  0x00b705a3, -- 4299c  sb a1,11(a4)
  0x00b70523, -- 429a0  sb a1,10(a4)
  0x00b704a3, -- 429a4  sb a1,9(a4)
  0x00b70423, -- 429a8  sb a1,8(a4)
  0x00b703a3, -- 429ac  sb a1,7(a4)
  0x00b70323, -- 429b0  sb a1,6(a4)
  0x00b702a3, -- 429b4  sb a1,5(a4)
  0x00b70223, -- 429b8  sb a1,4(a4)
  0x00b701a3, -- 429bc  sb a1,3(a4)
  0x00b70123, -- 429c0  sb a1,2(a4)
  0x00b700a3, -- 429c4  sb a1,1(a4)
  0x00b70023, -- 429c8  sb a1,0(a4)
  0x00008067, -- 429cc  ret
  0x0ff5f593, -- 429d0  zext.b a1,a1
  0x00859693, -- 429d4  slli a3,a1,0x8
  0x00d5e5b3, -- 429d8  or a1,a1,a3
  0x01059693, -- 429dc  slli a3,a1,0x10
  0x00d5e5b3, -- 429e0  or a1,a1,a3
  0xf6dff06f, -- 429e4  j 42950 <memset+0x18>
  0x00279693, -- 429e8  slli a3,a5,0x2
  0x00000297, -- 429ec  auipc t0,0x0
  0x005686b3, -- 429f0  add a3,a3,t0
  0x00008293, -- 429f4  mv t0,ra
  0xfa0680e7, -- 429f8  jalr -96(a3)
  0x00028093, -- 429fc  mv ra,t0
  0xff078793, -- 42a00  addi a5,a5,-16
  0x40f70733, -- 42a04  sub a4,a4,a5
  0x00f60633, -- 42a08  add a2,a2,a5
  0xf6c378e3, -- 42a0c  bgeu t1,a2,4297c <memset+0x44>
  0xf3dff06f, -- 42a10  j 4294c <memset+0x14>
  -- exit
  0xff010113, -- 42a14  addi sp,sp,-16
  0x00812423, -- 42a18  sw s0,8(sp)
  0x00112623, -- 42a1c  sw ra,12(sp)
  0x00000793, -- 42a20  li a5,0
  0x00050413, -- 42a24  mv s0,a0
  0x00078863, -- 42a28  beqz a5,42a38 <exit+0x24>
  0x00000593, -- 42a2c  li a1,0
  0x00000097, -- 42a30  auipc ra,0x0
  0x000000e7, -- 42a34  jalr zero # 0 <calc_in-0x100>
  0x00c000ef, -- 42a38  jal 42a44 <__libc_fini_array>
  0x00040513, -- 42a3c  mv a0,s0
  0xc6dff0ef, -- 42a40  jal 426ac <_exit>
  -- __libc_fini_array
  0xff010113, -- 42a44  addi sp,sp,-16
  0x00812423, -- 42a48  sw s0,8(sp)
  0x00000793, -- 42a4c  li a5,0
  0x00000413, -- 42a50  li s0,0
  0x40f40433, -- 42a54  sub s0,s0,a5
  0x00912223, -- 42a58  sw s1,4(sp)
  0x00112623, -- 42a5c  sw ra,12(sp)
  0x40245493, -- 42a60  srai s1,s0,0x2
  0x02048063, -- 42a64  beqz s1,42a84 <__libc_fini_array+0x40>
  0xffc40413, -- 42a68  addi s0,s0,-4
  0x00f40433, -- 42a6c  add s0,s0,a5
  0x00042783, -- 42a70  lw a5,0(s0)
  0xfff48493, -- 42a74  addi s1,s1,-1
  0xffc40413, -- 42a78  addi s0,s0,-4
  0x000780e7, -- 42a7c  jalr a5
  0xfe0498e3, -- 42a80  bnez s1,42a70 <__libc_fini_array+0x2c>
  0x00000793, -- 42a84  li a5,0
  0x00078e63, -- 42a88  beqz a5,42aa4 <__libc_fini_array+0x60>
  0x00812403, -- 42a8c  lw s0,8(sp)
  0x00c12083, -- 42a90  lw ra,12(sp)
  0x00412483, -- 42a94  lw s1,4(sp)
  0x01010113, -- 42a98  addi sp,sp,16
  0x00000317, -- 42a9c  auipc t1,0x0
  0x00000067, -- 42aa0  jr zero # 0 <calc_in-0x100>
  0x00c12083, -- 42aa4  lw ra,12(sp)
  0x00812403, -- 42aa8  lw s0,8(sp)
  0x00412483, -- 42aac  lw s1,4(sp)
  0x01010113, -- 42ab0  addi sp,sp,16
  0x00008067] -- 42ab4  ret

end Calc
