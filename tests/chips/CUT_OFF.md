# The block addition of a matrix unit is a sum in 32 bits

**What is shown.** NVIDIA's matrix units add up to 16 products and the sum that runs so far in one go. All numbers are cut off at the same place, the cut numbers are added exactly, and the result is cut to 24 bits. Our assumption on sums (`Sum32 Op32` in
Lib32.lean) speaks of additions of two numbers at a time, each of them right where 24 bits are enough and otherwise off by at most one part in 2^23. Every result of the block addition is also the result of such a chain. In Lean (`proofs/src/Chip/LibBlock.lean`, `LibBlockRange.lean`, `LibUnit16.lean`; three standard axioms):
`Sum32.block` for cutting and rounding in any direction, `blockAdd_sum` for the published unit itself, `unitRow_row` for a whole row that such a unit computes block after block: rounded to 16 bits it is a `LibRow`, with the limits of the format, if no product that is not 0 is smaller than 2^-100
(the machine's are not below 2^-87).

**The unit** (published for the A100, Ada cards such as the L4, H100 and B200: Khattak and Mikaitis, arXiv:2512.07004; on our L4 it gave every one of 3,072,000 rows with six to nine products and two or more tokens in a call, `results/l4_many.json`; the smallest matrix was computed in pieces with 64 and 512 tokens, and the sums of the pieces added to nearest). Let 2^E be the greatest power of two in the numbers that are added. The place
is u = 2^(E-24) on the A100 and Ada (8 products) and 2^(E-25) on the H100 and B200 (16 products).

**Proof.**
1. *Who loses digits.* A product of two 16-bit numbers has at most 16 significant bits. If it has a digit below u, it is smaller than 2^15 u. The running sum c has at most 24 bits. If it has a digit below u, it is smaller than 2^23 u. The greatest number m
   is at least 2^24 u and loses nothing.
2. *The products.* Start with m and add the products that lose digits, one after the other, each time giving the sum without the lost digits. With at most 16 of them every partial sum keeps a size above 2^23 u. So one part in 2^23 of it is more than u, and
   the loss is less than u. And the true sum has a digit below u, so at this size it has more than 24 bits: the machine is allowed to be off.
3. *The running sum* comes next. The same holds, unless m + c has become smaller than 2^23 u. That is possible only when c takes away almost half of m. Then c has exactly one digit below u, and its loss is u/2. In this case the last product takes over the loss
   of c: together they are off by less than 1.5 u, and one part in 2^23 of that partial sum is more than 1.8 u. After that c is added exactly.
4. *The others* lose nothing and are added exactly.
5. *The cut to 24 bits at the end* belongs to the last addition. If this is an exact one, the cut alone is one part in 2^23 at most. If it is one of the lossy steps, both losses come together: the sum is a whole number of places u, so the last cut takes at most
   a step of the 24-bit numbers less one u, and with the loss of less than u it stays below one step.

**Why the assumption says "off by at most one part in 2^23" and not "a number with 24 bits".** The smallest case: three products in one row, 1.5, 1.5 x 2^-24 and -1.5. On the L4, in units of 2^-24:

| tokens in one call | result | with 24-bit partial sums possible |
|---|---|---|
| 1 | 1.5 or 2 | 0, 1.5, 2, 4 |
| 2, 4, 8, 64 | 1 or 0 | 0, 1.5, 2, 4: **not 1** |

The unit cuts 1.5 x 2^-24 to 1 x 2^-24, one place behind the last digit that a 24-bit number between 1 and 2 can have. Its partial sum 1.5 + 2^-24 has 25 bits. An assumption that every rounded partial sum is a 32-bit number would be false for this card.

**What is not covered.** A unit that cuts one place earlier, at 2^(E-23), as published for the V100 (4 products). Partial sums kept in 16 bits: PyTorch allows them on cards by default, and our L4 then used them with 64 and 512 tokens in one call (not with 1 and 8); one kernel uses them on ARM processors.
Numbers outside the range of the format.
