# A program that adds, proven as far as the text on the screen

`sum.s` is a program of 107 RISC-V instructions for the chat program that comes with the model. When the language model closes a tool call, the program reads the text of the call, adds the numbers in it, and prints the answer in the same frame as the calculator of the model. If the call holds no plain sum, it prints `error`.

**What it reads.** The expression of a call is what stands behind the second `>` up to the next `<`; in the form that the chat asks for, `<function=calc>`, `<parameter=expression>` and then `123 + 456`. A plain sum is one or more numbers of decimal digits, of any length that fits into 80 tokens, with plus signs between them. Blanks and line ends may stand around a number. Everything else is an error: `1000 - 1`, `2 * 3`, `1.5`, `1,000`, `12 34`, `1 +`.

**How it works.** The listing has four parts.
1. Find the expression and copy its characters into cells of the memory.
2. Go over them from the last to the first, and add each digit to the cell of its place: units to cell 0, tens to cell 1, and so on. A plus sign goes back to cell 0.
3. Go over the cells from the units on, leave one digit in each, and carry the rest to the next.
4. Print the digits from the top, without zeros in front.

**What is proven.** The files are `ChatSum.lean`, `ChatTotal.lean`, `ChatOnce.lean` and the folder `Adder`. All of it holds in every run of the chat program, for every library that fits the assumptions and every text of the language model whose first token does not close a tool call.
- `sum_serves`: behind every tool call of at most 80 tokens stands the reply of the program, or, while the program is still at work, the beginning of it. From the closing tag of the call until the reply is complete, the processor writes at most 3,100 + 126 n tokens, where n is the number of characters that it keeps of the call (of each token the first 16).
- `sum_total`: a call with at most 450 characters is answered after at most 59,800 tokens. The chat program stops an answer after 60,000 tokens of the processor, those of all its calls together. In tests with random calls the processor wrote at most 8,866 tokens for a call.
- `sum_no_fault`: no fault stands among the tokens of the processor. (A fault could be read from the list of tokens, not from the text that the user sees: there only a new line would end the reply.)
- `reply_right`: the reply holds the right sum, or `error` if there is no plain sum. So it never holds a wrong number.
- `reply_two`: for `a+b` and `a + b` the reply holds the decimal digits of the sum of `a` and `b`.
- `sum_once`: such runs exist. For every call of at most 80 tokens there is a run in which the user reads the call and the whole reply, and all conditions of the theorems hold.

**The files here.** `sum.s` with comments, `sum.elf` for the option `--firmware` of the chat program, and `sum.lst`, the same as the assembler sees it. It was made with

    riscv64-unknown-elf-gcc -march=rv32im_zba -mabi=ilp32 -nostdlib -nostartfiles -Wl,-n -Wl,-Ttext=0x40000 -Wl,-e,0x40000 -o sum.elf sum.s

and `riscv64-unknown-elf-strip --strip-all --remove-section=.riscv.attributes sum.elf`. `words_to_lean.py sum.elf sum.s Program.lean` writes the file `Adder/Program.lean`, which holds the 107 words that the theorems speak of; `decoded_to_lean.py Program.lean Decoded.lean` writes their decoded form, which Lean checks.
