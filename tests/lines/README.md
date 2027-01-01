# The definition in Lean, line by line, against the library

The theorem speaks about a run that is defined in Lean, line by line after the published layer code (`../../proofs/src/Chip/LibStep.lean`, `LibNorm.lean`, `LibSampler.lean`, `LibRun.lean`). These two programs do the same lines one after the other as
single operations, run the library's own functions on the same numbers, and compare the results bit for bit. That the lines stand in the order of the code for a whole token was seen in a trace of every operation that
PyTorch executes (`../checker/`).

| program | what it compares |
|---|---|
| `step_lines.py OUT.json [--device cpu\|cuda] [--trials N] [--seed N]` | the recurrent step: query, key, value and state in, state and read out; every line of `StepLines` with whole-number arithmetic |
| `norm_choice_lines.py OUT.json [--device cpu\|cuda] [--trials N] [--choices N] [--seed N]` | both norms of the layers, and the choice of the token from 478,656 scores (temperature and softmax) |

Both need torch and transformers 5.27.1, no model file, and a few minutes.

## Results

PyTorch 2.9.1, on an NVIDIA L4 and two x86 processors (the step on an AMD EPYC, norms and choice on an Intel Cascade Lake), there on the library's three code paths (AVX-512, AVX2, plain). No line failed.

| part | comparisons | different |
|---|---|---|
| recurrent step, new state | 24,576,000 numbers in 1,500 random steps (250 on the L4) | 0 |
| recurrent step, what is read | 192,000 numbers | 0 |
| norms | 19,660,800 numbers in 9,600 random vectors (2,400 on the L4) | 0 |
| choice, on the L4 | 200 choices, 95,731,200 numbers; bit for bit, with PyTorch's own exponential | 0 |
| choice, on the processor | the same numbers on each code path; the results agree up to the last two bits of the exponential, which its vector routine computes in another way than the single call | 0 outside this bound |

The definition allows two forms of a division by a number that is the same for a whole tensor, because both occur: the quotient rounded once, and the product with the rounded inverse. The mean of 3,968 squares and the division by the temperature are quotients on
the processor and products on the card. In the last step of the softmax it is the other way round (`forms` in the result files).
