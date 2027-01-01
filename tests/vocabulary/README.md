# The words of the vocabulary

The chat theorem is about tokens: the language model writes them, and the processor keeps of each one what stands in its row of the published file. A user sees characters. `vocabulary.py` compares the two for all 248,320 tokens of the ordinary text, and answers four questions from the model file and its tokenizer.

| question | answer |
|---|---|
| How large are the numbers that a word brings along in the 2,560 original columns? | at most 0.1923828125 in absolute value; the squares of one row add up to at most 1.1905; none is infinite or undefined |
| Does the file hold the first 16 bytes of every token, as the tokenizer shows it? | yes, for all 248,070 tokens that have a text. The other 250 are placeholders, `<\|reserved_0\|>` to `<\|reserved_249\|>`; their rows are empty |
| What is lost of longer tokens? | 6,881 tokens have more than 16 bytes. None loses a digit or a sign `<`. One token is a row of 32 plus signs and loses 16 of them. Two special tokens, `<\|object_ref_start\|>` and `<\|object_ref_end\|>`, lose their `>` |
| Can other tokens show the same characters as the tags of a tool call? | yes. `<`, `tool`, `_call`, `>` are four ordinary tokens and look like the special token `<tool_call>`. Only the special tokens open and close a call for the processor |

**What this means for a sum.** Take a call without the 252 special tokens named above. If the expression on the screen is a plain sum, the program gets a plain sum with the same value: a longer token inside such an expression can only consist of blanks and line ends, and 16 of them are kept. The other way round there is a small difference. Five tokens are long rows of blanks with a tab or a carriage return at the end, which the program does not see, and it skips a byte 0. Then it adds the numbers, although a strict reader would say that the text has another character in it.

400,000 random calls say the same: 123,069 were plain sums on the screen, and where the program got something else, in 21,145 of them, one of the 252 special tokens stood in the call.

    python3 vocabulary.py MODEL_DIR results/vocabulary.json > results/vocabulary.txt

MODEL_DIR is the folder of the published model file. The program needs numpy and transformers and runs for about a minute and a half. It uses nothing of the processor's own software: it finds the 128 columns that hold the text by comparing, and each of the 128 bits has exactly one column that agrees with it at all tokens.
