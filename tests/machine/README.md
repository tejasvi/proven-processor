# Test your machine against Table 1

    python check_machine.py

Table 1 of the paper lists what the theorem assumes about a machine: how the library adds the products of a row, that single operations give the nearest 32-bit number, and a few values of five functions. This program tries each line with the PyTorch that it finds, on the graphics card if there is one, else on the processor. The last line says `NO VIOLATION OF TABLE 1 FOUND`, or `VIOLATION OF TABLE 1` with the line of the table, the first case, and what has helped elsewhere. No such test can try every sum of products, so the first answer is no proof that the machine does what the table says. It takes about a minute and needs PyTorch and numpy. `--full` tries every input of the functions and takes one to four minutes; `--many` adds calls with several tokens at once, which the theorem does not cover; `--no-onednn` and `--sum16 on|off` try the two settings of PyTorch that matter.

For the sums the program makes rows with 2 to 5 products, goes through all orders of adding, and asks whether the result is one that Table 1 allows (`sums.py`). With the files `circuit.npz` and `recorded_inputs.npz` of the data record it also takes the stored rows of the processor in the model. Everything else is in `operations.py`. It also tries results below 2^-126, where a layer only has to give something as small, but the choice of the token needs the nearest number of the format; a library that replaces small results by 0 fails there. Two faults are planted at the start, partial sums in 16 bits and a sum that is cut off; if one of them is not noticed, the program stops. The last two lines of the table, on random drawing and on unused numbers, are not tested, only explained.

| machine | setting | time | answer | results that violate the table |
|---|---|---|---|---|
| NVIDIA L4 | as found | 46 s | no violation found | 0 of 751,848,389 |
| NVIDIA L4 | `--full --many` | 230 s | no violation found | 0 of 13,353,755,591; with several tokens in one call 194,790 of 8,601,600 rows, from 64 tokens on |
| AMD EPYC 9B14, 12 threads | as found | 30 s | no violation found | 0 of 751,734,071 |
| Intel Cascade Lake, 4 threads | as found | 51 s | no violation found | 0 of 751,734,071 |
| ARM Neoverse-V2, 8 threads, PyTorch 2.9.1 | as found | 27 s | violation: sum of products | 722,976 of 7,373,960 sums |
| the same | `--no-onednn --full` | 98 s | no violation found | 0 of 13,354,275,119 |
| the same, PyTorch 2.12.0 | `--many` | 50 s | no violation found | 0 of 751,734,071; with several tokens in one call 1,910,586 of 8,601,600 rows, from 2 tokens on |
| the same, PyTorch 2.14.0 | `--full --many` | 84 s | no violation found | 0 of 13,354,275,119, several tokens included |
| the same, PyTorch 2.16.0 | `--full --many` | 67 s | no violation found | 0 of 13,354,275,119, several tokens included |

(PyTorch 2.9.1 where no other version is named. The whole outputs are in `results/`; another program ran on the L4 and its processor at the same time.)

On the ARM chip the short rows alone show the fault: 710,559 of the 3,072,000 short rows of matrices, nearly one in four, give a result that Table 1 forbids. The library adds in blocks of about 660 columns and stores the sum between them in 16 bits, so only rows whose products lie in different blocks can go wrong; in half of the rows the products stand close together. Of the 3,040,392 stored rows that were tried only gate rows are wrong, 12,417 of 1,081,680. `imitate.py` runs the same test on an imitation of this fault on any machine; it gives the same 12,417. PyTorch 2.12 and 2.13 take another routine for a single token, and only for that; from 2.14 on the cause is repaired (`../rules/FINDING_ROWS_ARM.md`).

`results/sums_neoverse_v2*.json` is a longer search for forbidden sums on the ARM chip, the one that was made on the other three chips (`sums.py` of the folder on the chips): 2,017,636 of 9,216,000 rows as the chip comes with PyTorch 2.9.1, none with oneDNN switched off, none with PyTorch 2.16.0.
