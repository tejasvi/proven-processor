"""How many results of operations the runs at words and at tokens of the processor have: the last line of each file counts my own comparisons too (order of the operators, original columns, zeros that are put back); they are taken off here.
usage: python3 results.py DATA_DIR"""
import re, sys
MINE = ("order of the operators", "layers with exactly 86 operators", "norm: the own numbers of the word go in as stored", "norm: numbers in the norm", "norm: mean, the same as without the own numbers", "stream: the original columns stay as stored",
        "code columns: the next token is the recorded one", "compact: rows of 0 put back", "fast: rows of 0 put back")
FILES = (("at words, L4", ("words_l4_compact", "words_l4_library", "long_l4_compact", "long_l4_library")), ("at words, EPYC", ("words_epyc_compact", "words_epyc_library", "words_epyc_library_2", "long_epyc_compact", "long_epyc_library")),
         ("at tokens of the processor, L4", ("lines_l4_fast_W", "lines_l4_fast_call200")))
total = {}
for where, files in FILES:
    for f in files:
        t = open(f"{sys.argv[1]}/{f}.txt").read()
        n, wrong = {}, 0
        for m in re.finditer(r"(?m)^(.+?) +([\d,]+) numbers, wrong (\d+);", t):
            n[m.group(1).strip()] = int(m.group(2).replace(",", "")); wrong += int(m.group(3))
        last = int(re.search(r"(?m)^all ([\d,]+) wrong 0", t).group(1).replace(",", ""))
        assert sum(n.values()) == last and wrong == 0, f
        results = last - sum(n.get(k, 0) for k in MINE)
        w = re.search(r"words of the language model (\d+) closing tags (\d+) printed characters and new lines (\d+)", t)
        print(f"{f + '.txt':28s} {where:32s} results of operations {results:>15,}  wrong 0" + (f"  tokens of the text {sum(map(int, w.groups()))}" if w else "") + f"  (last line of the file {last:,})")
        total[where] = total.get(where, 0) + results
for k, v in total.items():
    print(f"sum {k}: {v:,}")
print(f"sum at words, both machines: {sum(v for k, v in total.items() if 'words' in k):,}")
