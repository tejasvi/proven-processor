"""on_reference.py AUTHOR TOKENIZER FIRMWARE     the sums of questions.py on the author's reference machine, without the model: every call as the model should write it, in one conversation

Prints for each call its number of tokens, the steps and the answer that the user would read."""
import re
import sys

sys.path.insert(0, sys.argv[1])
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import elf, ref  # noqa: E402

import questions as Q  # noqa: E402

T = BR.Text(sys.argv[2])
m = ref.Machine.from_program(elf.program(sys.argv[3]))
BR.park(m)
s = BR.Session(T, m)
bad = calls = 0


def call(text):
    """(tokens of the call, records of the run, what the user reads between the two marks)"""
    ids = T.encode(f"\n<function=calc>\n<parameter=expression>\n{text}\n</parameter>\n</function>\n")
    k = len(s.toks)
    s.qwen([T.TCO] + ids + [T.TCC])
    shown = T.decode_bytes(s.runs[-1]).decode(errors="replace")
    a = re.search(r"<tool_response>\n(.*?)\n</tool_response>", shown, re.S)
    return len(ids), len(s.toks) - k - len(ids) - 2, a.group(1) if a else repr(shown)


for q, parts in Q.SUMS:
    for numbers in parts:
        for text in (" + ".join(map(str, numbers)), "+".join(map(str, numbers))):
            n, run, a = call(text)
            calls += 1
            bad += a != str(sum(numbers))
            print(f"{n:3d} tokens {run:6d} tokens of the run  {text[:70]:70s} = {a}{'' if a == str(sum(numbers)) else '   WRONG, right is ' + str(sum(numbers))}")
for text in ("007 + 08 + 09", "1,250,000 + 375,500 + 89,999"):
    n, run, a = call(text)
    calls += 1
    bad += a != Q.read(text)
    print(f"{n:3d} tokens {run:6d} tokens of the run  {text[:70]:70s} = {a}")
print(f"{calls} plain sums in one conversation, {bad} wrong\n\nno plain sums:")
for q, text, right in Q.OTHER:
    n, run, a = call(text)
    print(f"{n:3d} tokens {run:6d} tokens of the run  {text[:70]:70s} = {a}   right is {right}")
