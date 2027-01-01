"""chat_sums.py AUTHOR MODEL FIRMWARE OUT.json [other]     the questions of questions.py through the author's chat program (chipformer/rv/chat.py, unchanged) with another program in the processor

For each question the lines of chat.py's own main(): the program is run to its first stop, loaded, and every token is compared with the reference machine while it is made.  The model is loaded once.
With `other` the five questions that are no plain sums.  Asked of each answer: is it the sum of the numbers in the call; does the call hold the numbers of the question; does the text behind it name the right result."""
import hashlib
import json
import re
import sys

sys.path.insert(0, sys.argv[1])
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import elf, ref  # noqa: E402
from chipformer.rv.chat import RvChat  # noqa: E402

import questions as Q  # noqa: E402

firmware, other = sys.argv[3], sys.argv[5:] == ["other"]
chat = RvChat(sys.argv[2], fast=True)
TCO, TCC = chat.T.TCO, chat.T.TCC
res = []
for n, entry in enumerate(Q.OTHER if other else Q.SUMS, 1):
    m, m2 = (ref.Machine.from_program(elf.program(firmware)) for _ in range(2))
    BR.park(m), BR.park(m2)
    ids = chat.prompt_ids([{"role": "user", "content": entry[0]}])
    lock = BR.Session(chat.T, m2)
    lock.history(ids)
    r = chat.generate(ids, m, 600, check_head=True, lock=lock)
    said = [i for i in r["tokens"] if i < chat.v0]
    sizes = [said.index(TCC, i) - i - 1 for i, t in enumerate(said) if t == TCO and TCC in said[i:]]                    # tokens of each call
    text = chat.text_of(r["tokens"])
    calls = re.findall(r"<parameter=expression>\n(.*?)\n</parameter>.*?<tool_response>\n(.*?)\n</tool_response>", text, re.S)
    end = text.rsplit("</think>", 1)[-1]
    numbers = set(re.sub(r"(?<=\d),(?=\d{3})", "", end).replace("**", " ").split())
    named = lambda v: any(re.sub(r"\D+$", "", w) == str(v) or w.strip("*.,:;()=") == str(v) for w in numbers)
    d = {"question": entry[0], "calls": calls, "tokens of the calls": sizes, "machine tokens": r["chip_tokens"], "text tokens": r["text_tokens"], "seconds": round(r["seconds"], 1),
         "first token that differs from the reference machine": r["lock_error"], "head mismatches": r["head_mismatch"], "text": text}
    if other:
        d |= {"right": entry[2]}
        say = " | ".join(f"{c!r} gives {a!r}" for c, a in calls) + f"   right is {entry[2]}"
    else:
        want = [sum(x) for x in entry[1]]
        d |= {"plain sums": [Q.plain(c) for c, _ in calls], "sum of the call": [a == Q.read(c) for c, a in calls], "numbers of the question": [a for _, a in calls] == [str(v) for v in want], "named in the text": [named(v) for v in want]}
        say = " | ".join(f"{c!r} = {a}" for c, a in calls) + f"   sums {d['sum of the call']} plain {d['plain sums']} as asked {d['numbers of the question']} named {d['named in the text']}"
    res.append(d)
    print(f"{n:2d} {entry[0][:60]!r}: {say}; call {sizes} tokens, {r['chip_tokens']} machine, {r['text_tokens']} text, {r['seconds']:.0f} s, difference: {r['lock_error']}", flush=True)
json.dump({"firmware": firmware.split("/")[-1], "sha256 of the firmware": hashlib.sha256(open(firmware, "rb").read()).hexdigest(), "results": res}, open(sys.argv[4], "w"), indent=1)
ok = [x for x in res if x["first token that differs from the reference machine"] is None and not x["head mismatches"]]
print(f"{len(ok)} of {len(res)} questions: every token of the processor as the reference machine says")
if not other:
    print(f"{sum(all(x['sum of the call']) and bool(x['calls']) for x in res)} of {len(res)}: every answer is the sum of the numbers in its call; {sum(x['numbers of the question'] for x in res)}: and these are the numbers asked for; "
          f"{sum(all(x['named in the text']) for x in res)}: the text behind names every result")
