"""chat_ten.py AUTHOR MODEL FIRMWARE OUT.json [slow]: ten questions through the author's chat program (chipformer/rv/chat.py, unchanged) with another program in the processor

For each question the lines of chat.py's own main(): the program is run to its first stop, loaded, and every token is compared with the reference machine while it is made.  The model is loaded once."""
import json
import re
import sys

sys.path.insert(0, sys.argv[1])
from chipformer.rv import bridge as BR  # noqa: E402
from chipformer.rv import calc, elf, ref  # noqa: E402
from chipformer.rv.chat import RvChat  # noqa: E402

firmware = sys.argv[3]
chat = RvChat(sys.argv[2], fast=len(sys.argv) < 6)
ASK = ["123456789 * 987654321", "17 + 25", "1000 - 1", "98765432109876543210 // 12345678901", "2 ** 100", "gcd(123456789012, 987654321098)", "84 / 18 + 5 / 6", "1.25 * -3.5 + 0.1", "(12345 * 678 - 9) % 1001", "7 / 0"]
res = []
for e in ASK:
    m, m2 = (ref.Machine.from_program(elf.program(firmware)) for _ in range(2))
    BR.park(m), BR.park(m2)
    ids = chat.prompt_ids([{"role": "user", "content": f"Use calc: what is {e}?"}])
    lock = BR.Session(chat.T, m2)
    lock.history(ids)
    r = chat.generate(ids, m, 600, check_head=True, lock=lock)
    text = chat.text_of(r["tokens"])
    calls = re.findall(r"<parameter=expression>\n(.*?)\n</parameter>.*?<tool_response>\n(.*?)\n</tool_response>", text, re.S)
    ok = [calc.expected(c.replace("\n", "")).strip() == a for c, a in calls]
    res.append({"question": e, "calls": calls, "as Python": ok, "machine tokens": r["chip_tokens"], "text tokens": r["text_tokens"], "seconds": round(r["seconds"], 1), "first different token": r["lock_error"], "head mismatches": r["head_mismatch"], "text": text})
    print(e, "|", calls, ok, r["chip_tokens"], "machine tokens", r["text_tokens"], "text tokens", f"{r['seconds']:.0f} s", "difference:", r["lock_error"], flush=True)
json.dump(res, open(sys.argv[4], "w"), indent=1)
