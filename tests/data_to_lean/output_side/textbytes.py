#!/usr/bin/env python3
"""textbytes.py TOKENIZER.json OUT.bin   the first 16 bytes of the spelling of each text token (numbers 0 to 248,319), padded with zeros.
The token list is read as data.  In the byte alphabet of the tokenizer every byte is written as one visible character; added tokens are plain text.
Tokens whose name begins with "<|reserved_" are fillers without a spelling."""
import json
import sys

src, out = sys.argv[1:3]
t = json.load(open(src, encoding="utf-8"))
visible = [*range(33, 127), *range(161, 173), *range(174, 256)]
char = {chr(b): b for b in visible}
n = 0
for b in range(256):
    if b not in visible:
        char[chr(256 + n)] = b
        n += 1
assert len(char) == 256
rows = {}
for s, i in t["model"]["vocab"].items():
    assert i not in rows
    rows[i] = bytes(char[ch] for ch in s) if all(ch in char for ch in s) else s.encode()
odd = sum(not all(ch in char for ch in s) for s in t["model"]["vocab"])
fill = 0
for a in t["added_tokens"]:
    if a["id"] < 248320:
        filler = a["content"].startswith("<|reserved_")
        fill += filler
        rows[a["id"]] = b"" if filler else a["content"].encode()
assert sorted(rows) == list(range(248320)), "a number without a token"
with open(out, "wb") as f:
    for i in range(248320):
        f.write(rows[i][:16].ljust(16, b"\0"))
print("text tokens", len(rows), "fillers", fill, "not in the byte alphabet", odd, "longer than 16 bytes", sum(len(b) > 16 for b in rows.values()))
