"""The first 16 UTF-8 bytes of every text token, from the tokenizer file (byte-level alphabet).   python text_bytes.py tokenizer.json OUT.npy"""
import json
import sys

import numpy as np

t = json.load(open(sys.argv[1], encoding="utf-8"))
keep = [b for b in range(256) if 33 <= b <= 126 or 161 <= b <= 172 or 174 <= b <= 255]
letter = {chr(b): b for b in keep}
letter.update({chr(256 + i): b for i, b in enumerate(b for b in range(256) if b not in set(keep))})
rows = np.zeros((248320, 16), dtype=np.uint8)
for s, i in t["model"]["vocab"].items():
    if i < len(rows):
        b = bytes(letter[c] for c in s) if all(c in letter for c in s) else s.encode()
        rows[i, :len(b[:16])] = list(b[:16])
for a in t["added_tokens"]:
    if a["id"] < len(rows):
        b = a["content"].encode()[:16]
        rows[a["id"]] = 0
        rows[a["id"], :len(b)] = list(b)
np.save(sys.argv[2], rows)
print(rows.shape, bytes(rows[248058]), bytes(rows[198]), bytes(rows[1000]))
