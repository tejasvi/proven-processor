"""Do the rows of the 248,320 text tokens in the published file hold the first 16 bytes of each token, as the tokenizer of the model spells it?  And: which tokens are longer, and could a cut token change an expression that is added up?
usage: python3 text_bytes.py AUTHOR_DIR MODEL11_DIR INFO_DIR SLOTS"""
import json, struct, sys
import numpy as np
sys.path.insert(0, sys.argv[1])
from pathlib import Path
from chipformer.rv import bridge as BR
T = BR.Text(Path(sys.argv[3]) / "tokenizer.json")
slots = json.loads(open(sys.argv[4]).readline())
p = sys.argv[2] + "/model.safetensors"
with open(p, "rb") as f:
    n = struct.unpack("<Q", f.read(8))[0]
    h = json.loads(f.read(n))
k = next(x for x in h if x.endswith("embed_tokens.weight"))
E = np.memmap(p, dtype="<u2", mode="r", offset=8 + n + h[k]["data_offsets"][0], shape=tuple(h[k]["shape"]))
R = np.array(E[:248320, 2560:])[:, slots]
print("patterns in the 128 columns:", [hex(x) for x in np.unique(R)])
B = np.packbits((R != 0), axis=1, bitorder="little")
W = np.array([np.frombuffer(T.row_bytes(q), dtype=np.uint8) for q in range(248320)])
bad = (B != W).any(1)
print("text rows", len(B), "with other bytes than the tokenizer's", int(bad.sum()), [int(x) for x in np.nonzero(bad)[0][:10]], "; rows without any byte", int((~B.any(1)).sum()))
long = [q for q in range(248320) if len(T.bytes[q]) > 16]
ok = set(b"0123456789+ \n")
sus = [q for q in long if set(T.bytes[q][:16]) <= ok and not set(T.bytes[q]) <= ok]
num = [q for q in long if set(T.bytes[q]) <= ok and set(T.bytes[q][16:]) - set(b" \n")]
mark = [q for q in long if (b"<" in T.bytes[q]) or (b">" in T.bytes[q])]
print("tokens of more than 16 bytes", len(long), "; whose first 16 bytes could stand in a sum while the rest could not", sus[:10], "; whose cut-off part holds a digit or a plus sign", num[:10], "; with < or >", len(mark), [T.bytes[q] for q in mark[:12]])
zero = [q for q in range(248320) if 0 in T.bytes[q]]
print("tokens with a byte 0", zero[:10], "; tokens with digits and something else", sum(any(48 <= b < 58 for b in T.bytes[q]) and not all(48 <= b < 58 for b in T.bytes[q]) for q in range(248320)), "; longest run of digits in one token", max(len(T.bytes[q]) for q in range(248320) if T.bytes[q].isdigit()))
