"""The token that the machine prints for character p, by the formula `charTok` of the statement, against the tokenizer of the published model: does the user see this character?   usage: python3 printed.py AUTHOR_DIR INFO_DIR"""
import sys
sys.path.insert(0, sys.argv[1])
from pathlib import Path
from chipformer.rv import bridge as BR
from tokenizers import Tokenizer
T = BR.Text(Path(sys.argv[2]) / "tokenizer.json")
K = Tokenizer.from_file(str(Path(sys.argv[2]) / "tokenizer.json"))
def char_tok(p):
    return p + 188 if p < 33 else p - 33 if p < 127 else p + 94 if p < 161 else p - 67 if p < 173 else 255 if p == 173 else p - 68 if p < 256 else p + 247810
bad = [p for p in range(256) if T.bytes[char_tok(p)] != bytes([p])]
marks = [T.bytes[char_tok(p)].decode() for p in range(256, 260)]
ascii_ = [p for p in range(1, 128) if K.decode([char_tok(p)], skip_special_tokens=False) != chr(p)]
print("bytes with another spelling", bad, "; marks", marks, "; ASCII characters that the tokenizer decodes to something else", ascii_, "; same table as the author's", [char_tok(p) for p in range(260)] == T.printable, "; different tokens", len({char_tok(p) for p in range(260)}))
head, tail = "\n<function=calc>\n<parameter=expression>\n", "\n</parameter>\n</function>\n"
for a, b in ((12, 34), (10 ** 27, 10 ** 27), (10 ** 28, 10 ** 27)):
    for plus in (" + ", "+"):
        print(len(str(a)) + len(str(b)), "digits with", repr(plus), "tokens in the call", len(T.encode(head + f"{a}{plus}{b}" + tail)))
