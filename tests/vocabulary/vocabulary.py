"""vocabulary.py MODEL_DIR OUT.json     four questions about the words of the vocabulary, answered from the published file and its tokenizer

1. How large are the numbers that a word brings along in the original columns of the stream?  (The norms in front of the eleven added layers add their squares.)
2. Does the file hold the first 16 bytes of every token, as the tokenizer shows it?
3. What is lost of a token with more than 16 bytes, and can that change a sum?
4. Which ordinary tokens show the same characters as the special tokens around a tool call?

Needs numpy and transformers.  Nothing of the processor's own software is used: the 128 columns that hold the text are found by comparing."""
import json
import os
import re
import struct
import sys
from fractions import Fraction

import numpy as np

MODEL, OUT = sys.argv[1], sys.argv[2]
found = {}


def say(key, text, value):
    found[key] = value
    print(text, flush=True)


chip = json.load(open(os.path.join(MODEL, "chipformer.json")))
WORDS, FIRST, ROW = chip["chip_token_offset"], chip["chip_dims_offset"], 16              # rows below WORDS are words; columns below FIRST are the original ones


def tensor(name):
    """a stored matrix as 16-bit patterns, read from the file where it stands"""
    path = os.path.join(MODEL, json.load(open(os.path.join(MODEL, "model.safetensors.index.json")))["weight_map"][name])
    with open(path, "rb") as f:
        n = struct.unpack("<Q", f.read(8))[0]
        h = json.loads(f.read(n))[name]
    assert h["dtype"] == "BF16"
    return np.memmap(path, dtype="<u2", mode="r", offset=8 + n + h["data_offsets"][0], shape=tuple(h["shape"]))


def number(u):
    """16-bit patterns (bfloat16) as 32-bit numbers, without any change of value"""
    return (u.astype(np.uint32) << 16).view(np.float32)


# ---- the tokens, from the tokenizer's file
visible = [*range(33, 127), *range(161, 173), *range(174, 256)]                           # the byte alphabet of the file: each byte is written as one visible character
byte = {chr(b): b for b in visible}
byte.update({chr(256 + k): b for k, b in enumerate(b for b in range(256) if b not in visible)})
spelled = json.load(open(os.path.join(MODEL, "tokenizer.json"), encoding="utf-8"))
special = {a["id"]: a["content"] for a in spelled["added_tokens"]}
full = [None] * WORDS
for s, i in spelled["model"]["vocab"].items():
    if i < WORDS and i not in special:
        full[i] = bytes(byte[c] for c in s)
for i, s in special.items():
    if i < WORDS:
        full[i] = s.encode()
assert None not in full
reserved = [i for i in range(WORDS) if i in special and re.fullmatch(r"<\|reserved_\d+\|>", special[i])]


reserved_set = set(reserved)


def show(i):
    return full[i].decode("utf-8", "replace")


# ---- 1. the numbers in the original columns
E = tensor(next(k for k in json.load(open(os.path.join(MODEL, "model.safetensors.index.json")))["weight_map"] if k.endswith("embed_tokens.weight")))
print(f"== 1. the first {FIRST:,} columns of the vocabulary's rows below {WORDS:,}")
top, squares, strange = (0.0, 0, 0), np.zeros(WORDS), 0
for a in range(0, WORDS, 8192):
    x = number(np.asarray(E[a:min(a + 8192, WORDS), :FIRST])).astype(np.float64)
    strange += int((~np.isfinite(x)).sum())
    k = np.unravel_index(np.abs(x).argmax(), x.shape)
    top = max(top, (abs(float(x[k])), a + int(k[0]), int(k[1])))
    squares[a:a + len(x)] = (x * x).sum(1)
most = int(squares.argmax())
exact = sum(Fraction(float(v)) ** 2 for v in number(np.asarray(E[most, :FIRST])))
say("numbers", f"{WORDS * FIRST:,} numbers, {strange} of them infinite or undefined", [WORDS * FIRST, strange])
say("largest", f"largest absolute value {top[0]} at token {top[1]} ({show(top[1])!r}), column {top[2]}", [top[0], top[1], top[2]])
say("squares", f"largest sum of the squares of a row: {float(exact)} at token {most} ({show(most)!r}); the smallest {squares.min()} at token {int(squares.argmin())}", [float(exact), most, float(squares.min()), int(squares.argmin())])
tail = sum(int(np.count_nonzero(np.asarray(E[a:a + 8192, :FIRST]))) for a in range(WORDS, len(E), 8192))
say("own", f"the {len(E) - WORDS:,} rows of the processor's own tokens: {tail} numbers other than 0 in these columns", [len(E) - WORDS, tail])

# ---- 2. the text in the file
print(f"\n== 2. the text of a token in the processor's columns, its first {ROW} bytes")
rows = np.asarray(E[:WORDS, FIRST:])
want = np.array([np.frombuffer(b[:ROW].ljust(ROW, b"\0"), np.uint8) for b in full])
known = np.ones(WORDS, bool)
known[reserved] = False
bits = np.unpackbits(want, axis=1, bitorder="little").astype(bool)                       # bit 8 j + k: bit k of byte j
held = {}
for c in range(rows.shape[1]):
    held.setdefault(np.packbits(rows[known, c] != 0).tobytes(), []).append(c)
place = [held.get(np.packbits(bits[known, b]).tobytes(), []) for b in range(8 * ROW)]
say("columns", f"{sum(len(c) == 1 for c in place)} of the {8 * ROW} bits of the text have exactly one column that agrees with them at all {int(known.sum()):,} tokens with a text", [sum(len(c) == 1 for c in place), int(known.sum())])
cols = [c[0] for c in place]
assert len(set(cols)) == 8 * ROW
block = rows[:, cols]
patterns = sorted(hex(v) for v in np.unique(block))
differ = np.nonzero(((block != 0) != bits).any(1))[0]
empty = [int(i) for i in np.nonzero(~(block != 0).any(1))[0]]
say("patterns", f"the patterns in these columns: {', '.join(patterns)} (0 and 1)", patterns)
say("differ", f"tokens whose row holds something else than the first {ROW} bytes of what the tokenizer shows: {len(differ)}, all of them the reserved ones <|reserved_0|> to <|reserved_{len(reserved) - 1}|>: {sorted(map(int, differ)) == reserved}; "
    f"their rows are empty: {set(reserved) <= set(empty)}", [len(differ), sorted(map(int, differ)) == reserved, set(reserved) <= set(empty)])
say("empty", f"other tokens with an empty row: {[(i, full[i]) for i in empty if i not in set(reserved)]}", [i for i in empty if i not in set(reserved)])

from transformers import AutoTokenizer  # noqa: E402     (only for the comparison with what a chat shows)

tok = AutoTokenizer.from_pretrained(MODEL)
other = [i for i in range(WORDS) if tok.decode([i], skip_special_tokens=False) != show(i)]
say("decoded", f"each token alone, decoded by the library as in the chat program (decode, skip_special_tokens=False): {len(other)} of {WORDS:,} show other characters than the bytes above", len(other))
rng = np.random.default_rng(1)
n = bad = 0
for _ in range(20000):
    q = [int(i) for i in rng.integers(0, WORDS, rng.integers(2, 81))]
    bad += tok.decode(q, skip_special_tokens=False) != b"".join(full[i] for i in q).decode("utf-8", "replace")
    n += 1
say("sequences", f"{n:,} random sequences of 2 to 80 tokens: {bad} show something else than their bytes, one after the other", [n, bad])

# ---- 3. what is lost
print(f"\n== 3. tokens with more than {ROW} bytes, or with a byte 0 (which the program skips like an empty place)")
use = [i for i in range(WORDS) if known[i]]
long = [i for i in use if len(full[i]) > ROW]
zero = [i for i in use if 0 in full[i]]
say("long", f"{len(long):,} tokens have more than {ROW} bytes, the longest {max(len(full[i]) for i in long)}; with a byte 0: {[(i, full[i]) for i in zero]}", [len(long), max(len(full[i]) for i in long), zero])
SIGNS = {"a digit": b"0123456789", "a plus sign": b"+", "the sign <": b"<", "the sign >": b">"}
for name, s in SIGNS.items():
    w = [i for i in long if set(full[i][ROW:]) & set(s)]
    say("lost " + name, f"{name} behind the {ROW}th byte: {len(w)} tokens {[(i, show(i)) for i in w]}", w)
SUM = set(b"0123456789+ \n")                                                              # the characters of a plain sum
inside = [i for i in long if set(full[i]) <= SUM]
say("inside", f"tokens with more than {ROW} bytes made only of digits, plus signs, blanks and line ends: {len(inside)}; they lose only blanks and line ends, except {[(i, show(i)) for i in inside if set(full[i][ROW:]) - set(b' ' + bytes([10]))]}",
    [len(inside), [i for i in inside if set(full[i][ROW:]) - set(b" \n")]])
mixed = [i for i in long if set(full[i][:ROW]) <= SUM and not set(full[i]) <= SUM]
say("mixed", f"tokens whose first {ROW} bytes could stand in a plain sum while the rest could not: {[(i, show(i)) for i in mixed]}", mixed)
digits = [i for i in use if set(full[i]) & set(SIGNS["a digit"])]
say("digits", f"tokens with a digit: {[show(i) for i in digits]}", digits)



def total(text):
    """the value of a call, if its expression (behind the second sign > up to the next <) is a plain sum, else None"""
    m = re.match(rb"[^>]*>[^>]*>([^<]*)<", text)
    return sum(int(x) for x in m[1].split(b"+")) if m and re.fullmatch(rb"[ \n]*[0-9]+[ \n]*(\+[ \n]*[0-9]+[ \n]*)*", m[1]) else None


# random calls: the text that a user sees against the text that the program gets, the first 16 bytes of each token, where a byte 0 counts as an empty place
plain_plus = next(i for i in use if full[i] == b"+")
LOSE = set(reserved) | {i for i in long if set(full[i][ROW:]) & set(b"<>")}                # special tokens that show a sign < or > which the file does not hold
SPACE = set(mixed) | set(zero)                                                            # tokens of which the program does not see a tab, a carriage return or a byte 0
blanks = [i for i in use if set(full[i]) <= set(b" \n")]
marks = [i for i in use if set(full[i]) & set(b"<>") and i not in LOSE]
plus = [i for i in use if b"+" in full[i] and set(full[i]) <= SUM]
others = sorted(LOSE | SPACE | {85118})
head, foot = (tok.encode(t, add_special_tokens=False) for t in ("\n<function=calc>\n<parameter=expression>\n", "\n</parameter>\n</function>\n"))
pick = lambda a: int(a[rng.integers(0, len(a))])
count = {"calls": 0, "a plain sum on the screen": 0, "of these another value, or none, for the program": 0, "with a special token that loses a sign": 0, "a plain sum for the program only": 0, "with a tab, a carriage return or a byte 0 that the program does not see": 0, "with a special token that loses a sign ": 0}
for _ in range(400000):
    q = list(head) if rng.random() < 0.8 else [pick(marks) if rng.random() < 0.5 else int(rng.integers(0, WORDS)) for _ in range(rng.integers(1, 6))]
    for k in range(rng.integers(1, 6)):
        if k:
            q.append(pick(plus) if rng.random() < 0.5 else digits[0] if rng.random() < 0.02 else plain_plus)
        q += [pick(blanks) for _ in range(rng.integers(0, 2))] + [pick(digits) for _ in range(rng.integers(1, 9))] + [pick(blanks) for _ in range(rng.integers(0, 2))]
    q += list(foot) if rng.random() < 0.8 else [pick(marks)]
    if rng.random() < 0.3:
        q.insert(int(rng.integers(0, len(q) + 1)), pick(others))
    seen, got = total(b"".join(full[i] for i in q)), total(b"".join(b"" if i in reserved_set else full[i][:ROW].replace(b"\0", b"") for i in q))
    count["calls"] += 1
    if seen is not None:
        count["a plain sum on the screen"] += 1
        if got != seen:
            count["of these another value, or none, for the program"] += 1
            count["with a special token that loses a sign"] += bool(set(q) & LOSE)
    elif got is not None:
        count["a plain sum for the program only"] += 1
        count["with a tab, a carriage return or a byte 0 that the program does not see"] += bool(set(q) & SPACE) and not set(q) & LOSE
        count["with a special token that loses a sign "] += bool(set(q) & LOSE)
say("random calls", "random calls, the text on the screen against the text that the program gets:\n" + "\n".join(f"    {v:>8,}  {k.strip()}" for k, v in count.items()), {k.strip() if not k.endswith(" ") else k.strip() + " (program only)": v for k, v in count.items()})

# ---- 4. the same characters with ordinary tokens
print("\n== 4. the same characters as the special tokens around a tool call, with ordinary tokens")
plain = {}
for i in use:
    if i not in special:
        plain.setdefault(full[i], i)
for t in ("<tool_call>", "</tool_call>", "<tool_response>", "</tool_response>", "<think>", "</think>"):
    b = t.encode()
    ways, short = [1] + [0] * len(b), [[]] + [None] * len(b)                               # in how many ways the first k bytes can be written, and a shortest one
    for k in range(1, len(b) + 1):
        for a in range(k):
            if b[a:k] in plain and ways[a]:
                ways[k] += ways[a]
                if short[k] is None or len(short[a]) + 1 < len(short[k]):
                    short[k] = short[a] + [plain[b[a:k]]]
    q = short[-1]
    one = next(i for i, s in special.items() if s == t)
    assert tok.decode(q, skip_special_tokens=False) == tok.decode([one], skip_special_tokens=False) == t and not set(q) & set(special)
    say(t, f"{t} is token {one}; {ways[-1]:,} sequences of ordinary tokens show the same, for example {q} = {' '.join(repr(show(i)) for i in q)}", [one, ways[-1], q, [show(i) for i in q]])
    alone = [FIRST + int(c) for c in np.nonzero(rows[one])[0] if np.count_nonzero(rows[:, c]) == 1]
    say("mark " + t, f"    columns in which of all words only token {one} has a number: {len(alone)}", len(alone))
json.dump(found, open(OUT, "w"), indent=1, ensure_ascii=False)
