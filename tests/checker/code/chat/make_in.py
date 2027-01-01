"""inputs for RunChat.lean: a recorded conversation and planted errors.   usage: python3 make_in.py RECORD.json FIRMWARE.elf OUT_DIR, or with a folder for FIRMWARE.elf: then every conversation names its own file"""
import json, os, struct, sys
rec, elf, out = sys.argv[1:4]
GO, V0, OPEN, CLOSE, NL = 478642, 248320, 248058, 248059, 198


def segments(path):
    b = open(path, "rb").read()
    assert b[:5] == b"\x7fELF\x01"
    off, = struct.unpack_from("<I", b, 28)
    size, num = struct.unpack_from("<HH", b, 42)
    for i in range(num):
        t, o, va, pa, fs, ms, fl, al = struct.unpack_from("<8I", b, off + i * size)
        if t == 1:
            yield va, b[o:o + fs]


def words(path, lo, hi):
    w = {}
    for va, d in segments(path):
        for i, x in enumerate(d):
            a = va + i
            if lo <= a < hi:
                w[(a - lo) // 4] = w.get((a - lo) // 4, 0) | x << 8 * ((a - lo) % 4)
    return {i: x for i, x in w.items() if x}


def char_of(tok):
    p = tok + 33 if tok < 94 else None
    return chr(p) if p else None


def is_word(q):
    return q < V0


def places(t):
    """for every closed call: (index of the closing token, indices of the characters that the run writes, the last one its new line)"""
    r, i = [], 0
    while i < len(t):
        if t[i] == CLOSE:
            j, seen = i + 1, []
            while j < len(t) and (not is_word(t[j]) or not is_word(t[j - 1])):
                if is_word(t[j]):
                    seen.append(j)
                j += 1
            r.append((i, seen)); i = j
        else:
            i += 1
    return r


def variants(t):
    yield "recorded", t
    pl = places(t)
    for c, (cl, seen) in enumerate(pl, 1):
        digits = [j for j in seen if t[j] in range(15, 25)]
        if digits:
            j = digits[0]; u = list(t); u[j] = 15 + (t[j] - 14) % 10
            yield f"call{c}:wrong_first_digit", u
            j = digits[-1]; u = list(t); u[j] = 15 + (t[j] - 14) % 10
            yield f"call{c}:wrong_last_digit", u
            yield f"call{c}:digit_missing", t[:digits[-1]] + t[digits[-1] + 1:]
            yield f"call{c}:digit_twice", t[:digits[-1]] + [t[digits[-1]]] + t[digits[-1]:]
        yield f"call{c}:no_new_line_at_the_end", t[:seen[-1]] + t[seen[-1] + 1:]
        u = list(t); u[seen[-1]] = 220
        yield f"call{c}:blank_for_the_new_line", u
        yield f"call{c}:first_character_missing", t[:seen[0]] + t[seen[0] + 1:]
        yield f"call{c}:no_run", t[:cl + 1] + t[seen[-1] + 1:]
        yield f"call{c}:ends_early", t[:seen[len(seen) // 2]] + [NL] + t[seen[-1] + 1:]
        for name, j in (("start", cl + 2), ("middle", seen[len(seen) // 2] - 3), ("end", seen[-1])):
            yield f"call{c}:stands_still_at_the_{name}", t[:j] + [t[j - 1]] * 20000 + t[j:]
        op = max(i for i in range(cl) if t[i] == OPEN)
        inside = [i for i in range(op, cl) if t[i] in range(15, 25)]
        if inside:
            j = inside[-1]; u = list(t); u[j] = 15 + (t[j] - 14) % 10
            yield f"call{c}:other_digit_in_the_call", u
    if len(pl) > 1:
        a, b = pl[0], pl[1]
        u = t[:a[0]] + t[b[0]:b[1][-1] + 1] + t[a[1][-1] + 1:b[0]] + t[a[0]:a[1][-1] + 1] + t[b[1][-1] + 1:]
        yield "answers_of_two_calls_exchanged", u
    w = pl[-1][1][-1] + 4 if pl else 5
    for n in (1, 20000):
        yield f"{n}_machine_tokens_in_the_models_turn", t[:w] + [GO + (i % 2) for i in range(n)] + t[w:]
    first = pl[0][0]
    yield "machine_tokens_inside_an_open_call", t[:first - 2] + [GO] * 500 + t[first - 2:]


d = json.load(open(rec))
os.makedirs(out, exist_ok=True)
for ci, c in enumerate(d["conversations"]):
    fw = elf + "/" + c["firmware"] if os.path.isdir(elf) else elf
    code, drom = words(fw, 0x40000, 0x80000), words(fw, 0x20000, 0x40000)
    ci = c.get("name", f"c{ci}")
    head = [f"P {0x40000 + 4 * (c['anchor'] + c['n'])}", "G " + " ".join(str(x & 0xFFFFFFFF) for x in c["regs"])]
    head += [f"I {i} {x}" for i, x in sorted(code.items())] + [f"M {i} {x & 0xFFFFFFFF}" for i, x in enumerate(c["ram"]) if x] + [f"D {i} {x}" for i, x in sorted(drom.items())]
    head += [f"W {q} {int.from_bytes(bytes.fromhex(h)[:16], 'little')}" for q, h in d["rows"].items()]
    vs = list(variants(c["tokens"]))
    k = max(1, len(vs) // 8)
    for a in range(0, len(vs), k):
        open(f"{out}/{ci}_{a:02d}.txt", "w").write("\n".join(head + [f"T {ci}:{n} " + " ".join(map(str, t)) for n, t in vs[a:a + k]]) + "\n")
    print(ci, c["question"], "tokens", len(c["tokens"]), "calls", [(cl, len(s)) for cl, s in places(c["tokens"])], "variants", len(vs), "code words", len(code), "data words", len(drom))
