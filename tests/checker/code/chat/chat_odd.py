"""Odd programs inside the chat: the eleven layers of the published file, the author's loader (`core.snapshot`, `hf.inject`) and the author's reading of the code columns (`RvChat.code_token`), unchanged.  The words of the language model
are chosen here; where a code stands, it names the next token, as in `RvChat.generate`.  For every conversation one input file for RunChat.lean.
usage: python3 chat_odd.py AUTHOR_DIR MODEL11 TOKENIZER_AND_META_DIR RUN_CODE_DIR OUT_DIR SEED"""
import json, os, random, sys, time
from types import SimpleNamespace as N
sys.path.insert(0, sys.argv[1]); sys.path.insert(0, sys.argv[4])
import torch
from pathlib import Path
from real11 import Real
from emu import asm as A
import emu
from chipformer.q35.ir import Target
from chipformer.rv import bridge as BR, core, hf, ref
from chipformer.rv.chat import RvChat
model, info, out, seed = sys.argv[2], Path(sys.argv[3]), sys.argv[5], int(sys.argv[6])
OPEN, CLOSE, V0 = 248058, 248059, 248320
R = random.Random(seed)
T = BR.Text(info / "tokenizer.json")
meta = json.loads((info / "chipformer.json").read_text())
cfg = json.loads((info / "config.json").read_text()); cfg = cfg.get("text_config", cfg)
c = core.build(Target(cfg["linear_num_key_heads"], cfg["linear_num_value_heads"], cfg["intermediate_size"]), T)
dims = torch.tensor(meta["code_dims"])
me = N(T=T, v0=meta["chip_token_offset"])
li = lambda r, v: [A("lui", r, (v + 0x800) >> 12 & 0xFFFFF), A("addi", r, r, v)]
put = lambda ch: [A("addi", 17, 0, 1), *li(10, ch), A("ecall")]
bye = [A("addi", 17, 0, 93), A("ecall")]
word = lambda: R.randrange(0, 248000)
call = lambda n: [OPEN] + [word() for _ in range(n)] + [CLOSE]
S = []


def add(name, code, words, start=None, ram=None, drom=None, regs=None):
    start = R.randrange(0, 60000) if start is None else start
    x = [0] + [R.choice([R.getrandbits(32), R.getrandbits(8), 0, 0xFFFFFFFF]) for _ in range(31)]
    for k, v in (regs or {}).items():
        x[k] = v
    S.append(dict(name=name, rom={start + i: w for i, w in enumerate(code)}, pc=start, x=x, ram=ram or {}, drom=drom or {}, words=words))


# all 260 characters
add("all_characters", [A("addi", 17, 0, 1), A("addi", 10, 0, 0), A("addi", 5, 0, 260), A("ecall"), A("addi", 10, 10, 1), A("bne", 10, 5, -8), *bye], call(3) + [word(), word()])
# the text of the call, byte by byte, from rows 1 to 5; nested calls, a call that is closed twice, a word with more than 16 bytes, 0, 1, 79 and 80 tokens
echo = [A("lui", 8, 8), A("addi", 8, 8, 16), A("addi", 9, 8, 80), A("addi", 17, 0, 1), A("lbu", 10, 0, 8), A("beq", 10, 0, 8), A("ecall"), A("addi", 8, 8, 1), A("bne", 8, 9, -16), A("addi", 17, 0, 93), A("ecall"), A("jal", 0, -44)]
long = [i for i in range(0, 248000) if len(T.bytes[i]) > 16]
for k, w in enumerate((call(5) + [word()] + call(0) + [word()] + call(1), [OPEN, word(), word(), OPEN, word(), CLOSE, word(), CLOSE, word()], [OPEN] + R.sample(long, 4) + [CLOSE, word()] + [OPEN, *T.encode("π≈3.14, 你好 🙂"), CLOSE, word()],
                       call(79) + [word()] + call(80) + [word()], [word(), CLOSE, word(), word()] + call(2) + [CLOSE, word(), CLOSE])):
    add(f"echo_{k}", echo, w, drom={})
# every way to end a run, one call each
ends = dict(ebreak=[A("ebreak")], zero=[0], ones=[0xFFFFFFFF], load_odd=[A("lw", 9, 2, 0)], half_odd=[A("lhu", 9, 1, 0)], load_hole=[A("lui", 6, 0x10), A("lw", 9, 0, 6)], load_code=[A("lui", 6, 0x40), A("lw", 9, 0, 6)], load_top=[A("lw", 9, -4, 0)],
            store_text=[A("lui", 6, 8), A("sb", 6, 16, 6)], store_data=[A("lui", 6, 0x20), A("sw", 6, 0, 6)], store_odd=[A("sh", 6, 3, 0)], jump_low=[A("jalr", 1, 0, 0x100)], jump_odd=[A("auipc", 6, 0), A("jalr", 1, 6, 10)], jump_far=[A("lui", 6, 0x80), A("jalr", 0, 6, 0)],
            branch_odd=[A("beq", 0, 0, 6)], jal_odd=[A("jal", 1, 6)], jal_out=[A("jal", 1, -0x80000)], branch_not=[A("bne", 0, 0, 6), A("ebreak")], call_0=[A("addi", 17, 0, 0), A("ecall")], call_2=[A("addi", 17, 0, 2), A("ecall")], call_257=[A("addi", 17, 0, 257), A("ecall")],
            call_minus=[A("addi", 17, 0, -1), A("ecall")], fence_then=[A("fence"), 0x0000100F, A("ecall")])
code, words, n = [], [], 0
for k, e in ends.items():
    code += put(65 + n % 26) + e; n += 1
    words += call(1) + [word()]
add("all_endings", code, words, start=1000)
add("all_endings_again", [x for k, e in reversed(list(ends.items())) for x in e + put(97)], words, start=2047)
# the counter of instructions at its border: runs of every length from 55 to 70 behind a jump
code, words = [A("jal", 0, 4)], []
for n in range(55, 71):
    code += [A("addi", 5, 5, 1)] * (n - 3) + [A("addi", 17, 0, 1), A("addi", 10, 0, 48 + n % 10), A("ecall"), A("addi", 17, 0, 93), A("ecall"), A("jal", 0, 4)]
    words += [CLOSE, word()]
add("borders", code, words)
add("silent", [A("ecall")] * 6, [CLOSE, word()] * 6, regs={17: 5})
add("keeps_memory", [A("lw", 10, 64, 0), A("addi", 10, 10, 1), A("sw", 10, 64, 0), A("addi", 10, 10, 48), A("addi", 17, 0, 1), A("ecall"), A("addi", 8, 8, 1), A("andi", 10, 8, 15), A("addi", 10, 10, 65), A("ecall"), A("ebreak"), A("jal", 0, -44)], (call(2) + [word()]) * 5, ram={})
add("high_bits", put(0x241) + put(0xFFFFFE42 - (1 << 32)) + put(0x12345643) + put(0x7FFFF303) + bye, call(1) + [word()])
add("no_character", put(65) + put(300) + bye, call(1) + [word()])
add("no_character_260", put(260) + bye, call(1) + [word()])
add("last_words", put(66) + bye, call(1) + [word()] + call(0), start=65536 - 7)
add("call_number_later", [A("addi", 10, 0, 88), A("ecall"), A("addi", 17, 0, 1), A("ecall"), A("ecall"), A("sub", 17, 17, 17), A("ecall")], (call(1) + [word()]) * 2, regs={17: 1})
# random programs with prints
for k in range(14):
    hi = lambda: R.randrange(8, 32)
    code, calls = [], R.randrange(2, 5)
    for q in range(calls):
        for _ in range(R.randrange(4, 30)):
            d = R.random()
            if d < 0.35:
                code.append(A(R.choice([*emu.F3R, *emu.F3M]), hi(), R.randrange(32), R.randrange(32)))
            elif d < 0.5:
                code.append(A(R.choice([*emu.F3I]), hi(), R.randrange(32), R.randrange(-2048, 2048)))
            elif d < 0.6:
                op = R.choice(["sb", "sh", "sw"]); s = 1 << emu.F3S[op]
                code.append(A(op, R.randrange(32), s * (R.randrange(0, 64) // s), 1))
            elif d < 0.75:
                op = R.choice([*emu.F3L]); s = 1 << (emu.F3L[op] & 3)
                code.append(A(op, hi(), 16 + s * (R.randrange(0, 200) // s), 3))
            elif d < 0.8:
                code.append(A(R.choice([*emu.F3B]), R.randrange(32), R.randrange(32), 4))
            else:
                code += [A("addi", 17, 0, 1), A("andi", 10, hi(), 255), A("ecall")]
        code.append(R.choice([A("ebreak"), A("lw", 9, 1, 0), A("sb", 3, 0, 2), 0]))
    w = [word()]
    for q in range(calls):
        w += call(R.choice([0, 1, 7, 30])) + [word() for _ in range(R.randrange(1, 4))]
    add(f"random_{k}", code, w, ram={R.randrange(8192): R.getrandbits(32) for _ in range(300)}, drom={R.randrange(32768): R.getrandbits(32) for _ in range(300)}, regs={1: 0x400, 2: 0x20000, 3: 0x8000})

B = len(S)
r = Real(model, dev="cpu")
ca = r.cache()
for t in (OPEN, 16, CLOSE, 198, 14990):                            # a prompt that leaves an open run behind in the states
    r.step(torch.full((B,), t), ca)
for b, s in enumerate(S):
    rom, ram, dr = [0] * 65536, [0] * 8192, bytearray(4 * 32768)
    for d, t in ((s["rom"], rom), (s["ram"], ram)):
        for i, v in d.items():
            t[i] = v & 0xFFFFFFFF
    for i, v in s["drom"].items():
        dr[4 * i:4 * i + 4] = v.to_bytes(4, "little")
    m = ref.Machine(rom, ram, list(s["x"]), s["pc"], drom=bytes(dr))
    core.snapshot(c, m)
    hf.inject(c, N(layers=[N(recurrent_states=[lay.recurrent_states[0][b:b + 1]]) for lay in ca.layers[:11]]))
    s.update(toks=[], i=0, end=None)
    s["next"] = s["words"][0]; s["i"] = 1
t0 = time.time(); steps = 0
while any(s["end"] is None for s in S):
    ids = torch.tensor([s["next"] if s["end"] is None else 198 for s in S])
    for s in S:
        if s["end"] is None:
            s["toks"].append(s["next"])
    r.step(ids, ca)
    steps += 1
    for b, s in enumerate(S):
        if s["end"] is not None:
            continue
        try:
            t = RvChat.code_token(me, r.last[b][dims])
        except RuntimeError as e:
            s["end"] = str(e); continue
        if t is None:
            if s["next"] >= V0:
                s["end"] = "the circuit gave up a chip position"
            elif s["i"] == len(s["words"]):
                s["end"] = "no more words"
            else:
                s["next"] = s["words"][s["i"]]; s["i"] += 1
        else:
            s["next"] = t
        if len(s["toks"]) >= 4000:
            s["end"] = "4000 tokens"
    if steps % 200 == 0:
        print(steps, "steps", round(time.time() - t0), "s, still going", sum(s["end"] is None for s in S), flush=True)
os.makedirs(out, exist_ok=True)
for s in S:
    f = [f"P {0x40000 + 4 * s['pc']}", "G " + " ".join(str(v & 0xFFFFFFFF) for v in s["x"])]
    f += [f"I {i} {v & 0xFFFFFFFF}" for i, v in s["rom"].items()] + [f"M {i} {v}" for i, v in s["ram"].items()] + [f"D {i} {v}" for i, v in s["drom"].items()]
    f += [f"W {q} {int.from_bytes(T.row_bytes(q), 'little')}" for q in sorted({q for q in s["toks"] if q < V0})]
    f += [f"T {s['name']} " + " ".join(map(str, s["toks"]))]
    open(f"{out}/{s['name']}.txt", "w").write("\n".join(f) + "\n")
    print(s["name"], "; tokens", len(s["toks"]), "text", sum(q < V0 for q in s["toks"]), "; words left", len(s["words"]) - s["i"], "; end:", s["end"], "|", repr(T.decode_bytes([q for q in s["toks"] if q < V0]).decode("utf8", "replace"))[-110:])
print("conversations", B, "steps", steps, round(time.time() - t0), "s")
