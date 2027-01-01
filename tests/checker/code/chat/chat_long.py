"""Long calls inside the chat: the eleven layers of the published file, the author's loader (`core.snapshot`, `hf.inject`) and the author's reading of the code columns (`RvChat.code_token`), unchanged.  The words of the language model
are chosen here; where a code stands, it names the next token, as in `RvChat.generate`.  For every conversation one input file for RunChat.lean.
SUM: the firmware file of the program that adds.   usage: python3 chat_long.py AUTHOR_DIR MODEL11 TOKENIZER_AND_META_DIR RUN_CODE_DIR OUT_DIR SEED"""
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


# calls that are longer than the buffer: the program prints what it finds in the rows 1, 2, 79 and 80; then a short call, and a long one again
rows = []
for q in (1, 2, 79, 80):
    rows += [A("lui", 8, 8), A("addi", 8, 8, 16 * q), A("addi", 9, 8, 16), A("addi", 17, 0, 1), A("lbu", 10, 0, 8), A("beq", 10, 0, 8), A("ecall"), A("addi", 8, 8, 1), A("bne", 8, 9, -16)]
rows += [A("addi", 17, 0, 93), A("ecall"), A("jal", 0, -4 * (len(rows) + 2))]
for n in (79, 80, 81, 100, 125, 126, 127, 133, 134, 135, 149, 150, 151, 156, 157, 158, 200, 400):
    add(f"long_{n}", rows, call(n) + [word(), word()] + call(3) + [word()] + (call(90) + [word()] if n < 160 else []))
add("long_open_twice", rows, [OPEN] + [word() for _ in range(170)] + call(5) + [word()] + call(140) + [CLOSE, word()])
# the program that adds, parked by its own first call
from chipformer.rv import elf
fw = ref.Machine.from_program(elf.program(os.environ["SUM"]))
BR.park(fw)
head, tail = "\n<function=calc>\n<parameter=expression>\n", "\n</parameter>\n</function>\n"
say = lambda t: [OPEN, *T.encode(t), CLOSE]
ones = lambda n: " + ".join(["1"] * n)
for name, t in (("sum_plain", head + "12 + 30" + tail), ("sum_cut", head + ones(60) + tail), ("sum_cut_wrong", head + ones(60) + "\n<"), ("sum_80", None)):
    w = [say(t)] if t else []
    if name == "sum_80":                                       # exactly 80, 79 and 81 tokens: blanks between the numbers fill the call
        for want in (79, 80, 81):
            for k in range(1, 80):
                e = T.encode(head + "7" + "+ 1" * k + tail)
                if len(e) == want:
                    w.append([OPEN, *e, CLOSE]); break
            else:
                e = T.encode(head + "7 + 5" + tail); pad = [T.encode("\n")[0]] * (want - len(e))
                k = len(T.encode(head)); w.append([OPEN, *e[:k], *pad, *e[k:], CLOSE])
    add(name, [], [x for c_ in w for x in (*c_, word())], start=0)
    S[-1].update(rom={i: v for i, v in enumerate(fw.rom) if v}, pc=fw.anchor + fw.n, anchor=fw.anchor, n=fw.n, x=list(fw.x), ram={i: v for i, v in enumerate(fw.ram) if v})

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
    m = ref.Machine(rom, ram, list(s["x"]), s.get("anchor", s["pc"]), s.get("n", 0), drom=bytes(dr))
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
