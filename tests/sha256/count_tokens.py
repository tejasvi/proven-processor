#!/usr/bin/env python3
"""count_tokens.py REALRUN_DIR [N]   steps and tokens of the hash program for messages of 0 to 55 bytes, with the emulator of the machine (the start token is not counted; the fault record is)."""
import hashlib
import importlib.util
import random
import struct
import sys
sys.path.insert(0, sys.argv[1])
from run_common import expected_ids
sp = importlib.util.spec_from_file_location('asm', 'asm.py')
a = importlib.util.module_from_spec(sp)
sp.loader.exec_module(a)
words = [w for w, *_ in a.assemble(open('sha256.s').read())]
K, H = a.consts()
rnd = random.Random(1)
msgs = [b'', b'abc'] + [bytes(rnd.randrange(256) for _ in range(n)) for n in range(56)]
text = b'The quick brown fox jumps over the lazy dog'
more = int(sys.argv[2]) if len(sys.argv) > 2 else 0
msgs += [text, b'This message has fifty-five bytes, the most in a block.'] + [bytes(rnd.randrange(32, 127) for _ in range(rnd.randrange(56))) for _ in range(more)]
res = []
for m in msgs:
    p = {'pc': 0x40000, 'regs': [0] * 32, 'rom': {'0': words}, 'drom': {'0': K + H}, 'ram': {'0': list(struct.unpack('<16I', a.pad(m)))}}
    ids, cpu = expected_ids(p, None, 10**6)
    steps, x, mem, vals = a.run(words, a.pad(m))
    assert tuple(vals[-8:]) == struct.unpack('>8I', hashlib.sha256(m).digest())
    res.append((len(ids) - 2, steps, len(m)))           # without the closing tag in front and the start token
t = sorted(res)
print(f"{len(res)} messages of 0 to 55 bytes; steps always {set(s for _, s, _ in res)}; tokens from {t[0][0]} ({t[0][2]} bytes) to {t[-1][0]} ({t[-1][2]} bytes)")
f = [n for n, _, l in res if l == 55]
print(f"{len(f)} of them have 55 bytes: {min(f)} to {max(f)} tokens")
print("the empty message", res[0][0], "- abc", res[1][0], "- fox sentence", res[58][0], "- the 55-byte text", res[59][0])
