#!/usr/bin/env python3
"""mkrun.py OUT.jsonl   messages for a run of the published model on the hash program (program file for runs/run_real.py)."""
import hashlib
import importlib.util
import json
import random
import struct
import sys
sp = importlib.util.spec_from_file_location('asm', 'asm.py')
a = importlib.util.module_from_spec(sp)
sp.loader.exec_module(a)
words = [w for w, *_ in a.assemble(open('sha256.s').read())]
K, H = a.consts()
rnd = random.Random(7)
msgs = {'hash_abc': b'abc', 'hash_empty': b'', 'hash_fox': b'The quick brown fox jumps over the lazy dog', 'hash_55': b'This message has fifty-five bytes, the most in a block.'}
out = []
for n, m in msgs.items():
    assert len(m) <= 55 and (n != 'hash_55' or len(m) == 55), (n, len(m))
    b = a.pad(m)
    # registers and the rest of the working memory hold random numbers: the theorem asks nothing of them
    out.append({'name': n, 'pc': 0x40000, 'regs': [0] + [rnd.getrandbits(32) for _ in range(31)], 'rom': {'0': words}, 'drom': {'0': K + H},
                'ram': {'0': list(struct.unpack('<16I', b)), '64': [rnd.getrandbits(32) for _ in range(40)]}, 'max_tokens': 11600, 'message': m.decode(), 'sha256': hashlib.sha256(m).hexdigest()})
    print(n, len(m), out[-1]['sha256'])
open(sys.argv[1], 'w').write('\n'.join(json.dumps(p) for p in out) + '\n')
