"""cross.py AUTHOR REALRUN FILE.elf CASES RESULTS [N]: the same calls on two other emulators, written by other hands: our rvhost.py and the author's reference machine.  Output, instructions and tokens must equal those of emu."""
import random
import struct
import sys
from multiprocessing import Pool

sys.path[:0] = [sys.argv[1], sys.argv[2]]
import numpy as np  # noqa: E402
import rvhost as R  # noqa: E402
from chipformer.rv import bridge, elf, ref  # noqa: E402
from chipformer.rv import spec as S  # noqa: E402

path = sys.argv[3]
cases = [l.rstrip("\n").split("\t") for l in open(sys.argv[4])]
res = {l.split("\t")[0]: l.rstrip("\n").split("\t")[1:] for l in open(sys.argv[5])}
N = int(sys.argv[6]) if len(sys.argv) > 6 else 200
prog = elf.program(path)


def rows(h):
    r = [bytes(16)] * 128
    for k in range(0, len(h), 32):
        r[min(k // 32 + 1, 80)] = bytes.fromhex(h[k:k + 32])
    return r


def one(c):
    i, h = c
    want = res[i]
    # our emulator: first to the first stop, then the call
    data = prog.data + bytes(-len(prog.data) % 4)
    ram = np.zeros(1 << 13, dtype="<u4")
    w = np.frombuffer(data, dtype="<u4")
    ram[:len(w)] = w
    dr = prog.rodata + bytes(-len(prog.rodata) % 4)
    drom = np.zeros(1 << 15, dtype="<u4")
    drom[:len(dr) // 4] = np.frombuffer(dr, dtype="<u4")
    regs = [0] * 32
    regs[2] = 0x8000
    cpu = R.Cpu(dict(enumerate(prog.text)), ram, drom, regs, prog.symbols["_start"] if hasattr(prog, "symbols") else 0x40000, text=b"".join(rows(h)))
    cpu.run(10 ** 7)
    first = cpu.steps
    cpu.halted, cpu.out = False, []
    t = cpu.run(10 ** 7)
    a = ["".join(f"{x:04x}" for x in cpu.out), str(cpu.steps - first), str(len(t))]
    # the author's reference machine
    m = ref.Machine.from_program(prog)
    bridge.park(m)
    m.text = rows(h)
    s0 = m.steps
    toks, n = [S.tok("GO")], 0
    while not m.halted:
        toks += m.record()
    out = [S.family(x)[1] for x in toks if S.family(x)[0] == "BYTE"]
    b = ["".join(f"{x:04x}" for x in out), str(m.steps - s0), str(len(toks))]
    w = [want[0], want[1], want[3]]
    return i, a == w, b == w, a[1:], b[1:], w[1:], toks == t


if __name__ == "__main__":
    pick = random.Random(5).sample(cases, N)
    with Pool(8) as p:
        r = p.map(one, pick, chunksize=4)
    print(path.split("/")[-1], N, "calls; our other emulator equal:", sum(x[1] for x in r), "; the author's machine equal:", sum(x[2] for x in r), "; the two token by token equal:", sum(x[6] for x in r))
    for x in [x for x in r if not (x[1] and x[2] and x[6])][:5]:
        print(x)
