"""Program files: one JSON object per line with
  name, pc, regs (32 values), max_tokens,
  rom / ram / drom      {start word index: [32-bit words]}; rom holds plain instruction words
  fill                  {"ram": seed, "drom": seed}: the memory is first filled with pseudo-random words (every 16th word is 0);
                        "ram_digits": 1 makes every byte of the RAM a decimal digit in ASCII
  digits                8 x 128 decimal digits of the long-number registers (optional)
  n                     instructions since the last jump at the start (default 0)
  prefix                text tokens before the host writes the states (default: the closing tag of a tool call)
  after                 text tokens fed after the host has written the states, before the machine runs (default: none)
  text_rows             {row: 16 bytes} what `after` leaves in the text buffer, for the emulator (optional)."""
import numpy as np

import rvhost as R

CLOSE = 248059                      # </tool_call>: the machine answers it with its start token


def fill(seed, n):
    """n pseudo-random 32-bit words (splitmix64), every 16th of them 0."""
    with np.errstate(over="ignore"):
        z = (np.arange(1, n + 1, dtype=np.uint64) * np.uint64(0x9E3779B97F4A7C15)) + np.uint64(seed) * np.uint64(0xD1342543DE82EF95)
        z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        z ^= z >> np.uint64(31)
    w = (z & np.uint64(0xFFFFFFFF)).astype(np.int64)
    w[(z >> np.uint64(40)) % np.uint64(16) == 0] = 0
    return w


def expand(d, size, seed=None):
    a = np.zeros(size, dtype=np.int64) if seed is None else fill(seed, size)
    for k, v in (d or {}).items():
        a[int(k):int(k) + len(v)] = v
    return a


def memories(p):
    f = p.get("fill", {})
    if f.get("ram_digits"):
        w = fill(f["ram"], R.RAM_WORDS)
        w = sum((48 + (w >> 8 * i & 255) % 10) << 8 * i for i in range(4))
        for k, v in (p.get("ram") or {}).items():
            w[int(k):int(k) + len(v)] = v
        return w, expand(p.get("drom"), R.DROM_WORDS, f.get("drom"))
    return expand(p.get("ram"), R.RAM_WORDS, f.get("ram")), expand(p.get("drom"), R.DROM_WORDS, f.get("drom"))


def raw_rom(p):
    return {int(k) + i: w for k, v in p["rom"].items() for i, w in enumerate(v)}


def states_of(p):
    rom = np.zeros(R.ROM_WORDS, dtype=np.int64)
    for i, w in raw_rom(p).items():
        rom[i] = R.rom_word(w, R.ROM_BASE + 4 * i)
    ram, drom = memories(p)
    return R.initial_states(p["regs"], ram, rom, drom, (p["pc"] - R.ROM_BASE) >> 2, p.get("digits"), p.get("n", 0))


def emulator(p, printable=None):
    ram, drom = memories(p)
    text = None
    if p.get("text_rows"):
        text = bytearray(R.TEXT_BYTES)
        for r, b in p["text_rows"].items():
            text[16 * int(r):16 * int(r) + 16] = bytes(b)
    return R.Cpu(raw_rom(p), ram, drom, p["regs"], p["pc"], p.get("digits"), text, printable, p.get("n", 0))


def expected_ids(p, printable, limit):
    """The whole token sequence by the emulator: prefix, forced text, then the run (model ids; -1: an echo that has no token)."""
    cpu = emulator(p, printable)
    run = [x[1] if isinstance(x, tuple) else R.TOK0 + x for x in cpu.run(limit)]
    return list(p.get("prefix", [CLOSE])) + list(p.get("after", [])) + run, cpu
