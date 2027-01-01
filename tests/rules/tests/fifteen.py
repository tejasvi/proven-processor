"""Two small programs in the program format of the real runs (../../runs/run_common.py):   python fifteen.py OUT.jsonl
square15: x5 = 15, x7 = x5 * x5, end.     print15: the same product, then its three decimal digits are printed."""
import json
import os
import sys

sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", d) for d in ("realrun", "runs")]
import rvhost as R  # noqa: E402

ecall = 0x73
li = lambda rd, v: R.enc_i("addi", rd, 0, v)              # noqa: E731
square = [li(5, 15), R.enc_r("mul", 7, 5, 5)]
end = [li(17, 93), ecall]
show = [li(6, 100), R.enc_r("divu", 8, 7, 6), R.enc_r("remu", 7, 7, 6), R.enc_i("addi", 10, 8, 48), li(17, 1), ecall,
        li(6, 10), R.enc_r("divu", 8, 7, 6), R.enc_r("remu", 7, 7, 6), R.enc_i("addi", 10, 8, 48), ecall, R.enc_i("addi", 10, 7, 48), ecall]
with open(sys.argv[1], "w") as f:
    for name, code, n in (("square15", square + end, 6), ("print15", square + show + end, 60)):
        f.write(json.dumps({"name": name, "pc": R.ROM_BASE, "regs": [0] * 32, "rom": {"0": code}, "max_tokens": n}) + "\n")
        print(name, " ".join(f"{w:08x}" for w in code))
