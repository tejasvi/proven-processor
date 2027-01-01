"""Does this machine compute as Table 1 of the paper says?

    python check_machine.py [--device cuda|cpu] [--full] [--many] [--no-onednn] [--sum16 on|off]

Table 1 lists what the theorem assumes about the machine: how the library adds the products of a row, that single operations give the nearest 32-bit number, and a few values of five functions.  (Its last two lines, on random
drawing and on unused numbers, are only explained here.)  This program tries each other line with the PyTorch that it finds: on the graphics card if there is one, else on the processor.  It takes about a minute.  The last line
says NO VIOLATION OF TABLE 1 FOUND (exit code 0), or VIOLATION OF TABLE 1 with the line of the table and the first case (exit code 1); exit code 2: the test could not run.  No such test can try every sum of products, so the first
answer is no proof that the machine does what the table says; and both answers hold for this machine with this version and these settings only.
--full         try every input of the functions, not a sample (one to four minutes)
--many         also calls with several tokens at once, which the theorem does not cover; reported apart
--no-onednn    processor: switch the library oneDNN off
--sum16        graphics card: PyTorch's setting that allows sums in 16 bits (allow_bf16_reduced_precision_reduction); without this option it stays as it is
Needs PyTorch and numpy.  With the files circuit.npz and recorded_inputs.npz of the data record it also tries the stored rows of the processor in the model; the model file is not needed."""
import argparse
import json
import os
import platform
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
FILES = {"circuit.npz": ("data", "../circuit/data", "../../circuit/data"), "recorded_inputs.npz": ("data", "../rules/data", "../../rules/data")}
SUM = "sum of products"
LINES = (SUM, "one addition, product or division", "rounding to 16 bits", "SiLU, sigmoid", "inverse root", "softplus, exponential", "two constants")


def stop(why):
    print("COULD NOT TEST THIS MACHINE:", why)
    sys.exit(2)


def find(name, given):
    return next((p for p in [given] * bool(given) + [os.path.join(HERE, d, name) for d in FILES[name]] if os.path.exists(p)), None)


def chip(torch, dev):
    if dev == "cuda":
        return torch.cuda.get_device_name(0)
    try:
        names = [x.split(":")[1].strip() for x in open("/proc/cpuinfo") if x.startswith("model name")]
        if not names:
            names = [" ".join(x.split(":")[1].strip() for x in subprocess.run(["lscpu"], capture_output=True, text=True).stdout.split("\n") if x.startswith(("Vendor ID", "Model name")))]
        return names[0] or platform.processor()
    except (OSError, IndexError):
        return platform.processor() or platform.machine()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--device", choices=("cuda", "cpu"))
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--many", action="store_true")
    ap.add_argument("--no-onednn", action="store_true")
    ap.add_argument("--sum16", choices=("on", "off"))
    ap.add_argument("--circuit", help="circuit.npz of the data record: the stored numbers of the eleven layers")
    ap.add_argument("--inputs", help="recorded_inputs.npz of the data record: inputs of recorded runs")
    ap.add_argument("--json", default="check_machine.json", help="file for the single results")
    ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    try:
        import numpy as np
        import torch
    except ImportError as e:
        stop(f"{e}.  Needed: numpy and torch.")
    dev = a.device or ("cuda" if torch.cuda.is_available() else "cpu")
    if dev == "cuda" and not torch.cuda.is_available():
        stop("PyTorch sees no graphics card here.")
    import operations as O
    import sums as S
    allow = torch.backends.cuda.matmul
    if a.sum16:
        allow.allow_bf16_reduced_precision_reduction = a.sum16 == "on"
    if a.no_onednn:
        torch.backends.mkldnn.enabled = False
    name = chip(torch, dev)
    onednn = bool(torch.backends.mkldnn.is_available() and torch._C._get_mkldnn_enabled())
    setting = (f"sums in 16 bits {'allowed' if allow.allow_bf16_reduced_precision_reduction else 'not allowed'}" + ("" if a.sum16 else ", PyTorch's setting as found here") if dev == "cuda"
               else f"oneDNN {'on' if onednn else 'off'}, {torch.get_num_threads()} threads")
    print(f"{name}; PyTorch {torch.__version__}; {setting}\n", flush=True)
    t0, g = time.time(), np.random.default_rng(a.seed)
    rows, table = [], {k: [0, 0, None] for k in LINES}

    def take(line, what, n, bad, first, count=True):
        rows.append({"line of Table 1": line, "what": what, "cases": int(n), "wrong": int(bad), "first": first, "counts": count})
        if count:
            t = table[line]
            t[0], t[1], t[2] = t[0] + n, t[1] + bad, t[2] or first
        print(f"  {what[:118]:118s}{int(n):15,d}{int(bad):10,d}", flush=True)

    with torch.no_grad():
        # two planted faults: a test that cannot fail says nothing
        seen = [S.planted(g), O.planted(dev)]
        print(f"planted faults noticed: partial sums rounded to 16 bits: {'yes' if seen[0] else 'NO'}; a sum that is cut off instead of rounded: {'yes' if seen[1] else 'NO'}\n")
        if not all(seen):
            stop("a planted fault was not noticed, so this program does not work here.")
        print(f"  {'tried':118s}{'cases':>15s}{'outside':>10s}")
        files = [find(n, v) for n, v in (("circuit.npz", a.circuit), ("recorded_inputs.npz", a.inputs))]
        tests = [S.short_rows(g, dev, 20), S.convolution(g, dev, 20)] + ([S.stored_rows(*files, dev, 108 if a.full else 24)] if all(files) else []) + [S.sums32(g, dev, 16)]
        for test in tests:
            for what, n, bad, first in test:
                take(SUM, what, n, bad, first)
        for test in (O.pairs(dev, a.seed, 64 if a.full else 16), O.written(dev, a.seed, a.full), O.plain_division(dev, a.seed, 40 if a.full else 12), O.small(dev, a.seed, 40 if a.full else 12), O.rounding(dev, a.seed, a.full), O.activation(dev),
                     O.inverse_root(dev, a.seed, a.full), O.exponential(dev, a.seed, a.full), O.constants(dev, a.seed, a.full)):
            for line, what, n, bad, first in test:
                take(line, what, n, bad, first)
        if a.many:
            print("\nseveral tokens or programs in one call (the theorem does not cover them, and the last line does not count them)")
            for tokens in (2, 8, 64, 512):
                for form in ("tokens", "programs") if tokens < 512 else ("tokens",):
                    for what, n, bad, first in S.short_rows(g, dev, 4, tokens, form):
                        take(SUM, what, n, bad, first, count=False)
    print(f"\n{'line of Table 1':40s}{'cases':>15s}{'outside':>10s}")
    for k in LINES:
        print(f"{k:40s}{table[k][0]:15,d}{table[k][1]:10,d}")
    print(f"{'random drawing':40s}{'not tested':>15s}{'':10s}  by the source of PyTorch 2.9.1 a token with probability 0 is never drawn on a graphics card; on an ordinary processor it can be, about once in 20 billion tokens with the vocabulary of the model")
    print(f"{'unused numbers':40s}{'not tested':>15s}{'':10s}  that they are finite can be seen only in a run of the whole model: on an L4 none of 1.9 billion numbers, 24 tokens through all 43 layers, was infinite")
    if not all(files):
        print("not tried: the stored rows of the model; " + ", ".join(n for n, f in zip(FILES, files) if not f) + " not found (data record, proven-processor-tests.tar.gz; options --circuit and --inputs)")
    many = [r for r in rows if not r["counts"] and r["wrong"]]
    if a.many:
        print(f"several tokens in one call: {len(many)} of {sum(not r['counts'] for r in rows)} kinds of call give results that Table 1 forbids" + (f"; the first: {many[0]['what']}" if many else "")
              + ("; what helps: torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False" if many and dev == "cuda" and allow.allow_bf16_reduced_precision_reduction else ""))
    info = {"chip": name, "device": dev, "torch": torch.__version__, "setting": setting, "machine": platform.machine(), "full": a.full, "seed": a.seed, "stored rows": all(files), "seconds": round(time.time() - t0)}
    try:
        json.dump({"machine": info, "tests": rows}, open(a.json, "w"), indent=1)
        kept = f"single results: {a.json}"
    except OSError as e:
        kept = f"the single results could not be written ({e})"
    print(f"{kept}; time: {time.time() - t0:.0f} s")
    print("No such test can try every sum of products.  This one speaks about one token at a time, with this software and these settings.")
    wrong = [k for k in LINES if table[k][1]]
    if not wrong:
        print(f"NO VIOLATION OF TABLE 1 FOUND ({sum(t[0] for t in table.values()):,} results; {name}, PyTorch {torch.__version__}, {setting})")
        sys.exit(0)
    if dev == "cuda":
        helps = "torch.backends.cuda.matmul.allow_bf16_reduced_precision_reduction = False (try --sum16 off)" if SUM in wrong and allow.allow_bf16_reduced_precision_reduction else "another version of PyTorch, or the processor (--device cpu)"
    else:
        helps = "PyTorch 2.16.0 (2.12 only for one token at a time), or torch.backends.mkldnn.enabled = False (try --no-onednn)" if onednn else "another version of PyTorch"
    print("VIOLATION OF TABLE 1: " + "; ".join(f"{k} ({table[k][1]:,} of {table[k][0]:,} results)" for k in wrong)
          + f".  The first: {table[wrong[0]][2]}.  The theorem says nothing about this machine as it is.  What has helped elsewhere: {helps}")
    sys.exit(1)


if __name__ == "__main__":
    main()
