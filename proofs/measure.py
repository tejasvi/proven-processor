#!/usr/bin/env python3
"""measure.py TREE JOBS LOG [NAME=VALUE ...]     runs `check.sh JOBS` in TREE at low priority and measures the memory it needs

Written to LOG at the end: the largest processes (peak resident memory, with the module they worked on), and the greatest sum over all processes at one moment, shared pages counted once
(proportional set size, sampled every 10 s).  NAME=VALUE: environment for check.sh (KEEP=1, MODULES=1).
If less than 20 GB of the machine's memory stay free, the run that this program started is ended, nothing else.
"""
import os
import signal
import subprocess
import sys
import time

tree, jobs, log = sys.argv[1:4]
env = dict(os.environ, **dict(a.split("=", 1) for a in sys.argv[4:]))
out = open(log, "w")
child = subprocess.Popen(["nice", "-n", "10", "bash", "check.sh", jobs], cwd=tree, env=env, stdout=out, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, start_new_session=True)
peak, most, least, step, stopped = {}, (0, 0), 1 << 60, 0, False
T0 = time.time()


def field(path, name):
    try:
        for l in open(path):
            if l.startswith(name):
                return int(l.split()[1])
    except (OSError, ValueError, IndexError):
        pass
    return 0


def members():
    for p in os.listdir("/proc"):
        if p.isdigit():
            try:
                if int(open(f"/proc/{p}/stat").read().rsplit(")", 1)[1].split()[2]) == child.pid:
                    yield p, open(f"/proc/{p}/cmdline").read().split("\0")
            except (OSError, ValueError, IndexError):
                continue


def label(cmd):
    c = [x for x in cmd if x]
    if not c:
        return None
    b = os.path.basename(c[0])
    if b in ("bash", "nice", "time", "xargs", "sh", "sleep", "tail", "git", "sort"):
        return None
    f = [x for x in c[1:] if x.endswith((".lean", ".json", ".export")) and "setup" not in x and "ilean" not in x]
    return b + " " + (os.path.relpath(f[0], tree) if f and f[0].startswith("/") else f[0] if f else " ".join(c[1:3]))


while child.poll() is None:
    total = 0
    for p, cmd in members():
        n = label(cmd)
        if n:
            peak[n] = max(peak.get(n, 0), field(f"/proc/{p}/status", "VmHWM:"))
        if step % 10 == 0:
            total += field(f"/proc/{p}/smaps_rollup", "Pss:")
    if total > most[0]:
        most = (total, time.time() - T0)
    free = field("/proc/meminfo", "MemAvailable:")
    least = min(least, free)
    if free < 20000000 and not stopped:
        stopped = True
        out.write(f"stopped: only {free} kB of the machine's memory were free\n")
        os.killpg(child.pid, signal.SIGTERM)
    step += 1
    time.sleep(1)
g = 1048576
out.write(f"\nend: return code {child.returncode}, {time.time() - T0:.0f} s in all, {jobs} jobs\n")
out.write(f"all processes together at most {most[0] / g:.1f} GB (shared pages counted once; {most[1]:.0f} s after the start); least free memory of the machine {least / g:.1f} GB\n")
out.write("largest processes (peak resident memory):\n")
for n, v in sorted(peak.items(), key=lambda x: -x[1])[:12]:
    out.write(f"  {v / g:6.1f} GB  {n}\n")
out.close()
