"""compiles everything that Riscv needs, from my own copy of the sources; a compiled file of my earlier build is taken over only if the file and everything it imports have the same checksums as there.
usage: python3 mk4.py SRC OUT OLD_BUILD OLD_SUMS JOBS TOP..."""
import hashlib, os, re, shutil, subprocess, sys, time
src, out, oldb, sums, J = sys.argv[1:6]
J = int(J); tops = sys.argv[6:]
src, out, oldb = map(os.path.abspath, (src, out, oldb))
old = {l.split()[1][:-5]: l.split()[0] for l in open(sums)}
text = lambda m: open(f"{src}/{m}.lean").read()
imp, todo = {}, list(tops)
while todo:
    m = todo.pop()
    if m in imp: continue
    imp[m] = [x.replace(".", "/") for x in re.findall(r"^import (\S+)", text(m), re.M) if os.path.exists(f"{src}/{x.replace('.', '/')}.lean")]
    todo += imp[m]
memo = {}
def same(m):
    if m not in memo:
        memo[m] = old.get(m) == hashlib.sha256(text(m).encode()).hexdigest() and os.path.exists(f"{oldb}/{m}.olean") and all(same(x) for x in imp[m])
    return memo[m]
done = {m for m in imp if same(m)}
for m in done:
    os.makedirs(os.path.dirname(f"{out}/{m}"), exist_ok=True)
    shutil.copy(f"{oldb}/{m}.olean", f"{out}/{m}.olean")
left = set(imp) - done
print("modules needed", len(imp), "taken over", len(done), "to compile", len(left), sorted(left)[:60], flush=True)
run, bad = {}, []
os.chdir(src)
while left or run:
    for m in sorted(left, key=lambda m: -len(text(m))):
        if len(run) < J and all(x in done for x in imp[m]):
            left.discard(m)
            os.makedirs(os.path.dirname(f"{out}/{m}"), exist_ok=True)
            run[m] = (subprocess.Popen(["lean", "-DmaxHeartbeats=400000", "-o", f"{out}/{m}.olean", f"{m}.lean"], stdout=open(f"{out}/{m}.log", "w"), stderr=subprocess.STDOUT), time.time())
    if not run: break
    time.sleep(0.3)
    for m, (p, t) in list(run.items()):
        if p.poll() is not None:
            del run[m]
            if p.returncode: bad.append(m); print(m, "rc", p.returncode, open(f"{out}/{m}.log").read()[:900], flush=True)
            else: done.add(m)
print("compiled files", len(done), "of", len(imp), "failed", bad, "not started", sorted(left)[:10])
