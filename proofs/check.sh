#!/bin/bash
# check.sh [JOBS]     the one command: fetches what is missing, builds the whole proof from nothing, lets two kernels check the finished theorems from an empty environment,
# and only then prints their axioms.  Last line "ALL OK", or it stops before with "FAILED: ...".  JOBS: number of files that are compiled at the same time (default 8).
# SMALL=1  builds everything and prints the axioms, without the second run of the kernels on the finished theorems (that needs much memory).  Lean's kernel checks every theorem while
#          it builds; what this mode leaves out is the check of the finished result from an empty environment, and the second kernel.
# KEEP=1  takes over what is built already (lake compares the sources of a file and of everything it imports, the official model included).
# MODULES=1  replays every module of the proof with leanchecker too, theorems that nothing uses included, beside the two kernels (that needs much more memory).
set -eu; export LC_ALL=C
cd "$(dirname "$(readlink -f "$0")")"; J=${1:-8}; mkdir -p log
t() { echo "$(date -u +%FT%TZ) $*"; }
fail() { echo "FAILED: $*"; exit 1; }
if [ ! -x /usr/bin/time ]; then clock() { shift; "$@"; }; else clock() { local f=$1; shift; /usr/bin/time -f "$f" "$@"; }; fi; export -f clock   # time and memory of one program
sum() { find "$1" -name '*.lean' -not -path '*/.lake/*' | sort | xargs sha256sum | sha256sum | cut -c1-64; }
command -v lake > /dev/null || fail "Lean is missing: install elan (github.com/leanprover/elan); it fetches the version that the file lean-toolchain names"
export PATH=$(lean --print-prefix)/bin:$PATH   # leanexport and nanoda_bin come with Lean, but elan puts only lean and lake on the path
t "$(lean --version)"
if [ ! -e official/gen/lakefile.toml ]; then t "0 the official model and the runtime library of the Sail compiler"; bash official/setup.sh; fi
if [ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then t "0 Mathlib (compiled files, several GB)"; lake exe cache get > log/cache.log 2>&1 || { tail -20 log/cache.log; fail "Mathlib"; }; fi
t "proof: $(find src -name '*.lean' | wc -l) files, $(cat $(find src -name '*.lean') | wc -l) lines, sha256 over the sorted list $(sum src)"
M=$(cd official/gen && sum .); [ "$M" = "$(cat official/generated.sha256)" ] || fail "the text of the official model is not the expected one"
t "official model: $(find official/gen -name '*.lean' -not -path '*/.lake/*' | wc -l) files, sha256 over the sorted list $M; runtime library $(cd official/lean-sail && sum .); mathlib $(git -C .lake/packages/mathlib rev-parse HEAD)"
[ -n "${KEEP:-}" ] || rm -rf .lake/build official/gen/.lake official/lean-sail/.lake
t "1 build, $J jobs, $([ -d .lake/build ] && echo "on top of an earlier one" || echo "from an empty folder")"
S=$SECONDS; LEAN_NUM_THREADS=$J lake build > log/build.log 2>&1 || { tail -40 log/build.log; fail build; }
t "built in $((SECONDS - S)) s: $(tail -1 log/build.log)"
grep -q "declaration uses" log/build.log && fail "a file uses sorry"
export LEAN_PATH=$(lake env printenv LEAN_PATH)
# every module once more, with Lean's kernel; runs beside the other checks
replay() {
  ( for d in .lake/build/lib/lean official/gen/.lake/build/lib/lean official/lean-sail/.lake/build/lib/lean; do ( cd $d && find . -name '*.olean' | sed 's|^\./||; s|\.olean$||; s|/|.|g' ); done ) | grep -v '^SailTest' | sort > log/modules.txt
  one() { ( export LEAN_NUM_THREADS=2; clock '%e s %M kB' timeout 3000 leanchecker "$1" > "log/replay.$1.log" 2>&1; echo "$1 rc $? $(tail -1 "log/replay.$1.log")" ); }
  export -f one; local S=$SECONDS; xargs -P $(((J + 1) / 2)) -I{} bash -c 'one {}' < log/modules.txt > log/replay.txt
  local n=$(wc -l < log/modules.txt) k=$(grep -c ' rc 0 ' log/replay.txt); t "every module once more: rc 0 for $k of $n, $((SECONDS - S)) s, largest $(awk '{print $(NF-1)}' log/replay.txt | sort -n | tail -1) kB"
  [ "$k" = "$n" ] || { grep -v ' rc 0 ' log/replay.txt | head; return 1; }
}
R=""; K=""; E=""
stop() { local p; for p in $(ps -o pid= --ppid "$1"); do stop "$p"; done; kill "$1" 2> /dev/null || true; }
trap 'for p in $R $K; do stop "$p"; done' EXIT   # nothing goes on when this command is interrupted
if [ -n "${MODULES:-}" ]; then t "every module once more, $(((J + 1) / 2)) at the same time"; replay & R=$!; fi
if [ -n "${SMALL:-}" ]; then t "2 left out (SMALL=1): the two kernels on the finished theorems"; else
T=$(sed -n 's/^#print axioms //p' Axioms.lean | tr '\n' ' '); I=$(sed -n 's/^import //p' Axioms.lean | tr '\n' ' ')
t "2 two kernels, side by side, each from an empty environment: $T"
clock 'export: %e s %M kB' leanexport $I -- $T > log/theorems.export || E=export; t "export: $(wc -l < log/theorems.export) lines"
if [ -z "$E" ]; then
cat > log/nanoda.json <<J
{"export_file_path": "log/theorems.export", "use_stdin": false, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "num_threads": $((J < 8 ? J : 8)), "nat_extension": true, "string_extension": true, "print_success_message": true}
J
kernel() { local b=0; clock '%e s %M kB' leanchecker --from-export log/theorems.export > log/leankernel.log 2>&1 || b=$?; t "Lean's own kernel: rc $b; $(tr '\n' ' ' < log/leankernel.log | tail -c 300)"; return $b; }
kernel & K=$!
clock '%e s %M kB' nanoda_bin log/nanoda.json > log/nanoda.log 2>&1 && a=0 || a=$?; t "nanoda: rc $a; $(tr '\n' ' ' < log/nanoda.log | tail -c 300)"
wait $K || E="Lean's own kernel"; K=""; [ $a = 0 ] || E="nanoda${E:+, $E}"
fi; fi
if [ -n "$R" ]; then wait $R || E="${E:+$E, }replay"; R=""; fi
[ -z "$E" ] || fail "$E"
t "3 axioms"
lean Axioms.lean > log/axioms.txt 2>&1 || { cat log/axioms.txt; fail axioms; }
cat log/axioms.txt
[ "$(grep -c 'depends on axioms' log/axioms.txt)" = "$(grep -c '^#print axioms' Axioms.lean)" ] || fail "an axiom line is missing"
sed 's/.*depends on axioms: \[//; s/\]$//; s/, /\n/g' log/axioms.txt | grep -vx 'propext\|Classical.choice\|Quot.sound' && fail "another axiom"
t "ALL OK$([ -z "${SMALL:-}" ] || echo ", without the second run of the kernels")"
