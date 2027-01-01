#!/bin/bash
# net_parts.sh DIR JOBS    the test of Chip.Net on every part and piece of a recorded run (the files that streams2.py writes).  LEAN_PATH: Mathlib and the compiled modules of the proof
D=$1; HERE=$(dirname "$(realpath "$0")"); export HERE
one() { f=$1; l=$2; lean --run "$HERE/NetTest2.lean" $l < $f.txt > $f.out 2>&1; echo "rc $?" >> $f.out; }
export -f one
for f in $D/p*_*.txt; do b=$(basename $f .txt); l=${b#p}; echo "${f%.txt} ${l%%_*}"; done | xargs -P $2 -L1 bash -c 'one $0 $1'
