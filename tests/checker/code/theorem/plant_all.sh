#!/bin/bash
# plant_all.sh PROGRAM BASE NAME...    planted errors, three at a time.  PROGRAM is plant.py, plant2.py or plant3.py; BASE is a folder with the unchanged sources and, in BASE/build, their compiled files.
# OFFICIAL and LEAN_PATH as in build_and_check.sh.
set -eu
PROG=$(realpath "$1"); export BASE=$(realpath "$2"); shift 2
export LEAN_PATH=$OFFICIAL/lean-sail/.lake/build/lib/lean:$OFFICIAL/gen/.lake/build/lib/lean:$LEAN_PATH
printf '%s\n' "$@" | xargs -P 3 -I{} bash -c "python3 '$PROG' {} 8" | tee planted.txt
