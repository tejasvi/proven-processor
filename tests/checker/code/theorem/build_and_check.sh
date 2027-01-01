#!/bin/bash
# build_and_check.sh SRC OUT    compiles every module of the proof from nothing; exports the theorems; walks the export for axioms; lets two kernels check it from an empty environment.
#   SRC       the folder proofs/src
#   OFFICIAL  the compiled Lean text of the official RISC-V model and its runtime library: folders gen/ and lean-sail/, each with .lake/build/lib/lean
#   Lean 4.35.0-rc3 on the PATH, LEAN_PATH set to Mathlib's compiled files.  JOBS modules at a time (a few need 40 GB each); nanoda needs 90 GB here, Lean's own kernel 30 GB.
set -eu
SRC=$(realpath "$1"); OUT=$2; HERE=$(dirname "$(realpath "$0")"); JOBS=${JOBS:-8}
mkdir -p "$OUT/bld" "$OUT/none"; OUT=$(realpath "$OUT"); cd "$OUT"; : > none.sha256
export LEAN_PATH=$OUT/bld:$OFFICIAL/lean-sail/.lake/build/lib/lean:$OFFICIAL/gen/.lake/build/lib/lean:$LEAN_PATH
( cd "$SRC" && find . -name '*.lean' | sed 's#^./##' | sort | xargs sha256sum ) > sources.sha256
python3 "$HERE/mk4.py" "$SRC" bld none none.sha256 "$JOBS" RiscvFloat ShaModel SameWord RomWord Chip/Sharp Chip/FloatMemory Chip/TenAll Sha/ProgramTest Sha/SpecTest
T="Chip.published_model_runs_riscv Chip.published_model_ends_riscv Chip.published_model_serves_riscv Chip.published_run_exists Chip.HoldsRun.bits Chip.HoldsRun.count Chip.published_model_hashes
 Chip.official_hashes Chip.hash_run_exists Chip.model_runs_riscv Chip.model_ends_riscv Chip.model_serves_riscv Chip.riscv_run_exists Chip.call_runs_riscv Chip.call_ends_riscv Chip.call_serves_riscv
 Chip.model_sharp Chip.Remembers.kept Chip.ten_instructions same_word Link.decode_official Link.official_step Link.official_run_ticks Link.official_from_start Chip.official_follows Chip.startFor_starts
 Chip.starts_plainOf"
leanexport ShaModel SameWord Chip.Sharp Chip.FloatMemory Chip.TenAll -- $T > final.export; sha256sum final.export
python3 -I "$HERE/walk.py" final.export $T > walk.txt; grep "rests on\|not safe\|suspicious" walk.txt
[ "${KERNELS:-1}" = 1 ] || exit 0                          # KERNELS=0: stop here
cat > nanoda.json <<'J'
{"export_file_path": "final.export", "use_stdin": false, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true,
 "num_threads": 16, "nat_extension": true, "string_extension": true, "print_success_message": true}
J
nanoda_bin nanoda.json > nanoda.log 2>&1; echo "nanoda rc $?"
leanchecker --from-export final.export > official.log 2>&1; echo "Lean's own kernel rc $?"
