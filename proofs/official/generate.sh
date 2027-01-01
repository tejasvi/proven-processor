#!/bin/bash
# generate.sh SAIL_RISCV_DIR CONFIG.json OUT_DIR MODULE...
# Runs the public Sail compiler on the unchanged official RISC-V model (release 0.14.1) and writes the Lean 4 translation.
# The flags are those of the official build target generated_lean_executable_rv32d (model/CMakeLists.txt of that release);
# the module names are the value of the official option SAIL_MODULES, the configuration file is the official input --config.
set -eu
SRC=$(readlink -f "$1"); CFG=$(readlink -f "$2"); mkdir -p "$3"; OUT=$(readlink -f "$3"); shift 3
cd "$SRC/model"
sail --strict-var --strict-bitvector --strict-exponentials --require-version "$(tr -d ' \n' < ../cmake/sail_required_version.txt)" \
  --memo-z3-path "$OUT/sail_smt_cache" \
  --config "$CFG" --lean --memo-z3 --lean-output-dir "$OUT" --lean-force-output \
  --lean-non-beq-type instruction ${EXTRA_FLAGS:-} \
  --lean-non-beq-type ExecutionResult --lean-non-beq-type Step \
  --lean-import-file ../handwritten_support/RiscvExtrasExecutable.lean -o Lean_RV32D_executable \
  "$@" riscv.sail_project
