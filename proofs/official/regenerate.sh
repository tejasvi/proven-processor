#!/bin/bash
# regenerate.sh SAIL_RISCV SAIL_BIN DEST     translates the official RISC-V model into Lean again (about 5 minutes) and compares the text with generated.tar.gz
#   SAIL_RISCV  github.com/riscv/sail-riscv, commit e4b243f4eb5d1ed05bbbc030ad338c2a32c45d72 (release 0.14.1)
#   SAIL_BIN    folder with the released program sail 0.20.3 (github.com/rems-project/sail, tag 0.20.3-binary) and z3
#   DEST        new folder for the result
# The configuration is the official template for 32 bit with the settings of machine_config.py (all listed in rv32im_zba.changes.txt).
set -eu; export LC_ALL=C
H=$(dirname "$(readlink -f "$0")"); S=$(readlink -f "$1"); B=$(readlink -f "$2"); mkdir "$3"; D=$(readlink -f "$3")
python3 -I "$H/default_config.py" "$S/config/config.json.in" 32 8 5 "$D/default.json" > /dev/null
python3 -I "$H/machine_config.py" "$D/default.json" "$D/rv32im_zba.json" "$D/changes.txt" > /dev/null
cmp "$D/rv32im_zba.json" "$H/rv32im_zba.json"; echo "configuration: as expected"
P=""; for f in translate_PTE_addr update_and_write_pte pt_walk translate_stage translate_g_stage translate_TLB_hit translate_TLB_miss translate; do P="$P --lean-partial-function $f"; done
PATH=$B:$PATH EXTRA_FLAGS="$P" bash "$H/generate.sh" "$S" "$D/rv32im_zba.json" "$D/out" \
  I_insts M_insts Zba Zifencei Zicsr_insts Zicntr Zkr Sscofpmf Ssqosid Zicbom_insts Zicboz Zicfiss_regs Zaamo Zimop postlude > "$D/sail.log" 2>&1
cd "$D/out/Lean_RV32D_executable"; X=$(find . -name '*.lean' | sort | xargs sha256sum | sha256sum | cut -c1-64)
[ "$X" = "$(cat "$H/generated.sha256")" ] && echo "the official model in Lean: the same bytes ($X)" || { echo "DIFFERENT: $X"; exit 1; }
