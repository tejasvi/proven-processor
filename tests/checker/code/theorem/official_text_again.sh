#!/bin/bash
# official_text_again.sh DL GEN USED    translates the official RISC-V model once more from the release archive with the released compiler, and compares the text with the one the theorems use.
#   DL    the archives sail-riscv-0.14.1.tar.gz and sail-0.20.3-Linux-x86_64.tar.gz;   GEN   default_config.py, machine_config.py, generate.sh, rv32im_zba.json;   USED   the folder with the .lean files in use
set -eu
DL=$(realpath "$1"); GEN=$(realpath "$2"); USED=$(realpath "$3")
mkdir -p again/src again/sail; cd again
tar -C src -xzf "$DL/sail-riscv-0.14.1.tar.gz"; tar -C sail -xzf "$DL/sail-0.20.3-Linux-x86_64.tar.gz"
SRC=$(ls -d src/*/ | head -1); SAIL=$(realpath "$(dirname "$(find sail -name sail -type f | head -1)")")
cp "$GEN"/* .
python3 default_config.py "$SRC/config/config.json.in" 32 8 5 default.json
python3 machine_config.py default.json mine.json mine.changes.txt; cmp mine.json rv32im_zba.json && echo "configuration made again: same file"
PF=""; for f in translate_PTE_addr update_and_write_pte pt_walk translate_stage translate_g_stage translate_TLB_hit translate_TLB_miss translate; do PF="$PF --lean-partial-function $f"; done
mkdir -p out
EXTRA_FLAGS="$PF" PATH=$SAIL:$PATH bash generate.sh "$SRC" mine.json out I_insts M_insts Zba Zifencei Zicsr_insts Zicntr Zkr Sscofpmf Ssqosid Zicbom_insts Zicboz Zicfiss_regs Zaamo Zimop postlude > sail.log 2>&1
G=$(dirname "$(find out -name 'LeanRV32DExecutable.lean' | head -1)")
( cd "$G" && find . -name '*.lean' | sort | xargs sha256sum ) > new.sha; ( cd "$USED" && find . -name '*.lean' -not -path './.lake/*' | sort | xargs sha256sum ) > used.sha
diff new.sha used.sha && echo "all $(wc -l < new.sha) files are the same"
