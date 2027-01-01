#!/bin/bash
# build.sh SOURCE OUT   builds the calculator without own instructions, for the chat program of the model
# SOURCE: the folder experimental/riscv of github.com/divagr18/qwenputer at commit 0cab57038a8b218dabe481f994174c3437405e3d (MIT licence); OUT: a folder for the result.
# Used from it, unchanged: env/calc/calc.c, env/crt0.S, env/sys.c, env/rt.h, env/rom.ld.  Ours: bn.h beside this script.
# Compiler: gcc-riscv64-unknown-elf 13.2.0-11ubuntu1+12 and picolibc-riscv64-unknown-elf 1.8.6-2, packages of Ubuntu 24.04.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ENV=$1/chipformer/rv/env
OUT=$2
PICO=/usr/lib/picolibc/riscv64-unknown-elf
GCC=riscv64-unknown-elf-gcc
LIBGCC=$($GCC -march=rv32im -mabi=ilp32 -print-libgcc-file-name)
OPT=${OPT:--O2}
B=$(mktemp -d)
mkdir -p "$OUT"
cp "$ENV/calc/calc.c" "$ENV/crt0.S" "$ENV/sys.c" "$ENV/rt.h" "$HERE/bn.h" "$B/"
# calc_in first in RAM (0x100), as in the original
sed 's/  .data : {/  .calcin : { *(.calcin) } > RAM\n  .data : {/' "$ENV/rom.ld" > "$B/calc.ld"
cd "$B"
for v in calc:-DNONE calc-bridge:-DBRIDGE; do
  n=${v%%:*}
  for f in crt0.S calc.c sys.c; do
    $GCC -march=rv32im_zba -mabi=ilp32 $OPT ${v#*:} -isystem "$PICO/include" -I. -c -o "${f%.*}.o" $f
  done
  $GCC -march=rv32im_zba -mabi=ilp32 -nostdlib -nostartfiles -static -Tcalc.ld -o plain.elf crt0.o calc.o sys.o \
    -Wl,--start-group "$PICO/lib/release/rv32im/ilp32/libc.a" "$LIBGCC" -Wl,--end-group
  riscv64-unknown-elf-strip --strip-all --remove-section=.comment --remove-section=.riscv.attributes plain.elf
  cp plain.elf "$OUT/$n-plain.elf"
done
cd /
rm -rf "$B"
sha256sum "$OUT/calc-plain.elf" "$OUT/calc-bridge-plain.elf"
