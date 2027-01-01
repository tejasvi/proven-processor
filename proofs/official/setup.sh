#!/bin/bash
# setup.sh     makes official/gen (the official RISC-V model in Lean 4, text unchanged) and official/lean-sail (the runtime library of the Sail compiler)
# The model's text is unpacked from generated.tar.gz; regenerate.sh makes the same bytes again from the official source.
# The runtime library is fetched from github.com/rems-project/lean-sail, tag v10, or taken from the folder LEAN_SAIL if that is set; it gets a small addition at the end of one file
# (lean435_repair.lean.txt: two notation rules and one instance, for Lean 4.34 and later).
set -eu; export LC_ALL=C
cd "$(dirname "$(readlink -f "$0")")"
rm -rf gen lean-sail Lean_RV32D_executable
tar -xzf generated.tar.gz; mv Lean_RV32D_executable gen
H=$(cd gen && find . -name '*.lean' | sort | xargs sha256sum | sha256sum | cut -c1-64)
[ "$H" = "$(cat generated.sha256)" ] || { echo "the text of the official model is not the expected one: $H"; exit 1; }
if [ -n "${LEAN_SAIL:-}" ]; then cp -r "$LEAN_SAIL" lean-sail; else
  git clone -q https://github.com/rems-project/lean-sail lean-sail; git -C lean-sail checkout -q e4745c82fe329f162700020dcd31da6b342473b9; fi
rm -rf lean-sail/.lake lean-sail/.git
S=$(cd lean-sail && cat Sail.lean $(find Sail -name '*.lean' | sort) | sha256sum | cut -c1-64)
[ "$S" = "$(cat lean-sail.sha256)" ] || { echo "the runtime library is not the expected one: $S"; exit 1; }
cat lean435_repair.lean.txt >> lean-sail/Sail/Sail.lean
cat ../lean-toolchain | tee gen/lean-toolchain > lean-sail/lean-toolchain
rm -f gen/lake-manifest.json lean-sail/lake-manifest.json
python3 - gen/lakefile.toml <<'PY'
import re, sys
p = sys.argv[1]; s = open(p).read()
s, n = re.subn(r'name = "Sail"\ngit = "[^"]*"\nrev = "[^"]*"', 'name = "lean-sail"\npath = "../lean-sail"', s)
assert n == 1, "require block not found"
open(p, "w").write(s)
PY
echo "official model: $(find gen -name '*.lean' | wc -l) files, $(cat $(find gen -name '*.lean') | wc -l) lines, text as expected"
