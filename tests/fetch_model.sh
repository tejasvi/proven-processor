#!/bin/bash
# fetch_model.sh DIR   fetches the published model from its author's page, at revision 5ba9ad0, whose weight files are those of 994df14, the revision that the paper names (model_revisions.txt), and checks every weight file (18.7 GB).
# Files that are there and right are kept, so it can be started again after a broken connection.
R=5ba9ad0cb4460776f6ab28295216896c3b355547
U=https://huggingface.co/divagr1925/Qwen3.5-4B-Qwenputer/resolve/$R
D=${1:?folder}; mkdir -p "$D"; cd "$D" || exit 1
cat > WEIGHTS.sha256 <<'S'
eb519d673020a5485df8a0e5383ea3f64c815679610ac5593c4791f546d4a5f6  model-00001-of-00008.safetensors
87d9524fed7a5ec476bc46e78661c3218a1ba8c37f5090129e34b8ce681a600b  model-00002-of-00008.safetensors
afd73680effff12a6d5455612e618fd71188e220e84ad944290f1c5881b68430  model-00003-of-00008.safetensors
3e8f9714c41163e33650241dc054c863e74fc73f5ef7990227aef1ce28da902a  model-00004-of-00008.safetensors
7942fca5c6994cc22b4c7e393620e22e6f107d528a933f717e7ddb914f5cb19b  model-00005-of-00008.safetensors
ed59921915d7e28697116730231792e12e6b229887be23c545434acb9d8a11c6  model-00006-of-00008.safetensors
9147f4faecde9255788ab81eb6d241f68ab066b64a02cd868c2f25b0518e640a  model-00007-of-00008.safetensors
72b67f53bfbd8ff615ab564adab5b967f8d652f7bb79823c8319d90970c8bc5f  model-00008-of-00008.safetensors
e19093118788e378d474b0a7f6d7f7c321da1fabcc6fd5ef6c68c3c28cf79e66  tokenizer.json
S
for f in config.json chipformer.json model.safetensors.index.json generation_config.json tokenizer_config.json chat_template.jinja LICENSE README.md; do
  curl -sSL --fail -o "$f" "$U/$f" || { echo "FAILED $f"; exit 1; }
done
while read -r sum f; do
  if [ -s "$f" ] && echo "$sum  $f" | sha256sum --status -c -; then echo "$f is there and right"; continue; fi
  curl -L --fail -C - -o "$f" "$U/$f" || { rm -f "$f"; curl -L --fail -o "$f" "$U/$f"; } || { echo "FAILED $f"; exit 1; }
done < WEIGHTS.sha256
sha256sum -c WEIGHTS.sha256
