#!/bin/bash
# proofs.sh BIN_DIR OUT_DIR CNF...    a second solver answers every CNF, its proof is checked by drat-trim
# (each CNF says: "some obligation fails or some predicted token differs"; it must be unsatisfiable)
B=$1; O=$2; shift 2; mkdir -p $O; T=$O/proofs.tsv
printf 'cnf\tsha256\tvariables\tclauses\tanswer\tproof_bytes\tproof_checked\tseconds\n' > $T
for f in "$@"; do
  n=$(basename $f .cnf); t0=$(date +%s.%N)
  a=$($B/cadical -q --no-binary $f $O/$n.drat | grep '^s ' | cut -c3-)
  c=$($B/drat-trim $f $O/$n.drat -t 100000 2>/dev/null | grep -c 's VERIFIED')
  t1=$(date +%s.%N)
  read -r _ _ v cl < <(grep '^p cnf' $f)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%.1f\n' $n $(sha256sum < $f | cut -c1-64) $v $cl "$a" $(stat -c %s $O/$n.drat) "$([ $c = 1 ] && echo yes || echo NO)" $(echo "$t1 - $t0" | bc) >> $T
  xz -f -T1 $O/$n.drat 2>/dev/null || gzip -f $O/$n.drat
done
echo "files $(($(wc -l < $T) - 1)), unsatisfiable $(grep -c $'\tUNSATISFIABLE\t' $T), proofs checked $(grep -c $'\tyes\t' $T)"
