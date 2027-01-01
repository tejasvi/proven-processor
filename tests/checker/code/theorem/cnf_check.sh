#!/bin/bash
# cnf_check.sh FOLDER    the kept formulas of the search over all values with another copy of a solver (the cadical of the Lean toolchain): each must be unsatisfiable, and satisfiable once its last
# clause (some goal fails) is taken out
one() { f=$1; n=$(basename $f .cnf); a=$(cadical -q $f | grep '^s ' | cut -c3-)
  awk 'NR==FNR{t=FNR;next} /^p cnf/{print $1,$2,$3,$4-1;next} FNR<t{print}' $f $f > w_$n.cnf; b=$(cadical -q -n w_$n.cnf | grep '^s ' | cut -c3-); rm -f w_$n.cnf
  echo "$n $(sha256sum < $f | cut -c1-64) $a / without the last clause: $b"; }
export -f one
ls "$1"/*.cnf | xargs -P 6 -L1 bash -c 'one $0'
