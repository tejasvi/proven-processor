"""Save the states that the host writes for each program: python save_states.py PROGRAMS.jsonl OUT_DIR
One file per program: rows (layer, value head, row, column, value) of all numbers that are not 0."""
import json
import os
import sys

import numpy as np

from run_common import states_of

for x in open(sys.argv[1]):
    p = json.loads(x)
    S, out = states_of(p), []
    for L in range(11):
        i = np.argwhere(S[L] != 0)
        if len(i):
            out.append(np.concatenate([np.full((len(i), 1), L), i, S[L][tuple(i.T)][:, None]], 1).astype(np.float64))
    a = np.concatenate(out)
    np.savez_compressed(os.path.join(sys.argv[2], p["name"] + ".states.npz"), layer_valuehead_row_column_value=a)
    print(p["name"], a.shape)
