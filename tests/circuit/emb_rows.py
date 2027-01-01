"""Copy the embedding rows of the machine's tokens and of a few text tokens into one small file.   python emb_rows.py MODEL_DIR OUT.npz ID..."""
import sys

import numpy as np

from stfile import Checkpoint

emb = Checkpoint(sys.argv[1]).raw("model.embed_tokens.weight")
ids = sorted(set(map(int, sys.argv[3:])))
np.savez_compressed(sys.argv[2], ids=np.array(ids), rows=np.array(emb[ids]))
