"""Write the stored feed-forward weights as Lean data, with the tables of shared columns.

usage: gen_data.py named.pkl raw_ff.json OUT_DIR [UNITS_PER_LITERAL] [UNITS_PER_MODULE]
Raw numbers come from the file (raw_ff.json); the named circuit gives only the tables: column of each value, value removed by each
value, value in each column before each part.
"""
import json
import os
import pickle
import sys

named, rawf, out = sys.argv[1:4]
PER_LIT = int(sys.argv[4]) if len(sys.argv) > 4 else 32
PER_MOD = int(sys.argv[5]) if len(sys.argv) > 5 else 1024
d = pickle.load(open(named, "rb"))
raw = json.load(open(rawf))
os.makedirs(out, exist_ok=True)
NOTHING = 4095
FIRST = d["m"] + 1  # machine column of slot 0
dims, nodes, slots = d["dims"], d["nodes"], d["slots"]
col = {i: FIRST + s for i, s in slots.items()}
top = max(n[2] for n in nodes)
# extra numbers for sums that two groups of heads write one after the other: value -> number of the half sum
extra, nxt = {}, len(dims)
writers = {}
for n in nodes:
    if n[0] == "head":
        for vh in n[5]:
            for _, dd, _ in vh["out"]:
                writers.setdefault(dd, set()).add(n[2])
half = {}
for dd in sorted(writers):
    if len(writers[dd]) > 1:
        half[dd] = nxt
        nxt += 1
print("half sums", {dims[k][0]: (v, sorted(writers[k])) for k, v in list(half.items())[:3]}, len(half))
# numbers for the predicted code and the marker after the last part, which reuse the columns of the token's own code and marker
out_id = {}
for n in nodes:
    if n[0] == "ffn" and n[4] and n[2] == top:
        out_id[n[3]] = nxt
        nxt += 1
print("written again in the last part:", len(out_id), "first number", min(out_id.values()))
# value in each column before each sublayer; level[v]: the first sublayer before which value v stands in its column
own = {c: NOTHING for c in range(FIRST - 1, 1408)}
heads_later = set(writers)
level = {}
for i in sorted(slots):
    if dims[i][1] == "token" and i not in heads_later:
        own[col[i]] = i
        level[i] = 1
own_at = {}
for lv in range(1, top + 2):
    own_at[lv] = dict(own)
    for n in nodes:
        if n[2] != lv:
            continue
        if n[0] == "ffn":
            if not n[4]:
                want = d["subtract"].get(n[3], NOTHING)
                assert own_at[lv][col[n[3]]] == want, (n[1], own_at[lv][col[n[3]]], want)
                own[col[n[3]]] = n[3]
                level[n[3]] = lv + 1
            elif lv == 2:
                assert n[1] == "code.clear"
                own[col[n[3]]] = NOTHING
            else:
                own[col[n[3]]] = out_id[n[3]]
                level[out_id[n[3]]] = lv + 1
        else:
            for vh in n[5]:
                for _, dd, _ in vh["out"]:
                    last = max(writers[dd])
                    if lv == min(writers[dd]):
                        assert own_at[lv][col[dd]] == NOTHING, (n[1], dims[dd])
                    v = dd if lv == last else half[dd]
                    own[col[dd]] = v
                    level[v] = lv + 1
    if lv == top:
        keep = {col[i] for i in d["keep"]}
        for c in own:
            if c not in keep:
                own[c] = NOTHING
for dd, v in list(half.items()) + list(out_id.items()):
    col[v] = col[dd]


def pack(vals, bits=12):
    x = 0
    for i, v in enumerate(vals):
        assert 0 <= v < 1 << bits
        x |= v << (bits * i)
    return x


def lit(x, name, doc):
    """a definition of a large number, written in pieces of at most 1,024 hex digits"""
    h = f"{x:x}"
    if len(h) <= 1024:
        return f"/-- {doc} -/\ndef {name} : ℕ := 0x{h}\n"
    parts = []
    while h:
        parts.append(h[-1024:])
        h = h[:-1024]
    s = f"/-- {doc} -/\ndef {name} : ℕ :=\n"
    s += " +\n".join(f"  0x{p.lstrip('0') or '0'}" + (f" * 2 ^ {4096 * i}" if i else "") for i, p in enumerate(parts))
    return s + "\n"


n_ids = nxt
with open(f"{out}/Tables.lean", "w") as f:
    f.write("/-\nChip.Data.Tables: which column of the residual stream holds which value (generated).\n-/\nimport Chip.Raw\n\nnamespace Chip.Data\n\n")
    f.write(lit(pack([col.get(i, 0) for i in range(n_ids)]), "slotT", "the column of each value, 12 bits each"))
    f.write("\n")
    f.write(lit(pack([d["subtract"].get(i, 0) for i in range(len(dims))]), "oldT", "the value whose column a value takes over, 0 if none"))
    f.write("\n")
    f.write(lit(pack([level.get(i, 0) for i in range(n_ids)]), "levelT", "the first part before which a value stands in its column"))
    for lv in range(1, top + 2):
        f.write("\n" + lit(pack([own_at[lv].get(c, NOTHING) for c in range(1408)]), f"own{lv}T",
                           f"the value in each column before part {lv}; 4095 if there is none"))
    f.write("\n/-- the table for part `l` -/\ndef ownT : ℕ → ℕ\n" + "".join(f"  | {lv} => own{lv}T\n" for lv in range(1, top + 2)) + "  | _ => 0\n")
    f.write("\n/-- entry `i` of a packed table -/\ndef entry (t i : ℕ) : ℕ := (t >>> (12 * i)) % 4096\n\nend Chip.Data\n")


def words(u):
    w = [u[1], u[2], len(u[3]), len(u[4])]
    for c, b in u[3] + u[4]:
        w += [c, b]
    return w


summary = {}
# the stored entries of a row in the order of the value numbers they mean (constant columns first)
for lv in range(2, top + 1, 2):
    L = lv // 2 - 1
    units = raw[str(L)]
    own_l = own_at[lv]
    key = lambda e: -1 if e[0] < d["m"] else own_l[e[0]]
    units = [[u[0], u[1], u[2], sorted(u[3], key=key), sorted(u[4], key=key)] for u in units]
    mods = [units[i:i + PER_MOD] for i in range(0, len(units), PER_MOD)] or []
    for mi, us in enumerate(mods):
        lits = [us[i:i + PER_LIT] for i in range(0, len(us), PER_LIT)]
        with open(f"{out}/R{lv}_{mi}.lean", "w") as f:
            f.write(f"/-\nChip.Data.R{lv}_{mi}: stored units {mi * PER_MOD} to {mi * PER_MOD + len(us) - 1} of feed-forward part {lv} (generated from the model file).\n-/\n"
                    "import Chip.Raw\n\nnamespace Chip.Data\n\n")
            for i, g in enumerate(lits):
                x = 0
                for j, w in enumerate([y for u in g for y in words(u)]):
                    x |= w << (16 * j)
                f.write(lit(x, f"r{lv}_{mi}_{i}", f"{len(g)} units"))
            f.write(f"\ndef R{lv}_{mi} : List (ℕ × ℕ) := [" + ", ".join(f"({len(g)}, r{lv}_{mi}_{i})" for i, g in enumerate(lits)) + "]\n\nend Chip.Data\n")
    summary[lv] = (len(units), len(mods))
print(summary, "values", len(dims), "numbers", n_ids)
json.dump(dict(summary={str(k): v for k, v in summary.items()}, half={dims[k][0]: v for k, v in half.items()}), open(f"{out}/summary.json", "w"))
