"""Own evaluation of the eleven layers by the short rules of the Lean definition `Net` (Chip/Net.lean, Chip/Raw.lean, Chip/Table.lean), with my own reading of the weight files, in 64-bit
floating point, on every kept run of part (a); compared with the kept residual streams of the published model, all 1,408 machine columns behind each of the 11 layers.
Beside it: which units are ever open, which value heads write and read, and whether keys, queries, gates and decays are sharp at every position.
usage: python3 net64.py MODEL_DIR HARNESS_DIR RUN_DIR PROGRAMS.jsonl OUT.npz [BATCH]
A run with PLANT=layer,unit changes the sign of one number of that unit's gate row (the comparison has to notice it)."""
import json, os, struct, sys, time
import numpy as np
import torch
model, harness, rundir, jsonl, out = sys.argv[1:6]
B = int(sys.argv[6]) if len(sys.argv) > 6 else 64
sys.path.insert(0, harness)
import run_common as RC
where = {}
for name in sorted(os.listdir(model)):
    if name.endswith(".safetensors"):
        p = os.path.join(model, name)
        with open(p, "rb") as f:
            n = struct.unpack("<Q", f.read(8))[0]
            for k, h in json.loads(f.read(n)).items():
                if k != "__metadata__":
                    where[k] = (p, 8 + n + h["data_offsets"][0], h["dtype"], h["shape"])


def raw(k):
    p, off, dt, sh = where[k]
    assert dt == "BF16", (k, dt)
    return np.memmap(p, dtype="<u2", mode="r", offset=off, shape=tuple(sh))


num = lambda a: (np.asarray(a, dtype=np.uint32) << 16).view(np.float32).astype(np.float64)
dev = "cuda"
T = lambda a: torch.from_numpy(np.asarray(a)).to(dev)
NOREAL = bool(os.environ.get("NOREAL"))          # tokens only: no streams to compare with
plant = [int(x) for x in os.environ["PLANT"].split(",")] if os.environ.get("PLANT") else None
count = {}
layers = []
for L in range(11):
    q = f"model.layers.{L}."
    tot = 0
    for k in where:
        if k.startswith(q):
            a = np.array(raw(k))
            nz = int(np.count_nonzero(a & 0x7FFF))
            count[k] = nz
            if k.endswith(("in_proj_a.weight", "in_proj_b.weight", "in_proj_qkv.weight", "in_proj_z.weight", "gate_proj.weight", "up_proj.weight")):
                assert not (a[:, :2560] & 0x7FFF).any(), k
            if k.endswith(("out_proj.weight", "down_proj.weight")):
                assert not (a[:2560] & 0x7FFF).any(), k
    g = lambda k: num(np.array(raw(q + k)))
    assert not g("input_layernorm.weight").any() and not g("post_attention_layernorm.weight").any()
    assert not g("linear_attn.A_log").any() and (g("linear_attn.dt_bias") == -110).all() and (g("linear_attn.norm.weight") == 1).all()
    V, C, Z, a, b, O = (g("linear_attn." + k) for k in ("in_proj_qkv.weight", "conv1d.weight", "in_proj_z.weight", "in_proj_a.weight", "in_proj_b.weight", "out_proj.weight"))
    V, Z, a, b, O = V[:, 2560:], Z[:, 2560:], a[:, 2560:], b[:, 2560:], O[2560:]
    rows = np.nonzero(V.any(1))[0]
    live = [vh for vh in range(32) if O[:, vh * 128:(vh + 1) * 128].any()]
    G, U, D = g("mlp.gate_proj.weight")[:, 2560:], g("mlp.up_proj.weight")[:, 2560:], g("mlp.down_proj.weight")[2560:]
    un = np.nonzero(D.any(0))[0]
    if plant and plant[0] == L:
        i = plant[1]
        s = np.nonzero(G[i])[0][-1]
        print("planted: layer", L, "unit", i, "column", s, "number", G[i, s], "->", -G[i, s])
        G[i, s] = -G[i, s]
    layers.append(dict(rows=T(rows), V=T(V[rows]).T.contiguous(), tap=T(np.stack([C[rows, 0, 3 - t] for t in range(4)])), Z=T(Z).T.contiguous(), a=T(a).T.contiguous(), b=T(b).T.contiguous(), O=T(O).T.contiguous(), live=live,
                       un=T(un), G=T(G[un]).T.contiguous(), U=T(U[un]).T.contiguous(), D=T(D[:, un]).T.contiguous(), kk=T(np.array([v for v in live if V[2048 + (v // 2) * 128:2048 + (v // 2 + 1) * 128].any()], dtype=np.int64)), qrows=T(rows[rows < 2048]), krows=T(rows[(rows >= 2048) & (rows < 4096)]), dec=[vh for vh in live if a[vh].any()]))
print("non-zero numbers in layers 0 to 10, my reader:", sum(count.values()), "of them constants of the decay and of the head norm (dt_bias, norm):",
      sum(v for k, v in count.items() if k.endswith(("dt_bias", "linear_attn.norm.weight"))), "; units with a way out:", sum(len(l["un"]) for l in layers), "; value heads with a way out:", sum(len(l["live"]) for l in layers), flush=True)
emb = raw("model.embed_tokens.weight")
progs = [json.loads(x) for x in open(jsonl)]
progs = [p for p in progs if os.path.exists(f"{rundir}/{p['name']}.npz")]
data = {p["name"]: np.load(f"{rundir}/{p['name']}.npz")["ids"].astype(np.int64) for p in progs}
progs.sort(key=lambda p: (len(p.get("prefix", [RC.CLOSE])), len(data[p["name"]])))
npos = ncmp = 0
zero = lambda: torch.zeros((), dtype=torch.int64, device=dev)
ndiff, ntok, tokbad, unspelled = zero(), zero(), zero(), zero()
soft = {k: zero() for k in ("query", "key_open", "key_shut", "write", "decay", "outgate", "unit", "twoq", "twok")}
opened = [torch.zeros(9216, dtype=torch.bool, device=dev) for _ in range(11)]
wrote, readh = torch.zeros((11, 32), dtype=torch.int64, device=dev), torch.zeros((11, 32), dtype=torch.int64, device=dev)
first = []
t0 = time.time()
sharp = lambda y: (y == 128) | (y <= -128)
# the code of every vocabulary row, from the bytes: signs of the 21 code columns
code = np.array(emb[:, 2560 + 194:2560 + 215])
has = (code & 0x7FFF).any(1)
key = (((code >> 15) ^ 1).astype(np.int64) << np.arange(21)).sum(1)
table = np.full(1 << 21, -1, dtype=np.int64)
table[key[has]] = np.nonzero(has)[0]
assert len(np.unique(key[has])) == int(has.sum()) and set(np.unique(code[has])) == {0x4300, 0xC300}
table = T(table)
pow2 = T(2 ** np.arange(21))
vh32 = torch.arange(32, device=dev)
i0 = 0
with torch.no_grad():
    while i0 < len(progs):
        pre = len(progs[i0].get("prefix", [RC.CLOSE]))
        ps = [p for p in progs[i0:i0 + B] if len(p.get("prefix", [RC.CLOSE])) == pre]
        i0 += len(ps)
        n = len(ps)
        lens = [len(data[p["name"]]) for p in ps]
        N = max(lens)
        ids = np.full((n, N), -1, dtype=np.int64)
        real = torch.zeros((n, 1 if NOREAL else N, 11, 1408), dtype=torch.int16, device=dev)
        E = np.zeros((n, N, 1408))
        for i, p in enumerate(ps):
            ids[i, :lens[i]] = data[p["name"]]
            if not NOREAL:
                r = np.load(f"{rundir}/{p['name']}.resid.npy")
                assert r.shape == (lens[i], 11, 1408) and r.dtype == np.uint16
                real[i, :lens[i]] = T(r.view(np.int16))
            E[i, :lens[i]] = num(emb[ids[i, :lens[i]]][:, 2560:])
        E = T(E)
        want_all = T(ids)
        valid = T(np.arange(N)[None] < np.array(lens)[:, None])
        S = [torch.zeros((n, 32, 128, 128), dtype=torch.float64, device=dev) if l["live"] else None for l in layers]
        hist = [[torch.zeros((n, len(l["rows"])), dtype=torch.float64, device=dev) for _ in range(4)] for l in layers]
        bi = torch.arange(n, device=dev)[:, None]
        given = np.zeros((n, N), dtype=bool)                     # tokens of a conversation that were given, not chosen by the model
        for i, p in enumerate(ps):
            if p.get("forced"):
                given[i, :lens[i]] = np.array(p["forced"], dtype=bool)
        given = T(given)
        after = T(np.array([len(p.get("after", [])) for p in ps]))
        bad_at = torch.zeros((N, 11), dtype=torch.int64, device=dev)
        npos += sum(lens); ncmp += 1408 * 11 * sum(lens)
        for t in range(N):
            if t == pre:                                            # the host writes the states
                for i, p in enumerate(ps):
                    k = p["n"] if "mytext" in p else 0              # my programs may begin with n instructions since the last jump
                    s0 = RC.states_of(dict(p, pc=p["pc"] - 4 * k) if k else p)
                    if k:
                        s0 = {L: s0[L] for L in range(11)}
                        s0[0] = np.array(s0[0], dtype=np.float64)
                        s0[0][2, 0, 2] = 128 * 2.0 ** -k
                    if p.get("mytext"):                             # words of the text buffer, by my own code
                        s9 = np.array(s0[9], dtype=np.int64)
                        tw = {int(k): v[0] for k, v in p["mytext"].items()}
                        for q in range(1, 81):
                            ws = [tw.get(4 * q + i, 0) for i in range(4)]
                            if any(ws):
                                for a in (0, 1):
                                    s9[a, q, :2] = 1 << 24
                                    for i in range(32):
                                        s9[a, q, 2 + i] = 128 * (ws[2 * a] >> i & 1)
                                        s9[a, q, 34 + i] = 128 * (ws[2 * a + 1] >> i & 1)
                        s0 = {L: s0[L] for L in range(11)} if not isinstance(s0, dict) else dict(s0)
                        s0[9] = s9
                    for L in range(11):
                        if S[L] is not None:
                            v = s0.get(L) if isinstance(s0, dict) else s0[L]
                            S[L][i] = 0 if v is None else T(np.asarray(v, dtype=np.float64))
            x, ok = E[:, t].clone(), valid[:, t]
            o1 = ok[:, None]
            for L, l in enumerate(layers):
                xn = x * 2.0 ** -37
                if l["live"]:
                    h = hist[L]
                    h.insert(0, xn @ l["V"]); h.pop()
                    full = torch.zeros((n, 8192), dtype=torch.float64, device=dev)
                    full[:, l["rows"]] = l["tap"][0] * h[0] + l["tap"][1] * h[1] + l["tap"][2] * h[2] + l["tap"][3] * h[3]
                    kk, kr = l["kk"], l["krows"]
                    qon, kon = full[:, :2048].view(n, 16, 128) > 0, full[:, 2048:4096].view(n, 16, 128) > 0
                    ga, gb, gz = xn @ l["a"], xn @ l["b"], (xn @ l["Z"]).view(n, 32, 128)
                    soft["query"] += (~sharp(full[:, l["qrows"]]) & o1).sum()
                    soft["twoq"] += ((qon.sum(2) > 2) & o1).sum()
                    if len(kk):
                        opn = (gb.view(n, 16, 2) > 0).any(2)
                        ko = opn[:, (kr - 2048) // 128]
                        bad = ~sharp(full[:, kr]) & o1
                        soft["key_open"] += (bad & ko).sum(); soft["key_shut"] += (bad & ~ko).sum()
                        soft["twok"] += ((kon.sum(2) > 1) & opn & o1).sum()
                        soft["write"] += (~sharp(gb[:, kk]) & o1).sum()
                        soft["decay"] += (~((ga[:, kk] == 0) | (ga[:, kk] == 110) | (ga[:, kk] == 238)) & o1).sum()
                        # the states: a written row is replaced, all others fade
                        for vh in l["dec"]:
                            S[L][:, vh] *= torch.where(ga[:, vh] == 0, 1.0, torch.where(ga[:, vh] == 110, 0.5, 0.0)).to(torch.float64)[:, None, None]
                        W = full[:, 4096:].view(n, 32, 128).clamp(min=0)
                        bb, hh, rr = (kon[:, kk // 2] & (gb[:, kk] > 0)[:, :, None]).nonzero(as_tuple=True)
                        S[L][bb, kk[hh], rr] = W[bb, kk[hh]]
                        wrote[L].index_add_(0, kk[hh], ok[bb].long())
                    m, idx = qon.to(torch.float64).topk(2, dim=2)    # at most two rows are chosen (counted above)
                    m, idx = m.repeat_interleave(2, dim=1), idx.repeat_interleave(2, dim=1)
                    r = S[L][bi, vh32[None], idx[:, :, 0]] * m[:, :, 0, None] + S[L][bi, vh32[None], idx[:, :, 1]] * m[:, :, 1, None]
                    c0 = r[:, :, :1]
                    readh[L] += ((c0[:, :, 0] != 0) & o1).sum(0)
                    soft["outgate"] += (((gz > -128) & (gz < 128) & (gz != 0)) & o1[:, :, None]).sum()
                    x = x + (gz.clamp(min=0) * torch.where(c0 == 0, 0.0, r * 8 / torch.where(c0 == 0, 1.0, c0))).view(n, 4096) @ l["O"]
                    xn = x * 2.0 ** -37
                g = xn @ l["G"]
                soft["unit"] += (((g > -128) & (g < 128) & (g != 0)) & o1).sum()
                opened[L][l["un"]] |= ((g > 0) & o1).any(0)
                x = x + (g.clamp(min=0) * (xn @ l["U"])) @ l["D"]
                if NOREAL:
                    continue
                rv = ((real[:, t, L].to(torch.int32) & 0xFFFF) << 16).view(torch.float32).to(torch.float64)
                nd = ((rv != x) & o1).sum()
                ndiff += nd
                bad_at[t, L] = nd
            if t + 1 < N:                                            # the next token, as the code columns spell it
                c = x[:, 194:215]
                sp = (c.abs() == 2.0 ** -20).all(1)
                pred = torch.where(sp, table[((c > 0).long() * pow2).sum(1)], -1)
                w_ = valid[:, t + 1] & ~given[:, t + 1] & ~((t >= pre - 1) & (t < pre - 1 + after)) & (t >= pre - 1)
                ntok += w_.sum(); tokbad += (w_ & (pred != want_all[:, t + 1])).sum(); unspelled += (w_ & ~sp).sum()
                if NOREAL:
                    for i in (w_ & (pred != want_all[:, t + 1])).nonzero().flatten().tolist():
                        print("   next token differs:", ps[i]["name"], "position", t + 1, "exact", int(pred[i]) - 248320, "model", int(want_all[i, t + 1]) - 248320, flush=True)
        if bool(bad_at.any()) and len(first) < 5:
            first.append(([p["name"] for p in ps][:3], "first (position, layer) with a difference", [int(v[0]) for v in bad_at.nonzero(as_tuple=True)]))
        print(f"{i0} programs, {npos} positions, {0 if NOREAL else ncmp} numbers, different {int(ndiff)}, next tokens {int(ntok)} wrong {int(tokbad)} not spelled {int(unspelled)}, soft", {k: int(v) for k, v in soft.items()}, f"{time.time() - t0:.0f} s", first[:2], flush=True)
np.savez(out, opened=torch.stack(opened).cpu().numpy(), wrote=wrote.cpu().numpy(), read=readh.cpu().numpy(), npos=npos, ncmp=ncmp, ndiff=int(ndiff))
print("units open at least once:", int(sum(int(o.sum()) for o in opened)), "; value heads that wrote:", int((wrote > 0).sum()), "; that read a row:", int((readh > 0).sum()))
