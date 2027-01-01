/-
Chip.LibRun: the published model as a library computes it, one operation after the other.  The main proof says for every operation which rule its result follows (`Runs`, in Chip.FloatMain, and the definitions under it); here
stands what is computed: sums in 32 bits in any order, rounding to 16 bits, and the functions of a library (`Lib`).  From this the rules follow, operation by operation, and so every theorem about `Runs`.

The operations stand in the order of the code (`modeling_qwen3_5.py` of transformers 5.27.1, one token at a time with the states kept between the tokens); the line of the code stands beside each field.  The numbers in brackets are those of the list of all operations (OPERATIONS.md).
-/
import Chip.FloatExist
import Chip.LibStep
import Chip.LibNorm

open scoped BigOperators

namespace Chip

open M (Tok Word)

variable {L : Lib}

/-! ### a feed-forward part -/

/-- a row of a matrix without bias (`nn.Linear`) times the normed stream -/
def LibLin (nx : Col) (es : List (ℕ × ℕ)) (v : ℚ) : Prop := LibRow (termsOf nx es) v

/-- **The lines of one unit** of `Qwen3_5MLP`: `g` and `u` are 16-bit numbers, and so is the result `p`. -/
structure UnitLines (L : Lib) (nx : Col) (r : Raw) (g u p : ℚ) : Prop where
  /-- [17] `self.gate_proj(x)` -/
  gate : LibLin nx r.gate g
  /-- [17] `self.up_proj(x)` -/
  up : LibLin nx r.up u
  /-- [18, 19] `self.act_fn(...) * ...`; the activation is the SiLU, of a 16-bit tensor with a 16-bit result -/
  prod : LibRow [L.silu16 g * u] p

/-- the units one after the other, with their results -/
def LibUnits (L : Lib) (nx : Col) : List Raw → List ℚ → Prop
  | [], [] => True
  | r :: rs, p :: ps => (∃ g u, UnitLines L nx r g u p) ∧ LibUnits L nx rs ps
  | _, _ => False

/-- **The lines of a feed-forward part.**  `x` and `y` are the 1,408 machine columns of the stream before and behind, and `o` the numbers in the 2,560 original columns; `nx` and `no` the normed stream in both, `ps` the results of the units,
`d` what the part adds.  For the original columns a machine layer has only zeros stored: no unit reads `no`, and the part adds nothing to `o`. -/
structure FFLines (L : Lib) (units : List Raw) (o : ℕ → ℚ) (x y nx : Col) (no : ℕ → ℚ) (ps : List ℚ) (d : Col) : Prop where
  /-- [16] `hidden_states = self.post_attention_layernorm(hidden_states)`, over all 3,968 columns; the stored gains of a machine layer are 0 -/
  norm : LibNorm L 3968 (mix x o) (mix nx no)
  /-- [17, 18, 19] `self.act_fn(self.gate_proj(x)) * self.up_proj(x)` -/
  results : LibUnits L nx units ps
  /-- [20] `self.down_proj(...)` -/
  down : ∀ s, s < 1408 → LibRow (downTerms s units ps) (d s)
  /-- [21] `hidden_states = residual + hidden_states` -/
  sum : ∀ s, s < 1408 → LibRow [x s, d s] (y s)

/-- a feed-forward part takes the stream `x` to `y`, with the numbers `o` in the original columns -/
def LibFF (L : Lib) (units : List Raw) (o : ℕ → ℚ) (x y : Col) : Prop := ∃ (nx : Col) (no : ℕ → ℚ) (ps : List ℚ) (d : Col), FFLines L units o x y nx no ps d

theorem LibUnits.rule {nx : Col} : ∀ {units : List Raw} {ps : List ℚ}, LibUnits L nx units ps → Prods L.arith nx units ps
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨g, u, h1⟩, h⟩ => ⟨⟨g, u, h1.gate.rule L, h1.up.rule L, h1.prod.rule L⟩, h.rule⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem LibFF.rule {units : List Raw} {o : ℕ → ℚ} {x y : Col} (ho : ∀ k, |o k| ≤ 2 ^ 16) (h : LibFF L units o x y) : FFRun L.arith units x y := by
  obtain ⟨nx, no, ps, d, h⟩ := h
  exact ⟨nx, ps, d, ⟨o, no, ho, h.norm.rule⟩, h.results.rule, fun s hs => (h.down s hs).rule L, fun s hs => (h.sum s hs).rule L⟩

/-! ### an attention part -/

/-- **One channel of query, key or value behind the convolution** [5, 6] (`causal_conv1d_update`).  `c k r`: what row `r` of `in_proj_qkv` gave `k` positions back; the four weights of the channel stand in `r.taps`.
`out = F.conv1d(hidden_states_new, weight.unsqueeze(1), ...)`, then `out = ACT2FN[activation](out)`, the SiLU of a 16-bit tensor. -/
def LibChan (L : Lib) (c : ℕ → RRow → ℚ) (r : RRow) (v : ℚ) : Prop :=
  ∃ w, LibRow [val16 (r.taps.getD 0 0) * c 0 r, val16 (r.taps.getD 1 0) * c 1 r, val16 (r.taps.getD 2 0) * c 2 r, val16 (r.taps.getD 3 0) * c 3 r] w ∧ v = L.silu16 w

/-- **The lines of one value head** (number `w` of its key head `h`).  `Q`, `K`: query and key; `T`, `T'`: the state before and behind the position; `f`: what the head hands to `out_proj`.  Between the lines the code keeps the value
`V`, the output gate `z`, the decay number `a`, the write number `b`, what is read from the state, `o`, and the same normed, `y`. -/
structure ValueLines (L : Lib) (nx : Col) (c : ℕ → RRow → ℚ) (h : List RRow) (w : ℕ) (Q K : ℕ → ℚ) (T T' : St) (f V z o y : ℕ → ℚ) (a b : ℚ) : Prop where
  /-- [5, 6] `value`, a part of `mixed_qkv = causal_conv1d_forward(self.conv1d, mixed_qkv, ..., activation=self.activation)` -/
  value : ∀ i, i < 128 → AtRow (kind (2 + w) h) i (LibChan L c) (V i)
  /-- [4] `z = self.in_proj_z(hidden_states)` -/
  gate : ∀ i, i < 128 → AtRow (kind (4 + w) h) i (fun r => LibLin nx r.es) (z i)
  /-- [4] `a = self.in_proj_a(hidden_states)` -/
  decay : AtRow (kind (6 + w) h) 0 (fun r => LibLin nx r.es) a
  /-- [4] `b = self.in_proj_b(hidden_states)` -/
  write : AtRow (kind (8 + w) h) 0 (fun r => LibLin nx r.es) b
  /-- [7 to 11] `beta = b.sigmoid()`, `g = -self.A_log.float().exp() * F.softplus(a.float() + self.dt_bias)`,
  `core_attn_out, last_recurrent_state = torch_recurrent_gated_delta_rule(query, key, value, g=g, beta=beta, initial_state=recurrent_state, ...)`: these lines stand in `LibStep` -/
  step : LibStep L Q K V a b T T' o
  /-- [12] `Qwen3_5RMSNormGated`: `hidden_states = hidden_states * torch.rsqrt(variance + self.variance_epsilon)`, `hidden_states = self.weight * hidden_states.to(input_dtype)`; the stored weight is 1 -/
  norm : LibNormIn L 128 (fun _ => 1) o y
  /-- [13] `hidden_states = hidden_states * ACT2FN[self.activation](gate.to(torch.float32))`, the SiLU in 32 bits, and `hidden_states.to(input_dtype)` -/
  gated : ∀ i, i < 128 → LibRow [y i * L.silu (z i)] (f i)

/-- **The lines of one key head** with its two value heads at one position; a value head without an output row (`kind (10 + w) h`) has no stored number and hands on nothing. -/
structure LibHead (L : Lib) (nx : Col) (c : ℕ → RRow → ℚ) (h : List RRow) (T T' : ℕ → St) (f : ℕ → ℕ → ℚ) : Prop where
  /-- [4] `mixed_qkv = self.in_proj_qkv(hidden_states)`: the rows of query, key and values; the convolution remembers these numbers -/
  now : ∀ t, t < 4 → ∀ r ∈ kind t h, LibLin nx r.es (c 0 r)
  /-- [5, 6] `query` and `key`, the other parts of `causal_conv1d_forward(...)`, and the value heads -/
  run : ∃ Q K : ℕ → ℚ, (∀ i, i < 128 → AtRow (kind 0 h) i (LibChan L c) (Q i)) ∧ (∀ i, i < 128 → AtRow (kind 1 h) i (LibChan L c) (K i)) ∧
    ∀ w, w < 2 → kind (10 + w) h ≠ [] → ∃ (V z o y : ℕ → ℚ) (a b : ℚ), ValueLines L nx c h w Q K (T w) (T' w) (f w) V z o y a b

/-- **The lines of an attention part** (`Qwen3_5GatedDeltaNet` in a machine layer).  `x`, `y`: the machine columns of the stream before and behind, `o`: the numbers in the original columns; `nx` and `no` the normed stream in both, `f j w`
what value head `w` of key head `j` hands on, `d` what the part adds. -/
structure AttLines (L : Lib) (hs : List (List RRow)) (o : ℕ → ℚ) (x y : Col) (c : ℕ → ℕ → RRow → ℚ) (T T' : ℕ → ℕ → St) (nx : Col) (no : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (d : Col) : Prop where
  /-- [2] `hidden_states = self.input_layernorm(hidden_states)`, over all 3,968 columns; the stored gains of a machine layer are 0.  Behind it the code calls `apply_mask_to_padding_states` [3], which changes nothing for one sequence
  without padding -/
  norm : LibNorm L 3968 (mix x o) (mix nx no)
  /-- [4 to 13] the lines of `forward`, head by head -/
  heads : ∀ j h, hs[j]? = some h → LibHead L nx (fun k => c k j) h (T j) (T' j) (f j)
  /-- [14] `output = self.out_proj(output)` -/
  out : ∀ s, s < 1408 → LibRow (outTerms f s hs) (d s)
  /-- [15] `hidden_states = residual + hidden_states` -/
  sum : ∀ s, s < 1408 → LibRow [x s, d s] (y s)

/-- an attention part takes the stream `x` to `y` and the states `T` to `T'`, with the numbers `o` in the original columns -/
def LibAtt (L : Lib) (hs : List (List RRow)) (o : ℕ → ℚ) (x y : Col) (c : ℕ → ℕ → RRow → ℚ) (T T' : ℕ → ℕ → St) : Prop := ∃ (nx : Col) (no : ℕ → ℚ) (f : ℕ → ℕ → ℕ → ℚ) (d : Col), AttLines L hs o x y c T T' nx no f d

theorem AtRow.imp {rs : List RRow} {i : ℕ} {P P' : RRow → ℚ → Prop} {v : ℚ} (hP : ∀ r v, P r v → P' r v) (h : AtRow rs i P v) : AtRow rs i P' v := by
  unfold AtRow at h ⊢
  cases e : rs.find? fun r => Nat.beq r.i i with
  | none => rw [e] at h; exact h
  | some r => rw [e] at h; exact hP r v h

theorem LibChan.rule {c : ℕ → RRow → ℚ} {r : RRow} {v : ℚ} (h : LibChan L c r v) : Chan L.arith c r v := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨w, h1.rule L, h2⟩

theorem LibHead.rule {nx : Col} {c : ℕ → RRow → ℚ} {h : List RRow} {T T' : ℕ → St} {f : ℕ → ℕ → ℚ} (H : LibHead L nx c h T T' f) : HeadRun L.arith nx c h T T' f where
  now t ht r hr := (H.now t ht r hr).rule L
  run := by
    obtain ⟨Q, K, h1, h2, h3⟩ := H.run
    refine ⟨Q, K, fun i hi => (h1 i hi).imp fun _ _ => LibChan.rule, fun i hi => (h2 i hi).imp fun _ _ => LibChan.rule, fun w hw hk => ?_⟩
    obtain ⟨V, z, o, y, a, b, g⟩ := h3 w hw hk
    have lin : ∀ (r : RRow) (v : ℚ), LibLin nx r.es v → Lin L.arith nx r v := fun r v h => LibRow.rule L h
    exact ⟨V, z, o, y, a, b, fun i hi => (g.value i hi).imp fun _ _ => LibChan.rule, fun i hi => (g.gate i hi).imp lin, g.decay.imp lin, g.write.imp lin, g.step.state, g.step.read, g.norm.rule,
      fun i hi => (g.gated i hi).rule L⟩

theorem LibAtt.rule {hs : List (List RRow)} {o : ℕ → ℚ} {x y : Col} {c : ℕ → ℕ → RRow → ℚ} {T T' : ℕ → ℕ → St} (ho : ∀ k, |o k| ≤ 2 ^ 16) (h : LibAtt L hs o x y c T T') : AttRun L.arith hs x y c T T' := by
  obtain ⟨nx, no, f, d, h⟩ := h
  exact ⟨nx, f, d, ⟨o, no, ho, h.norm.rule⟩, fun j g hj => (h.heads j g hj).rule, fun s hs => (h.out s hs).rule L, fun s hs => (h.sum s hs).rule L⟩

/-! ### one position -/

/-- One position of the eleven layers: `embed_tokens`, then attention part and feed-forward part of each layer.  `row`: the machine columns of the vocabulary row of the token; `o l`: the numbers in the 2,560 original columns before part `l`;
`x n l`: the machine columns of the stream before part `l`; `c`: what the convolutions keep; `T l j w n`: the state of value head `w` of key head `j` of attention part `l` after position `n`.

The original columns belong to the language model.  At a token of the machine they are 0.  At a word they hold the numbers that the vocabulary row of the word has there; in the eleven layers only the norms see them, and the theorem on the
chat holds for all such numbers up to `2 ^ 16` in size. -/
structure LibAt (L : Lib) (row : Col) (o : ℕ → ℕ → ℚ) (x : ℕ → ℕ → Col) (c : Cache) (T : States) (n : ℕ) : Prop where
  /-- [1] `inputs_embeds = self.embed_tokens(input_ids)`: a stored row -/
  emb : ∀ s, s < 1408 → x n 1 s = row s
  /-- [16 to 21] the second half of a layer -/
  ff : ∀ l, 1 ≤ l → l < 23 → l % 2 = 0 → LibFF L (ff l) (o l) (x n l) (x n (l + 1))
  /-- [2 to 15] the first half of a layer -/
  att : ∀ l, l < 23 → l % 2 = 1 → LibAtt L (hd l) (o l) (x n l) (x n (l + 1)) (fun k => c (n - k) l) (fun j w => T l j w (n - 1)) (fun j w => T l j w n)

theorem LibAt.rule {row : Col} {o : ℕ → ℕ → ℚ} {x : ℕ → ℕ → Col} {c : Cache} {T : States} {n : ℕ} (ho : ∀ l k, |o l k| ≤ 2 ^ 16) (h : LibAt L row o x c T n) : FAt L.arith row x c T n :=
  ⟨h.emb, fun l h1 h2 h3 => (h.ff l h1 h2 h3).rule (ho l), fun l h1 h2 => (h.att l h1 h2).rule (ho l)⟩

/-! ### behind the machine -/

/-- **The lines of one original layer** [22], from the stream `x` to the stream `y`; `act` is the activation of its output gates.  The numbers between the lines are those of `Way`.  Nothing is said about the numbers `m` that the layer reads
from its state or from its keys and values: they are any numbers. -/
structure LibGoes (L : Lib) (Q : LayerQ) (act : ℚ → ℚ) (x : ℕ → ℚ) (W : Way) (y : ℕ → ℚ) : Prop where
  /-- `hidden_states = self.input_layernorm(hidden_states)` -/
  norm1 : LibNormG L 3968 Q.gain1 x W.n₁
  /-- `self.in_proj_z(hidden_states)` in a recurrent layer, the second half of `self.q_proj(hidden_states)` in a full attention layer -/
  gates : ∀ i, i < 4096 → LibRow (prods (Q.gate i) W.n₁) (W.z i)
  /-- what the layer has read from its state, or from its keys and values, are finite numbers, not infinite and not undefined; this is assumed, and nothing else is said about them.  (They are multiplied with a shut gate, and
  infinity times 0 would be undefined.) -/
  finite : ∀ i, i < 4096 → |W.m i| < 2 ^ 128
  /-- `hidden_states * ACT2FN[self.activation](gate.to(torch.float32))`, or `attn_output * torch.sigmoid(gate)` -/
  gated : ∀ i, i < 4096 → LibRow [W.m i * act (W.z i)] (W.p i)
  /-- `self.out_proj(output)`, or `self.o_proj(attn_output)` -/
  out : ∀ k, k < 3968 → LibRow ((List.range 4096).map fun i => Q.out k i * W.p i) (W.d k)
  /-- `hidden_states = residual + hidden_states` -/
  sum1 : ∀ k, k < 3968 → LibRow [x k, W.d k] (W.h k)
  /-- `hidden_states = self.post_attention_layernorm(hidden_states)` -/
  norm2 : LibNormG L 3968 Q.gain2 W.h W.n₂
  /-- `self.gate_proj(x)` -/
  ffGate : ∀ i, i < 9216 → LibRow (prods (Q.ffGate i) W.n₂) (W.g i)
  /-- `self.up_proj(x)` -/
  ffUp : ∀ i, i < 9216 → LibRow (prods (Q.ffUp i) W.n₂) (W.u i)
  /-- `self.act_fn(self.gate_proj(x)) * self.up_proj(x)` -/
  prod : ∀ i, i < 9216 → LibRow [L.silu16 (W.g i) * W.u i] (W.e i)
  /-- `self.down_proj(...)` -/
  down : ∀ k, k < 3968 → LibRow ((List.range 9216).map fun i => Q.down k i * W.e i) (W.c k)
  /-- `hidden_states = residual + hidden_states` -/
  sum2 : ∀ k, k < 3968 → LibRow [W.h k, W.c k] (y k)

/-- the original layers, one after the other: `true` a recurrent layer, whose gates go through the SiLU, `false` a full attention layer, whose gates go through the sigmoid -/
def LibAllGo (L : Lib) : List (LayerQ × Bool) → (ℕ → ℚ) → (ℕ → ℚ) → Prop
  | [], x, y => ∀ k, k < 3968 → y k = x k
  | (Q, r) :: Ls, x, y => ∃ W z, LibGoes L Q (if r = true then L.silu else L.sigm) x W z ∧ LibAllGo L Ls z y

/-- The scores of the 478,656 rows when the machine columns behind the eleventh layer are `y`: the original layers [22], `hidden_states = self.norm(hidden_states)` [23], and `logits = self.lm_head(hidden_states)` [24], whose rows are those
of the embedding table. -/
def LibScores (L : Lib) {txt : ℕ → ℕ} (W : TailQ txt) (y : Col) (sc : ℕ → ℚ) : Prop :=
  ∃ x n, LibAllGo L W.layers (behindQ y) x ∧ LibNormG L 3968 W.out.gain x n ∧ ∀ r, r < 478656 → LibRow (prods (W.out.row r) n) (sc r)

theorem LibGoes.rule {Q : LayerQ} {act : ℚ → ℚ} {x : ℕ → ℚ} {W : Way} {y : ℕ → ℚ} (h : LibGoes L Q act x W y) : Goes L.arith Q act x W y :=
  ⟨h.norm1.rule, fun i hi => (h.gates i hi).rule L, fun i hi => (h.gated i hi).rule L, fun k hk => (h.out k hk).rule L, fun k hk => (h.sum1 k hk).rule L, h.norm2.rule, fun i hi => (h.ffGate i hi).rule L,
    fun i hi => (h.ffUp i hi).rule L, fun i hi => (h.prod i hi).rule L, fun k hk => (h.down k hk).rule L, fun k hk => (h.sum2 k hk).rule L⟩

theorem LibAllGo.rule : ∀ {Ls : List (LayerQ × Bool)} {x y : ℕ → ℚ}, LibAllGo L Ls x y → AllGo L.arith Ls x y
  | [], _, _, h => h
  | (_, _) :: _, _, _, ⟨W, z, h1, h2⟩ => ⟨W, z, h1.rule, h2.rule⟩

theorem LibScores.rule {txt : ℕ → ℕ} {W : TailQ txt} {y : Col} {sc : ℕ → ℚ} (h : LibScores L W y sc) : ScoresF L.arith W y sc := by
  obtain ⟨x, n, h1, h2, h3⟩ := h
  exact ⟨x, n, h1.rule, h2.rule, fun r hr => (h3 r hr).rule L⟩

/-! ### the run -/

/-- **A run of the published model computed by a library**, up to position `N`, which is at most that of the run's last token of the machine (behind the end token stands a word of the text again; for that see `ChatRuns`).  `ids n`: the number of
the token at position `n`; `x`, `c`, `T`: streams, remembered numbers and states, as in `LibAt`.  Behind the eleven layers stand the 32 original layers, the last norm and the head (`W`), which give the scores. -/
structure LibRuns (L : Lib) {txt : ℕ → ℕ} (W : TailQ txt) (Sm : Sampler) (N : ℕ) (ids : ℕ → ℕ) (x : ℕ → ℕ → Col) (c : Cache) (T : States) : Prop where
  /-- [1 to 21] every position, from the start token on.  The vocabulary row of a token of the machine is 0 in the original columns, and no machine layer writes there -/
  at' : ∀ n, 3 ≤ n → n ≤ N → LibAt L (rowCol txt (ids n)) (fun _ _ => 0) x c T n
  /-- [22 to 24] the scores behind position `n`, and [25] the choice: the next token is one that the sampler can take from them, at any temperature up to 60, or one with the greatest score (`do_sample=False`).  The lines of the
  sampler stand in `LibSampler` -/
  next : ∀ n, 3 ≤ n → n < N → ∃ sc, LibScores L W (withText (x n 23)) sc ∧ CanTake Sm 478656 60 sc (ids (n + 1))

/-- **What a library computes follows the rules of the main proof**, in every operation: every theorem about `Runs` holds for it. -/
theorem LibRuns.rule {txt : ℕ → ℕ} {W : TailQ txt} {Sm : Sampler} {N : ℕ} {ids : ℕ → ℕ} {x : ℕ → ℕ → Col} {c : Cache} {T : States} (h : LibRuns L W Sm N ids x c T) : Runs L.arith W Sm N ids x c T where
  at' n h1 h2 := (h.at' n h1 h2).rule fun _ _ => by norm_num
  next n h1 h2 := by
    obtain ⟨sc, h3, h4⟩ := h.next n h1 h2
    exact ⟨sc, h3.rule, h4⟩

end Chip
