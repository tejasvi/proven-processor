"""Lean modules with the numbers that MY reader found in the weight file (own packing: base 2^17, one number for 64 units, an end digit 1), and the
kernel check that they are the stored units of Chip.Circuit.  Only the order of the entries inside a row is taken from the Lean dump.
usage: python3 -I gen_mine.py LEAN_DIR FILE_DIR OUT_DIR"""
import os, sys
lean, file, out = sys.argv[1:4]
os.makedirs(out, exist_ok=True)


def rd(path):
    return [tuple([tuple(map(int, e.split(":"))) for e in x.split()] for x in l.rstrip("\n").split("\t")[1:]) for l in open(path)]


open(f"{out}/Own.lean", "w").write('''import Chip.Circuit
namespace Own
open Chip

/-- digits in base 2^17, lowest first, up to the end digit -/
def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x => bif Nat.beq x 1 then [] else (x % 131072) :: dig n (x / 131072)

/-- `n` pairs and the rest -/
def prs : ℕ → List ℕ → List (ℕ × ℕ) × List ℕ
  | n + 1, a :: b :: l => ((a, b) :: (prs n l).1, (prs n l).2)
  | _, l => ([], l)

/-- units: output column, output pattern, length of the up row, length of the gate row, up entries, gate entries -/
def rd : ℕ → List ℕ → List Raw
  | n + 1, o :: c :: nu :: ng :: l => ⟨o, c, (prs nu l).1, (prs ng (prs nu l).2).1⟩ :: rd n (prs ng (prs nu l).2).2
  | _, _ => []

def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | (a, b) :: l, (c, d) :: m => Nat.beq a c && Nat.beq b d && eqP l m
  | _, _ => false

theorem eqP_ok (l m : List (ℕ × ℕ)) (h : eqP l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons q m => simp [eqP] at h
  | cons p l ih => cases m with
    | nil => simp [eqP] at h
    | cons q m =>
      obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
      simp only [eqP, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1.1, Nat.eq_of_beq_eq_true h.1.2, ih m h.2]

def eqR : List Raw → List Raw → Bool
  | [], [] => true
  | r :: l, s :: m => Nat.beq r.out s.out && Nat.beq r.c s.c && eqP r.up s.up && eqP r.gate s.gate && eqR l m
  | _, _ => false

theorem eqR_ok (l m : List Raw) (h : eqR l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m with
    | nil => rfl
    | cons q m => simp [eqR] at h
  | cons r l ih => cases m with
    | nil => simp [eqR] at h
    | cons s m =>
      obtain ⟨a, b, c, d⟩ := r; obtain ⟨a', b', c', d'⟩ := s
      simp only [eqR, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqP_ok _ _ h3, eqP_ok _ _ h4, ih m h5]

end Own
''')
for L in range(4, 10):
    a, b = rd(f"{lean}/lean_{2 * L + 2}.txt"), rd(f"{file}/file_{L}.txt")
    assert len(a) == len(b)
    lits = []
    total = 0
    for k in range(0, len(b), 64):
        ds = []
        for i in range(k, min(k + 64, len(b))):
            (o, c), = b[i][0]
            rows = []
            for r in (1, 2):
                mine = dict(b[i][r])
                assert len(mine) == len(b[i][r])
                order = [x for x, _ in a[i][r]]                      # the order of the columns only
                assert sorted(order) == sorted(mine), (L, i)
                rows.append([(x - 2560, mine[x]) for x in order])
            ds += [o - 2560, c, len(rows[0]), len(rows[1])] + [v for r in rows for e in r for v in e]
            total += 1 + len(rows[0]) + len(rows[1])
        x = 1
        for d in reversed(ds):
            assert 0 <= d < 1 << 17
            x = x << 17 | d
        lits.append((min(64, len(b) - k), len(ds), x))
    l = 2 * L + 2
    with open(f"{out}/Own{l}.lean", "w") as f:
        f.write(f"import Own\nset_option maxRecDepth 100000\nnamespace Own\nopen Chip\n\n")
        for i, (n, m, x) in enumerate(lits):
            f.write(f"def q{l}_{i} : ℕ := 0x{x:x}\n")
        f.write(f"\n/-- the {len(b)} units ({total} numbers) that my reader found in layer {L} of the weight file -/\ndef mine{l} : List Raw :=\n  "
                + " ++\n  ".join(f"rd {n} (dig {m + 1} q{l}_{i})" for i, (n, m, x) in enumerate(lits)) + "\n")
        f.write(f"\ntheorem same{l} : ff {l} = mine{l} := eqR_ok _ _ (by decide +kernel)\ntheorem count{l} : mine{l}.length = {len(b)} := by decide +kernel\n"
                f"#print axioms same{l}\nend Own\n")
    print(l, len(b), "units", total, "numbers", len(lits), "literals")
