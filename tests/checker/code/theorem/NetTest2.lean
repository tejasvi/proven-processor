import Chip.Net
/-! The test of `Chip.Net` on a piece of a real run: the streams behind every part and the states at the end of the piece, with the definitions of Chip.Net; and the conditions
under which its short rules for a state are the ones of the layer: at most one key row, one query row or two with the same number, a write gate at 128 or at most -128, a decay
number 0, 110 or 238, two equal constants in every row that is read, output gates that are 0, at least 128 or at most -128.   input: a file of streams2.py; argument: the part -/
open Chip

abbrev Mp := Std.HashMap ℕ ℚ
def qOf (m e : ℤ) : ℚ := if e ≥ 0 then (m : ℚ) * 2 ^ e.toNat else (m : ℚ) / 2 ^ (-e).toNat
structure Inp where
  x : Std.HashMap ℕ (Array ℚ) := {}
  y : Std.HashMap ℕ (Array ℚ) := {}
  z : Std.HashMap ℕ Mp := {}
  w : Std.HashMap ℕ Mp := {}
  a : ℕ := 0
  b : ℕ := 0
def zeros : Array ℚ := Array.replicate 1408 0
def put (m : Std.HashMap ℕ (Array ℚ)) (n s : ℕ) (v : ℚ) : Std.HashMap ℕ (Array ℚ) := m.alter n fun a => some ((a.getD zeros).set! s v)
def putS (m : Std.HashMap ℕ Mp) (k q : ℕ) (v : ℚ) : Std.HashMap ℕ Mp := m.alter k fun a => some ((a.getD {}).insert q v)
partial def rd (h : IO.FS.Stream) (i : Inp) : IO Inp := do
  let l ← h.getLine
  if l.isEmpty then return i
  let f := l.trimAscii.toString.splitOn " "
  let v := (f.tail.map String.toInt!).toArray
  match f.head! with
  | "F" => rd h { i with a := v[0]!.toNat, b := v[1]!.toNat }
  | "X" => rd h { i with x := put i.x v[0]!.toNat v[1]!.toNat (qOf v[2]! v[3]!) }
  | "Y" => rd h { i with y := put i.y v[0]!.toNat v[1]!.toNat (qOf v[2]! v[3]!) }
  | "Z" => rd h { i with z := putS i.z (2 * v[0]!.toNat + v[1]!.toNat) (128 * v[2]!.toNat + v[3]!.toNat) (qOf v[4]! v[5]!) }
  | "W" => rd h { i with w := putS i.w (2 * v[0]!.toNat + v[1]!.toNat) (128 * v[2]!.toNat + v[3]!.toNat) (qOf v[4]! v[5]!) }
  | _ => return i
def fn (m : Mp) : St := fun r c => if c < 128 then m.getD (128 * r + c) 0 else 0
def add (a : Array ℚ) (s : ℕ) (v : ℚ) : Array ℚ := if v = 0 then a else a.modify s (· + v)
def diff (a b : Array ℚ) : List ℕ := (List.range 1408).filter fun s => a[s]! != b[s]!
/-- `chan` without the terms whose stored weight is the pattern 0 -/
def chanQ (x : ℕ → Col) (n : ℕ) (r : RRow) : ℚ :=
  ((r.taps.zip [n, n - 1, n - 2, n - 3]).map fun (t, m) => if t = 0 then 0 else val16 t * rdot (x m) r.es).sum

def main (args : List String) : IO Unit := do
  let l := args.head!.toNat!
  let i ← rd (← IO.getStdin) {}
  let xs : ℕ → Col := fun n => let a := i.x.getD n zeros; fun s => a.getD s 0
  let mut bad := 0
  let mut nums := 0
  let mut first : List String := []
  let mut full := 0
  let mut fullbad := 0
  if l % 2 = 0 then
    let us := ff l
    let mut soft := 0
    for n in List.range' i.a (i.b + 1 - i.a) do
      let mut acc := i.x.getD n zeros
      let xn := xs n
      for r in us do
        acc := add acc r.out (rawU xn r)
        let g := rdot xn r.gate
        if 0 < g ∧ g < 128 ∨ -128 < g ∧ g < 0 then soft := soft + 1
      let d := diff acc (i.y.getD n zeros)
      nums := nums + 1408
      if !d.isEmpty then
        bad := bad + d.length
        if first.length < 5 then first := first ++ [s!"position {n} columns {d.take 6}"]
      if n = i.b then
        for s in [70, 352 + n % 100, 1000] do
          full := full + 1
          if xn s + rawMlp us xn s != acc[s]! then fullbad := fullbad + 1
    IO.println s!"part {l} positions {i.a} to {i.b}: numbers {nums} different {bad} {first} state 0 different 0 definition {full} different {fullbad} soft gates {soft}"
  else
    let hs := (hd l).toArray
    let ks := hs.map fun h => (List.range 12).toArray.map fun t => kind t h
    let mut st := i.z
    let mut chosen := 0
    let mut tame := 0
    let mut why : List String := []
    let mut reads := 0
    let mut writesN := 0
    for n in List.range' i.a (i.b + 1 - i.a) do
      let xn := xs n
      let mut acc := i.x.getD n zeros
      let old := st
      for j in List.range hs.size do
        let k := ks[j]!
        let kv := k[1]!.filterMap fun r => let y := chanQ xs n r; if 0 < y then some (r.i, y) else none
        let qv := k[0]!.filterMap fun r => let y := chanQ xs n r; if 0 < y then some (r.i, y) else none
        let on := kv.map (·.1)
        let q := qv.map (·.1)
        chosen := chosen + on.length + q.length
        if on.length > 1 ∨ q.length > 2 ∨ kv.any (fun p => p.2 != 128) ∨ qv.any (fun p => p.2 != 128) then
          tame := tame + 1
          if why.length < 4 then why := why ++ [s!"position {n} head {j} keys {kv.take 4} queries {qv.take 4}"]
        for w in [0, 1] do
          if k[10 + w]!.isEmpty then continue
          let key := 2 * j + w
          let α := formR xn k[6 + w]! 0
          let β := formR xn k[8 + w]! 0
          if !(α = 0 ∨ α = 110 ∨ α = 238) ∨ !(β = 128 ∨ β ≤ -128) then
            tame := tame + 1
            if why.length < 4 then why := why ++ [s!"position {n} head {j} {w} decay {α} gate {β}"]
          let f := fade α
          let mut m := st.getD key {}
          if f != 1 then m := m.map fun _ v => v * f
          if 0 < β then
            for r in on do
              writesN := writesN + 1
              for c in List.range 128 do m := m.insert (128 * r + c) (newR xs n k[2 + w]! c)
          st := st.insert key m
          let S := fn m
          if !q.isEmpty then
            reads := reads + 1
            let c0 := (q.map (S · 0)).sum
            let c1 := (q.map (S · 1)).sum
            let sq := (((List.range 128).drop 2).map fun c => let y := (q.map (S · c)).sum; y * y).sum
            if c0 != c1 ∨ !(sq * 2 ^ 25 ≤ c0 * c0) ∨ (c0 != 0 ∧ c0 != 2 ^ 24 ∧ c0 != 2 ^ 25) then
              tame := tame + 1
              if why.length < 4 then why := why ++ [s!"position {n} head {j} {w} read constants {c0} {c1} squares of the others {sq}"]
            for r in k[10 + w]! do
              let z := formR xn k[4 + w]! r.i
              if -128 < z ∧ z < 128 ∧ z != 0 then
                tame := tame + 1
                if why.length < 4 then why := why ++ [s!"position {n} head {j} {w} output gate {z}"]
              let v := max z 0
              if v != 0 then
                let g := v * readCol S q r.i
                for e in r.es do acc := add acc e.1 (val16 e.2 * g)
          if n = i.b ∧ (j = 0 ∨ j + 1 = hs.size) then
            for (r, c) in (on.take 1).flatMap (fun r => [(r, 0), (r, 2), (r, 40)]) ++ [(0, 0), (0, 2), (1, 1), (5, 34)] do
              full := full + 1
              if stepR xs n hs[j]! w (fn (old.getD key {})) r c != S r c then fullbad := fullbad + 1
      let d := diff acc (i.y.getD n zeros)
      nums := nums + 1408
      if !d.isEmpty then
        bad := bad + d.length
        if first.length < 5 then first := first ++ [s!"position {n} columns {d.take 6}"]
      if n = i.b ∧ hs.size > 0 then
        let now := st
        for s in ((hs[0]!.filterMap fun r => if 10 ≤ r.tag then r.es.head?.map (·.1) else none).take 1) ++ [70] do
          full := full + 1
          if xn s + attR xs n (hd l) (fun j w => fn (now.getD (2 * j + w) {})) s != acc[s]! then fullbad := fullbad + 1
    let mut sb := 0
    let mut sn := 0
    for key in List.range 32 do
      let a := st.getD key {}
      let b := i.w.getD key {}
      if (match ks[key / 2]? with | some k => !k[10 + key % 2]!.isEmpty | none => false) then
        for q in List.range 16384 do
          sn := sn + 1
          if a.getD q 0 != b.getD q 0 then
            sb := sb + 1
            if first.length < 5 then first := first ++ [s!"state {key / 2} {key % 2} row {q / 128} column {q % 128}: {a.getD q 0} against {b.getD q 0}"]
    IO.println s!"part {l} positions {i.a} to {i.b}: numbers {nums} different {bad} {first} state {sn} different {sb} definition {full} different {fullbad} untamed {tame} {why} rows chosen {chosen} written {writesN} reads {reads}"
