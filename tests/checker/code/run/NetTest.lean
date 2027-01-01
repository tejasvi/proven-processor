import Chip.Net
/-! Is `Chip.Net` (the eleven layers in exact arithmetic, on the stored numbers) what the published layers do?  For one part `l`: the real stream before the part at every
position goes through the definitions of Chip.Net (`rawU`, `chan`, `onR`, `newR`, `formR`, `fade`, `readCol`, `val16`), and the result is compared with the real stream behind
the part, all 1,408 columns; the states are carried along by the same definitions and compared with the model's states at the end.  At some places the full
definitions `rawMlp`, `stepR` and `attR` are evaluated themselves.   input: part_l.txt on the standard input; argument: l -/
open Chip

abbrev Mp := Std.HashMap ℕ ℚ
def qOf (m e : ℤ) : ℚ := if e ≥ 0 then (m : ℚ) * 2 ^ e.toNat else (m : ℚ) / 2 ^ (-e).toNat

structure Inp where
  x : Std.HashMap ℕ (Array ℚ) := {}
  y : Std.HashMap ℕ (Array ℚ) := {}
  z : Std.HashMap ℕ Mp := {}
  w : Std.HashMap ℕ Mp := {}
  last : ℕ := 0

def zeros : Array ℚ := Array.replicate 1408 0
def put (m : Std.HashMap ℕ (Array ℚ)) (n s : ℕ) (v : ℚ) : Std.HashMap ℕ (Array ℚ) := m.alter n fun a => some ((a.getD zeros).set! s v)
def putS (m : Std.HashMap ℕ Mp) (k q : ℕ) (v : ℚ) : Std.HashMap ℕ Mp := m.alter k fun a => some ((a.getD {}).insert q v)

partial def rd (h : IO.FS.Stream) (i : Inp) : IO Inp := do
  let l ← h.getLine
  if l.isEmpty then return i
  let f := l.trimAscii.toString.splitOn " "
  let v := (f.tail.map String.toInt!).toArray
  match f.head! with
  | "X" => rd h { i with x := put i.x v[0]!.toNat v[1]!.toNat (qOf v[2]! v[3]!) }
  | "Y" => rd h { i with y := put i.y v[0]!.toNat v[1]!.toNat (qOf v[2]! v[3]!) }
  | "Z" => rd h { i with z := putS i.z (2 * v[0]!.toNat + v[1]!.toNat) (128 * v[2]!.toNat + v[3]!.toNat) (qOf v[4]! v[5]!) }
  | "W" => rd h { i with w := putS i.w (2 * v[0]!.toNat + v[1]!.toNat) (128 * v[2]!.toNat + v[3]!.toNat) (qOf v[4]! v[5]!) }
  | "E" => return { i with last := v[0]!.toNat }
  | _ => rd h i

def fn (m : Mp) : St := fun r c => if c < 128 then m.getD (128 * r + c) 0 else 0
def add (a : Array ℚ) (s : ℕ) (v : ℚ) : Array ℚ := if v = 0 then a else a.modify s (· + v)
/-- the columns in which two streams differ -/
def diff (a b : Array ℚ) : List ℕ := (List.range 1408).filter fun s => a[s]! != b[s]!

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
    for n in List.range (i.last + 1) do
      if n < 2 then continue
      let mut acc := i.x.getD n zeros
      let xn := xs n
      for r in us do acc := add acc r.out (rawU xn r)
      let d := diff acc (i.y.getD n zeros)
      nums := nums + 1408
      if !d.isEmpty then
        bad := bad + d.length
        if first.length < 5 then first := first ++ [s!"position {n} columns {d.take 6}"]
      if n = 3 ∨ n = i.last then
        for s in [70, 194, 352 + n, 1000, 1200] do
          full := full + 1
          if xn s + rawMlp us xn s != acc[s]! then fullbad := fullbad + 1
    IO.println s!"part {l}: positions {i.last - 1}, units {us.length}, numbers {nums}, different {bad} {first}; the definition itself at {full} places, different {fullbad}"
  else
    let hs := (hd l).toArray
    let ks := hs.map fun h => (List.range 12).toArray.map fun t => kind t h
    let mut st := i.z
    let mut writesN := 0
    let mut readsN := 0
    for n in List.range (i.last + 1) do
      if n < 3 then continue
      let xn := xs n
      let mut acc := i.x.getD n zeros
      let old := st
      for j in List.range hs.size do
        let k := ks[j]!
        let on := onR xs n k[1]!
        let q := onR xs n k[0]!
        for w in [0, 1] do
          if k[10 + w]!.isEmpty then continue
          let key := 2 * j + w
          let f := fade (formR xn k[6 + w]! 0)
          let mut m := st.getD key {}
          if f != 1 then m := m.map fun _ v => v * f
          if 0 < formR xn k[8 + w]! 0 then
            for r in on do
              writesN := writesN + 1
              for c in List.range 128 do m := m.insert (128 * r + c) (newR xs n k[2 + w]! c)
          st := st.insert key m
          let S := fn m
          if !q.isEmpty then
            readsN := readsN + 1
            for r in k[10 + w]! do
              let v := max (formR xn k[4 + w]! r.i) 0
              if v != 0 then
                let g := v * readCol S q r.i
                for e in r.es do acc := add acc e.1 (val16 e.2 * g)
          -- the definition of the state itself, at a few places
          if (n = 3 ∨ n = i.last) ∧ (j = 0 ∨ j + 1 = hs.size) then
            for (r, c) in (on.take 1).flatMap (fun r => [(r, 0), (r, 2), (r, 40)]) ++ [(0, 0), (0, 2), (1, 1), (5, 34)] do
              full := full + 1
              if stepR xs n hs[j]! w (fn (old.getD key {})) r c != S r c then fullbad := fullbad + 1
      let d := diff acc (i.y.getD n zeros)
      nums := nums + 1408
      if !d.isEmpty then
        bad := bad + d.length
        if first.length < 5 then first := first ++ [s!"position {n} columns {d.take 6}"]
      if n = 3 ∨ n = i.last then
        let now := st
        for s in ((hs[0]!.filterMap fun r => if 10 ≤ r.tag then r.es.head?.map (·.1) else none).take 1) ++ [70] do
          full := full + 1
          if xn s + attR xs n (hd l) (fun j w => fn (now.getD (2 * j + w) {})) s != acc[s]! then fullbad := fullbad + 1
    -- the states at the end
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
            if first.length < 5 then first := first ++ [s!"state head {key / 2} {key % 2} row {q / 128} column {q % 128}: {a.getD q 0} against {b.getD q 0}"]
    IO.println s!"part {l}: positions {i.last - 2}, key heads {hs.size}, rows written {writesN}, reads {readsN}, numbers {nums}, different {bad} {first}; states at the end {sn} numbers, different {sb}; the definitions themselves at {full} places, different {fullbad}"
