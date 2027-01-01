import RomWord

/-!
romw : reads pairs (instruction word, address) from standard input, two little-endian 32-bit numbers each, and writes for each pair the word
`RomWord.romWord address (Step32.decode word)` to standard output (little-endian, 32 bits).
-/

def get32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| (b[i + 1]!.toUInt32 <<< 8) ||| (b[i + 2]!.toUInt32 <<< 16) ||| (b[i + 3]!.toUInt32 <<< 24)

def push32 (b : ByteArray) (c : UInt32) : ByteArray :=
  (((b.push c.toUInt8).push (c >>> 8).toUInt8).push (c >>> 16).toUInt8).push (c >>> 24).toUInt8

partial def fill (i : IO.FS.Stream) (b : ByteArray) (n : Nat) : IO ByteArray := do
  if b.size ≥ n then return b
  let c ← i.read (n - b.size).toUSize
  if c.isEmpty then return b
  fill i (b ++ c) n

partial def loop (i o : IO.FS.Stream) : IO Unit := do
  let b ← fill i (ByteArray.emptyWithCapacity 524288) 524288
  if b.isEmpty then return
  let mut r := ByteArray.emptyWithCapacity 262144
  for k in [0 : b.size / 8] do
    r := push32 r (RomWord.romWord ⟨(get32 b (8 * k + 4)).toFin⟩ (Step32.decode ⟨(get32 b (8 * k)).toFin⟩)).toNat.toUInt32
  o.write r
  o.flush
  loop i o

def main : IO UInt32 := do
  loop (← IO.getStdin) (← IO.getStdout)
  return 0
