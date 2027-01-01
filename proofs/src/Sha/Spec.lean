/-
Sha.Spec: the hash function SHA-256 as the standard FIPS 180-4 defines it, for messages of any number of whole bytes.
-/

namespace Sha

abbrev Word := BitVec 32
abbrev Byte := BitVec 8

/-! ## The functions (section 4.1.2) -/

def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- the standard's large sigma 0 and 1, and its small sigma 0 and 1 -/
def S0 (x : Word) : Word := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def S1 (x : Word) : Word := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def s0 (x : Word) : Word := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def s1 (x : Word) : Word := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-! ## The constants (sections 4.2.2 and 5.3.3) -/

def K : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def H : List Word := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-! ## Padding (section 5.1.1) -/

/-- The bytes of a number, the highest first. -/
def bytesOf (n k : Nat) : List Byte := (List.range n).map fun i => BitVec.ofNat 8 (k / 256 ^ (n - 1 - i))

/-- The message, a bit 1, as many bits 0 as are needed to end 64 bits before the end of a block, and the length of the message in bits as a 64-bit number. -/
def pad (m : List Byte) : List Byte := m ++ [0x80] ++ List.replicate ((119 - m.length % 64) % 64) 0 ++ bytesOf 8 (8 * m.length)

/-- Word `t` of a list of bytes: four bytes, the highest first. -/
def wordAt (l : List Byte) (t : Nat) : Word := l.getD (4 * t) 0 ++ l.getD (4 * t + 1) 0 ++ l.getD (4 * t + 2) 0 ++ l.getD (4 * t + 3) 0

/-! ## One block (section 6.2.2) -/

/-- The message schedule of a block `M` of 16 words. -/
def W (M : Nat → Word) (t : Nat) : Word :=
  if t < 16 then M t else s1 (W M (t - 2)) + W M (t - 7) + s0 (W M (t - 15)) + W M (t - 16)

/-- the eight working variables, or the eight words of a hash value -/
structure Eight where
  (a b c d e f g h : Word)
  deriving DecidableEq, Repr

/-- One round, with the constant `k` and the word `w` of the schedule. -/
def round (k w : Word) (v : Eight) : Eight :=
  let T1 := v.h + S1 v.e + Ch v.e v.f v.g + k + w
  let T2 := S0 v.a + Maj v.a v.b v.c
  ⟨T1 + T2, v.a, v.b, v.c, v.d + T1, v.e, v.f, v.g⟩

/-- the first `t` rounds -/
def rounds (M : Nat → Word) (v : Eight) : Nat → Eight
  | 0 => v
  | t + 1 => round (K.getD t 0) (W M t) (rounds M v t)

/-- The next hash value: 64 rounds, then the old value is added. -/
def compress (v : Eight) (M : Nat → Word) : Eight :=
  let r := rounds M v 64
  ⟨v.a + r.a, v.b + r.b, v.c + r.c, v.d + r.d, v.e + r.e, v.f + r.f, v.g + r.g, v.h + r.h⟩

/-! ## The hash function -/

/-- the starting value -/
def start : Eight := ⟨H.getD 0 0, H.getD 1 0, H.getD 2 0, H.getD 3 0, H.getD 4 0, H.getD 5 0, H.getD 6 0, H.getD 7 0⟩

/-- the hash value after the first `n` blocks of the padded message `l` -/
def blocks (l : List Byte) : Nat → Eight
  | 0 => start
  | n + 1 => compress (blocks l n) fun t => wordAt l (16 * n + t)

def Eight.words (v : Eight) : List Word := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

/-- **SHA-256**: the digest of a message, as eight words. -/
def sha256 (m : List Byte) : List Word := (blocks (pad m) ((pad m).length / 64)).words

end Sha
