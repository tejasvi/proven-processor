/-
Sha.SpecTest: known values of the hash function.
-/
import Sha.Spec
open Sha
def ofString (s : String) : List Byte := s.toUTF8.toList.map fun b => BitVec.ofNat 8 b.toNat
-- the values of the standard's examples and of the empty message
#guard sha256 (ofString "") = [0xe3b0c442, 0x98fc1c14, 0x9afbf4c8, 0x996fb924, 0x27ae41e4, 0x649b934c, 0xa495991b, 0x7852b855]
#guard sha256 (ofString "abc") = [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad]
#eval sha256 (ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
