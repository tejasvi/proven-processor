#!/usr/bin/env python3
"""mktest.py OUT.lean   a Lean file that compares the specification Sha.Spec with Python's hashlib on 60 random messages of 0 to 300 bytes (all lengths around the borders of a block among them)."""
import hashlib
import random
import sys
r = random.Random(11)
L = [0, 1, 2, 3, 54, 55, 56, 57, 62, 63, 64, 65, 119, 120, 127, 128, 183, 184] + [r.randrange(300) for _ in range(42)]
rows = []
for n in L:
    m = bytes(r.randrange(256) for _ in range(n))
    rows.append('"%s %s"' % (m.hex(), hashlib.sha256(m).hexdigest()))
open(sys.argv[1], 'w').write('''import Sha.Spec
open Sha
def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def bytes : List Char → List Byte
  | a :: b :: l => BitVec.ofNat 8 (16 * digit a + digit b) :: bytes l
  | _ => []
def hexOf (w : Word) : String := String.ofList ((List.range 8).map fun i => "0123456789abcdef".toList.getD (w.toNat / 16 ^ (7 - i) % 16) ' ')
def cases : Array String := #[
''' + ',\n'.join(rows) + ''']
def one (s : String) : List Byte × String := match s.splitOn " " with | [a, b] => (bytes a.toList, b) | _ => ([], "")
def digestText (m : List Byte) : String := String.join ((sha256 m).map hexOf)
-- number of messages, number of bytes, all digests equal
#eval (cases.size, (cases.map fun c => (one c).1.length).foldl (· + ·) 0, cases.all fun c => digestText (one c).1 == (one c).2)
-- control: one bit of every message that is not empty is turned; is one of the digests still equal?
#eval cases.any fun c => (one c).1 ≠ [] ∧ digestText ((one c).1.set 0 ((one c).1.getD 0 0 ^^^ 1)) == (one c).2
''')
