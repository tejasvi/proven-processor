/-
Chip.ChatOff: which values of the circuit tell a printed character from a start token.  A character that the machine prints is a token of the text; the record behind it begins as behind a start token.  The two tokens differ only in
the marks of the token itself and in the raw numbers of the two counters of a record.  The kernel checks, over the lists of all heads and units (Chip.ChatOffA to Chip.ChatOffC), that nothing else reads these values.
-/
import Chip.NetTrace

namespace Chip

/-- the values in which a printed character and a start token in its place differ: the mark of the start token, the token's own code and its three markers (132 to 155), the bytes of a text token (158 to 285), and the raw numbers of the
two counters of a record (303, 304) -/
def marked (v : ℕ) : Bool := Nat.beq v 19 || (Nat.ble 132 v && Nat.blt v 156) || (Nat.ble 158 v && Nat.blt v 286) || Nat.beq v 303 || Nat.beq v 304

/-- a form, a unit list, a channel, a value head, a head that reads none of them -/
def offF (f : Form) : Bool := f.all fun p => !marked p.1
def offN (n : Node) : Bool := !marked n.d && n.us.all fun u => offF u.a && offF u.b
def offC (c : Ch) : Bool := offF c.f
def offV (v : VH) : Bool := v.v.all offC && offF v.a && offF v.b && v.z.all fun p => offF p.2
def offH (h : HD) : Bool := h.q.all offC && h.k.all offC && h.vh.all offV

/-- a channel that reads none of them at an earlier token -/
def lagC (c : Ch) : Bool := offF c.f || ((c.t.getD 1 0 == 0) && (c.t.getD 2 0 == 0) && (c.t.getD 3 0 == 0))
def lagH (h : HD) : Bool := h.q.all lagC && h.k.all lagC && h.vh.all fun v => v.v.all lagC

end Chip
