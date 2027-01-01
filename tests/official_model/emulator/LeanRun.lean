import LeanRV32DExecutable

/-!
The Lean text of the official model, compiled and run.

  leanrun IMAGE CASES > RESULT

IMAGE: 32 KB of RAM (address 0), 4 KB of the text page (address 0x8000) and 128 KB of read-only data (address 0x20000).  CASES: for each program two little-endian 32-bit numbers, the number of code words and the number
of steps, then the code words (address 0x40000).  RESULT, for each program: after each step the program counter and x1..x31; at the end mcause, mepc, mtval and the 32 KB of RAM.
Every program starts from the state after the official start-up, as in the official emulator.
-/
open LeanRV32DExecutable LeanRV32DExecutable.Functions Sail Sail.ConcurrencyInterfaceV1

abbrev OState := SequentialState RegisterType trivialChoiceSource
def zeroReg (r : Register) : RegisterType r := by cases r <;> exact default
def zeroState : OState :=
  { (default : OState) with regs := ((List.range 207).map Register.ofNat).foldl (fun m r => m.insert r (zeroReg r)) ∅ }

/-- The state after the official start-up, with the reset address of the machine's code. -/
def start : Except String OState :=
  match (do sail_model_init (); writeReg Register.pc_reset_address 0x40000#32; init_model ""; init_boot_requirements ()).run zeroState with
  | .ok _ s => .ok s
  | .error e _ => .error e.print

def v (s : OState) (r : Register) (h : RegisterType r = BitVec 32 := by rfl) : UInt32 :=
  match s.regs.get? r with
  | some x => (cast h x).toNat.toUInt32
  | none => 0xDEADBEEF

def view (s : OState) : Array UInt32 := #[v s .PC, v s .x1, v s .x2, v s .x3, v s .x4, v s .x5, v s .x6, v s .x7, v s .x8, v s .x9, v s .x10, v s .x11, v s .x12, v s .x13, v s .x14, v s .x15, v s .x16, v s .x17, v s .x18, v s .x19, v s .x20, v s .x21, v s .x22, v s .x23, v s .x24, v s .x25, v s .x26, v s .x27, v s .x28, v s .x29, v s .x30, v s .x31]

def get32 (b : ByteArray) (i : Nat) : UInt32 :=
  b[i]!.toUInt32 ||| (b[i + 1]!.toUInt32 <<< 8) ||| (b[i + 2]!.toUInt32 <<< 16) ||| (b[i + 3]!.toUInt32 <<< 24)

def push32 (b : ByteArray) (c : UInt32) : ByteArray :=
  (((b.push c.toUInt8).push (c >>> 8).toUInt8).push (c >>> 16).toUInt8).push (c >>> 24).toUInt8

def load (s : OState) (b : ByteArray) (i n a : Nat) : OState :=
  { s with mem := (List.range n).foldl (fun m k => m.insert (a + k) (BitVec.ofNat 8 b[i + k]!.toNat)) s.mem }

def steps (n k : Nat) (s : OState) (o : ByteArray) : Except String (OState × ByteArray) :=
  match n with
  | 0 => .ok (s, o)
  | n + 1 =>
    match (try_step k true).run s with
    | .ok _ s' => steps n (k + 1) s' ((view s').foldl push32 o)
    | .error e _ => .error s!"step {k}: {e.print}"

def main (args : List String) : IO UInt32 := do
  let [image, cases] := args | IO.eprintln "usage: leanrun IMAGE CASES"; return 2
  let im ← IO.FS.readBinFile image
  let cs ← IO.FS.readBinFile cases
  match start with
  | .error e => IO.eprintln s!"start-up: {e}"; return 1
  | .ok s0 =>
    let s1 := load (load (load s0 im 0 0x8000 0) im 0x8000 0x1000 0x8000) im 0x9000 0x20000 0x20000
    let s1 := { s1 with mem := (List.range 0x40000).foldl (fun m k => m.insert (0x40000 + k) 0#8) s1.mem }
    let out ← IO.getStdout
    let mut i := 0
    let mut c := 0
    while i < cs.size do
      let n := (get32 cs i).toNat
      let k := (get32 cs (i + 4)).toNat
      let s := load s1 cs (i + 8) (4 * n) 0x40000
      match steps k 0 s ByteArray.empty with
      | .error e => IO.eprintln s!"program {c}: {e}"; return 1
      | .ok (s', o) =>
        let mut o := push32 (push32 (push32 o (v s' .mcause)) (v s' .mepc)) (v s' .mtval)
        for a in [0 : 0x8000] do
          o := o.push ((s'.mem.get? a).getD 0#8).toNat.toUInt8
        out.write o
      i := i + 8 + 4 * n
      c := c + 1
    return 0
