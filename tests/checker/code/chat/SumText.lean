import ChatSum
/-! The text of `sum_serves` and `sum_chat` against recorded conversations: the words of the language model alone give, with `sumText` of the statement, the whole text that the user read; and behind every call of at most 80 tokens stands `replyTo` of
its characters.  input: the lines W and T of RunChat.lean -/
open Chip
/-- the words of the language model: a token of the text that stands behind a token of the machine was printed -/
def wordsOf : Bool → List ℕ → List ℕ
  | _, [] => []
  | behindMachine, q :: l => if isWord q then (if behindMachine then wordsOf false l else q :: wordsOf false l) else wordsOf true l
def show1 (l : List ℕ) : String := String.ofList (l.map fun p => if p < 256 then Char.ofNat p else if p = 256 then '«' else if p = 257 then '»' else '¦')
/-- the calls of a text with what stands behind each -/
partial def calls (v : List ℕ) : List (List ℕ × List ℕ) :=
  match v.dropWhile (· ≠ qOpen) with
  | [] => []
  | _ :: l =>
    let qs := l.takeWhile fun q => q ≠ qOpen ∧ q ≠ qClose
    match l.drop qs.length with
    | [] => []
    | q :: rest => if q = qClose then (qs, rest) :: calls rest else calls (q :: rest)
partial def loop (h : IO.FS.Stream) (rows : Std.HashMap ℕ ℕ) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let f := l.trimAscii.toString.splitOn " "
  match f.head! with
  | "W" => loop h (rows.insert f[1]!.toNat! f[2]!.toNat!)
  | "T" =>
    let txt := fun q => rows.getD q 0
    let ids := (f.drop 2).map String.toNat!
    let v := ids.filter isWord
    let u := wordsOf false ids
    IO.println s!"{f[1]!}: words of the language model {u.length}, text {v.length}; sumText of the words is the text: {sumText txt Caught.nothing u == v}"
    for (qs, rest) in calls v do
      let t := qs.flatMap (tokenChars txt)
      let a := replyTo t
      IO.println s!"  call of {qs.length} tokens: expression {(Adder.expression t).map show1}; answer of the statement {show1 (Adder.answer t)}; replyTo stands behind it: {a == rest.take a.length}"
    loop h rows
  | _ => loop h rows
def main : IO Unit := do loop (← IO.getStdin) {}
