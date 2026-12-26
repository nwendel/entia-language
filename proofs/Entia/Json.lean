import Entia.Core.Data

/-!
# A file's text as `Data`, and back

Unverified glue of `entia-ref`: `Lean.Json` keeps the members of an object in
an order of its own, and a store keeps the ones of its file (SPEC.md §7.28.6).
The compiled side has the same in `crates/entia_cli/src/json.rs`.
-/

namespace Entia.Json
open Entia.Run

/-- What is left to read, and how much was read. -/
abbrev Parser := StateT (List Char × Nat) (Except String)

def peek : Parser (Option Char) := return (← get).1.head?
def next : Parser Unit := modify fun (cs, n) => (cs.drop 1, n + 1)

def wrong {α : Type} : Parser α := do throw s!"it stops being JSON at character {(← get).2 + 1}"

def expect (c : Char) : Parser Unit := do
  if (← peek) == some c then next else wrong

partial def blanks : Parser Unit := do
  if (← peek).any fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r' then next; blanks

def word (w : String) : Parser Unit := w.toList.forM expect

def hex : Parser Nat := do
  let mut n := 0
  for _ in [0:4] do
    let some c := ← peek | wrong
    let d ← if c.isDigit then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c ∧ c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
      else wrong
    n := n * 16 + d
    next
  return n

partial def textRest (out : String) : Parser String := do
  let some c := ← peek | wrong
  if c.toNat < 32 then wrong
  next
  if c == '"' then return out
  if c != '\\' then return ← textRest (out.push c)
  let some e := ← peek | wrong
  next
  match e with
  | '"' | '\\' | '/' => textRest (out.push e)
  | 'b' => textRest (out.push (Char.ofNat 8))
  | 'f' => textRest (out.push (Char.ofNat 12))
  | 'n' => textRest (out.push '\n')
  | 'r' => textRest (out.push '\r')
  | 't' => textRest (out.push '\t')
  | 'u' =>
    let n ← hex
    if 0xD800 ≤ n ∧ n < 0xDC00 then
      word "\\u"
      let low ← hex
      if low < 0xDC00 ∨ 0xE000 ≤ low then wrong
      textRest (out.push (Char.ofNat (0x10000 + (n - 0xD800) * 1024 + (low - 0xDC00))))
    else if 0xDC00 ≤ n ∧ n < 0xE000 then wrong
    else textRest (out.push (Char.ofNat n))
  | _ => wrong

partial def digits (out : String) : Parser String := do
  match ← peek with
  | some c => if c.isDigit then next; digits (out.push c) else return out
  | none => return out

/-- One digit or more. -/
def someDigits : Parser String := do
  let ds ← digits ""
  if ds.isEmpty then wrong else return ds

def number : Parser Data := do
  let minus ← if (← peek) == some '-' then next; pure "-" else pure ""
  let whole ← someDigits
  if whole.length > 1 && whole.front == '0' then wrong
  let mut rest := ""
  if (← peek) == some '.' then
    next
    rest := "." ++ (← someDigits)
  if let some e := (← peek).filter fun c => c == 'e' || c == 'E' then
    next
    let sign ← match ← peek with
      | some '-' => next; pure "-"
      | some '+' => next; pure "+"
      | _ => pure ""
    rest := rest.push e ++ sign ++ (← someDigits)
  let written := minus ++ whole ++ rest
  if rest.isEmpty && written != "-0" then
    if let some n := Entia.Text.readInt written.toList then return .int n
  return .number written

/-- How deep the lists and objects of a file may nest (SPEC.md §7.28.6). -/
def depth : Nat := 128

mutual
/-- A value, with the blanks around it; `inside` is in how many lists and
objects it is. -/
partial def value (inside : Nat := 0) : Parser Data := do
  blanks
  let some c := ← peek | wrong
  if (c == '{' || c == '[') && inside ≥ depth then
    throw s!"it nests deeper than {depth} levels at character {(← get).2 + 1}"
  let d ← match c with
    | '{' => next; blanks; if (← peek) == some '}' then next; pure (.object []) else members (inside + 1) []
    | '[' => next; blanks; if (← peek) == some ']' then next; pure (.list []) else items (inside + 1) []
    | '"' => next; .text <$> textRest ""
    | 't' => word "true"; pure (.bool true)
    | 'f' => word "false"; pure (.bool false)
    | 'n' => word "null"; pure .null
    | _ => number
  blanks
  return d

partial def items (inside : Nat) (read : List Data) : Parser Data := do
  let read := (← value inside) :: read
  if (← peek) == some ',' then next; items inside read
  else expect ']'; return .list read.reverse

/-- The members, a repeated one as it is last. -/
partial def members (inside : Nat) (read : List (String × Data)) : Parser Data := do
  blanks
  expect '"'
  let k ← textRest ""
  blanks
  expect ':'
  let read := setNamed k (← value inside) read
  if (← peek) == some ',' then next; members inside read
  else expect '}'; return .object read
end

def parse (s : String) : Except String Data := do
  let (d, rest, n) ← value.run (s.toList, 0)
  if rest.isEmpty then return d else throw s!"it goes on after the JSON at character {n + 1}"

/-- On several lines, two blanks further in for each level, as `entia run`
prints a result without `--compact` and as a store's file is written. -/
partial def pretty (indent : String := "") : Data → String
  | .list [] => "[]"
  | .object [] => "{}"
  | .list ds => block "[" "]" (ds.map (pretty (indent ++ "  ")))
  | .object ms =>
    block "{" "}" (ms.map fun (k, d) => quoted k ++ ": " ++ pretty (indent ++ "  ") d)
  | d => d.compact
where
  block (first last : String) (parts : List String) : String :=
    first ++ "\n" ++ ",\n".intercalate (parts.map (indent ++ "  " ++ ·)) ++ "\n" ++ indent ++ last

#guard (parse " {\"b\":[1, -2,1.50,1e+3,-0], \"a\":{\"x\\u0041\\n\":null},\"b\":[true ,\"\\ud83d\\ude00/\"]}").toOption.map
  (·.compact) == some "{\"b\":[true,\"😀/\"],\"a\":{\"xA\\n\":null}}"
#guard (parse "[1,-2,1.50,1e+3,-0,9223372036854775808]").toOption.map (·.compact) ==
  some "[1,-2,1.50,1e+3,-0,9223372036854775808]"
#guard [depth, depth + 1].map (fun n =>
  (parse ("".pushn '[' n ++ "".pushn ']' n)).toOption.isSome) == [true, false]
#guard ["", "{", "[1,]", "01", "1.", "\"\\ud800\"", "\"\n\"", "[1] 2", "nul", "{\"a\" 1}", "-"].all
  fun s => (parse s).toOption.isNone

end Entia.Json
