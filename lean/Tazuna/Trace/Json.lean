import Tazuna.Gleam

/-! JSON as a trace holds it: whole numbers of any size, and objects that keep every key in the order it
stands in, so that a key that is there twice is seen. -/

namespace Tazuna.Trace

inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving Inhabited

namespace Json

/-! ## Writing -/

def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)

def textChar : Char → List Char
  | '"' => ['\\', '"']
  | '\\' => ['\\', '\\']
  | '\n' => ['\\', 'n']
  | '\r' => ['\\', 'r']
  | '\t' => ['\\', 't']
  | c => if c.toNat < 32 then ['\\', 'u', '0', '0', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)] else [c]

def textStr (s : String) : String :=
  if s.any fun c => c.toNat < 32 || c == '"' || c == '\\' then "\"" ++ String.ofList (s.toList.flatMap textChar) ++ "\""
  else "\"" ++ s ++ "\""

mutual

/-- On one line. -/
def text : Json → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .num n => toString n
  | .str s => textStr s
  | .arr items => "[" ++ ",".intercalate (texts items) ++ "]"
  | .obj fields => "{" ++ ",".intercalate (fieldTexts fields) ++ "}"

def texts : List Json → List String
  | [] => []
  | j :: js => text j :: texts js

def fieldTexts : List (String × Json) → List String
  | [] => []
  | (k, j) :: fs => (textStr k ++ ":" ++ text j) :: fieldTexts fs

end

/-! ## Reading -/

abbrev Rest := List Char

def skip : Rest → Rest
  | c :: cs => if c == ' ' || c == '\t' || c == '\r' || c == '\n' then skip cs else c :: cs
  | [] => []

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def hex4 (a b c d : Char) : Option Nat := do
  return (((← hexValue a) * 16 + (← hexValue b)) * 16 + (← hexValue c)) * 16 + (← hexValue d)

/-- After the opening quote. `half` is the first of two `\u` that make one character. -/
def readStr (half : Option Nat) (acc : List Char) : Rest → Except String (String × Rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: cs => match hex4 a b c d, half with
      | none, _ => .error "`\\u` takes four hexadecimal digits"
      | some n, some h =>
          if 0xDC00 ≤ n && n < 0xE000 then
            readStr none (Char.ofNat (0x10000 + (h - 0xD800) * 0x400 + (n - 0xDC00)) :: acc) cs
          else .error "half of a character stands alone in a text"
      | some n, none =>
          if 0xD800 ≤ n && n < 0xDC00 then readStr (some n) acc cs
          else if 0xDC00 ≤ n && n < 0xE000 then .error "half of a character stands alone in a text"
          else readStr none (Char.ofNat n :: acc) cs
  | c :: cs =>
      if half.isSome then .error "half of a character stands alone in a text"
      else if c == '"' then .ok (String.ofList acc.reverse, cs)
      else if c == '\\' then match cs with
        | '"' :: cs => readStr none ('"' :: acc) cs
        | '\\' :: cs => readStr none ('\\' :: acc) cs
        | '/' :: cs => readStr none ('/' :: acc) cs
        | 'b' :: cs => readStr none (Char.ofNat 8 :: acc) cs
        | 'f' :: cs => readStr none (Char.ofNat 12 :: acc) cs
        | 'n' :: cs => readStr none ('\n' :: acc) cs
        | 'r' :: cs => readStr none ('\r' :: acc) cs
        | 't' :: cs => readStr none ('\t' :: acc) cs
        | _ => .error "`\\` stands before a character that has no such form"
      else if c.toNat < 32 then .error "a control character stands in a text"
      else readStr none (c :: acc) cs
  | [] => .error "a text has no end"

def digits (n : Nat) : Rest → Nat × Rest
  | c :: cs => if c.isDigit then digits (n * 10 + (c.toNat - 48)) cs else (n, c :: cs)
  | [] => (n, [])

def readNum (neg : Bool) (cs : Rest) : Except String (Json × Rest) := do
  let (n, rest) ← match cs with
    | '0' :: '0' :: _ | '0' :: '1' :: _ | '0' :: '2' :: _ | '0' :: '3' :: _ | '0' :: '4' :: _ | '0' :: '5' :: _
    | '0' :: '6' :: _ | '0' :: '7' :: _ | '0' :: '8' :: _ | '0' :: '9' :: _ => .error "a number starts with 0"
    | c :: _ => if c.isDigit then .ok (digits 0 cs) else .error "a `-` stands before no number"
    | [] => .error "a `-` stands before no number"
  match rest with
  | '.' :: _ | 'e' :: _ | 'E' :: _ => .error "a number is not whole"
  | _ => return (.num (if neg then -(n : Int) else n), rest)

mutual

/-- `fuel` is more than there are characters left. -/
def readValue : (fuel : Nat) → Rest → Except String (Json × Rest)
  | 0, _ => .error "it ends too early"
  | fuel + 1, cs => match skip cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: cs => .ok (.null, cs)
    | 't' :: 'r' :: 'u' :: 'e' :: cs => .ok (.bool true, cs)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => .ok (.bool false, cs)
    | '"' :: cs => (readStr none [] cs).map fun (s, cs) => (.str s, cs)
    | '[' :: cs => match skip cs with
      | ']' :: cs => .ok (.arr [], cs)
      | cs => readItems fuel [] cs
    | '{' :: cs => match skip cs with
      | '}' :: cs => .ok (.obj [], cs)
      | cs => readFields fuel [] cs
    | '-' :: cs => readNum true cs
    | c :: cs => if c.isDigit then readNum false (c :: cs) else .error s!"`{c}` starts no value"
    | [] => .error "it ends too early"

def readItems : (fuel : Nat) → List Json → Rest → Except String (Json × Rest)
  | 0, _, _ => .error "it ends too early"
  | fuel + 1, acc, cs => do
    let (j, cs) ← readValue fuel cs
    match skip cs with
    | ',' :: cs => readItems fuel (j :: acc) cs
    | ']' :: cs => return (.arr (j :: acc).reverse, cs)
    | _ => .error "an array goes on with neither `,` nor `]`"

def readFields : (fuel : Nat) → List (String × Json) → Rest → Except String (Json × Rest)
  | 0, _, _ => .error "it ends too early"
  | fuel + 1, acc, cs => do
    let '"' :: cs := skip cs | .error "a key of an object is no text"
    let (k, cs) ← readStr none [] cs
    if acc.any (·.1 == k) then .error s!"an object has the key `{k}` twice" else
    let ':' :: cs := skip cs | .error s!"no `:` stands after the key `{k}`"
    let (j, cs) ← readValue fuel cs
    match skip cs with
    | ',' :: cs => readFields fuel ((k, j) :: acc) cs
    | '}' :: cs => return (.obj ((k, j) :: acc).reverse, cs)
    | _ => .error "an object goes on with neither `,` nor `}`"

end

def parse (s : String) : Except String Json := do
  let cs := s.toList
  let (j, rest) ← readValue (cs.length + 1) cs
  if (skip rest).isEmpty then return j else .error "more stands after the value"

end Tazuna.Trace.Json
