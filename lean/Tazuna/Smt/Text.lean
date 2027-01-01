import Tazuna.Smt.Script

/-! A script as text, in SMT-LIB.

`read` says what a text of commands says, and `text` gives a script's text only where `read` gives
that very script back. So nothing of the writing is trusted: not an operator's name, not an escape,
not the number of a datatype, a function or a definition. What is trusted is that the solver reads
the text as `read` does, and `read` is short. -/

namespace Tazuna.Smt

open Gleam (Str)

namespace Text

/-! ## Reading -/

inductive Token where
  | opens | closes
  | word (w : String)
  | txt (s : Str)

inductive SExp where
  | word (w : String)
  | txt (s : Str)
  | list (xs : List SExp)

def digit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

/-- What a quoted text stands for: a character is itself or `\\u{h}`, of one to five digits. The first
argument is the escape one is in: its number so far, and how many digits it has. -/
def unescape : Option (Nat × Nat) → List Char → Option (List Char)
  | none, [] => some []
  | some _, [] => none
  | none, '\\' :: 'u' :: '{' :: cs => unescape (some (0, 0)) cs
  | none, c :: cs => if c = '\\' then none else (unescape none cs).map (c :: ·)
  | some (n, k), '}' :: cs =>
      if 0 < k ∧ n.isValidChar then (unescape none cs).map (.ofNat n :: ·) else none
  | some (n, k), c :: cs => match digit? c with
      | some d => if k < 5 then unescape (some (16 * n + d, k + 1)) cs else none
      | none => none

/-- Where in a text one stands: in a word, whose letters so far are these from the last; in a quoted
text; or past its closing quote, which a second quote may not follow. -/
inductive At where
  | word (w : List Char)
  | quoted (s : List Char)
  | closed

def inWord (c : Char) : Bool := c.isAlphanum || "_-+*/<=>.".contains c

def endWord (w : List Char) (acc : List Token) : List Token :=
  if w.isEmpty then acc else .word (.ofList w.reverse) :: acc

/-- The tokens of a text, from the last, after these. -/
def tokens : At → List Token → List Char → Option (List Token)
  | .word w, acc, [] => some (endWord w acc)
  | .word w, acc, c :: cs =>
      if inWord c then tokens (.word (c :: w)) acc cs
      else
        let acc := endWord w acc
        match c with
        | '(' => tokens (.word []) (.opens :: acc) cs
        | ')' => tokens (.word []) (.closes :: acc) cs
        | '"' => tokens (.quoted []) acc cs
        | ' ' | '\n' => tokens (.word []) acc cs
        | _ => none
  | .quoted _, _, [] => none
  | .quoted s, acc, '"' :: cs => match (unescape none s.reverse).bind (Str.of? ∘ .ofList) with
      | some s => tokens .closed (.txt s :: acc) cs
      | none => none
  | .quoted s, acc, c :: cs => tokens (.quoted (c :: s)) acc cs
  | .closed, acc, [] => some acc
  | .closed, acc, c :: cs => match c with
      | ')' => tokens (.word []) (.closes :: acc) cs
      | ' ' | '\n' => tokens (.word []) acc cs
      | _ => none

/-- The expressions of these tokens, read from the last. `xs` is what the innermost parenthesis holds
so far, `outer` what those around it do. -/
def parse : List SExp → List (List SExp) → List Token → Option (List SExp)
  | xs, [], [] => some xs
  | _, _ :: _, [] => none
  | xs, outer, .word w :: ts => parse (.word w :: xs) outer ts
  | xs, outer, .txt s :: ts => parse (.txt s :: xs) outer ts
  | xs, outer, .closes :: ts => parse [] (xs :: outer) ts
  | xs, ys :: outer, .opens :: ts => parse (.list xs :: ys) outer ts
  | _, [], .opens :: _ => none

def nat? (cs : List Char) : Option Nat :=
  if !cs.isEmpty && cs.all Char.isDigit then
    some (cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0) else none

/-- The number of a name that starts with this letter. -/
def named? (c : Char) (w : String) : Option Nat := match w.toList with
  | d :: ds => if c = d then nat? ds else none
  | [] => none

/-- The numbers of a name of several, `c3_0`: constructor 0 of datatype 3. -/
def parts? (c : Char) (w : String) : Option (List Nat) := match w.toList with
  | d :: ds => if c = d then (ds.splitOn '_').mapM nat? else none
  | [] => none

def srt? (dts : Array Alts) : SExp → Option Srt
  | .word "Int" => some .int
  | .word "Bool" => some .bool
  | .word "String" => some .str
  | .word w => (named? 'D' w).bind (dts[·]?) |>.map .dt
  | _ => none

def arg? : SExp → Option Arg
  | .word "true" => some (.bool true)
  | .word "false" => some (.bool false)
  | .txt s => some (.txt s)
  | .list [.word "-", .word w] => (nat? w.toList).map fun n => .int (-n)
  | .word w => match nat? w.toList with
      | some n => some (.int n)
      | none => (named? 's' w).map .name
  | _ => none

/-- The operators that have one name whatever they are given. -/
def operators : List (String × SOp Alts) :=
  [("+", .add), ("-", .sub), ("*", .mul), ("div", .div), ("mod", .mod), ("<=", .le), ("<", .lt),
    ("=", .eq), ("and", .and), ("or", .or), ("not", .not), ("=>", .imp), ("ite", .ite),
    ("str.len", .strLen), ("str.++", .strApp)]

/-- An operator or a function, given these. -/
def applied? (dts : Array Alts) (as : List Arg) : SExp → Option Body
  | .word w => match operators.lookup w, named? 'f' w, parts? 'c' w, parts? 'g' w with
      | some o, _, _, _ => some (.app o as)
      | _, some f, _, _ => some (.call f as)
      | _, _, some [d, k], _ => dts[d]?.map fun cs => .app (.mk cs k) as
      | _, _, _, some [d, k, j] => dts[d]?.map fun cs => .app (.fld cs k j) as
      | _, _, _, _ => none
  | .list [.word "_", .word "is", .word w] => match parts? 'c' w with
      | some [d, k] => dts[d]?.map fun cs => .app (.tst cs k) as
      | _ => none
  | _ => none

/-- What a name stands for: what is applied, or alone what takes nothing. -/
def body? (dts : Array Alts) : SExp → Option Body
  | .list (f :: x :: xs) => do applied? dts (← (x :: xs).mapM arg?) f
  | .word w => applied? dts [] (.word w)
  | _ => none

/-- The fields of a constructor, each a selector of its own number and its sort. -/
def fields? (dts : Array Alts) (d k : Nat) : Nat → List SExp → Option Srts
  | _, [] => some .nil
  | j, .list [.word g, s] :: xs =>
      if parts? 'g' g = some [d, k, j] then do return .cons (← srt? dts s) (← fields? dts d k (j + 1) xs)
      else none
  | _, _ :: _ => none

def alts? (dts : Array Alts) (d : Nat) : Nat → List SExp → Option Alts
  | k, .list (.word c :: fs) :: xs =>
      if parts? 'c' c = some [d, k] then do
        let fs ← fields? dts d k 0 fs
        if xs.isEmpty then return .one fs else return .more fs (← alts? dts d (k + 1) xs)
      else none
  | _, _ => none

/-- One command, and the datatypes declared after it. -/
def command? (dts : Array Alts) : SExp → Option (Command × Array Alts)
  | .list [.word "declare-datatype", .word d, .list cs] =>
      if named? 'D' d = some dts.size then
        (alts? dts dts.size 0 cs).map fun cs => (.datatype cs, dts.push cs) else none
  | .list [.word "declare-fun", .word f, .list dom, cod] => do
      return (.function (← named? 'f' f) (← dom.mapM (srt? dts)) (← srt? dts cod), dts)
  | .list [.word "declare-const", .word n, s] => do
      return (.const (← named? 's' n) (← srt? dts s), dts)
  | .list [.word "define-fun", .word n, .list [], s, b] => do
      return (.define (← named? 's' n) (← srt? dts s) (← body? dts b), dts)
  | .list [.word "assert", a] => (arg? a).map fun a => (.assert a, dts)
  | _ => none

/-- The commands from here to the question, from the last, after these. -/
def commands (dts : Array Alts) (acc : List Command) : List SExp → Option (List Command)
  | [.list [.word "check-sat"]] => some acc
  | x :: xs => match command? dts x with
      | some (c, dts) => commands dts (c :: acc) xs
      | none => none
  | [] => none

/-- **What a text says.** -/
def read (t : String) : Option (List Command) :=
  match (tokens (.word []) [] t.toList).bind (parse [] []) with
  | some (.list [.word "set-logic", .word "ALL"] :: xs) => (commands #[] [] xs).map .reverse
  | _ => none

/-! ## Writing -/

def group (xs : List String) : String := s!"({" ".intercalate xs})"

def hex (n : Nat) : String := .ofList (Nat.toDigits 16 n)

def quote (s : Str) : String :=
  "\"" ++ String.join (s.1.toList.map fun c =>
    if c.isAlphanum || c = ' ' then c.toString else s!"\\u\{{hex c.toNat}}") ++ "\""

def writeArg : Arg → String
  | .int n => if n < 0 then group ["-", toString n.natAbs] else toString n
  | .bool b => toString b
  | .txt s => quote s
  | .name n => s!"s{n}"

section

variable (number : Std.HashMap Alts Nat)

/-- The number of a datatype. One that is not declared has none, and then `read` finds none. -/
def dtOf (cs : Alts) : String := match number[cs]? with
  | some d => toString d
  | none => "?"

def writeSrt : Srt → String
  | .int => "Int"
  | .bool => "Bool"
  | .str => "String"
  | .dt cs => "D" ++ dtOf number cs

def writeOp : SOp Alts → String
  | .mk cs k => s!"c{dtOf number cs}_{k}"
  | .fld cs k j => s!"g{dtOf number cs}_{k}_{j}"
  | .tst cs k => s!"(_ is c{dtOf number cs}_{k})"
  | o => match operators.find? (·.2 == o) with
      | some (w, _) => w
      | none => "?"

def writeBody : Body → String
  | .app o [] => writeOp number o
  | .app o as => group (writeOp number o :: as.map writeArg)
  | .call f [] => s!"f{f}"
  | .call f as => group (s!"f{f}" :: as.map writeArg)

def writeAlts (d : Nat) (cs : Alts) : String :=
  group <| cs.toList.zipIdx.map fun (fs, k) =>
    group (s!"c{d}_{k}" :: fs.toList.zipIdx.map fun (s, j) => group [s!"g{d}_{k}_{j}", writeSrt number s])

def writeCommand : Command → String
  | .datatype cs => group ["declare-datatype", s!"D{number.size}", writeAlts number number.size cs]
  | .function f dom cod =>
      group ["declare-fun", s!"f{f}", group (dom.map (writeSrt number)), writeSrt number cod]
  | .const n s => group ["declare-const", s!"s{n}", writeSrt number s]
  | .define n s b => group ["define-fun", s!"s{n}", "()", writeSrt number s, writeBody number b]
  | .assert a => group ["assert", writeArg a]

end

def write (cs : List Command) : String :=
  let lines := cs.foldl (init := ((#["(set-logic ALL)"], ∅) : Array String × Std.HashMap Alts Nat))
    fun (out, number) c => (out.push (writeCommand number c), match c with
      | .datatype cs => number.insert cs number.size
      | _ => number)
  "\n".intercalate (lines.1.push "(check-sat)\n").toList

end Text

/-- **The text of a script.** None where it would not be read as the script, as where a name in it is
of no sort. -/
def text (cs : List Command) : Option String :=
  let t := Text.write cs
  if Text.read t = some cs then some t else none

/-- **What is asked is the script**: nothing else is proved of the writing, and nothing need be. -/
theorem read_text {cs : List Command} {t : String} (h : text cs = some t) : Text.read t = some cs := by
  unfold text at h
  dsimp only at h
  split at h <;> cases h
  assumption

end Tazuna.Smt
