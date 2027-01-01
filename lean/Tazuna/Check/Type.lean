import Tazuna.Core.Spec
import Tazuna.Check.Finding

/-! Types while they are being found, and what a type is in `Core` once it is known. -/

namespace Tazuna.Check

open Core

/-- Something that a module defines. What Gleam itself brings is of the module `gleam`. -/
structure Name where
  module : String
  name : String
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- As an author writes it from another module: `table.get`. -/
def Name.text (n : Name) : String :=
  if n.module == "gleam" then n.name else s!"{"/".intercalate ((n.module.splitOn "/").reverse.take 1)}.{n.name}"

/-- A type that may not be known yet. -/
inductive MTy where
  /-- one to be found -/
  | hole (n : Nat)
  /-- a name for a type, such as `a` in `List(a)`; `_` is another one each time -/
  | var (name : String)
  | con (name : Name) (args : List MTy)
  | fn (takes : List MTy) (gives : MTy)
  deriving Inhabited

namespace MTy

mutual

def same : MTy → MTy → Bool
  | .hole a, .hole b => a == b
  | .var a, .var b => a == b
  | .con a xs, .con b ys => a == b && sameAll xs ys
  | .fn xs x, .fn ys y => sameAll xs ys && same x y
  | _, _ => false

def sameAll : List MTy → List MTy → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x y && sameAll xs ys
  | _, _ => false

end

instance : BEq MTy := ⟨same⟩

mutual

def hashOf : MTy → UInt64
  | .hole n => mixHash 1 (hash n)
  | .var n => mixHash 2 (hash n)
  | .con n xs => mixHash (hash n) (hashAll xs)
  | .fn xs x => mixHash (hashAll xs) (mixHash 3 (hashOf x))

def hashAll : List MTy → UInt64
  | [] => 7
  | x :: xs => mixHash (hashOf x) (hashAll xs)

end

instance : Hashable MTy := ⟨hashOf⟩

mutual

/-- With something in place of each hole and each name. -/
def map (hole : Nat → MTy) (var : String → MTy) : MTy → MTy
  | .hole n => hole n
  | .var n => var n
  | .con n xs => .con n (mapAll hole var xs)
  | .fn xs x => .fn (mapAll hole var xs) (map hole var x)

def mapAll (hole : Nat → MTy) (var : String → MTy) : List MTy → List MTy
  | [] => []
  | x :: xs => map hole var x :: mapAll hole var xs

end

mutual

def size : MTy → Nat
  | .hole _ | .var _ => 1
  | .con _ xs => sizeAll xs + 1
  | .fn xs x => sizeAll xs + size x + 1

def sizeAll : List MTy → Nat
  | [] => 0
  | x :: xs => size x + sizeAll xs

end

mutual

/-- The holes and the names in it, each once. -/
def open_ : MTy → List MTy
  | .hole n => [.hole n]
  | .var n => [.var n]
  | .con _ xs => openAll xs
  | .fn xs x => (openAll xs ++ open_ x).eraseDups

def openAll : List MTy → List MTy
  | [] => []
  | x :: xs => (open_ x ++ openAll xs).eraseDups

end

def prelude (name : String) (args : List MTy := []) : MTy := .con ⟨"gleam", name⟩ args
def int : MTy := prelude "Int"
def bool : MTy := prelude "Bool"
def string : MTy := prelude "String"
def nil : MTy := prelude "Nil"
def list (a : MTy) : MTy := prelude "List" [a]
def tuple (xs : List MTy) : MTy := prelude s!"#{xs.length}" xs

mutual

private def write (name : Name → String) : MTy → String
  | .hole _ => "_"
  | .var n => n
  | .con n xs =>
    let head := if n.name.startsWith "#" then "#" else name n
    if xs.isEmpty && head != "#" then head else s!"{head}({", ".intercalate (writeAll name xs)})"
  | .fn xs x => s!"fn({", ".intercalate (writeAll name xs)}) -> {write name x}"

private def writeAll (name : Name → String) : List MTy → List String
  | [] => []
  | x :: xs => write name x :: writeAll name xs

end

/-- As an author writes it. -/
def text : MTy → String := write (·.name)

/-- With the whole name of each type's module, so that no two types read the same. -/
def fullText : MTy → String := write fun n => if n.module == "gleam" then n.name else s!"{n.module}.{n.name}"

end MTy

/-! ## In `Core` -/

/-- Why something has no meaning. -/
structure Refusal where
  kind : FindingKind
  message : String

/-- A type's definition: what it is with these for its parameters. -/
abbrev Defined := List Ty → Except Refusal Ty

structure Types where
  /-- `none` while the topics are not known: then nothing holds a past -/
  topics : Option Topics
  defined : Std.HashMap Name Defined

private def refuse {α : Type} (kind : FindingKind) (message : String) : Except Refusal α := .error ⟨kind, message⟩

def keyRefusal (key : String) : Refusal :=
  ⟨.tableKey, s!"A table's key is `{key}`, which holds a list, a table or a bag. Two such keys can be equal without \
    being alike, so no row could be found by one. Use an id for the key, or a custom type or a tuple without them."⟩

/-- The parts of a spec, which are no values. -/
def isPart (n : Name) : Bool := n.module == "tazuna" && ["Topic", "Rule", "Deadline", "Input", "Output", "Service",
  "External", "Spec", "Taken", "Promised", "Model", "CollectionLimit"].contains n.name

mutual

/-- The type in `Core`, once nothing in it is open. -/
def Types.core (ts : Types) : MTy → Except Refusal Ty
  -- What nothing says is a type that no value shows, as in `table.size(table.new())`.
  | .hole _ | .var _ => .ok .nil
  | .fn .. => refuse .functionInData "A function is kept in a value here. A function can be given to another function, or \
      be named with `let`, but not be put in a list, a tuple, a table or a custom type. Keep a value that says which \
      function is meant, and choose it with `case` where it is used."
  | .con n given => do
    let args ← ts.cores given
    match n.module, n.name, args with
    | "gleam", "Int", [] => pure .int
    | "gleam", "Bool", [] => pure .bool
    | "gleam", "String", [] => pure .str
    | "gleam", "Nil", [] => pure .nil
    | "gleam", "List", [a] => pure (.list a)
    | "gleam", "Result", [a, e] => pure (.res a e)
    | "gleam", "Float", [] => refuse .float "A Float has no exact meaning in a proof. Use an Int of the smallest unit, such \
        as cents or milliseconds."
    | "gleam", "BitArray", [] => refuse .bitArray "A bit array has no meaning in a spec. Hold the value as an Int, a String \
        or a custom type."
    | "tazuna", "Id", [] => pure .id
    | "tazuna", "Fresh", [] => pure .fresh
    | "tazuna/instant", "Instant", [] => pure .instant
    | "tazuna/duration", "Duration", [] => pure .duration
    | "tazuna/date", "Date", [] => pure .date
    | "tazuna/bag", "Bag", [a] => pure (.bag a)
    | "tazuna/table", "Table", [k, v] => if k.simple then pure (.table k v) else .error (keyRefusal ((given.head?).elim "" (·.text)))
    | "tazuna", "Past", [] | "tazuna", "OwnPast", [_] => match ts.topics, args with
      | some topics, [event] => pure (.ownPast topics event)
      | some topics, _ => pure (.past topics)
      | none, _ => refuse .structureValue "A message holds the past, and the past is made of messages. Send only what the \
          others need to know."
    | m, name, args =>
      if m == "gleam" && name.startsWith "#" then
        pure (.data name (.cons name (args.foldr (.cons none · ·) .nil) .nil))
      else if isPart n then
        refuse .structureValue s!"A part of the spec, a `{name}`, is kept in a value here. The parts are not values: return \
          each from a function of its own, and call that function in the list where the part belongs."
      else match ts.defined[n]? with
        | some f => f args
        | none => refuse .foreignType s!"`{n.text}` says nothing of what it holds, so it has no meaning in a spec. \
            {if n.name == "Dict" then "Use `Table` of `tazuna/table`." else if n.name == "Set" then
              "Use a `Table` to `Nil`, or a `Bag`." else "Define a type of your own that does."}"

def Types.cores (ts : Types) : List MTy → Except Refusal (List Ty)
  | [] => .ok []
  | x :: xs => do pure ((← ts.core x) :: (← ts.cores xs))

end

end Tazuna.Check
