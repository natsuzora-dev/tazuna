import Tazuna.Trace.Value
import Std.Data.HashMap

/-! What an id stands for: the word that is closest to it in the text of the spec, which is the label of its
field or the constructor around it. -/

namespace Tazuna.Plain

open Tazuna.Core Tazuna.Trace

private def isGeneral (ctor : String) : Bool :=
  isTuple ctor || ["Ok", "Error", "Some", "None", "Ask", "Row", "Nil"].contains ctor

private def lowerWords (s : String) : String :=
  String.ofList (s.toList.zipIdx.flatMap fun (c, i) => if c.isUpper then (if i = 0 then [c.toLower] else ['_', c.toLower]) else [c])

/-- The key of a row is the id of what stands there, in most tables. No label has a space, so it is told apart from
an id that is labelled so. -/
private def keyWord (near : String) : Ty → String
  | .data name _ => (if isGeneral name then near else lowerWords name) ++ " key"
  | _ => near ++ " key"

/-- The word for a field of this constructor, from its label. The labels of an `Ask` and of a `Row` are the language's and
say nothing of an id: what is asked with has none, and the parts of a row are called as in their table. `rest` are the
fields after it. -/
private def wordOf (ctor near : String) (label : Option String) (rest : Fields) : String :=
  match ctor, label, rest with
  | "Ask", some "who", _ => "caller"
  | "Ask", some "what", _ => "id"
  | "Row", some "key", .cons _ value _ => keyWord near value
  | "Row", some "value", _ | _, some "id", _ | _, none, _ => near
  | _, some l, _ => l

/-- Says little of what an id is: the key of a table, or an ask that is an id and no more. -/
def isVague (word : String) : Bool := word.endsWith " key" || word == "id"

mutual

/-- Each part that has no parts, with the word that stands closest to it. -/
def atoms (near : String) : Ty → Val → List (String × Atom × Val)
  | .atom a, v => [(near, a, v)]
  | .data _ cs, .con k xs => atomsCtor near cs k xs
  | .list a, .lst xs | .bag a, .bag xs => xs.flatMap (atoms near a)
  | .table k v, .tbl rows => rows.flatMap fun r => atoms (keyWord near v) k r.1 ++ atoms near v r.2
  | _, _ => []
  termination_by t _ => sizeOf t

private def atomsCtor (near : String) : Ctors → Nat → List Val → List (String × Atom × Val)
  | .nil, _, _ => []
  | .cons name fs _, 0, xs => atomsFields name (if isGeneral name then near else lowerWords name) fs xs
  | .cons _ _ r, k + 1, xs => atomsCtor near r k xs
  termination_by cs _ _ => sizeOf cs

private def atomsFields (ctor near : String) : Fields → List Val → List (String × Atom × Val)
  | .cons label t r, x :: xs => atoms (wordOf ctor near label r) t x ++ atomsFields ctor near r xs
  | _, _ => []
  termination_by fs _ => sizeOf fs

end

mutual

/-- The value with each of those changed. -/
def mapAtoms (f : String → Atom → Val → Val) (near : String) : Ty → Val → Val
  | .atom a, v => f near a v
  | .data _ cs, .con k xs => .con k (mapCtor f near cs k xs)
  | .list a, .lst xs => .lst (xs.map (mapAtoms f near a))
  | .bag a, .bag xs => .bag (xs.map (mapAtoms f near a))
  | .table k v, .tbl rows => .tbl (rows.map fun r => (mapAtoms f (keyWord near v) k r.1, mapAtoms f near v r.2))
  | _, v => v
  termination_by t _ => sizeOf t

private def mapCtor (f : String → Atom → Val → Val) (near : String) : Ctors → Nat → List Val → List Val
  | .nil, _, xs => xs
  | .cons name fs _, 0, xs => mapFields f name (if isGeneral name then near else lowerWords name) fs xs
  | .cons _ _ r, k + 1, xs => mapCtor f near r k xs
  termination_by cs _ _ => sizeOf cs

private def mapFields (f : String → Atom → Val → Val) (ctor near : String) : Fields → List Val → List Val
  | .cons label t r, x :: xs => mapAtoms f (wordOf ctor near label r) t x :: mapFields f ctor near r xs
  | _, xs => xs
  termination_by fs _ => sizeOf fs

end

/-- The ids from outside in this value, each with its word. -/
def called (near : String) (t : Ty) (v : Val) : List (Int × String) :=
  (atoms near t v).filterMap fun
    | (word, _, .id (.outside n)) => some (n, word)
    | _ => none

/-- The value with its ids renamed, each by its word. -/
def renamed (f : String → Ident → Ident) (near : String) : Ty → Val → Val :=
  mapAtoms (fun word _ => fun | .id i => .id (f word i) | v => v) near

mutual

def mapIds (f : Ident → Ident) : Val → Val
  | .id i => .id (f i)
  | .con k xs => .con k (mapIdsAll f xs)
  | .lst xs => .lst (mapIdsAll f xs)
  | .bag xs => .bag (mapIdsAll f xs)
  | .tbl rows => .tbl (mapIdsRows f rows)
  | v => v

def mapIdsAll (f : Ident → Ident) : List Val → List Val
  | [] => []
  | x :: xs => mapIds f x :: mapIdsAll f xs

def mapIdsRows (f : Ident → Ident) : List (Val × Val) → List (Val × Val)
  | [] => []
  | (k, v) :: rows => (mapIds f k, mapIds f v) :: mapIdsRows f rows

end

/-- A text for each id from outside: its first word and a number. None reads as one of `made`, which are the
labels of what the service made. -/
def namesOf (made : List String) (ids : List (Int × String)) : Ident → Ident :=
  let (names, _) := ids.foldl (fun (names, count) (n, word) =>
    if names.contains n then (names, count) else
      let word := (word.dropSuffix " key").toString
      let word := if made.contains word then s!"other_{word}" else word
      let k := (count[word]?).elim 1 (· + 1)
      (names.insert n (numberOf s!"{word}{k}" : Int), count.insert word k))
    (({}, {}) : Std.HashMap Int Int × Std.HashMap String Nat)
  fun | .outside n => .outside ((names[n]?).elim n id) | i => i

end Tazuna.Plain
