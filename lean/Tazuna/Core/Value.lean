import Tazuna.Core.Domain
import Tazuna.Gleam

/-! Values, what belongs to a type, and the meaning of every built-in over values. Running a spec is
`eval` at this domain.

A table keeps its rows in one order, by key, and no two of its keys are equal; a bag keeps its items
in no order that any built-in can show. So `==` on a table asks for the same keys with equal values,
and `==` on a bag asks for each item as often in both. -/

namespace Tazuna.Core


/-- An id: made by this service in a step under a label, or from outside. A recorder can know no
more about where one comes from. -/
inductive Ident where
  | made (step : Int) (label : Gleam.Str)
  | outside (n : Int)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A value. Which type it belongs to is `Val.Has`. -/
inductive Val where
  | b (x : Bool)
  /-- `Int`, and the whole numbers `Instant`, `Duration` and `Date` are held as; a step's `Fresh` is
  its number. -/
  | n (i : Int)
  | s (t : Gleam.Str)
  | id (i : Ident)
  | con (k : Nat) (fields : List Val)
  | lst (items : List Val)
  | tbl (rows : List (Val × Val))
  | bag (items : List Val)
  deriving Inhabited

/-! ## Equality, at a type

Gleam compares two values at the type they both have, so this does too: at a bag the answer counts
occurrences, at a table it looks the key up, and at neither does the order of the rows show. -/

/-- Pairwise over two lists of the same length. -/
def listAll2 (eq : Val → Val → Bool) : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listAll2 eq xs ys
  | _, _ => false

/-- How often the list holds a value equal to `x`. -/
def countOf (eq : Val → Val → Bool) (x : Val) : List Val → Nat
  | [] => 0
  | y :: ys => (if eq x y then 1 else 0) + countOf eq x ys

/-- Each item of the first list occurs as often in both. With equal lengths this is equality as
multisets. -/
def sameCounts (eq : Val → Val → Bool) (xs ys : List Val) : Bool :=
  xs.all fun x => countOf eq x xs == countOf eq x ys

/-- The rows hold this key with an equal value. -/
def hasRow (eqK eqV : Val → Val → Bool) (key value : Val) : List (Val × Val) → Bool
  | [] => false
  | e :: ys => (eqK key e.1 && eqV value e.2) || hasRow eqK eqV key value ys

/-- Every row of the first list is a row of the second. With equal lengths and keys that are not
equal to each other, this is equality of tables. -/
def rowsIncluded (eqK eqV : Val → Val → Bool) : List (Val × Val) → List (Val × Val) → Bool
  | [], _ => true
  | e :: xs, ys => hasRow eqK eqV e.1 e.2 ys && rowsIncluded eqK eqV xs ys

mutual

/-- `==`, as the language means it at this type. -/
def Val.eqvAt : Ty → Val → Val → Bool
  | .atom .bool, .b a, .b c => a == c
  | .atom .int, .n a, .n c => a == c
  | .atom .instant, .n a, .n c => a == c
  | .atom .duration, .n a, .n c => a == c
  | .atom .date, .n a, .n c => a == c
  | .atom .fresh, .n a, .n c => a == c
  | .atom .str, .s a, .s c => a == c
  | .atom .id, .id a, .id c => a == c
  | .data _ cs, .con k xs, .con j ys => k == j && Val.eqvCtors cs k xs ys
  | .list a, .lst xs, .lst ys => listAll2 (Val.eqvAt a) xs ys
  | .table k v, .tbl xs, .tbl ys =>
      xs.length == ys.length && rowsIncluded (Val.eqvAt k) (Val.eqvAt v) xs ys
  | .bag a, .bag xs, .bag ys => xs.length == ys.length && sameCounts (Val.eqvAt a) xs ys
  | _, _, _ => false
termination_by t _ _ => sizeOf t

/-- The fields of constructor `k`, compared pairwise. -/
def Val.eqvCtors : Ctors → Nat → List Val → List Val → Bool
  | .nil, _, _, _ => false
  | .cons _ fs _, 0, xs, ys => Val.eqvFields fs xs ys
  | .cons _ _ r, m + 1, xs, ys => Val.eqvCtors r m xs ys
termination_by cs _ _ _ => sizeOf cs

def Val.eqvFields : Fields → List Val → List Val → Bool
  | .nil, [], [] => true
  | .cons _ t r, x :: xs, y :: ys => Val.eqvAt t x y && Val.eqvFields r xs ys
  | _, _, _ => false
termination_by fs _ _ => sizeOf fs

end

/-! ## One order for a table's rows

The order a table keeps its rows in shows in no result, and no theorem rests on it; it is here so
that one table has one shape, whichever way it was built. Which key is equal to which is `eqvAt`
alone, and `Table.insert` drops every equal key, so the order cannot make two rows of one key. -/

mutual

/-- Values in one order, for the rows of a table. -/
def Val.cmp : Val → Val → Ordering
  | .b a, .b c => compare a c
  | .n a, .n c => compare a c
  | .s a, .s c => compare a c
  | .id (.made s1 l1), .id (.made s2 l2) => (compare s1 s2).then (compare l1 l2)
  | .id (.outside a), .id (.outside c) => compare a c
  | .id (.made ..), .id (.outside _) => .lt
  | .id (.outside _), .id (.made ..) => .gt
  | .con k xs, .con j ys => (compare k j).then (Val.cmpL xs ys)
  | .lst xs, .lst ys => Val.cmpL xs ys
  | .bag xs, .bag ys => Val.cmpL xs ys
  | .tbl xs, .tbl ys => Val.cmpP xs ys
  | a, c => compare (Val.tagOf a) (Val.tagOf c)

/-- Which kind of value it is, for the one order. -/
def Val.tagOf : Val → Nat
  | .b _ => 0
  | .n _ => 1
  | .s _ => 2
  | .id _ => 3
  | .con .. => 4
  | .lst _ => 5
  | .tbl _ => 6
  | .bag _ => 7

def Val.cmpL : List Val → List Val → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (Val.cmp x y).then (Val.cmpL xs ys)

def Val.cmpP : List (Val × Val) → List (Val × Val) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => ((Val.cmp x.1 y.1).then (Val.cmp x.2 y.2)).then (Val.cmpP xs ys)

end

/-! ## Reading a value where the type says what it is

A term says what type its value has, so these never meet another shape; where one does, the answer
is the empty collection or zero. -/

namespace Val

def toInt : Val → Int | .n i => i | _ => 0
def toBool : Val → Bool | .b x => x | _ => false
def toStr : Val → Gleam.Str | .s t => t | _ => default
def rows : Val → List (Val × Val) | .tbl es => es | _ => []
def items : Val → List Val | .bag es => es | _ => []
def elems : Val → List Val | .lst es => es | _ => []

end Val

/-! ## Tables over values -/

namespace Table

/-- The rows without this key. -/
def delete (eqK : Val → Val → Bool) (key : Val) (rows : List (Val × Val)) : List (Val × Val) :=
  rows.filter fun e => !eqK key e.1

/-- The row in the place the order gives it. -/
def place (row : Val × Val) : List (Val × Val) → List (Val × Val)
  | [] => [row]
  | e :: es => match Val.cmp row.1 e.1 with
    | .lt => row :: e :: es
    | _ => e :: place row es

/-- The rows with this key mapped to this value, replacing any value it had. -/
def insert (eqK : Val → Val → Bool) (key value : Val) (rows : List (Val × Val)) :
    List (Val × Val) :=
  place (key, value) (delete eqK key rows)

/-- The rows with the key a pair holds mapped to the value it holds. -/
def insertPair (eqK : Val → Val → Bool) (rows : List (Val × Val)) : Val → List (Val × Val)
  | .con _ [key, value] => insert eqK key value rows
  | _ => rows

/-- The key's value, where the rows hold the key. -/
def get (eqK : Val → Val → Bool) (key : Val) : List (Val × Val) → Option Val
  | [] => none
  | e :: es => if eqK key e.1 then some e.2 else get eqK key es

end Table

/-! ## Picking one item of a bag -/

/-- The one item whose key beats every other: `Empty` where there is none, `Tie` where more than one
holds the winning key. -/
def pickBy (wins : Int → Int → Bool) (key : Val → Int) : List Val → Option (Option Val)
  | [] => none
  | x :: rest =>
    let best := rest.foldl (fun m y => if wins (key y) m then key y else m) (key x)
    match (x :: rest).filter (key · == best) with
    | [w] => some (some w)
    | _ => some none

/-! ## What belongs to a type -/

mutual

/-- The values of a type. A table's keys are not equal to each other, so one key names one row. A
table whose key is of a type no key may have has no value: no built-in makes one, and a state that
is said to hold one is not a state. -/
def Val.Has : Ty → Val → Prop
  | .atom .bool, .b _ => True
  | .atom .int, .n _ => True
  | .atom .instant, .n _ => True
  | .atom .duration, .n _ => True
  | .atom .date, .n _ => True
  | .atom .fresh, .n _ => True
  | .atom .str, .s _ => True
  | .atom .id, .id _ => True
  | .data _ cs, .con k xs => Val.HasCtors cs k xs
  | .list a, .lst xs => ∀ x ∈ xs, Val.Has a x
  | .table k v, .tbl es => k.simple = true ∧
      (∀ e ∈ es, Val.Has k e.1 ∧ Val.Has v e.2) ∧
      es.Pairwise fun a b => Val.eqvAt k a.1 b.1 = false
  | .bag a, .bag xs => ∀ x ∈ xs, Val.Has a x
  | _, _ => False
termination_by t _ => sizeOf t

def Val.HasCtors : Ctors → Nat → List Val → Prop
  | .nil, _, _ => False
  | .cons _ fs _, 0, xs => Val.HasFields fs xs
  | .cons _ _ r, m + 1, xs => Val.HasCtors r m xs
termination_by cs _ _ => sizeOf cs

def Val.HasFields : Fields → List Val → Prop
  | .nil, [] => True
  | .cons _ t r, x :: xs => Val.Has t x ∧ Val.HasFields r xs
  | _, _ => False
termination_by fs _ => sizeOf fs

end

/-! ## The meaning of every built-in over values -/

/-- The carrier that runs. A value says what it is, so the type is not needed to hold it. -/
@[reducible] def Run : Ty → Type := fun _ => Val

namespace Run

/-- The fields of a constructor, as a list. -/
def list : (fs : Fields) → Env Run fs.tys → List Val
  | .nil, _ => []
  | .cons _ _ r, e => e.1 :: list r e.2

/-- The fields of a constructor, as an arm wants them; junk for one that is missing, which no value
of the type has. -/
def fill : (fs : Fields) → List Val → Env Run fs.tys
  | .nil, _ => PUnit.unit
  | .cons _ _ r, [] => (default, fill r [])
  | .cons _ _ r, x :: xs => (x, fill r xs)

/-- `Ok(x)` and `Error(e)` of `Result`. -/
@[inline] def ok (x : Val) : Val := .con 0 [x]
@[inline] def err (e : Val) : Val := .con 1 [e]
/-- `Nil`, and `Empty` and `Tie` of `PickError`. -/
@[inline] def nilV : Val := .con 0 []
@[inline] def emptyV : Val := .con 0 []
@[inline] def tieV : Val := .con 1 []

/-- `min_by` and `max_by` give the item, or why they picked none. -/
def ofPick : Option (Option Val) → Val
  | none => err emptyV
  | some none => err tieV
  | some (some w) => ok w

def minute : Int := 60000
def hour : Int := 3600000
def day : Int := 86400000

/-- **One meaning for each built-in.** -/
def bi : {ins : List Ty} → {fns : List Arg} → {out : Ty} →
    Bi ins fns out → Env Run ins → Funs Unit Run fns → Val
  | _, _, _, .add, a, _ => .n (a.1.toInt + a.2.1.toInt)
  | _, _, _, .sub, a, _ => .n (a.1.toInt - a.2.1.toInt)
  | _, _, _, .mul, a, _ => .n (a.1.toInt * a.2.1.toInt)
  | _, _, _, .div, a, _ => .n (Gleam.div a.1.toInt a.2.1.toInt)
  | _, _, _, .mod, a, _ => .n (Gleam.mod a.1.toInt a.2.1.toInt)
  | _, _, _, .lt, a, _ => .b (a.1.toInt < a.2.1.toInt)
  | _, _, _, .le, a, _ => .b (a.1.toInt ≤ a.2.1.toInt)
  | _, _, _, .not, a, _ => .b (!a.1.toBool)
  | _, _, _, .eq t, a, _ => .b (Val.eqvAt t a.1 a.2.1)
  | _, _, _, .strLength, a, _ => .n (Gleam.length a.1.toStr)
  | _, _, _, .strAppend, a, _ => .s (a.1.toStr ++ a.2.1.toStr)
  | _, _, _, .newId l, a, _ => .id (.made a.1.toInt l)
  | _, _, _, .instantAdd, a, _ => .n (a.1.toInt + a.2.1.toInt)
  | _, _, _, .instantDiff, a, _ => .n (a.2.1.toInt - a.1.toInt)
  | _, _, _, .instantIsBefore, a, _ => .b (a.1.toInt < a.2.1.toInt)
  | _, _, _, .instantIsAfter, a, _ => .b (a.2.1.toInt < a.1.toInt)
  | _, _, _, .durationMilliseconds, a, _ => .n a.1.toInt
  | _, _, _, .durationSeconds, a, _ => .n (a.1.toInt * 1000)
  | _, _, _, .durationMinutes, a, _ => .n (a.1.toInt * minute)
  | _, _, _, .durationHours, a, _ => .n (a.1.toInt * hour)
  | _, _, _, .durationDays, a, _ => .n (a.1.toInt * day)
  | _, _, _, .durationAdd, a, _ => .n (a.1.toInt + a.2.1.toInt)
  | _, _, _, .dateFromEpochDay, a, _ => .n a.1.toInt
  | _, _, _, .dateAddDays, a, _ => .n (a.1.toInt + a.2.1.toInt)
  | _, _, _, .dateDaysBetween, a, _ => .n (a.2.1.toInt - a.1.toInt)
  | _, _, _, .listNil _, _, _ => .lst []
  | _, _, _, .listCons _, a, _ => .lst (a.1 :: a.2.1.elems)
  | _, _, _, .listLength _, a, _ => .n a.1.elems.length
  | _, _, _, .listContains t, a, _ => .b (a.1.elems.any fun x => Val.eqvAt t a.2.1 x)
  | _, _, _, .listAny _, a, f => .b (a.1.elems.any fun x => (f.1 () (x, PUnit.unit)).toBool)
  | _, _, _, .listAll _, a, f => .b (a.1.elems.all fun x => (f.1 () (x, PUnit.unit)).toBool)
  | _, _, _, .listMap _ _, a, f => .lst (a.1.elems.map fun x => f.1 () (x, PUnit.unit))
  | _, _, _, .listSum _, a, f =>
      .n ((a.1.elems.map fun x => (f.1 () (x, PUnit.unit)).toInt).foldl (· + ·) 0)
  | _, _, _, .tableNew _ _ _, _, _ => .tbl []
  | _, _, _, .tableFromList k _ _, a, _ =>
      .tbl (a.1.elems.foldl (Table.insertPair (Val.eqvAt k)) [])
  | _, _, _, .tableInsert k _ _, a, _ =>
      .tbl (Table.insert (Val.eqvAt k) a.2.1 a.2.2.1 a.1.rows)
  | _, _, _, .tableDelete k _ _, a, _ => .tbl (Table.delete (Val.eqvAt k) a.2.1 a.1.rows)
  | _, _, _, .tableGet k _ _, a, _ =>
      match Table.get (Val.eqvAt k) a.2.1 a.1.rows with
      | some v => ok v
      | none => err nilV
  | _, _, _, .tableMerge k _ _, a, _ =>
      .tbl (a.2.1.rows.foldl (fun es e => Table.insert (Val.eqvAt k) e.1 e.2 es) a.1.rows)
  | _, _, _, .tableSize _ _ _, a, _ => .n a.1.rows.length
  | _, _, _, .tableKeys _ _ _, a, _ => .bag (a.1.rows.map (·.1))
  | _, _, _, .tableValues _ _ _, a, _ => .bag (a.1.rows.map (·.2))
  | _, _, _, .tableFilter _ _ _, a, f =>
      .tbl (a.1.rows.filter fun e => (f.1 () (e.1, e.2, PUnit.unit)).toBool)
  | _, _, _, .tableMapValues _ _ _ _, a, f =>
      .tbl (a.1.rows.map fun e => (e.1, f.1 () (e.1, e.2, PUnit.unit)))
  | _, _, _, .tableCount _ _ _, a, f =>
      .n (a.1.rows.filter fun e => (f.1 () (e.1, e.2, PUnit.unit)).toBool).length
  | _, _, _, .tableAny _ _ _, a, f =>
      .b (a.1.rows.any fun e => (f.1 () (e.1, e.2, PUnit.unit)).toBool)
  | _, _, _, .tableAll _ _ _, a, f =>
      .b (a.1.rows.all fun e => (f.1 () (e.1, e.2, PUnit.unit)).toBool)
  | _, _, _, .bagFromList _, a, _ => .bag a.1.elems
  | _, _, _, .bagInsert _, a, _ => .bag (a.2.1 :: a.1.items)
  | _, _, _, .bagAppend _, a, _ => .bag (a.1.items ++ a.2.1.items)
  | _, _, _, .bagSize _, a, _ => .n a.1.items.length
  | _, _, _, .bagContains t, a, _ => .b (a.1.items.any fun x => Val.eqvAt t a.2.1 x)
  | _, _, _, .bagFilter _, a, f => .bag (a.1.items.filter fun x => (f.1 () (x, PUnit.unit)).toBool)
  | _, _, _, .bagMap _ _, a, f => .bag (a.1.items.map fun x => f.1 () (x, PUnit.unit))
  | _, _, _, .bagCount _, a, f =>
      .n (a.1.items.filter fun x => (f.1 () (x, PUnit.unit)).toBool).length
  | _, _, _, .bagSum _, a, f =>
      .n ((a.1.items.map fun x => (f.1 () (x, PUnit.unit)).toInt).foldl (· + ·) 0)
  | _, _, _, .bagAny _, a, f => .b (a.1.items.any fun x => (f.1 () (x, PUnit.unit)).toBool)
  | _, _, _, .bagAll _, a, f => .b (a.1.items.all fun x => (f.1 () (x, PUnit.unit)).toBool)
  | _, _, _, .bagMinBy _, a, f =>
      ofPick (pickBy (· < ·) (fun x => (f.1 () (x, PUnit.unit)).toInt) a.1.items)
  | _, _, _, .bagMaxBy _, a, f =>
      ofPick (pickBy (· > ·) (fun x => (f.1 () (x, PUnit.unit)).toInt) a.1.items)

end Run

instance : Domain Run where
  Place := Unit
  int n := .n n
  bool x := .b x
  str s := .s s
  bi b _ args fs := Run.bi b args fs
  con k _ args := .con k (Run.list _ args)
  case {_ cs _} v arms := match v with
    | .con k xs => match h : cs.at? k with
      | some fs => arms k h (Run.fill fs xs)
      | none => default
    | _ => default
  ite c a b := if c.toBool then a () else b ()

/-- Running one term in one environment. -/
@[inline] def run {ctx t} (e : Term ctx t) (env : Env Run ctx) : Val := eval e () env

end Tazuna.Core
