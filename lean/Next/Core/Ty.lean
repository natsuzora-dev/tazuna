import Tazuna.Linter

/-! The types a spec writes. A custom type carries its name, its constructors' names and its fields'
labels, so a value printed as JSON, a trace line and a solver's sort all read them off the type and
nothing keeps them on the side. -/

namespace Tazuna.Core

/-- A type that holds one value and nothing within it. An `Id` is not a number: it is made by this
service in a step under a label, or it comes from outside, and only `==` reads it. A `Fresh` is what
a step makes new ids from: no term writes one, so an id is new only in the step it is made in. -/
inductive Atom where
  | bool | int | str | id | instant | duration | date | fresh
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Atom

def name : Atom → String
  | .bool => "Bool"
  | .int => "Int"
  | .str => "String"
  | .id => "Id"
  | .instant => "Instant"
  | .duration => "Duration"
  | .date => "Date"
  | .fresh => "Fresh"

end Atom

mutual

/-- A type. Records, sums, tuples, `Option`, `Result` and `Nil` are all one form: a custom type with
a name and constructors. A record is a custom type with one constructor. -/
inductive Ty where
  | atom (a : Atom)
  | data (name : String) (ctors : Ctors)
  | list (item : Ty)
  | table (key value : Ty)
  | bag (item : Ty)

/-- The constructors of a custom type, in the order the author wrote them. -/
inductive Ctors where
  | nil
  | cons (name : String) (fields : Fields) (rest : Ctors)

/-- The fields of one constructor, in order: each a label or none, and a type. -/
inductive Fields where
  | nil
  | cons (label : Option String) (ty : Ty) (rest : Fields)

end

namespace Ty

@[reducible] def bool : Ty := .atom .bool
@[reducible] def int : Ty := .atom .int
@[reducible] def str : Ty := .atom .str
@[reducible] def id : Ty := .atom .id
@[reducible] def instant : Ty := .atom .instant
@[reducible] def duration : Ty := .atom .duration
@[reducible] def date : Ty := .atom .date
@[reducible] def fresh : Ty := .atom .fresh

end Ty

namespace Fields

/-- The types of the fields, in order. -/
def tys : Fields → List Ty
  | .nil => []
  | .cons _ t r => t :: r.tys

def count : Fields → Nat
  | .nil => 0
  | .cons _ _ r => r.count + 1

/-- The label of field `k`, where it has one. -/
def labelOf : Fields → Nat → Option String
  | .nil, _ => none
  | .cons l _ _, 0 => l
  | .cons _ _ r, n + 1 => r.labelOf n

end Fields

namespace Ctors

def count : Ctors → Nat
  | .nil => 0
  | .cons _ _ r => r.count + 1

/-- The fields of constructor `k`. -/
def at? : Ctors → Nat → Option Fields
  | .nil, _ => none
  | .cons _ fs _, 0 => some fs
  | .cons _ _ r, n + 1 => r.at? n

def names : Ctors → List String
  | .nil => []
  | .cons n _ r => n :: r.names

/-- The name of constructor `k`. -/
def nameOf? : Ctors → Nat → Option String
  | .nil, _ => none
  | .cons n _ _, 0 => some n
  | .cons _ _ r, m + 1 => r.nameOf? m

theorem at?_lt : ∀ {cs : Ctors} {k : Nat} {fs : Fields}, cs.at? k = some fs → k < cs.count
  | .cons _ _ _, 0, _, _ => Nat.succ_pos _
  | .cons _ _ r, n + 1, fs, h => Nat.succ_lt_succ (at?_lt (cs := r) (k := n) (fs := fs) h)

end Ctors

/-! ## The types the library's own built-ins give back -/

namespace Ty

/-- Gleam's `Nil`. -/
@[reducible] def nil : Ty := .data "Nil" (.cons "Nil" .nil .nil)

/-- Gleam's `Option(v)`: `Some` is constructor 0, `None` is 1, as Gleam declares them. -/
@[reducible] def opt (v : Ty) : Ty :=
  .data "Option" (.cons "Some" (.cons none v .nil) (.cons "None" .nil .nil))

/-- Gleam's `Result(ok, err)`. -/
@[reducible] def res (ok err : Ty) : Ty :=
  .data "Result" (.cons "Ok" (.cons none ok .nil) (.cons "Error" (.cons none err .nil) .nil))

/-- A tuple of two, as `#(a, b)`. -/
@[reducible] def pair (a b : Ty) : Ty :=
  .data "#2" (.cons "#2" (.cons none a (.cons none b .nil)) .nil)

/-- `tazuna/bag.PickError`: why `min_by` or `max_by` picks no item. -/
@[reducible] def pickError : Ty :=
  .data "PickError" (.cons "Empty" .nil (.cons "Tie" .nil .nil))

end Ty

/-! ## What a type is good for -/

mutual

/-- A type two values of which a solver compares with its own equality: an atom, or a custom type
built only from those. A table's key must be one, because a key is one expression and the key's
entry is read by indexing an array with it. A list, a table and a bag are not: `==` on them is the
meaning below, which no index agrees with. -/
def Ty.simple : Ty → Bool
  | .atom _ => true
  | .data _ cs => Ctors.simple cs
  | .list _ | .table _ _ | .bag _ => false

def Ctors.simple : Ctors → Bool
  | .nil => true
  | .cons _ fs r => Fields.simple fs && Ctors.simple r

def Fields.simple : Fields → Bool
  | .nil => true
  | .cons _ t r => Ty.simple t && Fields.simple r

end

theorem Fields.simple_tys : ∀ {fs : Fields} {k : Nat} {t : Ty},
    fs.simple = true → fs.tys[k]? = some t → t.simple = true
  | .cons _ u _, 0, t, h, hk => by
      simp only [Fields.tys, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact (by simpa [Fields.simple, Bool.and_eq_true] using h : _ ∧ _).1
  | .cons _ _ r, n + 1, t, h, hk => by
      simp only [Fields.tys, List.getElem?_cons_succ] at hk
      have h2 : Fields.simple r = true := (by simpa [Fields.simple, Bool.and_eq_true] using h : _ ∧ _).2
      exact Fields.simple_tys (fs := r) (k := n) h2 hk

theorem Ctors.simple_at? : ∀ {cs : Ctors} {k : Nat} {fs : Fields},
    cs.simple = true → cs.at? k = some fs → fs.simple = true
  | .cons _ gs _, 0, fs, h, hk => by
      simp only [Ctors.at?, Option.some.injEq] at hk
      subst hk
      exact (by simpa [Ctors.simple, Bool.and_eq_true] using h : _ ∧ _).1
  | .cons _ _ r, n + 1, fs, h, hk => by
      simp only [Ctors.at?] at hk
      have h2 : Ctors.simple r = true := (by simpa [Ctors.simple, Bool.and_eq_true] using h : _ ∧ _).2
      exact Ctors.simple_at? (cs := r) (k := n) h2 hk

/-! ## One text for one type

A type becomes a solver sort and a JSON tag, both named after this text. Two types with the same
text are the same type (`Ty.key_inj`): each piece says where it ends, and a name says how long it
is. -/

/-- A name with its length in front, so that no name runs into what follows it. -/
def lengthed (s : String) : String := toString s.length ++ ":" ++ s

mutual

def Ty.key : Ty → String
  | .atom a => a.name
  | .data n cs => "C" ++ lengthed n ++ Ctors.key cs
  | .list a => "L" ++ a.key
  | .table k v => "T" ++ k.key ++ v.key
  | .bag a => "G" ++ a.key

def Ctors.key : Ctors → String
  | .nil => ")"
  | .cons n fs r => "|" ++ lengthed n ++ Fields.key fs ++ Ctors.key r

def Fields.key : Fields → String
  | .nil => ";"
  | .cons none t r => "-" ++ t.key ++ Fields.key r
  | .cons (some l) t r => "+" ++ lengthed l ++ t.key ++ Fields.key r

end

instance : Inhabited Ty := ⟨.atom .bool⟩

deriving instance DecidableEq for Ty, Ctors, Fields
instance : Inhabited Ctors := ⟨.nil⟩
instance : Inhabited Fields := ⟨.nil⟩

end Tazuna.Core
