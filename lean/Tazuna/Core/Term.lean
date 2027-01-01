import Tazuna.Core.Ty
import Tazuna.Gleam

/-! Terms, typed by construction: a term that has no meaning cannot be written.

A built-in takes values and functions: `ins` are the values, `fns` the functions, each with the variables it binds. The
variables a form binds are listed innermost first, so the first one listed is `.here` and is the function's first
parameter. -/

namespace Tazuna.Core

inductive Var : List Ty → Ty → Type where
  | here {t ctx} : Var (t :: ctx) t
  | there {t u ctx} : Var ctx t → Var (u :: ctx) t

structure Arg where
  under : List Ty
  ty : Ty

inductive Bi : List Ty → List Arg → Ty → Type where
  | add : Bi [.int, .int] [] .int
  | sub : Bi [.int, .int] [] .int
  | mul : Bi [.int, .int] [] .int
  | div : Bi [.int, .int] [] .int
  | mod : Bi [.int, .int] [] .int
  /-- `Check` writes `>` and `>=` with the arguments the other way round. -/
  | lt : Bi [.int, .int] [] .bool
  | le : Bi [.int, .int] [] .bool
  | not : Bi [.bool] [] .bool
  | eq (t : Ty) : Bi [t, t] [] .bool
  /-- the number of code points -/
  | strLength : Bi [.str] [] .int
  | strAppend : Bi [.str, .str] [] .str
  | newId (label : Gleam.Str) : Bi [.fresh] [] .id
  | instantAdd : Bi [.instant, .duration] [] .instant
  | instantDiff : Bi [.instant, .instant] [] .duration
  | instantIsBefore : Bi [.instant, .instant] [] .bool
  | instantIsAfter : Bi [.instant, .instant] [] .bool
  | durationMilliseconds : Bi [.int] [] .duration
  | durationSeconds : Bi [.int] [] .duration
  | durationMinutes : Bi [.int] [] .duration
  | durationHours : Bi [.int] [] .duration
  | durationDays : Bi [.int] [] .duration
  | durationAdd : Bi [.duration, .duration] [] .duration
  | durationDivide : Bi [.duration, .duration] [] .int
  | dateFromEpochDay : Bi [.int] [] .date
  | dateAddDays : Bi [.date, .int] [] .date
  | dateDaysBetween : Bi [.date, .date] [] .int
  | listNil (a : Ty) : Bi [] [] (.list a)
  | listCons (a : Ty) : Bi [a, .list a] [] (.list a)
  | listLength (a : Ty) : Bi [.list a] [] .int
  | listContains (a : Ty) : Bi [.list a, a] [] .bool
  | listAny (a : Ty) : Bi [.list a] [⟨[a], .bool⟩] .bool
  | listAll (a : Ty) : Bi [.list a] [⟨[a], .bool⟩] .bool
  | listMap (a b : Ty) : Bi [.list a] [⟨[a], b⟩] (.list b)
  | listSum (a : Ty) : Bi [.list a] [⟨[a], .int⟩] .int
  | tableNew (k v : Ty) (hk : k.simple = true) : Bi [] [] (.table k v)
  | tableFromList (k v : Ty) (hk : k.simple = true) : Bi [.list (.pair k v)] [] (.table k v)
  | tableInsert (k v : Ty) (hk : k.simple = true) : Bi [.table k v, k, v] [] (.table k v)
  | tableDelete (k v : Ty) (hk : k.simple = true) : Bi [.table k v, k] [] (.table k v)
  | tableGet (k v : Ty) (hk : k.simple = true) : Bi [.table k v, k] [] (.res v .nil)
  | tableMerge (k v : Ty) (hk : k.simple = true) : Bi [.table k v, .table k v] [] (.table k v)
  | tableSize (k v : Ty) (hk : k.simple = true) : Bi [.table k v] [] .int
  | tableKeys (k v : Ty) (hk : k.simple = true) : Bi [.table k v] [] (.bag k)
  | tableValues (k v : Ty) (hk : k.simple = true) : Bi [.table k v] [] (.bag v)
  | tableFilter (k v : Ty) (hk : k.simple = true) :
      Bi [.table k v] [⟨[k, v], .bool⟩] (.table k v)
  | tableMapValues (k v w : Ty) (hk : k.simple = true) :
      Bi [.table k v] [⟨[k, v], w⟩] (.table k w)
  | tableCount (k v : Ty) (hk : k.simple = true) : Bi [.table k v] [⟨[k, v], .bool⟩] .int
  | tableAny (k v : Ty) (hk : k.simple = true) : Bi [.table k v] [⟨[k, v], .bool⟩] .bool
  | tableAll (k v : Ty) (hk : k.simple = true) : Bi [.table k v] [⟨[k, v], .bool⟩] .bool
  | bagFromList (a : Ty) : Bi [.list a] [] (.bag a)
  | bagInsert (a : Ty) : Bi [.bag a, a] [] (.bag a)
  /-- The library has no such function: what is sent in a step joins the past by it. -/
  | bagAppend (a : Ty) : Bi [.bag a, .bag a] [] (.bag a)
  | bagSize (a : Ty) : Bi [.bag a] [] .int
  | bagContains (a : Ty) : Bi [.bag a, a] [] .bool
  | bagFilter (a : Ty) : Bi [.bag a] [⟨[a], .bool⟩] (.bag a)
  | bagMap (a b : Ty) : Bi [.bag a] [⟨[a], b⟩] (.bag b)
  | bagCount (a : Ty) : Bi [.bag a] [⟨[a], .bool⟩] .int
  | bagSum (a : Ty) : Bi [.bag a] [⟨[a], .int⟩] .int
  | bagAny (a : Ty) : Bi [.bag a] [⟨[a], .bool⟩] .bool
  | bagAll (a : Ty) : Bi [.bag a] [⟨[a], .bool⟩] .bool
  | bagMinBy (a : Ty) : Bi [.bag a] [⟨[a], .int⟩] (.res a .pickError)
  | bagMaxBy (a : Ty) : Bi [.bag a] [⟨[a], .int⟩] (.res a .pickError)

mutual

inductive Term : List Ty → Ty → Type where
  | var {ctx t} (v : Var ctx t) : Term ctx t
  | int {ctx} (n : Int) : Term ctx .int
  | bool {ctx} (x : Bool) : Term ctx .bool
  | str {ctx} (s : Gleam.Str) : Term ctx .str
  | bi {ctx ins fns out} (b : Bi ins fns out) (args : Terms ctx ins) (fs : Lams ctx fns) :
      Term ctx out
  | con {ctx name cs fs} (k : Nat) (h : cs.at? k = some fs) (args : Terms ctx fs.tys) :
      Term ctx (.data name cs)
  /-- Each arm binds all fields of its constructor. Reading `r.x` and writing `R(..r, x: 1)` are `case` on a type with
  one constructor. -/
  | case {ctx name cs t} (scr : Term ctx (.data name cs)) (bs : Branches ctx cs t) : Term ctx t
  /-- `case` on a `Bool`, and so `&&` and `||`. Only the arm that is taken is run: a rule that reads the past would
  otherwise pay for the other one. -/
  | ite {ctx t} (c : Term ctx .bool) (a b : Term ctx t) : Term ctx t
  | let_ {ctx u t} (e : Term ctx u) (body : Term (u :: ctx) t) : Term ctx t

inductive Terms : List Ty → List Ty → Type where
  | nil {ctx} : Terms ctx []
  | cons {ctx t ts} (x : Term ctx t) (xs : Terms ctx ts) : Terms ctx (t :: ts)

inductive Branches : List Ty → Ctors → Ty → Type where
  | nil {ctx t} : Branches ctx .nil t
  | cons {ctx n fs r t} (b : Term (fs.tys ++ ctx) t) (bs : Branches ctx r t) :
      Branches ctx (.cons n fs r) t

inductive Lams : List Ty → List Arg → Type where
  | nil {ctx} : Lams ctx []
  | cons {ctx a as} (f : Term (a.under ++ ctx) a.ty) (fs : Lams ctx as) : Lams ctx (a :: as)

end

end Tazuna.Core
