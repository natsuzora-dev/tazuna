import Next.Core.Ty
import Next.Gleam

/-! Terms, typed by construction: a term that has no meaning cannot be written.

Every built-in of the library is one entry of `Bi`, which says what it is called and what it takes.
A built-in takes values and functions: `ins` are the values, `fns` the functions, each with the
variables it binds. The variables a form binds are listed innermost first, so the first one listed
is `.here` and is the function's first parameter. -/

namespace Tazuna.Core

/-- A place in the context. -/
inductive Var : List Ty → Ty → Type where
  | here {t ctx} : Var (t :: ctx) t
  | there {t u ctx} : Var ctx t → Var (u :: ctx) t

/-- A function a built-in takes: the variables it binds for it, innermost first, which are its
parameters in order, and the type its body has. -/
structure Arg where
  under : List Ty
  ty : Ty

/-- **The built-ins.** One entry for each function of the library, with the types it takes and
gives; `Bi.name` says what it is called and `Domain.bi` what it means. -/
inductive Bi : List Ty → List Arg → Ty → Type where
  /-- `+`, `-`, `*`, `/`, `%` on whole numbers. -/
  | add : Bi [.int, .int] [] .int
  | sub : Bi [.int, .int] [] .int
  | mul : Bi [.int, .int] [] .int
  | div : Bi [.int, .int] [] .int
  | mod : Bi [.int, .int] [] .int
  /-- `<` and `<=`; `Check` writes `>` and `>=` with the arguments the other way round. -/
  | lt : Bi [.int, .int] [] .bool
  | le : Bi [.int, .int] [] .bool
  /-- `!`; `&&` and `||` are `case` on a `Bool`. -/
  | not : Bi [.bool] [] .bool
  /-- `==` at any type. `!=` is `not` of it. -/
  | eq (t : Ty) : Bi [t, t] [] .bool
  /-- `tazuna/string.length`: the number of code points. -/
  | strLength : Bi [.str] [] .int
  /-- `<>`. -/
  | strAppend : Bi [.str, .str] [] .str
  /-- `tazuna.new_id(step, label)`: the id this step makes under this label. The argument is
      the step's `Fresh`. -/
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
  | dateFromEpochDay : Bi [.int] [] .date
  | dateAddDays : Bi [.date, .int] [] .date
  | dateDaysBetween : Bi [.date, .date] [] .int
  /-- `[]` and `[x, ..rest]`. -/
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
  /-- The items of both. The library has no such function: what is sent in a step joins the past by it. -/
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

namespace Bi

/-- What the built-in is called where a spec writes it. -/
def name {ins fns out} : Bi ins fns out → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .mod => "%"
  | .lt => "<"
  | .le => "<="
  | .not => "!"
  | .eq _ => "=="
  | .strLength => "string.length"
  | .strAppend => "<>"
  | .newId _ => "new_id"
  | .instantAdd => "instant.add"
  | .instantDiff => "instant.diff"
  | .instantIsBefore => "instant.is_before"
  | .instantIsAfter => "instant.is_after"
  | .durationMilliseconds => "duration.milliseconds"
  | .durationSeconds => "duration.seconds"
  | .durationMinutes => "duration.minutes"
  | .durationHours => "duration.hours"
  | .durationDays => "duration.days"
  | .durationAdd => "duration.add"
  | .dateFromEpochDay => "date.from_epoch_day"
  | .dateAddDays => "date.add_days"
  | .dateDaysBetween => "date.days_between"
  | .listNil _ => "[]"
  | .listCons _ => "[..]"
  | .listLength _ => "list.length"
  | .listContains _ => "list.contains"
  | .listAny _ => "list.any"
  | .listAll _ => "list.all"
  | .listMap _ _ => "list.map"
  | .listSum _ => "list.sum"
  | .tableNew _ _ _ => "table.new"
  | .tableFromList _ _ _ => "table.from_list"
  | .tableInsert _ _ _ => "table.insert"
  | .tableDelete _ _ _ => "table.delete"
  | .tableGet _ _ _ => "table.get"
  | .tableMerge _ _ _ => "table.merge"
  | .tableSize _ _ _ => "table.size"
  | .tableKeys _ _ _ => "table.keys"
  | .tableValues _ _ _ => "table.values"
  | .tableFilter _ _ _ => "table.filter"
  | .tableMapValues _ _ _ _ => "table.map_values"
  | .tableCount _ _ _ => "table.count"
  | .tableAny _ _ _ => "table.any"
  | .tableAll _ _ _ => "table.all"
  | .bagFromList _ => "bag.from_list"
  | .bagInsert _ => "bag.insert"
  | .bagAppend _ => "bag.append"
  | .bagSize _ => "bag.size"
  | .bagContains _ => "bag.contains"
  | .bagFilter _ => "bag.filter"
  | .bagMap _ _ => "bag.map"
  | .bagCount _ => "bag.count"
  | .bagSum _ => "bag.sum"
  | .bagAny _ => "bag.any"
  | .bagAll _ => "bag.all"
  | .bagMinBy _ => "bag.min_by"
  | .bagMaxBy _ => "bag.max_by"

end Bi

mutual

/-- A term of type `t` in a context. -/
inductive Term : List Ty → Ty → Type where
  | var {ctx t} (v : Var ctx t) : Term ctx t
  | int {ctx} (n : Int) : Term ctx .int
  | bool {ctx} (x : Bool) : Term ctx .bool
  | str {ctx} (s : Gleam.Str) : Term ctx .str
  /-- A built-in: its values, then its functions. -/
  | bi {ctx ins fns out} (b : Bi ins fns out) (args : Terms ctx ins) (fs : Lams ctx fns) :
      Term ctx out
  /-- One constructor of a custom type, with a term for each of its fields. -/
  | con {ctx name cs fs} (k : Nat) (h : cs.at? k = some fs) (args : Terms ctx fs.tys) :
      Term ctx (.data name cs)
  /-- `case`: one arm for each constructor, each binding all of its fields. Reading `r.x` and
      writing `R(..r, x: 1)` are `case` on a type with one constructor. -/
  | case {ctx name cs t} (scr : Term ctx (.data name cs)) (bs : Branches ctx cs t) : Term ctx t
  /-- `case` on a `Bool`, lazy in both arms, which `&&`, `||` and the `case` a spec writes are; a
      rule that reads the past would otherwise pay for the arm it does not take. -/
  | ite {ctx t} (c : Term ctx .bool) (a b : Term ctx t) : Term ctx t
  | let_ {ctx u t} (e : Term ctx u) (body : Term (u :: ctx) t) : Term ctx t

/-- One term for each of a list of types. -/
inductive Terms : List Ty → List Ty → Type where
  | nil {ctx} : Terms ctx []
  | cons {ctx t ts} (x : Term ctx t) (xs : Terms ctx ts) : Terms ctx (t :: ts)

/-- One arm for each constructor, each under that constructor's fields. -/
inductive Branches : List Ty → Ctors → Ty → Type where
  | nil {ctx t} : Branches ctx .nil t
  | cons {ctx n fs r t} (b : Term (fs.tys ++ ctx) t) (bs : Branches ctx r t) :
      Branches ctx (.cons n fs r) t

/-- One body for each function a built-in takes, under the variables it binds for it. -/
inductive Lams : List Ty → List Arg → Type where
  | nil {ctx} : Lams ctx []
  | cons {ctx a as} (f : Term (a.under ++ ctx) a.ty) (fs : Lams ctx as) : Lams ctx (a :: as)

end

end Tazuna.Core
