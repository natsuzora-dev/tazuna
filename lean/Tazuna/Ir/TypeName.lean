import Tazuna.Ir.Str
import Tazuna.Enum

/-! The names of declared types. What a name is allowed to be is part of its type: a prelude type is one of a fixed
list, and a type of the spec has a qualified name that neither tazuna nor the prelude has. -/

namespace Tazuna.Ir

inductive DslModule where
  | tazuna | bag | table | date | duration | instant | string
deriving Repr, DecidableEq

enum_list DslModule

def DslModule.name : DslModule → String
  | .tazuna => "tazuna"
  | .bag => "tazuna/bag"
  | .table => "tazuna/table"
  | .date => "tazuna/date"
  | .duration => "tazuna/duration"
  | .instant => "tazuna/instant"
  | .string => "tazuna/string"

/-- The declared types every spec has: Gleam's own, and the records and choices tazuna's functions take and give. -/
inductive PreludeTy where
  | nil | result | option | pickError | commandContext | next | timer | machineContext | reactionContext | queryContext | never
  | ownCommandContext | applyContext | timerContext | ownQueryContext | ownAfter | after
deriving Repr, DecidableEq, Hashable

enum_list PreludeTy

def PreludeTy.name : PreludeTy → String
  | .nil => "Nil"
  | .result => "Result"
  | .option => "gleam/option.Option"
  | .pickError => "tazuna/bag.PickError"
  | .commandContext => "tazuna.CommandContext"
  | .next => "tazuna.Next"
  | .timer => "tazuna.Timer"
  | .machineContext => "tazuna.MachineContext"
  | .reactionContext => "tazuna.ReactionContext"
  | .queryContext => "tazuna.QueryContext"
  | .never => "tazuna.Never"
  | .ownCommandContext => "tazuna.OwnCommandContext"
  | .applyContext => "tazuna.ApplyContext"
  | .timerContext => "tazuna.TimerContext"
  | .ownQueryContext => "tazuna.OwnQueryContext"
  | .ownAfter => "tazuna.OwnAfter"
  | .after => "tazuna.After"

/-- Whether `n` is a name as Gleam qualifies a top-level declaration: a module path, a dot, and the declaration's own
name, of letters, digits, `_`, `/` and `.` only. A type's text and a site's global are read back by these names, so
none holds the parentheses, commas and spaces those texts are built with. -/
def qualifiedName (n : String) : Bool :=
  n.toList.contains '.' && n.toList.all fun c => c.isAlphanum || c == '_' || c == '/' || c == '.'

def ownedByTazuna (n : String) : Bool := DslModule.all.any fun m => (m.name ++ ".").toList.isPrefixOf n.toList

def isPreludeName (n : String) : Bool := PreludeTy.all.any (·.name == n)

/-- The name of a type the spec declares. -/
structure SpecTypeName where
  text : String
  qualified : qualifiedName text = true
  notOwned : ownedByTazuna text = false
  notPrelude : isPreludeName text = false
deriving DecidableEq

instance : Hashable SpecTypeName := ⟨fun n => hash n.text⟩

instance : Repr SpecTypeName := ⟨fun n _ => repr n.text⟩

/-- A type the table declares: one of the spec's, or the one a service's layout adds for the requests that wait for a
response (`pendingDecl`). -/
inductive DeclaredName where
  | spec (n : SpecTypeName)
  | pending
deriving DecidableEq, Hashable, Repr

def DeclaredName.text : DeclaredName → String
  | .spec n => n.text
  | .pending => "pending"

inductive TypeName where
  | prelude (p : PreludeTy)
  | declared (n : DeclaredName)
deriving DecidableEq, Hashable, Repr

/-- Compared without building the name `.declared n`: a run asks it of each constructor it walks. -/
instance (m : TypeName) (n : DeclaredName) : Decidable (m = .declared n) := match m with
  | .prelude _ => isFalse nofun
  | .declared m => decidable_of_iff (m = n) ⟨congrArg _, fun h => by cases h; rfl⟩

def TypeName.text : TypeName → String
  | .prelude p => p.name
  | .declared n => n.text

theorem DeclaredName.text_inj : {m n : DeclaredName} → m.text = n.text → m = n
  | .spec ⟨_, _, _, _⟩, .spec ⟨_, _, _, _⟩, h => by cases h; rfl
  | .pending, .pending, _ => rfl
  | .spec m, .pending, h => absurd m.qualified (by rw [show m.text = "pending" from h]; decide)
  | .pending, .spec n, h => absurd n.qualified (by rw [← show "pending" = n.text from h]; decide)

theorem PreludeTy.name_inj {p q : PreludeTy} (h : p.name = q.name) : p = q := by
  revert h; cases p <;> cases q <;> decide

theorem PreludeTy.name_ne_declared (p : PreludeTy) : (n : DeclaredName) → p.name ≠ n.text
  | .spec n, h => by
    have := n.notPrelude
    rw [← show p.name = n.text from h] at this
    cases p <;> exact absurd this (by decide)
  | .pending, h => by cases p <;> exact absurd h (by decide)

/-- A type's name is told by its text. -/
theorem TypeName.text_inj : {m n : TypeName} → m.text = n.text → m = n
  | .prelude _, .prelude _, h => congrArg _ (PreludeTy.name_inj h)
  | .declared _, .declared _, h => congrArg _ (DeclaredName.text_inj h)
  | .prelude p, .declared n, h => absurd h (p.name_ne_declared n)
  | .declared n, .prelude p, h => absurd h.symm (p.name_ne_declared n)

instance : Coe PreludeTy TypeName := ⟨.prelude⟩

end Tazuna.Ir
