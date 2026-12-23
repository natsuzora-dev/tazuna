import Tazuna.Linter

namespace Tazuna.Ir

structure SpecPlace where
  file : String
  line : Nat
  col : Nat
deriving DecidableEq, Repr, Inhabited

/-- A construct of one written definition: the definition itself is 0, the rest count up in the order they are
written. An edit that moves a definition without changing it, such as a line above it, changes none. -/
structure NodeId where
  index : Nat
deriving DecidableEq, Repr, Inhabited

/-- A definition the IR writes. Types and values are named apart: nothing keeps their names distinct. -/
inductive DefinitionName where
  | type (name : String)
  | value (name : String)
deriving DecidableEq, Repr, Inhabited

def DefinitionName.text : DefinitionName → String
  | .type n | .value n => n

/-- A construct of the spec, named without saying where it is written: `SourceMap.place` says where. -/
structure NodeRef where
  definition : DefinitionName
  node : NodeId
deriving DecidableEq, Repr, Inhabited

/-- A construct `W` holds of. A pass over a tree of these names no construct but the tree's own, so `W` holds of each it
names. -/
structure RefIn (W : NodeRef → Prop) where
  ref : NodeRef
  holds : W ref

end Tazuna.Ir
