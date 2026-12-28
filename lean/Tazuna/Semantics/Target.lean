import Tazuna.Semantics.FaultTarget

namespace Tazuna.Ir

/-- A target: a property, which a fault or a late event breaks, or an output kind, which a run reaches. -/
inductive Target where
  | fault (g : FaultTarget)
  | deadline (name : String)
  | behavior (g : BehaviorTarget)
deriving DecidableEq, Repr, Hashable

end Tazuna.Ir
