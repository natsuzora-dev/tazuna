import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Ir

inductive FaultTarget where
  /-- A service invariant (`machine` none) or an instance invariant of the machine `machine`. -/
  | invariant (machine : Option String) (rule : String)
  | ensures (command : String) (rule : String)
  | cascade
  /-- An own request asking the service's command or query `name` for what it does not validate, or the service
  lacking it: the fault `invalidOwnRequest`. -/
  | ownRequest (name : String)
deriving DecidableEq, Repr, Hashable

/-- What a fault breaks, one target per rule it names, each naming its owner and rule: every rule, not the first, so
which targets a step breaks does not depend on the order the spec lists its rules in. -/
def Fault.atoms : Fault → List FaultTarget
  | .invariant bs => bs.map fun b => .invariant b.machine b.rule
  | .ensures c rs => rs.map fun r => .ensures c r
  | .cascadeLimit => [.cascade]
  | .invalidOwnRequest c _ => [.ownRequest c]

def FaultTarget.covers (g : FaultTarget) (f : Fault) : Bool := f.atoms.contains g

end Tazuna.Ir
