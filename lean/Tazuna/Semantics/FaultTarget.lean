import Tazuna.Semantics.GenTarget

/-! What a fault breaks. A target a fault breaks is one named rule with its owner (a service invariant, a machine's
instance invariant, a command's `ensures`), an own effect's acceptance, or the cascade bound. A rule is named by the
literal the spec gives it. -/

namespace Tazuna.Ir

/-- What `prove` shows a step never does, and what explore and search look for a run that breaks. -/
inductive FaultTarget where
  /-- A service invariant (`machine` none) or an instance invariant of the machine `machine`. -/
  | invariant (machine : Option String) (rule : String)
  /-- An `ensures` rule of the command, run as the input or as an internal step. -/
  | ensures (command : String) (rule : String)
  /-- More internal steps than the cascade bound: `Fault.cascadeLimit`. -/
  | cascade
  /-- An own effect asking the service's command or query `name` for what it does not accept, or the service lacking
  it: `Fault.invalidEffect`. -/
  | effect (name : String)
deriving DecidableEq, Repr, Hashable

/-- Whether some fault falls under both targets: they are one target. -/
def FaultTarget.meets (g g' : FaultTarget) : Bool := g == g'

/-- What a fault breaks, one target per rule it names, each naming its owner and rule: every rule, not the first, so
which targets a step breaks does not depend on the order the spec lists its rules in. -/
def Fault.atoms : Fault → List FaultTarget
  | .invariant bs => bs.map fun b => .invariant b.machine b.rule
  | .ensures c rs => rs.map fun r => .ensures c r
  | .cascadeLimit => [.cascade]
  | .invalidEffect c _ => [.effect c]

/-- Whether a step that faults with `f` breaks the target: the fault names the target's rule of its owner. -/
def FaultTarget.covers (g : FaultTarget) (f : Fault) : Bool := f.atoms.any g.meets

/-- Two targets that meet one rule a fault names meet each other. -/
theorem FaultTarget.meets_of_atom {g g' a : FaultTarget} {f : Fault} (_ : a ∈ f.atoms) (h : g.meets a = true)
    (h' : g'.meets a = true) : g'.meets g = true := by
  simp only [FaultTarget.meets, beq_iff_eq] at h h' ⊢
  rw [h, h']

end Tazuna.Ir
