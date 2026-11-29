import Tazuna.Semantics.GenTarget

/-! What a fault breaks. A target a fault breaks is one named rule with its owner (a service invariant, a machine's
instance invariant, a command's `ensures`), an own effect's acceptance, or the cascade bound. A rule is named by the
literal the spec gives it; `none` stands for every rule whose name the spec computes from values. -/

namespace Tazuna.Ir

/-- What `prove` shows a step never does, and what explore and search look for a run that breaks. -/
inductive FaultTarget where
  /-- A service invariant (`machine` none) or an instance invariant of the machine `machine`. -/
  | invariant (machine : Option String) (rule : Option String)
  /-- An `ensures` rule of the command, run as the input or as an internal step. -/
  | ensures (command : String) (rule : Option String)
  /-- More internal steps than the cascade bound: `Fault.cascadeLimit`. -/
  | cascade
  /-- An own effect asking the service's command or query `name` for what it does not accept, or the service lacking
  it: `Fault.invalidEffect`. -/
  | effect (name : String)
deriving DecidableEq, Repr, Hashable

/-- Whether some fault falls under both targets: the same kind of fault and the same owner (the machine, the
command, the own effect), and the same rule where both name one. -/
def FaultTarget.meets : FaultTarget → FaultTarget → Bool
  | .invariant m r, .invariant m' r' | .ensures m r, .ensures m' r' => m == m' && (r.isNone || r'.isNone || r == r')
  | .cascade, .cascade => true
  | .effect c, .effect c' => c == c'
  | _, _ => false

/-- What a fault breaks, one target per rule it names, each naming its owner and rule: every rule, not the first, so
which targets a step breaks does not depend on the order the spec lists its rules in. -/
def Fault.atoms : Fault → List FaultTarget
  | .invariant bs => bs.map fun b => .invariant b.machine (some b.rule)
  | .ensures c rs => rs.map fun r => .ensures c (some r)
  | .cascadeLimit => [.cascade]
  | .invalidEffect c _ => [.effect c]

/-- Whether a step that faults with `f` breaks the target: the fault names a rule of the target's owner, the target's
rule where it names one. -/
def FaultTarget.covers (g : FaultTarget) (f : Fault) : Bool := f.atoms.any g.meets

/-- Two targets that meet one rule a fault names meet each other: that rule's target names its rule. -/
theorem FaultTarget.meets_of_atom {g g' a : FaultTarget} {f : Fault} (ha : a ∈ f.atoms) (h : g.meets a = true)
    (h' : g'.meets a = true) : g'.meets g = true := by
  have hat : (∃ m r, a = .invariant m (some r)) ∨ (∃ c r, a = .ensures c (some r)) ∨ a = .cascade ∨
      ∃ c, a = .effect c := by
    cases f <;> simp only [Fault.atoms, List.mem_map, List.mem_singleton] at ha
    · obtain ⟨b, -, rfl⟩ := ha; exact .inl ⟨_, _, rfl⟩
    · obtain ⟨r, -, rfl⟩ := ha; exact .inr (.inl ⟨_, _, rfl⟩)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ⟨_, ha⟩))
  rcases hat with ⟨m, r, rfl⟩ | ⟨c, r, rfl⟩ | rfl | ⟨c, rfl⟩ <;>
    cases g <;> cases g' <;> revert h h' <;> simp only [FaultTarget.meets] <;> grind

end Tazuna.Ir
