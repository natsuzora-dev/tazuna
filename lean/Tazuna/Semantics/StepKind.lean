import Tazuna.Semantics.InputKind

namespace Tazuna.Ir

variable {T : Program}

inductive StepKind (v : ServiceV T) where
  | command (i : Fin v.commands.length)
  | query (i : Fin v.queries.length)
  | response (k : Fin (shapes v).length)
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length) (timed : (v.machines.get j).timers.isSome = true)
deriving DecidableEq

/-- Every response is one pick, as an input alone does not say which request it answers. -/
inductive PickKind (v : ServiceV T) where
  | command (i : Fin v.commands.length)
  | query (i : Fin v.queries.length)
  | response
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length)

section
variable {v : ServiceV T}

def StepKind.pick : StepKind v → PickKind v
  | .command i => .command i
  | .query i => .query i
  | .response _ => .response
  | .event i => .event i
  | .clock => .clock
  | .timer j _ => .timer j

def Input.pick : Input v → PickKind v
  | .command i _ _ => .command i
  | .query i _ _ => .query i
  | .response .. => .response
  | .event i _ => .event i
  | .clock _ => .clock
  | .timer t => .timer t.machine

def StepKind.writes : StepKind v → Bool
  | .query _ => false
  | .command _ | .response _ | .event _ | .clock | .timer .. => true

end

end Tazuna.Ir
