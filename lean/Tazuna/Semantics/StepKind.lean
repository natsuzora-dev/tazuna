import Tazuna.Semantics.InputKind

namespace Tazuna.Ir

variable {T : Program}

/-- The kinds of input whose step can change the state: a query's never does. -/
inductive StepKind (v : ServiceV T) where
  | command (i : Fin v.commands.length)
  | response (k : Fin (shapes v).length)
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length) (timed : (v.machines.get j).timers.isSome = true)
deriving DecidableEq

end Tazuna.Ir
