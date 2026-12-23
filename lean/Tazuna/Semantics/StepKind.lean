import Tazuna.Semantics.InputKind

/-! The kinds of step a run can take, each by what the service runs for it. -/

namespace Tazuna.Ir

variable {T : Program}

/-- A kind of step a run of `v` takes: a response's by the shape of the request it answers. -/
inductive StepKind (v : ServiceV T) where
  | command (i : Fin v.commands.length)
  | query (i : Fin v.queries.length)
  | response (k : Fin (shapes v).length)
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length) (timed : (v.machines.get j).timers.isSome = true)

/-- A step kind as search picks it: every response is one pick, as an input alone does not say which request it answers. -/
inductive PickKind (v : ServiceV T) where
  | command (i : Fin v.commands.length)
  | query (i : Fin v.queries.length)
  | response
  | event (i : Fin v.subscriptions.length)
  | clock
  | timer (j : Fin v.machines.length)
deriving DecidableEq, Hashable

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

/-- Whether a step of the kind can change the state. -/
def StepKind.writes : StepKind v → Bool
  | .query _ => false
  | .command _ | .response _ | .event _ | .clock | .timer .. => true

def PickKind.all (v : ServiceV T) : List (PickKind v) :=
  (List.finRange _).map .command ++ (List.finRange _).map .query ++ [.response] ++ (List.finRange _).map .event ++
    .clock :: (List.finRange _).map .timer

theorem PickKind.mem_all (k : PickKind v) : k ∈ PickKind.all v := by
  cases k <;> simp [PickKind.all]

/-- The number a selector names the kind by: its place among them all. -/
def PickKind.place (k : PickKind v) : Nat := (PickKind.all v).idxOf k

theorem PickKind.place_lt (k : PickKind v) : k.place < (PickKind.all v).length :=
  List.idxOf_lt_length_of_mem k.mem_all

theorem PickKind.getElem?_place (k : PickKind v) : (PickKind.all v)[k.place]? = some k := by
  rw [List.getElem?_eq_getElem k.place_lt]
  exact congrArg some (List.getElem_idxOf k.place_lt)

theorem PickKind.place_inj {a b : PickKind v} (h : a.place = b.place) : a = b :=
  Option.some.inj (a.getElem?_place.symm.trans (h ▸ b.getElem?_place))

end

end Tazuna.Ir
