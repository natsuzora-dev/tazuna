import Tazuna.Cli.Kind
import Tazuna.Semantics.Run

namespace Tazuna.Cli

open Tazuna.Ir

inductive CheckedBy where
  | verify
  | semantics
  /-- Nothing tazuna runs: the recorder keeps it by how it records. -/
  | recorder
  /-- Nothing: the line speaks only of the runs it lets through. -/
  | unchecked

ctor_names CheckedBy

ctor_tags Step.Assumption

/-- Why prove did not show that no step goes past the model's bounds. -/
inductive BoundsGap where
  /-- A step goes past them: an input type holds more items than they allow, or the solver found such a step. -/
  | pastBounds
  /-- The solver gave no answer, within its resource limit, to whether a step goes past them. -/
  | noAnswer
deriving DecidableEq

ctor_names BoundsGap

inductive Assumed where
  | run (a : Step.Assumption)
  | timerLate (machine : String) (ms : Int)
  | timerUnbounded (machine : String)
  | invariantTaken (machine : Option String) (rule : String)
  | inputsOneAtATime
  | timeOnClockLines
  | stateDurable
  /-- No step of the run goes past the model's bounds, which prove did not show, for the reason `why`. -/
  | stepsWithinBounds (why : BoundsGap)
deriving DecidableEq

def Assumed.checkedBy : Assumed → CheckedBy
  | .run .idsShownBeforeUse | .timerLate .. | .timerUnbounded _ => .verify
  | .run .stepsTaken | .run .stepsBeforeLastTaken | .run .lastStepTaken | .invariantTaken .. => .semantics
  | .inputsOneAtATime | .timeOnClockLines | .stateDurable => .recorder
  | .stepsWithinBounds _ => .unchecked

ctor_tags Assumed

/-- The assumption's tag: a run assumption's own constructor, else the `Assumed` one. -/
def Assumed.tagName : Assumed → String
  | .run a => a.tag.name
  | a => a.tag.name

def Assumed.key : Assumed → Nat × Nat × String × String
  | .run a => (0, a.ctorIdx, "", "")
  | .timerLate m _ | .timerUnbounded m => (1, 0, m, "")
  | .invariantTaken none r => (2, 0, "", r)
  | .invariantTaken (some m) r => (2, 0, m, r)
  | a@.inputsOneAtATime | a@.timeOnClockLines | a@.stateDurable => (3, a.ctorIdx, "", "")
  | .stepsWithinBounds _ => (4, 0, "", "")

/-- What the assumption asks of a run from `s` on `xs`, as a verdict's theorem takes it. A run assumption asks its own;
a timer's firing and a taken invariant ask nothing of a valid run beyond its validity, as the semantics keeps them: a
clock line past a timer's bound is no valid input, and a step that breaks a rule halts and leaves the state as it
was. Staying within the bounds asks nothing here either: a verdict within the bounds takes each step's fit as a
hypothesis of its own (`Answered.within_fault`). -/
def Assumed.Holds {v : ServiceV} [Runnable v] : Assumed → State v → List (Input v) → Prop
  | .run a => a.Holds
  | .timerLate .. | .timerUnbounded _ | .invariantTaken .. => fun _ _ => True
  | .inputsOneAtATime | .timeOnClockLines | .stateDurable | .stepsWithinBounds _ => fun _ _ => True

/-- What a verify line on the implementation's trace assumes: the recorder's duties (docs/traces.md), which make the trace
the implementation's run. No theorem takes them, as Lean has no model of the implementation; `replayAt_iff` speaks of
the trace alone. -/
def verifyAssumes : List Assumed := [.inputsOneAtATime, .timeOnClockLines, .stateDurable]

def _root_.Tazuna.Ir.ServiceV.timerAssumptions (v : ServiceV) : List Assumed :=
  v.machines.filterMap fun m => m.timers.map fun t => match t.lateness with
    | .lateByAtMost b _ => .timerLate m.name b
    | .unbounded => .timerUnbounded m.name

end Tazuna.Cli
