import Tazuna.Cli.Kind
import Tazuna.Semantics.Run

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir

inductive CheckedBy where
  | verify
  | semantics
  /-- Nothing tazuna runs: the recorder keeps it by how it records. -/
  | recorder

ctor_names CheckedBy

ctor_tags Step.Assumption

inductive Assumed where
  | run (a : Step.Assumption)
  | timerLate (machine : String) (ms : Int)
  | timerUnbounded (machine : String)
  | invariantTaken (machine : Option String) (rule : String)
  | inputsOneAtATime
  | timeOnClockLines
  | stateDurable

def Assumed.checkedBy : Assumed → CheckedBy
  | .run .idsShownBeforeUse | .timerLate .. | .timerUnbounded _ => .verify
  | .run .stepsTaken | .run .stepsBeforeLastTaken | .run .lastStepTaken | .invariantTaken .. => .semantics
  | .inputsOneAtATime | .timeOnClockLines | .stateDurable => .recorder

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

def Assumed.json (a : Assumed) : Json :=
  let about : List (LineField × Json) := match a with
    | .run _ | .inputsOneAtATime | .timeOnClockLines | .stateDurable => []
    | .timerLate m ms => [(.machine, .str m), (.lateBy, Lean.toJson ms)]
    | .timerUnbounded m => [(.machine, .str m)]
    | .invariantTaken m r => (m.map ((.machine, Json.str ·))).toList ++ [(.rule, .str r)]
  LineField.object ([(.tag, .str a.tagName)] ++ about ++ [(.checkedBy, .str a.checkedBy.ctorName)])

/-- What the assumption asks of a run from `s` on `xs`, as a verdict's theorem takes it. A run assumption asks its own;
a timer's firing and a taken invariant ask nothing of a valid run beyond its validity, as the semantics keeps them: a
clock line past a timer's bound is no valid input, and a step that breaks a rule halts and leaves the state as it
was. -/
def Assumed.Holds {v : ServiceV} : Assumed → State v → List (Input v) → Prop
  | .run a => a.Holds
  | .timerLate .. | .timerUnbounded _ | .invariantTaken .. => fun _ _ => True
  | .inputsOneAtATime | .timeOnClockLines | .stateDurable => fun _ _ => True

/-- What a verify line on the implementation's trace assumes: the recorder's duties (docs/traces.md), which make the trace
the implementation's run. No theorem takes them, as Lean has no model of the implementation; `replayAt_iff` speaks of
the trace alone. -/
def verifyAssumes : List Assumed := [.inputsOneAtATime, .timeOnClockLines, .stateDurable]

def assumesField (as : List Assumed) : LineField × Json :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  let le (a b : Assumed) : Bool := compare a.key b.key != .gt
  (.assumes, Json.arr (((as.mergeSort le).map Assumed.json).eraseDups).toArray)

def _root_.Tazuna.Ir.ServiceV.timerAssumptions (v : ServiceV) : List Assumed :=
  v.machines.filterMap fun m => m.timers.map fun t => match t.firing with
    | .lateByAtMost b => .timerLate m.name b
    | .noBound => .timerUnbounded m.name

end Tazuna.Cli
