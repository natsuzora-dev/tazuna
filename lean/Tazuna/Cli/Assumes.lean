import Tazuna.Cli.Kind

/-! A line's `assumes` field: each assumption its verdict rests on, as a structured entry with who checks it. -/

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir

/-- Who checks that an assumption a verdict rests on holds: `verify`, replaying the implementation's traces, or the
spec's own semantics, which tazuna's other lines judge. -/
inductive CheckedBy where
  | verify
  | semantics

ctor_names CheckedBy

ctor_names Step.Assumption

/-- One entry of a line's `assumes`: an assumption the verdict rests on, as its kind, what it is about, and who checks
that it holds. -/
inductive Assumed where
  /-- An assumption on runs that the theorems state (`Step.Assumption`), named as its constructor. -/
  | run (a : Step.Assumption)
  /-- The machine fires each timer at most `ms` milliseconds after its deadline (`FiringV.lateByAtMost`). -/
  | timerLate (machine : String) (ms : Int)
  /-- The machine fires each timer at or after its deadline, however late (`FiringV.noBound`). -/
  | timerUnbounded (machine : String)
  /-- An invariant the line took as holding before the step, which the run did not prove. -/
  | invariantTaken (machine : Option String) (rule : String)

/-- Every assumption on runs is a fact of a run the semantics gives; timers are checked by `verify` against the clock
lines (`timerLate`, `timerNotDue`); an invariant taken is a target, judged on its own line. Ids shown before use are
checked by `verify`, which refuses a fresh id no out line showed (`unshownId`), and a step that faults or is refused
leaves its state as it was, with the fault judged on its own target's line. -/
def Assumed.checkedBy : Assumed → CheckedBy
  | .run .idsShownBeforeUse | .timerLate .. | .timerUnbounded _ => .verify
  | .run .stepsTaken | .run .stepsBeforeLastTaken | .invariantTaken .. => .semantics

ctor_names Assumed

def Assumed.kind : Assumed → String
  | .run a => a.ctorName
  | a => a.ctorName

/-- Where an entry sorts in `assumes`: runs' assumptions in the order `Step.Assumption` declares them, then timers,
then invariants, each by what it is about. -/
def Assumed.key : Assumed → Nat × Nat × String × String
  | .run a => (0, a.ctorIdx, "", "")
  | .timerLate m _ | .timerUnbounded m => (1, 0, m, "")
  | .invariantTaken none r => (2, 0, "", r)
  | .invariantTaken (some m) r => (2, 0, m, r)

def Assumed.json (a : Assumed) : Json :=
  let about : List (String × Json) := match a with
    | .run _ => []
    | .timerLate m ms => [("machine", .str m), ("ms", Lean.toJson ms)]
    | .timerUnbounded m => [("machine", .str m)]
    | .invariantTaken m r => (m.map (("machine", Json.str ·))).toList ++ [("rule", .str r)]
  .mkObj ([("kind", .str a.kind)] ++ about ++ [("checkedBy", .str a.checkedBy.ctorName)])

/-- A line's `assumes` field: each assumption once, sorted (`Assumed.key`), so the field depends on no order of
the run. -/
def assumesField (as : List Assumed) : LineField × Json :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  let le (a b : Assumed) : Bool := compare a.key b.key != .gt
  (.assumes, Json.arr (((as.mergeSort le).map Assumed.json).eraseDups).toArray)

/-- How late each machine with timers fires them, as `assumes` entries: the step refuses a clock line that breaks a
bound (`NotEnabled.timerLate`), so every verdict on runs rests on the bounds; a timer with no bound is named too, so a
line shows every timing its verdict rests on. A machine without timers fires none. -/
def _root_.Tazuna.Ir.ServiceV.timerAssumptions (v : ServiceV) : List Assumed :=
  v.machines.filterMap fun m => m.timers.map fun t => match t.firing with
    | .lateByAtMost b => .timerLate m.name b
    | .noBound => .timerUnbounded m.name

end Tazuna.Cli
