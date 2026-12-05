import Tazuna.Cli.Kind

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir

inductive CheckedBy where
  | verify
  | semantics

ctor_names CheckedBy

ctor_names Step.Assumption

inductive Assumed where
  | run (a : Step.Assumption)
  | timerLate (machine : String) (ms : Int)
  | timerUnbounded (machine : String)
  | invariantTaken (machine : Option String) (rule : String)

def Assumed.checkedBy : Assumed → CheckedBy
  | .run .idsShownBeforeUse | .timerLate .. | .timerUnbounded _ => .verify
  | .run .stepsTaken | .run .stepsBeforeLastTaken | .invariantTaken .. => .semantics

ctor_names Assumed

def Assumed.kind : Assumed → String
  | .run a => a.ctorName
  | a => a.ctorName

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

def assumesField (as : List Assumed) : LineField × Json :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  let le (a b : Assumed) : Bool := compare a.key b.key != .gt
  (.assumes, Json.arr (((as.mergeSort le).map Assumed.json).eraseDups).toArray)

def _root_.Tazuna.Ir.ServiceV.timerAssumptions (v : ServiceV) : List Assumed :=
  v.machines.filterMap fun m => m.timers.map fun t => match t.firing with
    | .lateByAtMost b => .timerLate m.name b
    | .noBound => .timerUnbounded m.name

end Tazuna.Cli
