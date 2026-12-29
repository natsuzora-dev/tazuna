import Tazuna.Cli.Explore

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- What the command answers of a target's question, whether a run breaks the property or reaches the output kind: a
proof there is none, with the assumptions it rests on; a run; or neither, with why prove settled nothing and the turns
explore took, where it looked. -/
inductive TargetEnd (t : Target) where
  | proof (assumes : List Assumed)
  | run (trace : TraceFile) (steps : Nat) (fault : t.MetFault)
  | neither (opens : List LineOf.Open) (turns : Option Nat)

/-- How far a target's end settles it. -/
inductive Settled where
  | proof
  | run
  /-- Neither; `unanswered` where prove says why it settled nothing. -/
  | neither (unanswered : Bool)

def TargetEnd.settled {t : Target} : TargetEnd t → Settled
  | .proof _ => .proof
  | .run .. => .run
  | .neither os _ => .neither !os.isEmpty

/-- The kind of a target's line, by whether the target is a property and how far the command settled it (5a of the
spec): a proof is `holds` or `unreachable`, a run `violated` or `reached`, and neither `undecided` for a property or
where a question has no answer, else `notFound`. -/
def TargetKind.of (property : Bool) : Settled → TargetKind
  | .proof => if property then .holds else .unreachable
  | .run => if property then .violated else .reached
  | .neither unanswered => if property || unanswered then .undecided else .notFound

def ProveVerdict.isProof {t : Target} : ProveVerdict T t → Bool
  | .proved .. | .withinBounds .. | .unreachable .. | .unreachableWithinBounds .. => true
  | .unproved .. | .undecided .. | .notUnreachable .. => false

/-- prove's verdict as the target's end, where no run shows the target. -/
def ProveEnd.result {t : Target} (turns : Option Nat) : ProveEnd T t → TargetEnd t
  | ⟨.proved .., as⟩ | ⟨.unreachable .., as⟩ => .proof as
  | ⟨.withinBounds _ _ _ gap, as⟩ | ⟨.unreachableWithinBounds _ _ _ gap, as⟩ => .proof (as ++ [.stepsWithinBounds gap])
  | ⟨.unproved _ os, _⟩ | ⟨.undecided os, _⟩ => .neither os.1 turns
  | ⟨.notUnreachable _, _⟩ => .neither [] turns

namespace Judgment
variable {t : Target}

def result : Judgment T t → TargetEnd t
  | .proved p => p.result none
  | .explored p _ (.missed turns) => p.result (some turns)
  | .explored _ _ (.met tr steps fault) => .run tr steps fault

def proveEnd : Judgment T t → ProveEnd T t
  | .proved p | .explored p .. => p

/-- Whether explore met a run that shows the target. -/
def met : Judgment T t → Bool
  | .explored _ _ (.met ..) => true
  | .proved _ | .explored _ _ (.missed _) => false

theorem result_run {j : Judgment T t} : j.result.settled = .run ↔ j.met = true := by
  rcases j with ⟨v, _⟩ | ⟨⟨v, _⟩, _, _ | _⟩ <;> cases v <;> simp [result, ProveEnd.result, TargetEnd.settled, met]

theorem result_proof {j : Judgment T t} :
    j.result.settled = .proof ↔ j.proveEnd.verdict.isProof = true ∧ j.met = false := by
  rcases j with ⟨v, _⟩ | ⟨⟨v, _⟩, _, _ | _⟩ <;> cases v <;>
    simp [result, ProveEnd.result, TargetEnd.settled, met, proveEnd, ProveVerdict.isProof]

theorem result_neither {j : Judgment T t} :
    (∃ unanswered, j.result.settled = .neither unanswered) ↔ j.proveEnd.verdict.isProof = false ∧ j.met = false := by
  rcases j with ⟨v, _⟩ | ⟨⟨v, _⟩, _, _ | _⟩ <;> cases v <;>
    simp [result, ProveEnd.result, TargetEnd.settled, met, proveEnd, ProveVerdict.isProof, Classical.em]

end Judgment

def tracePath (file : String) : String := linePath (Dir.WriteTarget.generated.root / file)

/-- The line of a target with the end `r`: its type says the line is of the kind `TargetKind.of` gives, the
spec's table of verdicts. -/
def TargetEnd.line {rt : Ty} (a : LineOf.Aim) (model : String) (b : BoundsV T Nat rt) (limit : Int) :
    (r : TargetEnd a.target) → LineOf (.target (TargetKind.of a.target.breakable r.settled))
  | .proof as =>
    match a.target.breakable with
    | true => LineOf.holds a model b as
    | false => LineOf.unreachable a model b as
  | .run _ steps fault => LineOf.found a (tracePath (a.target.file a.service)) steps fault
  | .neither os turns =>
    show LineOf (.target (TargetKind.of a.target.breakable (.neither !os.isEmpty))) from
    match a.target.breakable, os.isEmpty with
    | false, true => LineOf.notFound a model b turns
    | true, _ | false, false => LineOf.undecided a model b limit os turns

def startSession (solver : Task (Except IO.Error Solver)) (name : String) (opts : Options) (c : CheckedRoot) : CliM (Option Session) := do
  let some cm ← c.model name | return none
  let solver ← IO.ofExcept (← IO.wait solver)
  return some {
    checked := c, cm, opts
    solver := { solver with resourceLimit := ⟨cm.model.resourceLimit, cm.resourceLimitPos⟩ } }

/-- Prints the line of each target that `--only` keeps, and writes the run it names. -/
def printTargets (r : Session) (services : List (ServiceTargets r.spec.checked)) : CliM Unit := do
  for sr in services do
    let v := sr.sv.v
    for t in sr.targets do
      let some j := t.judgment? | continue
      if let .run tr .. := j.result then (Dir.generatedAt (t.target.file v.name)).write tr.text
      let key := targetId v t.target
      emit (TargetEnd.line (t.aim key) r.name sr.sv.b r.cm.model.resourceLimit ((t.aim_target key).symm ▸ j.result))

def prove (solver : Task (Except IO.Error Solver)) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts c | return
  let some p ← proveStage r | return
  printTargets r p.services

/-- Removes the runs an earlier explore wrote for the targets this one judges: all of them without `--only`. -/
def clearRuns (r : Session) (services : List (ServiceTargets r.spec.checked)) : IO Unit := do
  if r.opts.only.isNone then Dir.generated.clear
  for sr in services do
    for t in sr.targets do
      if t.judgment?.isSome then (Dir.generatedAt (t.target.file sr.sv.v.name)).remove

/-- The runs of an earlier explore are its examples, so they go only once it has looked. -/
def explore (solver : Task (Except IO.Error Solver)) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts c | return
  let some p ← proveStage r | return
  let some services ← exploreStage r p | return
  clearRuns r services
  printTargets r services

end Tazuna.Cli
