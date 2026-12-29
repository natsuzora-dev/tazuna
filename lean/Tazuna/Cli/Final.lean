import Tazuna.Cli.Explore

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- How far the command settles a target's question, whether a run breaks the property or reaches the output kind. -/
inductive Settled where
  | proof
  | run
  /-- Neither; `unanswered` where prove says why it settled nothing. -/
  | neither (unanswered : Bool)

/-- The kind of a target's line, by whether the target is a property and how far the command settled it (5a of the
spec): a proof is `holds` or `unreachable`, a run `violated` or `reached`, and neither `undecided` for a property or
where a question has no answer, else `notFound`. -/
def TargetKind.of (property : Bool) : Settled → TargetKind
  | .proof => if property then .holds else .unreachable
  | .run => if property then .violated else .reached
  | .neither unanswered => if property || unanswered then .undecided else .notFound

def ProveVerdict.settled {t : Target} : ProveVerdict T t → Settled
  | .proved .. | .withinBounds .. | .unreachable .. | .unreachableWithinBounds .. => .proof
  | .unproved .. | .undecided .. => .neither true
  | .notUnreachable .. => .neither false

def ProveVerdict.isProof {t : Target} (p : ProveVerdict T t) : Bool :=
  match p.settled with
  | .proof => true
  | .run | .neither _ => false

theorem ProveVerdict.settled_ne_run {t : Target} {p : ProveVerdict T t} : p.settled ≠ .run := by
  cases p <;> simp [settled]

theorem ProveVerdict.settled_proof {t : Target} {p : ProveVerdict T t} : p.settled = .proof ↔ p.isProof = true := by
  cases p <;> simp [settled, isProof]

theorem ProveVerdict.settled_neither {t : Target} {p : ProveVerdict T t} :
    (∃ unanswered, p.settled = .neither unanswered) ↔ p.isProof = false := by
  cases p <;> simp [settled, isProof]

namespace Explored
variable {v : ServiceV T} [Runnable v] {chk : Ir.Checked v} {t : Aimed v} {p : ProveEnd T t.target}

def run? : Explored chk t p → Option (Found chk t)
  | .found _ run => some run
  | .byProve _ | .missed .. => none

def settled : Explored chk t p → Settled
  | .found .. => .run
  | .byProve _ | .missed .. => p.verdict.settled

theorem settled_run {e : Explored chk t p} : e.settled = .run ↔ e.run?.isSome = true := by
  cases e <;> simp [settled, run?, ProveVerdict.settled_ne_run]

theorem settled_proof {e : Explored chk t p} : e.settled = .proof ↔ p.verdict.isProof = true ∧ e.run? = none := by
  cases e <;> simp [settled, run?, ProveVerdict.settled_proof]

theorem settled_neither {e : Explored chk t p} :
    (∃ unanswered, e.settled = .neither unanswered) ↔ p.verdict.isProof = false ∧ e.run? = none := by
  cases e with
  | found => simp [settled, run?]
  | byProve | missed => exact ProveVerdict.settled_neither.trans (by simp [run?])

end Explored

def tracePath (file : String) : String := linePath (Dir.WriteTarget.generated.root / file)

/-- The line of the target that prove left with the end `p` and no run shows, after so many turns where explore looked:
its type says the line is of the kind `TargetKind.of` gives, the spec's table of verdicts. -/
def ProveEnd.line {rt : Ty} {v : ServiceV T} (t : Aimed v) (model : String) (b : BoundsV T Nat rt) (turns : Option Nat)
    (p : ProveEnd T t.target) : LineOf (.target (TargetKind.of t.target.breakable p.verdict.settled)) :=
  let proof (as : List Assumed) : LineOf (.target (TargetKind.of t.target.breakable .proof)) :=
    match t.target.breakable with
    | true => LineOf.holds t model b as
    | false => LineOf.unreachable t model b as
  let undecided (os : List LineOf.Open) : LineOf (.target (TargetKind.of t.target.breakable (.neither true))) :=
    match t.target.breakable with
    | true | false => LineOf.undecided t model b os turns
  match p with
  | ⟨.proved .., as⟩ | ⟨.unreachable .., as⟩ => proof as
  | ⟨.withinBounds _ _ _ gap, as⟩ | ⟨.unreachableWithinBounds _ _ _ gap, as⟩ => proof (as ++ [.stepsWithinBounds gap])
  | ⟨.unproved _ os, _⟩ | ⟨.undecided os, _⟩ => undecided os.1
  | ⟨.notUnreachable h, _⟩ => match t, h with
    | ⟨.behavior g, o⟩, _ => LineOf.notFound ⟨.behavior g, o⟩ model b turns

/-- The line of a target after explore, of the kind `TargetKind.of` gives. -/
def Explored.line {rt : Ty} {v : ServiceV T} [Runnable v] {chk : Ir.Checked v} {t : Aimed v} {p : ProveEnd T t.target}
    (model : String) (b : BoundsV T Nat rt) :
    (e : Explored chk t p) → LineOf (.target (TargetKind.of t.target.breakable e.settled))
  | .byProve _ => p.line t model b none
  | .missed _ turns => p.line t model b (some turns)
  | .found _ run => LineOf.found t (tracePath (t.target.file v.name)) run.run.length run.fault

def startSession (solver : Task (Except IO.Error Solver)) (name : String) (opts : Options) (c : CheckedRoot) : CliM (Option Session) := do
  let some cm ← c.model name | return none
  return some { checked := c, cm, opts, solver := ← IO.ofExcept (← IO.wait solver) }

def prove (solver : Task (Except IO.Error Solver)) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts c | return
  let some proved ← proveStage r | return
  for sr in proved do
    for t in sr.targets do
      if let some p := t.end? then
        emit (p.line t.toAimed r.name sr.sv.b none)

/-- Writes the runs and prints the line of each target. Without `--only`, the runs take the place of all that an earlier
explore wrote, at once; with it, each target it keeps gets its run or loses its file, and every other file stays. An
earlier explore's runs are examples this one reads, so they go only once it has looked. -/
def printExplored (r : Session) (services : List (ExploredService r.spec.checked)) : CliM Unit := do
  let runs := services.flatMap fun es => es.targets.map fun t =>
    (Dir.generatedAt (t.target.file es.sv.v.name), t.explored.run?.map (·.trace.text))
  -- Every target's file, so a name too long for one is refused from the start and not once an edit gives its target a run.
  for (p, _) in runs do p.fitsWhole
  if r.opts.only.isNone then
    Dir.WriteTarget.generated.replace (runs.filterMap fun (p, text?) => text?.map (p.names, ·))
  else
    for (p, text?) in runs do
      match text? with
      | some text => p.write text
      | none => p.remove
  for es in services do
    for t in es.targets do
      emit (t.explored.line r.name es.sv.b)

def explore (solver : Task (Except IO.Error Solver)) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts c | return
  let some proved ← proveStage r | return
  let some services ← exploreStage r proved | return
  printExplored r services

end Tazuna.Cli
