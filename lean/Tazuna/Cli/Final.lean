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

def ProveVerdict.isProof {t : Target} : ProveVerdict T t → Bool
  | .proved .. | .withinBounds .. | .unreachable .. | .unreachableWithinBounds .. => true
  | .unproved .. | .undecided .. | .notUnreachable .. => false

def ProveVerdict.settled {t : Target} : ProveVerdict T t → Settled
  | .proved .. | .withinBounds .. | .unreachable .. | .unreachableWithinBounds .. => .proof
  | .unproved .. | .undecided .. => .neither true
  | .notUnreachable .. => .neither false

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
def ProveEnd.line {rt : Ty} {t : Target} (a : LineOf.Aim) (model : String) (b : BoundsV T Nat rt) (limit : Int)
    (turns : Option Nat) (p : ProveEnd T t) : LineOf (.target (TargetKind.of t.breakable p.verdict.settled)) :=
  let proof (as : List Assumed) : LineOf (.target (TargetKind.of t.breakable .proof)) :=
    match t.breakable with
    | true => LineOf.holds a model b as
    | false => LineOf.unreachable a model b as
  let undecided (os : List LineOf.Open) : LineOf (.target (TargetKind.of t.breakable (.neither true))) :=
    match t.breakable with
    | true | false => LineOf.undecided a model b limit os turns
  match p with
  | ⟨.proved .., as⟩ | ⟨.unreachable .., as⟩ => proof as
  | ⟨.withinBounds _ _ _ gap, as⟩ | ⟨.unreachableWithinBounds _ _ _ gap, as⟩ => proof (as ++ [.stepsWithinBounds gap])
  | ⟨.unproved _ os, _⟩ | ⟨.undecided os, _⟩ => undecided os.1
  | ⟨.notUnreachable h, _⟩ => match t, h with
    | .behavior _, _ => LineOf.notFound a model b turns

/-- The line of a target after explore, of the kind `TargetKind.of` gives. -/
def Explored.line {rt : Ty} {v : ServiceV T} [Runnable v] {chk : Ir.Checked v} {t : Aimed v} {p : ProveEnd T t.target}
    (id model : String) (b : BoundsV T Nat rt) (limit : Int) :
    (e : Explored chk t p) → LineOf (.target (TargetKind.of t.target.breakable e.settled))
  | .byProve _ => p.line (t.aim id) model b limit none
  | .missed _ turns => p.line (t.aim id) model b limit (some turns)
  | .found _ run =>
    have h := t.aim_target id
    h ▸ LineOf.found (t.aim id) (tracePath (t.target.file v.name)) run.run.length (h ▸ run.fault)

def startSession (solver : Task (Except IO.Error Solver)) (name : String) (opts : Options) (c : CheckedRoot) : CliM (Option Session) := do
  let some cm ← c.model name | return none
  let solver ← IO.ofExcept (← IO.wait solver)
  return some {
    checked := c, cm, opts
    solver := { solver with resourceLimit := ⟨cm.model.resourceLimit, cm.resourceLimitPos⟩ } }

def prove (solver : Task (Except IO.Error Solver)) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts c | return
  let some p ← proveStage r | return
  for sr in p.services do
    for t in sr.targets do
      if let some p := t.end? then
        emit (p.line (t.aim (targetId sr.sv.v t.target)) r.name sr.sv.b r.cm.model.resourceLimit none)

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
      emit (t.explored.line (targetId es.sv.v t.target) r.name es.sv.b r.cm.model.resourceLimit)

def explore (solver : Task (Except IO.Error Solver)) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts c | return
  let some p ← proveStage r | return
  let some services ← exploreStage r p | return
  printExplored r services

end Tazuna.Cli
