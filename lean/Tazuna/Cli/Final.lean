import Tazuna.Cli.Search

namespace Tazuna.Cli

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- What the stages answered of a target's question, whether a run breaks the property or reaches the output kind:
a proof there is none, with the assumptions it rests on; a run, as a later stage found it; or neither, with why the
stages settled nothing and where they looked. -/
inductive TargetEnd (t : Target) where
  | proof (assumes : List Assumed)
  | run (by_ : LineOf.Finder) (trace : String) (steps : Nat) (fault : t.MetFault)
  | neither (opens : List (LineOf.Open)) (looked : List LineOf.Looked)

/-- How far a target's end settles it. -/
inductive Settled where
  | proof
  | run
  /-- Neither; `unanswered` where a question the stages asked has no answer. -/
  | neither (unanswered : Bool)

def TargetEnd.settled {t : Target} : TargetEnd t → Settled
  | .proof _ => .proof
  | .run .. => .run
  | .neither os _ => .neither !os.isEmpty

/-- The kind of a target's line, by whether the target is a property and how far the stages settled it (5a of the
spec): a proof is `holds` or `unreachable`, a run `violated` or `reached`, and neither `undecided` for a property or
where a question has no answer, else `notFound`. -/
def TargetKind.of (property : Bool) : Settled → TargetKind
  | .proof => if property then .holds else .unreachable
  | .run => if property then .violated else .reached
  | .neither unanswered => if property || unanswered then .undecided else .notFound

def firstRun {t : Target} : List (Later t) → Option (TargetEnd t)
  | [] => none
  | .met b tr st f :: _ => some (.run b tr st f)
  | _ :: ls => firstRun ls

/-- What explore's and search's ends and prove's verdict come to: a run a later stage found, else prove's proof,
else neither. -/
def TargetEnd.of {t : Target} (later : List (Later t)) : Option (ProveEnd T t) → TargetEnd t
  | p =>
    let opened := later.filterMap (·.opened?)
    let looked := later.filterMap (·.looked?)
    match firstRun later with
    | some r => r
    | none => match p with
      | some ⟨.proved .., as⟩ | some ⟨.unreachable .., as⟩ => .proof as
      | some ⟨.withinBounds _ _ _ gap, as⟩ | some ⟨.unreachableWithinBounds _ _ _ gap, as⟩ =>
        .proof (as ++ [.stepsWithinBounds gap])
      | some ⟨.unproved _ os, _⟩ | some ⟨.undecided os, _⟩ => .neither (os.1 ++ opened) looked
      | some ⟨.notUnreachable _, _⟩ | none => .neither opened looked

def Flow.result {t : Target} (f : Flow T t) : TargetEnd t := TargetEnd.of f.later f.prove?

theorem firstRun_met {t : Target} (ls : List (Later t)) (h : ∃ b tr st fl, Later.met b tr st fl ∈ ls) :
    ∃ b tr st fl, firstRun ls = some (.run b tr st fl) := by
  induction ls with
  | nil => obtain ⟨_, _, _, _, h⟩ := h; cases h
  | cons l ls ih =>
    cases l with
    | met b tr st fl => exact ⟨b, tr, st, fl, rfl⟩
    | looked _ =>
      obtain ⟨b, tr, st, fl, h⟩ := h
      simp only [firstRun]; exact ih ⟨b, tr, st, fl, by simpa using h⟩
    | opened _ =>
      obtain ⟨b, tr, st, fl, h⟩ := h
      simp only [firstRun]; exact ih ⟨b, tr, st, fl, by simpa using h⟩

theorem firstRun_none {t : Target} (ls : List (Later t)) (h : ∀ b tr st fl, Later.met b tr st fl ∉ ls) :
    firstRun ls = none := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    cases l with
    | met b tr st fl => exact absurd (by simp) (h b tr st fl)
    | looked _ => simp only [firstRun]; exact ih fun b tr st fl hm => h b tr st fl (by simp [hm])
    | opened _ => simp only [firstRun]; exact ih fun b tr st fl hm => h b tr st fl (by simp [hm])

theorem Flow.result_met {t : Target} {f : Flow T t} (h : ∃ b tr st fl, Later.met b tr st fl ∈ f.later) :
    f.result.settled = .run := by
  obtain ⟨b, tr, st, fl, hr⟩ := firstRun_met _ h
  unfold Flow.result TargetEnd.of
  rw [hr]
  rfl

theorem Flow.result_proof {t : Target} {f : Flow T t} {p : ProveEnd T t} (hp : f.prove? = some p)
    (hv : p.verdict.open = false ∨ p.verdict matches .withinBounds .. ∨ p.verdict matches .unreachableWithinBounds ..)
    (h : ∀ b tr st fl, Later.met b tr st fl ∉ f.later) : f.result.settled = .proof := by
  unfold Flow.result TargetEnd.of
  rw [firstRun_none _ h, hp]
  obtain ⟨v, a⟩ := p
  cases v <;> first | rfl | (simp [ProveVerdict.open] at hv)

/-- The line of a target with the end `r`: its type says the line is of the kind `TargetKind.of` gives, the
spec's table of verdicts. -/
def TargetEnd.line {rt : Ty} (a : LineOf.Aim) (model : String) (b : BoundsV T Nat rt) (limit : Int) :
    (r : TargetEnd a.target) → LineOf (.target (TargetKind.of a.target.breakable r.settled))
  | .proof as =>
    match a.target.breakable with
    | true => LineOf.holds a model b as
    | false => LineOf.unreachable a model b as
  | .run by_ trace steps fault => LineOf.found a by_ trace steps fault
  | .neither os ls =>
    show LineOf (.target (TargetKind.of a.target.breakable (.neither !os.isEmpty))) from
    match a.target.breakable, os.isEmpty with
    | false, true => LineOf.notFound a model b ls
    | true, _ | false, false => LineOf.undecided a model b limit os ls

/-- A target's one line, if `--only` keeps it. -/
def targetLine {c : CheckedSpec T W} (rm : SessionModel T) (sv : CheckedService c) (t : JudgedTarget sv.v) :
    Option AnyLine :=
  match t.flow with
  | .omitted => none
  | f =>
    let key := targetId sv.v t.target
    some ⟨_, TargetEnd.line (t.aim key) rm.name sv.b rm.model.resourceLimit ((t.aim_target key).symm ▸ f.result)⟩

def printBudgets (name : String) (m : ModelV T Nat) (scripts : Nat) (explored : Option ExploreSpent) :
    CliM Unit := do
  for measure in Measure.all do
    let some b := m.budgets.find? (·.measure == measure) | continue
    let spent : Option Nat := match measure with
      | .questions => some scripts
      | .states => explored.map (·.states)
      | .stepsRun => explored.map (·.stepsRun)
    let some v := spent | continue
    if (v : Int) ≤ b.limit then emit (LineOf.budgetWithin name measure v b.limit)
    else emit (LineOf.budgetOver name measure v b.limit)

def startSession (solver : Task (Except IO.Error Solver)) (name : String) (opts : Options) (stages : Route) (c : CheckedRoot) : CliM (Option Session) := do
  let some cm ← c.model name | return none
  let solver ← IO.ofExcept (← IO.wait solver)
  return some {
    checked := c, cm, opts, stages
    solver := { solver with resourceLimit := ⟨cm.model.resourceLimit, cm.resourceLimitPos⟩ } }

/-- Removes the files of an earlier run that this one judges the targets of: all of them without `--only`. They are its
examples, so they go only once every stage has ended. -/
def clearTraces (r : Session) (services : List (ServiceTargets r.spec.checked)) : IO Unit := do
  if r.opts.only.isNone then Dir.generated.clear
  for sr in services do
    for t in sr.targets do
      unless t.flow matches .omitted do unwriteTrace (t.target.file sr.sv.v.name)

def endSession (r : Session) (spent : Option ExploreSpent) (services : List (ServiceTargets r.spec.checked)) : CliM Unit := do
  unless r.stages matches .prove do clearTraces r services
  printBudgets r.name r.cm.model (← r.solver.scripts.get) spent
  for sr in services do
    for t in sr.targets do
      let some ⟨_, l⟩ := targetLine r.rm sr.sv t | continue
      if let some (file, tr) := t.testInput then writeTrace file tr
      emit l

/-- Runs the stages up to the command's own, then the budgets and each target's line. -/
def staged (solver : Task (Except IO.Error Solver)) (route : Route) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startSession solver model opts route c | return
  let some p ← proveStage r | return
  match route with
  | .prove => endSession r none p.services
  | .explore =>
    let some e ← exploreStage r p | return
    endSession r (some e.spent) e.services
  | .search =>
    let some e ← exploreStage r p | return
    let some ss ← searchStage r e | return
    endSession r (some e.spent) ss

end Tazuna.Cli
