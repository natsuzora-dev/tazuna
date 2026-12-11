import Tazuna.Cli.Search

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- What the stages answered of a target's question, whether a run breaks the property or reaches the output kind:
a proof there is none, with the assumptions it rests on; a run, as a later stage found it; or neither, with why the
stages settled nothing and where they looked. -/
inductive Result (t : Target) where
  | proof (assumes : List Assumed)
  | run (by_ : LineOf.Finder) (trace : String) (steps : Nat) (fault : t.MetFault)
  | neither (opens : List LineOf.Open) (looked : List LineOf.Looked)

/-- How far a result settles the target. -/
inductive Settled where
  | proof
  | run
  /-- Neither; `unanswered` where a question the stages asked has no answer. -/
  | neither (unanswered : Bool)

def Result.settled {t : Target} : Result t → Settled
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

/-- The first run a later stage found. -/
def firstRun {t : Target} : List (Later t) → Option (Result t)
  | [] => none
  | .met b tr st f :: _ => some (.run b tr st f)
  | _ :: ls => firstRun ls

/-- What explore's and search's results and prove's verdict come to: a run a later stage found, else prove's proof,
else neither. -/
def Result.of {t : Target} (later : List (Later t)) : Option (ProveEnd t) → Result t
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

/-- What the stages gave a target come to. -/
def Flow.result {t : Target} (f : Flow t) : Result t := Result.of f.later f.prove?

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

/-- A run a later stage found of the target is never hidden: the target's line holds a run. -/
theorem Flow.result_met {t : Target} {f : Flow t} (h : ∃ b tr st fl, Later.met b tr st fl ∈ f.later) :
    f.result.settled = .run := by
  obtain ⟨b, tr, st, fl, hr⟩ := firstRun_met _ h
  unfold Flow.result Result.of
  rw [hr]
  rfl

/-- prove's verdict at any depth or within the bounds stays the target's where no later stage found a run: the
line holds a proof. -/
theorem Flow.result_proof {t : Target} {f : Flow t} {p : ProveEnd t} (hp : f.prove? = some p)
    (hv : p.verdict.open = false ∨ p.verdict matches .withinBounds .. ∨ p.verdict matches .unreachableWithinBounds ..)
    (h : ∀ b tr st fl, Later.met b tr st fl ∉ f.later) : f.result.settled = .proof := by
  unfold Flow.result Result.of
  rw [firstRun_none _ h, hp]
  obtain ⟨v, a⟩ := p
  cases v <;> first | rfl | (simp [ProveVerdict.open] at hv)

/-- The line of a target with the result `r`, of the kind `TargetKind.of` gives (`Result.line_kind`). -/
def Result.line {t : Target} {rt : Ty} (a : LineOf.Aim) (ha : a.target = t) (model : String) (b : BoundsV rt)
    (limit : Int) : Result t → AnyLine
  | .proof as => if t.breakable then ⟨_, LineOf.holds a model b as⟩ else ⟨_, LineOf.unreachable a model b as⟩
  | .run by_ trace steps fault => ⟨_, (LineOf.found a by_ trace steps (ha ▸ fault)).2⟩
  | .neither os ls =>
    if t.breakable || !os.isEmpty then ⟨_, LineOf.undecided a model b limit os ls⟩
    else ⟨_, LineOf.notFound a model b ls⟩

theorem found_kind (a : LineOf.Aim) (by_ : LineOf.Finder) (trace : String) (steps : Nat) (fault : a.target.MetFault) :
    (LineOf.found a by_ trace steps fault).1 = if a.target.breakable then .violated else .reached := by
  obtain ⟨service, t, within, only⟩ := a
  cases t <;> rfl

/-- A target's line is of the kind its result and whether it is a property give, as the spec's table of verdicts
says. -/
theorem Result.line_kind {t : Target} {rt : Ty} (a : LineOf.Aim) (ha : a.target = t) (model : String) (b : BoundsV rt)
    (limit : Int) (r : Result t) : (r.line a ha model b limit).1 = .target (TargetKind.of t.breakable r.settled) := by
  cases r with
  | proof as =>
    simp only [Result.line, Result.settled, TargetKind.of]
    by_cases hc : t.breakable = true <;> simp [hc]
  | run by_ trace steps fault =>
    subst ha
    simp only [Result.line, Result.settled, TargetKind.of, found_kind]
  | neither os ls =>
    simp only [Result.line, Result.settled, TargetKind.of]
    by_cases hc : (t.breakable || !os.isEmpty) = true <;> simp only [hc] <;> rfl

/-- Each target's one line, of every target `--only` keeps. -/
def targetLines {c : CheckedSpec} (rm : RunModel) (services : List (ServiceRun c)) : List AnyLine :=
  services.flatMap fun ⟨sv, runs⟩ => runs.filterMap fun t =>
    match t.flow with
    | .omitted => none
    | f => some (f.result.line (t.aim (targetKey sv.v.name t.target)) (Aimed.aim_target ..) rm.name sv.b
      rm.model.resourceLimit)

def printBudgets (name : String) (m : ModelV) (tally : IO.Ref Tally) (explored : Option ExploreSpent) :
    CliM Unit := do
  let t ← tally.get
  for measure in Measure.all do
    let some b := m.budgets.find? (·.measure == measure) | continue
    let spent : Option Nat := match measure with
      | .questions => some t.scripts
      | .states => explored.map (·.states)
      | .transitions => explored.map (·.transitions)
    let some v := spent | continue
    if (v : Int) ≤ b.atMost then emit (LineOf.budgetWithin name measure v b.atMost)
    else emit (LineOf.budgetOver name measure v b.atMost)

def startRun (root name : String) (opts : Options) (stages : Route) (c : CheckedRoot) : CliM (Option Run) := do
  let tally ← IO.mkRef ({} : Tally)
  let some cm ← c.model root name | return none
  let solver ← Solver.find tally
  return some { cm, name, ir := c.ir, opts, stages, solver := { solver with resourceLimit := ⟨cm.model.resourceLimitNat, Ir.ModelV.resourceLimit_pos cm.floors⟩ } }

def endRun (r : Run) (spent : Option ExploreSpent) (services : List (ServiceRun r.cm.checked)) : CliM Unit := do
  printBudgets r.name r.cm.model r.solver.tally spent
  for ⟨_, l⟩ in targetLines r.rm services do emit l

/-- Runs the stages up to the command's own, then the budgets and each target's line. explore and search read their
test input directory before any stage runs, and write its marker or clear it only once their stages start writing. -/
def staged (s : Staged) (model : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let found ← match s with
    | .explore _ dir | .search _ dir => some <$> Dir.Tree.testInputsAt dir
    | .prove _ => pure none
  let some r ← startRun s.root model opts s.tag c | return
  let some p ← proveStage r | return
  let explored (dir : String) : CliM (Option (Explored r.cm.checked)) := do
    if found = some .fresh then Dir.Tree.markTestInputs dir
    if opts.only.isNone then (Dir.Tree.testInputs dir).place.clear
    exploreStage r dir p
  match s with
  | .prove _ => endRun r none p.services
  | .explore _ dir =>
    let some e ← explored dir | return
    endRun r (some e.spent) e.services
  | .search _ dir =>
    let some e ← explored dir | return
    let some ss ← searchStage r dir p e | return
    endRun r (some e.spent) ss

end Tazuna.Cli
