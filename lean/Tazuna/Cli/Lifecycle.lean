import Tazuna.Cli.Search

/-! A run's lifecycle and the `prove`, `explore` and `search` commands: each starts a run, runs its stages in order,
each later one on what the earlier left, and ends it with the budget lines, one final line per target and the line
naming what the deadline left. -/

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- Prints the run's `Run.unfinished` line where its deadline or the solver's safety net left targets, with which of
the two stopped it, and ends a run that has one at once: a cut-off explore search is pure and cannot be stopped, a job
waiting on a cut-off one never ends, and the deadline's timer sleeps on. -/
def finish (spec : SpecV) (runStop : RunStop) (unfinished : List (String × Target)) : CliM Unit := do
  unless unfinished.isEmpty do
    match ← runStop.stoppedBy with
    | some cause =>
      printLine .runUnfinished [(.cause, Json.str cause.name),
        (.targets, Json.arr (unfinished.eraseDups.map fun (s, t) =>
          Json.mkObj (LineField.keys [(.service, Json.str s), targetField spec s t])).toArray)]
    | none => internal "the run left targets unfinished, but nothing stopped it"
  if runStop.deadline.isSome || !unfinished.isEmpty then
    (← IO.getStdout).flush
    IO.Process.exit (← (← read).get).worst.code.toUInt8

def finalKind (later : List Kind) (proved : Option Kind) : Option Kind :=
  (later.filter judges).getLast? <|> proved <|> later.getLast?
where judges : Kind → Bool
  | .explore .inconclusive => false
  | _ => true

/-- A target a later stage printed a line about ends with a final line. -/
theorem finalKind_isSome {later : List Kind} (proved : Option Kind) (h : later ≠ []) :
    (finalKind later proved).isSome := by
  unfold finalKind
  cases (later.filter finalKind.judges).getLast? <;> cases proved <;> simp [h]

/-- `Explore.inconclusive` leaves prove's verdict the final one. -/
theorem finalKind_inconclusive {later : List Kind} {k : Kind} (h : ∀ k' ∈ later, k' = .explore .inconclusive) :
    finalKind later (some k) = some k := by
  have : later.filter finalKind.judges = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [h a ha, finalKind.judges]
  simp [finalKind, this]

/-- Prints a `Target.final` line for each target a stage of the run judged or explore took (`finalKind`), `later`
holding the explore and search stages' lines in the order they printed them. A target `--only` kept only some lines
of has no prove verdict, and an unfinished one gets none. -/
def printFinals (spec : SpecV) (opts : Options) (p : Proven) (later : List (String × Target × Kind))
    (unfinished : List (String × Target)) : CliM Unit := do
  for (s, proveds) in p.services do
    for pr in proveds do
      if !opts.keeps s pr.target none || unfinished.contains (s, pr.target) then continue
      let mine := (later.filter fun (s', t, _) => s' == s && t == pr.target).map (·.2.2)
      if let some k := finalKind mine pr.verdict then
        printLine .targetFinal [(.service, Json.str s), targetField spec s pr.target, (.verdict, Json.str k.name)]

def printBudgets (name : String) (m : ModelV) (tally : IO.Ref Tally) (explored : Option ExploreSpent)
    (unfinished : List (String × Target)) : CliM Unit := do
  unless unfinished.isEmpty do return
  let t ← tally.get
  let undecided := (← (← read).get).undecided
  for measure in Measure.all do
    let some b := m.budgets.find? (·.measure == measure) | continue
    let spent : Option Nat := match measure with
      | .questions => some t.scripts
      | .scriptBytes => some t.bytes
      | .largestScriptBytes => some t.largest
      | .states => explored.map (·.states)
      | .transitions => explored.map (·.transitions)
      | .undecided => some undecided
    let some v := spent | continue
    printLine (if (v : Int) ≤ b.atMost then .budgetWithin else .budgetOver)
      [(.model, Json.str name), (.measure, Json.str measure.name), (.spent, Lean.toJson v),
        (.atMost, Lean.toJson b.atMost)]

def startRun (root path : String) (opts : Options) :
    CliM (Option (CheckedModel × String × RunStop × IO.Ref Tally)) := do
  let start ← IO.monoMsNow
  let runStop ← RunStop.new (opts.timeout.map (start + 1000 * ·))
  let tally ← IO.mkRef ({} : Tally)
  return (← loadModel root path opts.model).map fun (cm, name) => (cm, name, runStop, tally)

/-- Ends a run after its stages: the budget lines, a final line per target, and the line naming what was left. -/
def endRun (cm : CheckedModel) (name : String) (opts : Options) (runStop : RunStop) (tally : IO.Ref Tally) (p : Proven)
    (spent : Option ExploreSpent) (later : List StageOut) : CliM Unit := do
  let unfinished := p.unfinished ++ later.flatMap (·.unfinished)
  printBudgets name cm.model tally spent unfinished
  printFinals cm.checked.spec opts p (later.flatMap (·.verdicts)) unfinished
  finish cm.checked.spec runStop unfinished

/-- The `prove` command: the prove stage alone. -/
def prove (root path : String) (opts : Options) : CliM Unit := do
  let some (cm, name, runStop, tally) ← startRun root path opts | return
  let some p ← proveStage cm name opts runStop tally false | return
  endRun cm name opts runStop tally p none []

/-- The `explore` command: the prove stage, then the explore stage for the targets prove left. -/
def explore (root dir path : String) (opts : Options) : CliM Unit := do
  let some (cm, name, runStop, tally) ← startRun root path opts | return
  let some p ← proveStage cm name opts runStop tally true | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage cm name dir opts runStop p false | return
  endRun cm name opts runStop tally p (some e.spent) [e.out]

/-- The `search` command: the prove stage, the explore stage for the targets prove left, then the search stage for the
targets explore left. -/
def search (root dir path : String) (opts : Options) : CliM Unit := do
  let some (cm, name, runStop, tally) ← startRun root path opts | return
  let some p ← proveStage cm name opts runStop tally true | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage cm name dir opts runStop p true | return
  let some s ← searchStage cm name dir opts runStop tally p e | return
  endRun cm name opts runStop tally p (some e.spent) [e.out, s]

end Tazuna.Cli
