import Tazuna.Cli.Search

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
          LineField.object ((.service, Json.str s) :: targetFields spec s t)).toArray)]
    | none => internal "the run left targets unfinished, but nothing stopped it"
  if runStop.timer.isSome || !unfinished.isEmpty then
    (← IO.getStdout).flush
    IO.Process.exit (← (← read).get).worst.code.toUInt8

def finalKind (later : List Verdict) (proved : Option Verdict) : Option Verdict :=
  (later.filter judges).getLast? <|> proved <|> later.getLast?
where judges : Verdict → Bool
  | .explore ⟨.inconclusive, _⟩ => false
  | _ => true

theorem finalKind_isSome {later : List Verdict} (proved : Option Verdict) (h : later ≠ []) :
    (finalKind later proved).isSome := by
  unfold finalKind
  cases (later.filter finalKind.judges).getLast? <;> cases proved <;> simp [h]

theorem finalKind_inconclusive {later : List Verdict} {k : Verdict}
    (h : ∀ k' ∈ later, k'.kind = .explore .inconclusive) : finalKind later (some k) = some k := by
  have : later.filter finalKind.judges = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      have := h a ha
      rcases a with ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [Verdict.kind, finalKind.judges]
  simp [finalKind, this]

def printFinals (spec : SpecV) (opts : Options) (p : Proven) (later : List (String × Target × Verdict))
    (unfinished : List (String × Target)) : CliM Unit := do
  for (s, proveds) in p.services do
    for pr in proveds do
      if !opts.keeps s pr.target none || unfinished.contains (s, pr.target) then continue
      let mine := (later.filter fun (s', t, _) => s' == s && t == pr.target).map (·.2.2)
      if let some k := finalKind mine (pr.verdict.map (·.verdict)) then
        printLine .targetFinal ((.service, Json.str s) :: targetFields spec s pr.target ++ [(.verdict, Json.str k.kind.name)])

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
      | .tries => none
    let some v := spent | continue
    printLine (if (v : Int) ≤ b.atMost then .budgetWithin else .budgetOver)
      [(.model, Json.str name), (.measure, Json.str measure.name), (.spent, Lean.toJson v),
        (.budget, Lean.toJson b.atMost)]

def startRun (root path : String) (opts : Options) : CliM (Option Run) := do
  let start ← IO.monoMsNow
  let runStop ← RunStop.new (opts.timeout.map (start + 1000 * ·))
  let tally ← IO.mkRef ({} : Tally)
  let some ir ← readIr root path | return none
  let some (cm, name) ← loadModel root ir opts.model | return none
  let solver ← Solver.find runStop tally
  return some { cm, name, ir, opts, solver := { solver with resourceLimit := ⟨cm.model.resourceLimitNat, Ir.ModelV.resourceLimit_pos cm.floors⟩ } }

def endRun (r : Run) (p : Proven) (spent : Option ExploreSpent) (later : List StageOut) : CliM Unit := do
  let unfinished := p.unfinished ++ later.flatMap (·.unfinished)
  printBudgets r.name r.cm.model r.solver.tally spent unfinished
  printFinals r.cm.checked.spec r.opts p (later.flatMap (·.verdicts)) unfinished
  finish r.cm.checked.spec r.solver.stop unfinished

def prove (root path : String) (opts : Options) : CliM Unit := do
  let some r ← startRun root path opts | return
  let some p ← proveStage r false | return
  endRun r p none []

def explore (root dir path : String) (opts : Options) : CliM Unit := do
  let some r ← startRun root path opts | return
  let some p ← proveStage r true | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage r dir p false | return
  endRun r p (some e.spent) [e.out]

def search (root dir path : String) (opts : Options) : CliM Unit := do
  let some r ← startRun root path opts | return
  let some p ← proveStage r true | return
  if opts.only.isNone then clearTraces dir
  let some e ← exploreStage r dir p true | return
  let some s ← searchStage r dir p e | return
  endRun r p (some e.spent) [e.out, s]

end Tazuna.Cli
