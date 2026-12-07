import Tazuna.Cli.Search

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- Prints the run's `Run.unfinished` line where its deadline or the solver's safety net left targets, with which of
the two stopped it. -/
def finish (spec : SpecV) (runStop : RunStop) (unfinished : List (String × Target)) : CliM Unit := do
  unless unfinished.isEmpty do
    match ← runStop.stoppedBy with
    | some cause =>
      printLine .runUnfinished [(.cause, Json.str cause.name),
        (.targets, Json.arr (unfinished.eraseDups.map fun (s, t) =>
          LineField.object ((.service, Json.str s) :: targetFields spec s t)).toArray)]
    | none => internal "the run left targets unfinished, but nothing stopped it"

/-- The line a target's `Target.final` repeats, of the later stages' lines on it and prove's verdict: the last line
that judges the target, else prove's, else the last line. -/
def finalKind {α : Type} (verdict : α → Verdict) (later : List α) (proved : Option α) : Option α :=
  (later.filter (finalKind.judges ∘ verdict)).getLast? <|> proved <|> later.getLast?
where judges : Verdict → Bool
  | .explore ⟨.inconclusive, _⟩ => false
  | _ => true

theorem finalKind_isSome {α : Type} {verdict : α → Verdict} {later : List α} (proved : Option α) (h : later ≠ []) :
    (finalKind verdict later proved).isSome := by
  unfold finalKind
  cases (later.filter (finalKind.judges ∘ verdict)).getLast? <;> cases proved <;> simp [h]

theorem finalKind_inconclusive {α : Type} {verdict : α → Verdict} {later : List α} {k : α}
    (h : ∀ k' ∈ later, (verdict k').kind = .explore .inconclusive) : finalKind verdict later (some k) = some k := by
  have : later.filter (finalKind.judges ∘ verdict) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      have := h a ha
      simp only [Function.comp]
      revert this
      generalize verdict a = x
      rcases x with ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp_all [Verdict.kind, finalKind.judges]
  simp [finalKind, this]

def printFinals (spec : SpecV) (opts : Options) (p : Proven)
    (later : List (String × Target × Verdict × List (LineField × Json))) (unfinished : List (String × Target)) :
    CliM Unit := do
  for (s, proveds) in p.services do
    for pr in proveds do
      if !opts.keeps s pr.target none || unfinished.contains (s, pr.target) then continue
      let mine := (later.filter fun (s', t, _) => s' == s && t == pr.target).map (·.2.2)
      let proved := pr.verdict.map fun v => (v.verdict, (p.rests.find? fun (s', t, k, _) =>
        s' == s && t == pr.target && k.name == v.verdict.kind.name).toList.flatMap (·.2.2.2))
      if let some (k, rests) := finalKind (·.1) mine proved then
        printLine .targetFinal ((.service, Json.str s) :: targetFields spec s pr.target ++
          [(.verdict, Json.str k.kind.name)] ++ rests)

def printBudgets (name : String) (m : ModelV) (tally : IO.Ref Tally) (explored : Option ExploreSpent)
    (undecided : Nat) (unfinished : List (String × Target)) : CliM Unit := do
  unless unfinished.isEmpty do return
  let t ← tally.get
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
  let undecided := p.undecided + (later.flatMap (·.verdicts)).countP fun (_, _, k, _) => k matches .undecided _
  printBudgets r.name r.cm.model r.solver.tally spent undecided unfinished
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
