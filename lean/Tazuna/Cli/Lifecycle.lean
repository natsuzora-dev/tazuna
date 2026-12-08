import Tazuna.Cli.Search

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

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
    (later : List (String × Target × Verdict × List (LineField × Json))) : CliM Unit := do
  for (s, proveds) in p.services do
    for pr in proveds do
      if !opts.keeps s pr.target none then continue
      let mine := (later.filter fun (s', t, _) => s' == s && t == pr.target).map (·.2.2)
      let proved := pr.verdict.map fun v => (v.verdict, (p.rests.find? fun (s', t, k, _) =>
        s' == s && t == pr.target && k.name == v.verdict.kind.name).toList.flatMap (·.2.2.2))
      if let some (k, rests) := finalKind (·.1) mine proved then
        printLine .targetFinal ((.service, Json.str s) :: targetFields spec s pr.target ++
          [(.verdict, Json.str k.kind.name)] ++ rests)

def printBudgets (name : String) (m : ModelV) (tally : IO.Ref Tally) (explored : Option ExploreSpent)
    (undecided : Nat) : CliM Unit := do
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
    let some v := spent | continue
    printLine (if (v : Int) ≤ b.atMost then .budgetWithin else .budgetOver)
      [(.model, Json.str name), (.measure, Json.str measure.name), (.spent, Lean.toJson v),
        (.budget, Lean.toJson b.atMost)]

def startRun (root : String) (opts : Options) (c : CheckedRoot) : CliM (Option Run) := do
  let tally ← IO.mkRef ({} : Tally)
  let some (cm, name) ← c.model root opts.model | return none
  let solver ← Solver.find tally
  return some { cm, name, ir := c.ir, opts, solver := { solver with resourceLimit := ⟨cm.model.resourceLimitNat, Ir.ModelV.resourceLimit_pos cm.floors⟩ } }

def endRun (r : Run) (p : Proven) (spent : Option ExploreSpent) (later : List StageOut) : CliM Unit := do
  let undecided := p.undecided + (later.flatMap (·.verdicts)).countP fun (_, _, k, _) => k.kind.exit matches .undecided
  printBudgets r.name r.cm.model r.solver.tally spent undecided
  printFinals r.cm.checked.spec r.opts p (later.flatMap (·.verdicts))

def prove (root : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startRun root opts c | return
  let some p ← proveStage r false | return
  endRun r p none []

def explore (root dir : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startRun root opts c | return
  let some p ← proveStage r true | return
  if opts.only.isNone then ({ target := .testInputs dir } : Dir.Place).clear
  let some e ← exploreStage r dir p false | return
  endRun r p (some e.spent) [e.out]

def search (root dir : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startRun root opts c | return
  let some p ← proveStage r true | return
  if opts.only.isNone then ({ target := .testInputs dir } : Dir.Place).clear
  let some e ← exploreStage r dir p true | return
  let some s ← searchStage r dir p e | return
  endRun r p (some e.spent) [e.out, s]

end Tazuna.Cli
