import Tazuna.Cli.Search

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt Tazuna.Trace

/-- The line a target's `Target.final` repeats, of the target's lines in the order the stages gave them, prove's
verdict first: each line takes the place of the one kept so far where `Standing.replaces` says so. -/
def finalLine {α : Type} (verdict : α → Verdict) (lines : List α) : Option α :=
  lines.foldl (finalLine.keep verdict) none
where keep (verdict : α → Verdict) : Option α → α → Option α
  | some e, l => some (if (verdict l).standing.replaces (verdict e).standing then l else e)
  | none, l => some l

section
variable {α : Type} {verdict : α → Verdict}

theorem finalLine.keep_mem : ∀ (init : Option α) (ls : List α) {x : α},
    ls.foldl (keep verdict) init = some x → x ∈ ls ∨ init = some x
  | _, [], _, h => .inr h
  | init, l :: ls, x, h => by
    rcases keep_mem (keep verdict init l) ls h with hm | he
    · exact .inl (List.mem_cons_of_mem _ hm)
    · cases init with
      | none =>
        simp only [keep, Option.some.injEq] at he
        exact .inl (by simp [← he])
      | some e =>
        simp only [keep, Option.some.injEq] at he
        split at he
        · exact .inl (by simp [← he])
        · exact .inr (by rw [he])

/-- `Target.final` repeats one of the target's lines, whose own theorem backs it. -/
theorem finalLine_mem {ls : List α} {x : α} (h : finalLine verdict ls = some x) : x ∈ ls := by
  rcases finalLine.keep_mem none ls h with hm | he
  · exact hm
  · cases he

theorem finalLine.keep_keeps (e : α) :
    ∀ ls : List α, (∀ l ∈ ls, (verdict l).standing.rank ≤ (verdict e).standing.rank) →
      ls.foldl (keep verdict) (some e) = some e
  | [], _ => rfl
  | l :: ls, h => by
    have hr : (verdict l).standing.replaces (verdict e).standing = false := by
      simp [Standing.replaces, h l (by simp)]
    simp only [List.foldl_cons, keep, hr, Bool.false_eq_true, ite_false]
    exact keep_keeps e ls fun l' hl' => h l' (by simp [hl'])

/-- A line stays the target's `Target.final` past every later line that settles the target no further: a later line
of equal standing does not take its place. -/
theorem finalLine_keeps {e : α} {later : List α}
    (h : ∀ l ∈ later, (verdict l).standing.rank ≤ (verdict e).standing.rank) :
    finalLine verdict (e :: later) = some e :=
  finalLine.keep_keeps e later h

theorem finalLine.keep_finds : ∀ (init : Option α) (ls : List α),
    (∃ l ∈ ls, (verdict l).standing = .witnessed) →
    ∃ x, ls.foldl (keep verdict) init = some x ∧ (verdict x).standing = .witnessed
  | _, [], ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | init, l :: ls, ⟨w, hw, hs⟩ => by
    by_cases hl : (verdict l).standing = .witnessed
    · obtain ⟨x, hk, hx⟩ : ∃ x, keep verdict init l = some x ∧ (verdict x).standing = .witnessed := by
        cases init with
        | none => exact ⟨l, rfl, hl⟩
        | some e =>
          by_cases he : (verdict e).standing = .witnessed
          · exact ⟨e, by simp [keep, Standing.replaces, he, hl], he⟩
          · refine ⟨l, ?_, hl⟩
            have hr : (verdict l).standing.replaces (verdict e).standing = true := by
              revert he; rw [hl]; cases (verdict e).standing <;> simp [Standing.replaces, Standing.rank]
            simp only [keep, hr, ite_true]
      simp only [List.foldl_cons, hk]
      refine ⟨x, keep_keeps x ls fun l' _ => ?_, hx⟩
      rw [hx]; cases (verdict l').standing <;> simp [Standing.rank]
    · have hm : w ∈ ls := by
        rcases List.mem_cons.1 hw with rfl | h
        · exact absurd hs hl
        · exact h
      exact keep_finds _ ls ⟨w, hm, hs⟩

/-- Where a line of the target holds a run that breaks or shows it, `Target.final` repeats such a line: no later line
hides a counterexample or a reached trace. -/
theorem finalLine_witnessed {ls : List α} (h : ∃ l ∈ ls, (verdict l).standing = .witnessed) :
    ∃ x, finalLine verdict ls = some x ∧ (verdict x).standing = .witnessed :=
  finalLine.keep_finds none ls h

end

def printFinals (spec : SpecV) (opts : Options) (p : Proven)
    (later : List (String × Target × Verdict × List (LineField × Json))) : CliM Unit := do
  for (s, proveds) in p.services do
    for pr in proveds do
      if !opts.keeps s pr.target none then continue
      let mine := (later.filter fun (s', t, _) => s' == s && t == pr.target).map (·.2.2)
      let proved := pr.verdict.map fun v => (v.verdict, (p.rests.find? fun (s', t, k, _) =>
        s' == s && t == pr.target && k.name == v.verdict.kind.name).toList.flatMap (·.2.2.2))
      if let some (k, rests) := finalLine (·.1) (proved.toList ++ mine) then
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

def startRun (root : String) (opts : Options) (stages : Route) (c : CheckedRoot) : CliM (Option Run) := do
  let tally ← IO.mkRef ({} : Tally)
  let some (cm, name) ← c.model root opts.model | return none
  let solver ← Solver.find tally
  return some { cm, name, ir := c.ir, opts, stages, solver := { solver with resourceLimit := ⟨cm.model.resourceLimitNat, Ir.ModelV.resourceLimit_pos cm.floors⟩ } }

def endRun (r : Run) (p : Proven) (spent : Option ExploreSpent) (later : List StageOut) : CliM Unit := do
  let undecided := p.undecided + (later.flatMap (·.verdicts)).countP fun (_, _, k, _) => k.kind.info.exit matches .undecided
  printBudgets r.name r.cm.model r.solver.tally spent undecided
  printFinals r.cm.checked.spec r.opts p (later.flatMap (·.verdicts))

def prove (root : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startRun root opts .prove c | return
  let some p ← proveStage r | return
  endRun r p none []

def explore (root dir : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startRun root opts .explore c | return
  let some p ← proveStage r | return
  if opts.only.isNone then (Dir.Tree.testInputs dir).place.clear
  let some e ← exploreStage r dir p | return
  endRun r p (some e.spent) [e.out]

def search (root dir : String) (opts : Options) (c : CheckedRoot) : CliM Unit := do
  let some r ← startRun root opts .search c | return
  let some p ← proveStage r | return
  if opts.only.isNone then (Dir.Tree.testInputs dir).place.clear
  let some e ← exploreStage r dir p | return
  let some s ← searchStage r dir p e | return
  endRun r p (some e.spent) [e.out, s]

end Tazuna.Cli
