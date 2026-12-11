import Tazuna.Cli.Check

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace

def textLines (text : String) : List String := (text.splitOn "\n").filter (!·.isEmpty)

section Scenario
open Tazuna.Ir.Step
variable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

variable (T) in
def firstUnshown [Runnable v] : List IdV → State v → List (Input v) → Nat → Option Nat
  | _, _, [], _ => none
  | seen, s, x :: xs, k =>
    if (x.ids).all (fun
      | .named _ => true
      | i => seen.contains i) then firstUnshown (seen ++ (step v s x).writtenIds x) (step v s x).state xs (k + 1)
    else some k

theorem knownRun_of_firstUnshown [Runnable v] : (seen : List IdV) → (s : State v) → (xs : List (Input v)) → (k : Nat) →
    firstUnshown seen s xs k = none → knownRun seen s xs = true
  | _, _, [], _, _ => rfl
  | seen, s, x :: xs, k, h => by
    unfold firstUnshown at h
    split at h
    · rename_i hx
      unfold knownRun
      rw [Bool.and_eq_true]
      refine ⟨?_, knownRun_of_firstUnshown _ _ xs (k + 1) h⟩
      rw [List.all_eq_true] at hx ⊢
      intro i hi
      cases i <;> first | rfl | exact hx _ hi
    · cases h

/-- The scenario's trace, or where it stops first in step order: an unshown id, which no step can process, comes before
whatever a later step, or its own step, stops on. -/
def scenarioTrace [Runnable v] (chk : Ir.Checked P v) (steps : List (StepV v.records v.event v.caller)) :
    Except ScenarioStop TraceFile :=
  match scenarioInputs v steps with
  | .error e => throw (match firstUnshown [] (State.init v) e.inputs 1 with
    | some k => .badStep k .unshownId
    | none => e.stop)
  | .ok ⟨xs, hnf⟩ =>
    match firstUnshown [] (State.init v) xs 1 with
    | some k => throw (.badStep k .unshownId)
    | none => pure (traceOf chk xs hnf)

theorem scenarioTrace_reads [Runnable v] {chk : Ir.Checked P v} (hv : v.Equivariant) {steps : List (StepV v.records v.event v.caller)}
    {tr : TraceFile} (h : scenarioTrace chk steps = .ok tr) : Reads v { State.init v with now := origin tr.numbered } {} tr.numbered := by
  unfold scenarioTrace at h
  split at h
  · cases h
  · rename_i xs hnf _
    split at h
    · cases h
    · rename_i hk
      cases h
      exact traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ hnf (knownRun_of_firstUnshown _ _ _ _ hk)

end Scenario

def testScenario (c : CheckedRoot) (v : ServiceV) [Runnable v] (hv : v ∈ c.checked.spec.services)
    (sc : ScenarioV v.records v.event v.caller) (update : Bool) : CliM Unit := do
  match scenarioTrace (c.checked.checked v hv) sc.steps with
  | .error (.fault k f) => emit (LineOf.testFault v.name sc.name k f)
  | .error (.badStep k w) => emit (LineOf.badStep v.name sc.name k w)
  | .error (.unmatched k) => internal s!"step {k} of scenario {sc.name} of {v.name}: the semantics found no pending \
      request for an answer the step matched to exactly one"
  | .ok tr =>
    let lines := tr.wires.map Wire.print
    let snapshot := Dir.Tree.snapshots.file [v.name, sc.name ++ ".jsonl"]
    let path := snapshot.path
    if update then
      snapshot.write (String.intercalate "\n" lines ++ "\n")
      emit (LineOf.testWritten v.name sc.name (linePath path))
      return
    let expected ← if ← path.pathExists then pure (some (textLines (← IO.FS.readFile path))) else pure none
    let some expected := expected | do
      emit (LineOf.testChanged v.name sc.name (linePath path) 1 none lines.head?)
    let n := max expected.length lines.length
    match (List.range n).find? fun i => expected[i]? != lines[i]? with
    | none => emit (LineOf.testPassed v.name sc.name)
    | some i => emit (LineOf.testChanged v.name sc.name (linePath path) ((i + 1 : Nat) : Int) expected[i]? lines[i]?)

def test (root : String) (update : Bool) (c : CheckedRoot) : CliM Unit := do
  if c.checked.spec.services.all (·.scenarios.isEmpty) then
    return ← emit (LineOf.usage .arguments s!"{root} lists no scenario, so test has nothing to compare")
  for ⟨v, hv⟩ in c.checked.spec.services.attach do
    for sc in v.scenarios do
      have : Runnable v := c.checked.runnable hv
      testScenario c v hv sc update

end Tazuna.Cli
