import Tazuna.Cli.Model

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Trace

def _root_.Tazuna.Trace.Unread.fields (u : Unread) : List (LineField × Json) :=
  (.cause, Json.str u.tag.name) :: match u with
    | .unlisted what name => [(.what, Json.str what.ctorName), (.handle, Json.str name)]
    | .notType part name => [(.part, Json.str part.ctorName), (.handle, Json.str name)]
    | .wideString str => [(.string, Json.str str)]
    | .unshownId name => [(.fresh, Json.str name)]
    | .time t now => [(.time, Json.num t), (.now, Json.num now)]
    | .outLine => []

def TraceFileError.fields : TraceFileError → List (LineField × Json)
  | .notTraceLine e => (.cause, Json.str e.tag.name) :: match e with
    | .notObject => []
    | .missingKey k | .extraKey k => [(.key, Json.str k)]
    | .keyType k t => [(.key, Json.str k), (.jsonType, Json.str t)]
    | .unknownTag k v => [(.key, Json.str k), (.held, Json.str v)]
  | e => (.cause, Json.str e.tag.name) :: match e with
    | .otherFormat k => [(.format, Json.num k), (.reads, Json.num formatVersion)]
    | .unknownService name => [(.service, Json.str name)]
    | .notJson m => [(.message, Json.str m)]
    | .empty | .noHeader | .headerOnly | .notTraceLine _ => []

def _root_.Tazuna.Trace.BadStep.fields : BadStep → List (LineField × Json)
  | .refused w => w.fields
  | w => (.cause, Json.str w.tag.name) :: match w with
    | .unlisted what name | .otherType what name => [(.what, Json.str what.ctorName), (.handle, Json.str name)]
    | .pendingMatches name n => [(.handle, Json.str name), (.count, Json.num n)]
    | .negativeWait ms => [(.ms, Json.num ms)]
    | .refused _ | .unshownId => []

def textLines (text : String) : List String := (text.splitOn "\n").filter (!·.isEmpty)

section Scenario
open Tazuna.Ir.Step
variable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

variable (T) in
def firstUnshown : List IdV → State v → List (Input v) → Nat → Option Nat
  | _, _, [], _ => none
  | seen, s, x :: xs, k =>
    if (x.ids).all (fun
      | .named _ => true
      | i => seen.contains i) then firstUnshown (seen ++ (step v s x).writtenIds x) (step v s x).state xs (k + 1)
    else some k

theorem knownRun_of_firstUnshown : (seen : List IdV) → (s : State v) → (xs : List (Input v)) → (k : Nat) →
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

def scenarioTrace (chk : Ir.Checked P v) (steps : List (StepV v.records v.event v.caller)) :
    Except ScenarioStop TraceFile := do
  let ⟨xs, hnf⟩ ← scenarioInputs v steps
  match firstUnshown [] (State.init v) xs 1 with
  | some k => throw (.badStep k .unshownId)
  | none => pure (traceOf chk xs hnf)

theorem scenarioTrace_reads {chk : Ir.Checked P v} (hv : v.Equivariant) {steps : List (StepV v.records v.event v.caller)}
    {tr : TraceFile} (h : scenarioTrace chk steps = .ok tr) : Reads v { State.init v with now := origin tr.numbered } {} tr.numbered := by
  unfold scenarioTrace at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r _
    obtain ⟨xs, hnf⟩ := r
    dsimp only at h
    split at h
    · cases h
    · rename_i hk
      cases h
      exact traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ hnf (knownRun_of_firstUnshown _ _ _ _ hk)

end Scenario

def testScenario (c : Ir.CheckedSpec) (v : ServiceV) (hv : v ∈ c.spec.services)
    (sc : ScenarioV v.records v.event v.caller) (update : Bool) : CliM Unit := do
  let at_ := [(.service, Json.str v.name), (.scenario, Json.str sc.name)]
  match scenarioTrace (c.checked v hv) sc.steps with
  | .error (.fault k f) =>
    printLine (.fault f.kind) (at_ ++ [(.scenarioStep, Json.num k)] ++ f.fields)
  | .error (.badStep k w) =>
    printLine (.test .badStep) (at_ ++ [(.scenarioStep, Json.num k)] ++ w.fields)
  | .ok tr =>
    let lines := tr.wires.map Wire.print
    let dir : System.FilePath := "snapshots" / v.name
    let path := dir / (sc.name ++ ".jsonl")
    if update then
      IO.FS.createDirAll dir
      Smt.writeWhole path (String.intercalate "\n" lines ++ "\n")
      printLine (.test .written) (at_ ++ [(.snapshot, Json.str (linePath path))])
      return
    let texts (l : Option String) : Json := Json.arr (l.toList.map Json.str).toArray
    let expected ← if ← path.pathExists then pure (some (textLines (← IO.FS.readFile path))) else pure none
    let some expected := expected | do
      printLine (.test .changed) (at_ ++ [(.snapshot, Json.str (linePath path)), (.line, Json.num 1),
        (.expected, texts none), (.actual, texts lines.head?)])
    let n := max expected.length lines.length
    match (List.range n).find? fun i => expected[i]? != lines[i]? with
    | none => printLine (.test .passed) at_
    | some i =>
      printLine (.test .changed) (at_ ++ [(.snapshot, Json.str (linePath path)), (.line, Json.num ((i + 1 : Nat) : Int)),
        (.expected, texts expected[i]?), (.actual, texts lines[i]?)])

def test (root path : String) (update : Bool) : CliM Unit := do
  let some c ← loadSpec root path | return
  if c.spec.services.all (·.scenarios.isEmpty) then
    return ← printLine (.usage .arguments)
      [(.message, Json.str s!"{root} lists no scenario, so test has nothing to compare")]
  for ⟨v, hv⟩ in c.spec.services.attach do
    for sc in v.scenarios do
      testScenario c v hv sc update

def readTrace (spec : SpecV) (text : String) : Except (Nat × TraceFileError) ((_ : ServiceV) × List (Nat × Line)) := do
  let raw := (text.splitOn "\n").zipIdx.filterMap fun (l, k) => if l.isEmpty then none else some (k + 1, l)
  let (n, first) :: rest := raw | throw (1, .empty)
  let some service := (Wire.parse first).toOption.bind headerService? |
    throw (n, ((Wire.parse first).toOption.bind otherFormat?).elim .noHeader .otherFormat)
  let some v := spec.services.find? (·.name == service) | throw (n, .unknownService service)
  if rest.isEmpty then throw (n, .headerOnly)
  let lines ← rest.mapM fun (k, l) => match Wire.parse l with
    | .ok w => match Line.ofWire w with
      | .ok line => pure (k, line)
      | .error e => throw (k, .notTraceLine e)
    | .error e => throw (k, .notJson e)
  pure ⟨v, lines⟩

def verify (root dir path : String) (model? : Option String) : CliM Unit := do
  let some ir ← readIr root path | return
  let some (cm, name) ← loadModel root ir model? | return
  let c := cm.checked
  let some tries := cm.model.budgets.find? (·.measure == .tries) |
    printLine (.usage .arguments) [(.message, Json.str s!"model {name}() sets no tries budget, which verify needs: \
      add tazuna.tries(at_most: <n>) to its budgets")]
  let files := (← System.FilePath.walkDir dir).toList.filter (·.extension == some "jsonl") |>.mergeSort
    fun a b => linePath a ≤ linePath b
  if files.isEmpty then
    return ← printLine (.usage .arguments)
      [(.message, Json.str s!"{dir} holds no .jsonl file, so verify has no trace to compare")]
  for file in files do
    let at_ := (.trace, Json.str (linePath file))
    let text ← IO.FS.readFile file
    match readTrace c.spec text with
    | .error (n, e) =>
      printLine .traceInvalid ([at_, (.line, Json.num n)] ++ e.fields)
    | .ok ⟨v, lines⟩ =>
      match replayAt v tries.atMost.toNat lines with
      | .passed => printLine .verifyPassed [at_, assumesField verifyAssumes]
      | .differs n expected actual =>
        let texts (ws : List Wire) := Json.arr (ws.map (Json.str ·.print)).toArray
        printLine .verifyDiffers [at_, (.line, Json.num n), (.cause, Json.str windowTag), (.expected, texts expected),
          (.actual, texts actual), assumesField verifyAssumes]
      | .refused n w =>
        printLine .verifyDiffers ([at_, (.line, Json.num n)] ++ w.fields ++ [assumesField verifyAssumes])
      | .invalid n w =>
        printLine .traceInvalid ([at_, (.line, Json.num n)] ++ w.fields)
      | .fault n f =>
        printLine (.fault f.kind) ([at_, (.line, Json.num n)] ++ f.fields)
      | .tryLimit n =>
        printLine (.undecided .tryLimit) [at_, (.line, Json.num n),
          (.scope, LineField.object [(.model, Json.str name), (.tries, Json.num tries.atMost)])]

end Tazuna.Cli
