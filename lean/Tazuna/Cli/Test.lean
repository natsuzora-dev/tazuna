import Tazuna.Cli.Run

/-! The `test` and `verify` commands. `test` runs each scenario and compares its trace with the snapshot
`snapshots/<service>/<scenario>.jsonl`, or writes the snapshot with `--update`. `verify` replays each trace in a
directory against the spec. -/

namespace Tazuna.Cli

open Lean (Json)
open Tazuna.Ir Tazuna.Trace

/-- Why an in line does not read, as fields: `cause` and what it names. -/
def _root_.Tazuna.Trace.Unread.fields : Unread → List (String × Json)
  | .unlisted what name => [("cause", Json.str "unlisted"), ("what", Json.str what), ("handle", Json.str name)]
  | .notType what name => [("cause", Json.str "notType"), ("what", Json.str what), ("handle", Json.str name)]
  | .wideString str => [("cause", Json.str "wideString"), ("string", Json.str str)]
  | .unshownId name => [("cause", Json.str "unshownId"), ("fresh", Json.str name)]
  | .time t now => [("cause", Json.str "time"), ("time", Json.num t), ("now", Json.num now)]
  | .outLine => [("cause", Json.str "outLine")]

/-- Why a trace file is no trace of the spec before any of its in lines is read. -/
inductive TraceFileError where
  | empty
  /-- The header is the trace's only line: there is no line to compare. -/
  | headerOnly
  /-- The first line is no header `{"trace":1,"service":...}`. -/
  | noHeader
  /-- The header names a service the spec does not list. -/
  | unknownService (name : String)
  /-- A line is JSON but no trace line. -/
  | notTraceLine (why : LineError)
  /-- A line is not JSON: the parser's message. -/
  | notJson (message : String)

def TraceFileError.fields : TraceFileError → List (String × Json)
  | .empty => [("cause", Json.str "empty")]
  | .noHeader => [("cause", Json.str "noHeader")]
  | .headerOnly => [("cause", Json.str "headerOnly")]
  | .unknownService name => [("cause", Json.str "unknownService"), ("service", Json.str name)]
  | .notTraceLine .notObject => [("cause", Json.str "notObject")]
  | .notTraceLine (.missingKey k) => [("cause", Json.str "missingKey"), ("key", Json.str k)]
  | .notTraceLine (.keyType k t) => [("cause", Json.str "keyType"), ("key", Json.str k), ("type", Json.str t)]
  | .notTraceLine (.unknownTag k v) => [("cause", Json.str "unknownTag"), ("key", Json.str k), ("value", Json.str v)]
  | .notTraceLine (.extraKey k) => [("cause", Json.str "extraKey"), ("key", Json.str k)]
  | .notJson m => [("cause", Json.str "notJson"), ("message", Json.str m)]

/-- Why a scenario step cannot run, as fields: `cause` and what it names. -/
def _root_.Tazuna.Trace.BadStep.fields : BadStep → List (String × Json)
  | .unlisted what name => [("cause", Json.str "unlisted"), ("what", Json.str what), ("handle", Json.str name)]
  | .otherType what name => [("cause", Json.str "otherType"), ("what", Json.str what), ("handle", Json.str name)]
  | .pendingMatches name n => [("cause", Json.str "pendingMatches"), ("handle", Json.str name), ("count", Json.num n)]
  | .negativeWait ms => [("cause", Json.str "negativeWait"), ("ms", Json.num ms)]
  | .refused w => w.fields
  | .unshownId => [("cause", Json.str "unshownId")]

def textLines (text : String) : List String := (text.splitOn "\n").filter (!·.isEmpty)

section Scenario
open Tazuna.Ir.Step
variable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

variable (T) in
/-- The number of the first input, from `k`, that carries an id the service made that no out line before it showed:
where `knownRun` fails. -/
def firstUnshown : List IdV → State v → List (Input v) → Nat → Option Nat
  | _, _, [], _ => none
  | seen, s, x :: xs, k =>
    if (x.ids T).all (fun
      | .named _ => true
      | i => seen.contains i) then firstUnshown (seen ++ (step T v s x).writtenIds T x) (step T v s x).state xs (k + 1)
    else some k

theorem knownRun_of_firstUnshown : (seen : List IdV) → (s : State v) → (xs : List (Input v)) → (k : Nat) →
    firstUnshown T seen s xs k = none → knownRun T seen s xs = true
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

/-- The trace of a scenario, written by the writer of every trace tazuna writes (`traceOf`), or why there is none:
a step that faults or names no input the state takes, or an input that carries an id no out line showed yet. -/
def scenarioTrace (chk : Ir.Checked P T v) (steps : List (StepV v.records v.event v.caller)) :
    Except ScenarioStop TraceFile := do
  let ⟨xs, hnf⟩ ← scenarioInputs T v steps
  match hk : firstUnshown T [] (State.init v) xs 1 with
  | some k => throw (.badStep k .unshownId)
  | none =>
    match h : traceOf T v xs with
    | .ok tr => pure tr
    | .error _ => absurd h (by obtain ⟨tr, h'⟩ := traceOf_ok chk hnf; rw [h']; nofun)

/-- A scenario's trace reads as the spec from the initial state at its first line's time, so verify replays it as
passed unless it runs out of tries (`replayAt_iff`). -/
theorem scenarioTrace_reads {chk : Ir.Checked P T v} (hv : v.Equivariant) {steps : List (StepV v.records v.event v.caller)}
    {tr : TraceFile} (h : scenarioTrace chk steps = .ok tr) : Reads T v { State.init v with now := origin tr.numbered } {} tr.numbered := by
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
      split at h
      · rename_i tr' htr
        cases h
        exact traceOf_reads chk ⟨hv, fun m hm => (chk.keys m hm).2⟩ hnf (knownRun_of_firstUnshown _ _ _ _ hk) htr
      · rename_i htr
        obtain ⟨tr'', h''⟩ := traceOf_ok chk hnf
        rw [h''] at htr; cases htr

end Scenario

-- Report text: an absent line shows as empty or null.
set_option linter.tazuna.silentDefault false in
/-- Runs one scenario and compares or writes its snapshot. Its trace is written by `traceOf`, so verify reads a
snapshot test writes or passes as the spec (`scenarioTrace_reads`). -/
def testScenario (c : Ir.CheckedSpec) (v : ServiceV) (hv : v ∈ c.spec.services)
    (sc : ScenarioV v.records v.event v.caller) (update : Bool) : Cmd Unit := do
  let at_ := [("service", Json.str v.name), ("scenario", Json.str sc.name)]
  match scenarioTrace (c.checked v hv) sc.steps with
  | .error (.fault k f) =>
    printLine (.fault f.kind) (at_ ++ [("step", Json.num k)] ++ f.fields)
  | .error (.badStep k w) =>
    printLine (.test .badStep) (at_ ++ [("step", Json.num k)] ++ w.fields)
  | .ok tr =>
    let lines := tr.wires.map Wire.text
    let dir : System.FilePath := "snapshots" / v.name
    let path := dir / (sc.name ++ ".jsonl")
    if update then
      IO.FS.createDirAll dir
      Smt.writeWhole path (String.intercalate "\n" lines ++ "\n")
      printLine (.test .written) (at_ ++ [("path", Json.str path.toString)])
      return
    let expected ← if ← path.pathExists then pure (some (textLines (← IO.FS.readFile path))) else pure none
    let some expected := expected | do
      printLine (.test .changed) (at_ ++ [("path", Json.str path.toString), ("line", Json.num 1),
        ("expected", Json.null), ("actual", Json.str (lines.headD ""))])
    let n := max expected.length lines.length
    match (List.range n).find? fun i => expected[i]? != lines[i]? with
    | none => printLine (.test .passed) at_
    | some i =>
      let text (l : Option String) : Json := (l.map Json.str).getD Json.null
      printLine (.test .changed) (at_ ++ [("path", Json.str path.toString), ("line", Json.num ((i + 1 : Nat) : Int)),
        ("expected", text expected[i]?), ("actual", text lines[i]?)])

def test (root path : String) (update : Bool) : Cmd Unit := do
  let some c ← loadSpec root path | return
  if c.spec.services.all (·.scenarios.isEmpty) then
    return ← printLine (.usage .arguments)
      [("message", Json.str s!"{root} lists no scenario, so test has nothing to compare")]
  for ⟨v, hv⟩ in c.spec.services.attach do
    for sc in v.scenarios do
      testScenario c v hv sc update

/-- Reads the lines of a trace after its header, each with its line number, and the service it names. -/
def readTrace (spec : SpecV) (text : String) : Except (Nat × TraceFileError) ((_ : ServiceV) × List (Nat × Line)) := do
  let raw := (text.splitOn "\n").zipIdx.filterMap fun (l, k) => if l.isEmpty then none else some (k + 1, l)
  let (n, first) :: rest := raw | throw (1, .empty)
  let some service := (Wire.parse first).toOption.bind headerService? | throw (n, .noHeader)
  let some v := spec.services.find? (·.name == service) | throw (n, .unknownService service)
  if rest.isEmpty then throw (n, .headerOnly)
  let lines ← rest.mapM fun (k, l) => match Wire.parse l with
    | .ok w => match Line.ofWire w with
      | .ok line => pure (k, line)
      | .error e => throw (k, .notTraceLine e)
    | .error e => throw (k, .notJson e)
  pure ⟨v, lines⟩

def verify (root dir path : String) : Cmd Unit := do
  match ← loadSpec root path with
  | none => pure ()
  | some c =>
    let files := (← System.FilePath.walkDir dir).toList.filter (·.extension == some "jsonl") |>.mergeSort
      fun a b => a.toString ≤ b.toString
    if files.isEmpty then
      return ← printLine (.usage .arguments)
        [("message", Json.str s!"{dir} holds no .jsonl file, so verify has no trace to compare")]
    for file in files do
      let at_ := ("trace", Json.str file.toString)
      let text ← IO.FS.readFile file
      match readTrace c.spec text with
      | .error (n, e) =>
        printLine .traceInvalid ([at_, ("line", Json.num n)] ++ e.fields)
      | .ok ⟨v, lines⟩ =>
        match replayAt c.T v lines with
        | .passed => printLine .verifyPassed [at_]
        | .differs n expected actual =>
          let texts (ws : List Wire) := Json.arr (ws.map (Json.str ·.text)).toArray
          printLine .verifyDiffers [at_, ("line", Json.num n), ("cause", Json.str "window"), ("expected", texts expected),
            ("actual", texts actual)]
        | .refused n w =>
          printLine .verifyDiffers ([at_, ("line", Json.num n)] ++ w.fields)
        | .invalid n w =>
          printLine .traceInvalid ([at_, ("line", Json.num n)] ++ w.fields)
        | .fault n f =>
          printLine (.fault f.kind) ([at_, ("line", Json.num n)] ++ f.fields)
        | .limit n =>
          let why := "verify ran out of tries to bind the trace's names to the spec's ids, and no binding read every \
            window"
          printLine (.undecided .limit) [at_, ("line", Json.num n), ("limit", Json.str why), ("tries", Json.num tryCap)]

end Tazuna.Cli
