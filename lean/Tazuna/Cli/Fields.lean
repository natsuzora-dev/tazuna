import Tazuna.Cli.LineOf

/-! The values of line fields rendered from the engine's types: faults and halts, targets and input kinds,
assumptions, bounds and scope, trace errors and explored values. A field's key and shape are `LineField.spec`'s; an
emitter adds its scalar fields (names, counts) inline, and `printLine` checks the whole line against its kind. -/

namespace Tazuna

open Trace (Wire)

def nameSet (ns : List String) : List String := (ns.mergeSort (· ≤ ·)).eraseDups

def Ir.InvariantRule.set (bs : List Ir.InvariantRule) : List Ir.InvariantRule :=
  let le (a b : Ir.InvariantRule) : Bool := match a.machine, b.machine with
    | none, some _ => true
    | some _, none => false
    | none, none => a.rule ≤ b.rule
    | some m, some m' => m < m' || (m == m' && a.rule ≤ b.rule)
  (bs.mergeSort le).eraseDups

def Ir.InvariantRule.json (b : Ir.InvariantRule) : Wire :=
  LineField.object ((b.machine.map ((.machine, Wire.str ·))).toList ++ [(.rule, Wire.str b.rule)])

/-- Rules by name, each once and in byte order, as objects as an invariant's are. -/
def rulesJson (ns : List String) : Wire := Wire.arr ((nameSet ns).map fun r => LineField.object [(.rule, Wire.str r)])

def Ir.Inadmissible.fields (w : Ir.Inadmissible) : LineFields :=
  (.cause, Wire.str w.tag.name) :: match w with
    | .callers => []
    | .rules rs => [(.rules, rulesJson rs)]

def Ir.NotEnabled.fields (w : Ir.NotEnabled) : LineFields :=
  (.cause, Wire.str w.tag.name) :: match w with
    | .answerBreaks | .unmatched | .clockBackwards | .timerNotDue | .timerLate => []

def Ir.Unaccepted.fields : Ir.Unaccepted → LineFields
  | .inadmissible w => w.fields
  | w => [(.cause, Wire.str w.tag.name)]

def Ir.Fault.fields : Ir.Fault → LineFields
  | .invariant bs => [(.rules, Wire.arr ((Ir.InvariantRule.set bs).map (·.json)))]
  | .ensures c rs => [(.command, Wire.str c), (.rules, rulesJson rs)]
  | .cascadeLimit => []
  | .invalidEffect n w => (.request, Wire.str n) :: w.fields

def Ir.Halt.json (h : Ir.Halt) : Wire :=
  LineField.object ((.tag, Wire.str h.tag.name) :: match h with
    | .answered _ | .rejected _ => []
    | .invalid w => w.fields
    | .refused w => w.fields
    | .fault f => (.fault, Wire.str f.kind.name) :: f.fields)

def Ir.Outcome.json : Ir.Outcome → Wire
  | .accepted => LineField.object [(.tag, Wire.str Ir.Outcome.Tag.accepted.name)]
  | .halted h => h.json

end Tazuna

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace Tazuna.Explore

def Assumed.json (a : Assumed) : Wire :=
  let about : LineFields := match a with
    | .run _ | .inputsOneAtATime | .timeOnClockLines | .stateDurable => []
    | .timerLate m ms => [(.machine, .str m), (.lateBy, Wire.num ms)]
    | .timerUnbounded m => [(.machine, .str m)]
    | .invariantTaken m r => (m.map ((.machine, Wire.str ·))).toList ++ [(.rule, .str r)]
  LineField.object ([(.tag, .str a.tagName)] ++ about ++ [(.checkedBy, .str a.checkedBy.ctorName)])

def assumesField (as : List Assumed) : LineField × Wire :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  let le (a b : Assumed) : Bool := compare a.key b.key != .gt
  (.assumes, Wire.arr (((as.mergeSort le).map Assumed.json).eraseDups))

def writtenFields {r : Ty} (b : BoundsV r) : LineFields :=
  [(.bounds, LineField.object [(.atMost, Wire.num b.atMostNat), (.except, Wire.arr (b.except.map fun c =>
    LineField.object [(match c.of with
      | .instances m _ _ => (.machine, Wire.str m)
      | col => (.field, Wire.arr (col.reads.toList.map Wire.str))), (.atMost, Wire.num c.atMostNat)]))])]

structure RunModel where
  name : String
  model : ModelV

def RunModel.field (m : RunModel) (values : LineFields) : LineField × Wire :=
  (.scope, LineField.object ((.model, Wire.str m.name) :: values))

def RunModel.undecided (m : RunModel) (k : Kind) (fields : LineFields) : LineFields :=
  if limitScoped.any (·.name == k.name) then fields ++ [m.field [(.resourceLimit, Wire.num m.model.resourceLimit)]]
  else fields

def variantField : Option String → LineFields
  | some k => [(.variant, .str k)]
  | none => []

def _root_.Tazuna.Ir.FaultTarget.json (g : FaultTarget) : Wire :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .invariant m r => (m.map ((.machine, Wire.str ·))).toList ++ [(.rule, .str r)]
    | .ensures c r => [(.command, .str c), (.rule, .str r)]
    | .cascade => []
    | .effect c => [(.request, .str c)])

def _root_.Tazuna.Ir.BehaviorTarget.json (g : BehaviorTarget) : Wire :=
  LineField.object ((.tag, .str g.tag.name) :: match g with
    | .accepted c => [(.command, .str c)]
    | .rejected c k => (.command, .str c) :: variantField k
    | .invalidCaller q => [(.request, .str q)]
    | .invalid q r => [(.request, .str q), (.rule, .str r)]
    | .answered q => [(.query, .str q)]
    | .event k => variantField k
    | .request x n => [(.external, .str x), (.name, .str n)])

def _root_.Tazuna.Ir.InputKind.json (k : InputKind) : Wire :=
  LineField.object ((.tag, .str k.tag.name) :: match k with
    | .command n v | .query n v => (.name, .str n) :: variantField v
    | .answer x n v => [(.external, .str x), (.name, .str n)] ++ variantField v
    | .event o n v => [(.source, .str o), (.name, .str n)] ++ variantField v
    | .clock m => (m.map ((.machine, Wire.str ·))).toList)

def InputStep.json : InputStep → Wire
  | .command n => LineField.object [(.tag, .str InputStep.Tag.command.name), (.name, .str n)]
  | .answer x n r p d => LineField.object ([(.tag, .str InputStep.Tag.answer.name), (.external, .str x), (.name, .str n),
    (.requester, .str r), (.payload, .str p)] ++ (d.map ((.digest, Wire.str ·))).toList)
  | .event o n => LineField.object [(.tag, .str InputStep.Tag.event.name), (.source, .str o), (.name, .str n)]
  | .clock m => LineField.object ([(.tag, .str InputStep.Tag.clock.name)] ++ (m.map ((.machine, Wire.str ·))).toList)

def Target.json : Target → Wire
  | .fault g => g.json
  | .response n => LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n)]
  | .behavior g => g.json
  | .pair a b => LineField.object [(.tag, .str Target.Tag.pair.name), (.firstInput, a.json), (.secondInput, b.json)]

/-- The target as a line names it: a response with its `within`, read off the service's response of its name, which
every response target has (`serviceItems` makes one per response). -/
def targetField (v : ServiceV) (t : Target) : Except String (LineField × Wire) :=
  match t with
  | .response n => match v.responses.find? (·.name == n) with
    | some r => .ok (.target,
      LineField.object [(.tag, .str Target.Tag.response.name), (.response, .str n), (.within, Wire.num r.within)])
    | none => .error s!"service {v.name} has no response {n}, which a target names"
  | .fault _ | .behavior _ | .pair .. => .ok (.target, t.json)

/-- A target-level line's target and its key, which `--only` keeps the line by. -/
def targetFields (v : ServiceV) (t : Target) : Except String LineFields :=
  return [← targetField v t, (.only, Wire.str (targetKey v.name t))]

def fieldPath (path : String) : Wire := Wire.arr ((path.splitOn ".").map Wire.str)

def sourcesJson {α : Type} (wire : α → Wire) (path ty : String) (s : Sources α) : Wire :=
  LineField.object [(.field, fieldPath path), (.type, Wire.str ty),
    (.boundaries, Wire.arr (s.boundaries.map wire)),
    (.modelValues, Wire.arr (s.model.map wire))]

def _root_.Tazuna.Explore.FieldValues.json : FieldValues → Wire
  | .ints path s => sourcesJson Wire.num path "Int" s
  | .strs path s => sourcesJson (fun x => Wire.str x.1) path "String" s
  | .dates path s => sourcesJson Wire.num path "Date" s

end Tazuna.Cli

namespace Tazuna.LineOf

/-- A `Usage` line, which says what went wrong in its message. -/
def usage : (k : UsageKind) → String → LineOf (.usage k)
  | .arguments, m => line% (.usage .arguments) { message := m }
  | .system, m => line% (.usage .system) { message := m }

/-- The line that says the engine has a bug, as its message says. -/
def internalEngine (message : String) : LineOf (.internal .engine) := line% (.internal .engine) { message := message }

/-- The `Engine.version` line of the version `v`, which the engine prints run with no arguments and the launcher
compares with its own version. -/
def version (v : String) : LineOf .engineVersion := line% .engineVersion { version := v }

def checkPassed (service : String) : LineOf .checkPassed := line% .checkPassed { service := service }

theorem illegal_slots {k : Ir.Illegal} (h : k ≠ .minimum) : (Kind.illegal k).info.slots = [Slot.req .message] := by
  cases k <;> first | exact absurd rfl h | rfl

/-- The line of an Illegal kind other than `minimum`, which says what is wrong in its message. -/
def illegal (k : Ir.Illegal) (h : k ≠ .minimum) (message : String) : LineOf (.illegal k) :=
  cast (congrArg (Universe.SlotsEl _ _ []) (illegal_slots h).symm)
    (obj% (.obj [Slot.req .message]) { message := message })

def minimum (place number : String) (value least : Int) : LineOf (.illegal .minimum) :=
  line% (.illegal .minimum) { «where» := place, number := number, value := value, least := least }

def engineRestrictedSlots : List Slot := [Slot.opt .file "where the IR names the module's file"] ++ position ++
  [Slot.req .message]

theorem restricted_slots {k : Restricted} (h : k.byEngine = true) :
    (Kind.restricted k).info.slots = engineRestrictedSlots := by
  cases k <;> first | rfl | simp [Restricted.byEngine, Restricted.reporter] at h

/-- The line of a Restricted kind the engine reports, at the place the IR names. -/
def restricted (k : Restricted) (h : k.byEngine = true) (file : Option String) (pos : Option Ir.Surface.At)
    (message : String) : LineOf (.restricted k) :=
  cast (congrArg (Universe.SlotsEl _ _ []) (restricted_slots h).symm)
    (obj% (.obj engineRestrictedSlots) { file := file, line := pos.map fun p => (p.line : Int),
      col := pos.map fun p => (p.col : Int), message := message })

def invalidIr (file : Option String) (pos : Option Ir.Surface.At) (message : String) :
    LineOf (.internal .invalidIr) :=
  line% (.internal .invalidIr) { file := file, line := pos.map fun p => (p.line : Int),
    col := pos.map fun p => (p.col : Int), message := message }

open Cli

variable {n : Nat} {k : Kind}

/-- Rules by name, each once and in byte order, as objects as an invariant's are. -/
def rulesOf (ns : List String) : FieldEl n 2 k (.list ruleShape) :=
  (nameSet ns).map fun r => obj% ruleShape { rule := r }

def invariantRules (bs : List Ir.InvariantRule) : FieldEl n 2 k (.list ruleShape) :=
  (Ir.InvariantRule.set bs).map fun b => obj% ruleShape { rule := b.rule, machine := b.machine }

def checkedBy (c : CheckedBy) : {t // t ∈ CheckedBy.ctorNames} := ⟨c.ctorName, by cases c <;> decide⟩

def assumed (a : Assumed) : FieldEl n 2 k assumedShape :=
  match a with
  | .run .idsShownBeforeUse => obj% assumedShape "idsShownBeforeUse" { checkedBy := checkedBy a.checkedBy }
  | .run .stepsTaken => obj% assumedShape "stepsTaken" { checkedBy := checkedBy a.checkedBy }
  | .run .stepsBeforeLastTaken => obj% assumedShape "stepsBeforeLastTaken" { checkedBy := checkedBy a.checkedBy }
  | .run .lastStepTaken => obj% assumedShape "lastStepTaken" { checkedBy := checkedBy a.checkedBy }
  | .timerLate m ms => obj% assumedShape "timerLate" { machine := m, lateBy := ms, checkedBy := checkedBy a.checkedBy }
  | .timerUnbounded m => obj% assumedShape "timerUnbounded" { machine := m, checkedBy := checkedBy a.checkedBy }
  | .invariantTaken m r =>
    obj% assumedShape "invariantTaken" { machine := m, rule := r, checkedBy := checkedBy a.checkedBy }
  | .inputsOneAtATime => obj% assumedShape "inputsOneAtATime" { checkedBy := checkedBy a.checkedBy }
  | .timeOnClockLines => obj% assumedShape "timeOnClockLines" { checkedBy := checkedBy a.checkedBy }
  | .stateDurable => obj% assumedShape "stateDurable" { checkedBy := checkedBy a.checkedBy }

/-- What a verdict assumes, each once, sorted by `Assumed.key`. -/
def assumes (as : List Assumed) : FieldEl n 2 k (.list assumedShape) :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  ((as.mergeSort fun a b => compare a.key b.key != .gt).eraseDups).map assumed

/-- Where a fault was found: a scenario's step, or a trace's line. -/
inductive FaultAt where
  | step (service scenario : String) (step : Int)
  | traceLine (file : String) (line : Int)

def FaultAt.service : FaultAt → Option String
  | .step s _ _ => some s
  | .traceLine .. => none

def FaultAt.scenarioName : FaultAt → Option String
  | .step _ s _ => some s
  | .traceLine .. => none

def FaultAt.scenarioStep : FaultAt → Option Int
  | .step _ _ k => some k
  | .traceLine .. => none

def FaultAt.file : FaultAt → Option String
  | .traceLine f _ => some f
  | .step .. => none

def FaultAt.line : FaultAt → Option Int
  | .traceLine _ l => some l
  | .step .. => none

def fault (a : FaultAt) : (f : Ir.Fault) → LineOf (.fault f.kind)
  | .invariant bs => line% (.fault .invariant) { service := a.service, scenario := a.scenarioName,
      scenarioStep := a.scenarioStep, trace := a.file, line := a.line, rules := invariantRules bs }
  | .ensures c rs => line% (.fault .ensures) { service := a.service, scenario := a.scenarioName,
      scenarioStep := a.scenarioStep, trace := a.file, line := a.line, command := c, rules := rulesOf rs }
  | .cascadeLimit => line% (.fault .cascadeLimit) { service := a.service, scenario := a.scenarioName,
      scenarioStep := a.scenarioStep, trace := a.file, line := a.line }
  | .invalidEffect r (.inadmissible (.rules rs)) => line% (.fault .invalidEffect) { service := a.service,
      scenario := a.scenarioName, scenarioStep := a.scenarioStep, trace := a.file, line := a.line, request := r,
      cause := ⟨Ir.Inadmissible.Tag.rules.name, by decide⟩, rules := rulesOf rs }
  | .invalidEffect r (.inadmissible .callers) => line% (.fault .invalidEffect) { service := a.service,
      scenario := a.scenarioName, scenarioStep := a.scenarioStep, trace := a.file, line := a.line, request := r,
      cause := ⟨Ir.Inadmissible.Tag.callers.name, by decide⟩ }
  | .invalidEffect r .unlisted => line% (.fault .invalidEffect) { service := a.service,
      scenario := a.scenarioName, scenarioStep := a.scenarioStep, trace := a.file, line := a.line, request := r,
      cause := ⟨Ir.Unaccepted.Tag.unlisted.name, by decide⟩ }
  | .invalidEffect r .undeclared => line% (.fault .invalidEffect) { service := a.service,
      scenario := a.scenarioName, scenarioStep := a.scenarioStep, trace := a.file, line := a.line, request := r,
      cause := ⟨Ir.Unaccepted.Tag.undeclared.name, by decide⟩ }

def badStep (service scenario : String) (step : Int) : Trace.BadStep → LineOf (.test .badStep)
  | .unlisted what name => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
      cause := ⟨Trace.BadStep.Tag.unlisted.name, by decide⟩, what := ⟨what.ctorName, by cases what <;> decide⟩, handle := name }
  | .otherType what name => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
      cause := ⟨Trace.BadStep.Tag.otherType.name, by decide⟩, what := ⟨what.ctorName, by cases what <;> decide⟩, handle := name }
  | .pendingMatches name count => line% (.test .badStep) { service := service, scenario := scenario,
      scenarioStep := step, cause := ⟨Trace.BadStep.Tag.pendingMatches.name, by decide⟩, handle := name,
      count := (count : Int) }
  | .negativeWait ms => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
      cause := ⟨Trace.BadStep.Tag.negativeWait.name, by decide⟩, ms := ms }
  | .refused w => match w with
    | .unmatched => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
        cause := ⟨Ir.NotEnabled.Tag.unmatched.name, by decide⟩ }
    | .answerBreaks => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
        cause := ⟨Ir.NotEnabled.Tag.answerBreaks.name, by decide⟩ }
    | .clockBackwards => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
        cause := ⟨Ir.NotEnabled.Tag.clockBackwards.name, by decide⟩ }
    | .timerNotDue => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
        cause := ⟨Ir.NotEnabled.Tag.timerNotDue.name, by decide⟩ }
    | .timerLate => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
        cause := ⟨Ir.NotEnabled.Tag.timerLate.name, by decide⟩ }
  | .unshownId => line% (.test .badStep) { service := service, scenario := scenario, scenarioStep := step,
      cause := ⟨Trace.BadStep.Tag.unshownId.name, by decide⟩ }

def budgetWithin (model : String) (m : Ir.Measure) (spent budget : Int) : LineOf .budgetWithin :=
  line% .budgetWithin { model := model, measure := ⟨m.name, by cases m <;> decide⟩, spent := spent, budget := budget }

def budgetOver (model : String) (m : Ir.Measure) (spent budget : Int) : LineOf .budgetOver :=
  line% .budgetOver { model := model, measure := ⟨m.name, by cases m <;> decide⟩, spent := spent, budget := budget }

def testPassed (service scenario : String) : LineOf (.test .passed) :=
  line% (.test .passed) { service := service, scenario := scenario }

def testWritten (service scenario snapshot : String) : LineOf (.test .written) :=
  line% (.test .written) { service := service, scenario := scenario, snapshot := snapshot }

/-- Where the run's trace and the snapshot first differ: line `line`, each side's line there if it has one. -/
def testChanged (service scenario snapshot : String) (line : Int) (expected actual : Option String) :
    LineOf (.test .changed) :=
  line% (.test .changed) { service := service, scenario := scenario, snapshot := snapshot, line := line,
    expected := expected.toList, actual := actual.toList }

def verifyPassed (file : String) : LineOf .verifyPassed :=
  line% .verifyPassed { trace := file, assumes := assumes verifyAssumes }

def differsWindow (file : String) (line : Int) (expected actual : List Trace.Wire) : LineOf .verifyDiffers :=
  line% .verifyDiffers { trace := file, line := line, cause := ⟨windowTag, by decide⟩,
    expected := expected.map (·.print), actual := actual.map (·.print), assumes := assumes verifyAssumes }

def differsRefused (file : String) (line : Int) : Ir.NotEnabled → LineOf .verifyDiffers
    | .unmatched => line% .verifyDiffers { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.unmatched.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .answerBreaks => line% .verifyDiffers { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.answerBreaks.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .clockBackwards => line% .verifyDiffers { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.clockBackwards.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .timerNotDue => line% .verifyDiffers { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.timerNotDue.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .timerLate => line% .verifyDiffers { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.timerLate.name, by decide⟩,
        assumes := assumes verifyAssumes }

def tryLimit (file : String) (line : Int) (model : String) (tries : Int) : LineOf (.undecided .tryLimit) :=
  line% (.undecided .tryLimit) { trace := file, line := line, scope := obj% scopeShape { model := model, tries := tries } }

def unread (file : String) (line : Int) : Trace.Unread → LineOf .traceInvalid
  | .unlisted what name => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.unlisted.name, by decide⟩, what := ⟨what.ctorName, by cases what <;> decide⟩,
      handle := name }
  | .notType part name => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.notType.name, by decide⟩, part := ⟨part.ctorName, by cases part <;> decide⟩,
      handle := name }
  | .wideString str => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.wideString.name, by decide⟩, string := str }
  | .unshownId name => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.unshownId.name, by decide⟩, fresh := name }
  | .time t now => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.time.name, by decide⟩, time := t, now := now }
  | .outLine => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.outLine.name, by decide⟩ }

def traceFileError (file : String) (line : Int) : TraceFileError → LineOf .traceInvalid
  | .notTraceLine .notObject => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.notObject.name, by decide⟩ }
  | .notTraceLine (.missingKey k) => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.missingKey.name, by decide⟩, key := k }
  | .notTraceLine (.extraKey k) => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.extraKey.name, by decide⟩, key := k }
  | .notTraceLine (.keyType k t) => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.keyType.name, by decide⟩, key := k, jsonType := t }
  | .notTraceLine (.unknownTag k v) => line% .traceInvalid { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.unknownTag.name, by decide⟩, key := k, held := v }
  | .otherFormat f => line% .traceInvalid { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.otherFormat.name, by decide⟩, format := f, reads := (Trace.formatVersion : Int) }
  | .unknownService name => line% .traceInvalid { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.unknownService.name, by decide⟩, service := name }
  | .notJson m => line% .traceInvalid { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.notJson.name, by decide⟩, message := m }
  | .empty => line% .traceInvalid { trace := file, line := line, cause := ⟨TraceFileError.Tag.empty.name, by decide⟩ }
  | .noHeader => line% .traceInvalid { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.noHeader.name, by decide⟩ }
  | .headerOnly => line% .traceInvalid { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.headerOnly.name, by decide⟩ }

end Tazuna.LineOf

namespace Tazuna

/-- A line of some kind. -/
abbrev AnyLine := (kind : Kind) × LineOf kind

/-- A kind whose line, as check prints it for a gap, says what is wrong in its message alone. -/
inductive MessageKind where
  | restricted (k : Restricted) (h : k.byEngine = true)
  | illegal (k : Ir.Illegal) (h : k ≠ .minimum)

def MessageKind.line (message : String) : MessageKind → AnyLine
  | .restricted k h => ⟨_, LineOf.restricted k h none none message⟩
  | .illegal k h => ⟨_, LineOf.illegal k h message⟩

end Tazuna
