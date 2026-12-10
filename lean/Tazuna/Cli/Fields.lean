import Tazuna.Cli.LineOf

/-! Each kind's lines built from the engine's types, through `line%`: faults and halts, targets and input kinds,
assumptions, bounds and scope, trace errors and explored values, each a value of its field's shape. -/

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

end Tazuna

namespace Tazuna.Cli

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace Tazuna.Explore

structure RunModel where
  name : String
  model : ModelV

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

theorem illegal_slots {k : Ir.Illegal} (h : k.messageOnly = true) : (Kind.illegal k).info.slots = [Slot.req .message] := by
  cases k <;> first | rfl | simp [Ir.Illegal.messageOnly] at h

/-- The line of an Illegal kind that says what is wrong in its message. -/
def illegal (k : Ir.Illegal) (h : k.messageOnly = true) (message : String) : LineOf (.illegal k) :=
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

/-- The line that refuses a spec whose initial state breaks the service's invariants `rules`. -/
def initialInvariant (service : String) (rules : List String) : LineOf (.illegal .initialInvariant) :=
  line% (.illegal .initialInvariant) { service := service, rules := rulesOf rules }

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
  | .stepsWithinBounds why => obj% assumedShape "stepsWithinBounds"
    { why := ⟨why.ctorName, by cases why <;> decide⟩, checkedBy := checkedBy a.checkedBy }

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
  | .invalidEffect r rs => line% (.fault .invalidEffect) { service := a.service,
      scenario := a.scenarioName, scenarioStep := a.scenarioStep, trace := a.file, line := a.line, request := r,
      cause := ⟨Ir.Inadmissible.Tag.rules.name, by decide⟩, rules := rulesOf rs }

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

def tryLimit (file : String) (line : Int) (model : String) (tries : Int) : LineOf .tryLimit :=
  line% .tryLimit { trace := file, line := line, scope := obj% scopeShape { model := model, tries := tries } }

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

def inputKind (i : Ir.InputKind) : FieldEl n 2 k inputKindShape :=
  match i with
  | .command nm v => obj% inputKindShape "command" { name := nm, variant := v }
  | .query nm v => obj% inputKindShape "query" { name := nm, variant := v }
  | .answer x nm v => obj% inputKindShape "answer" { external := x, name := nm, variant := v }
  | .event o nm v => obj% inputKindShape "event" { source := o, name := nm, variant := v }
  | .clock m => obj% inputKindShape "clock" { machine := m }

def step (s : InputStep) : FieldEl n 2 k stepShape :=
  match s with
  | .command nm => obj% stepShape "command" { name := nm }
  | .answer x nm r p d => obj% stepShape "answer" { external := x, name := nm, requester := r, payload := p, digest := d }
  | .event o nm => obj% stepShape "event" { source := o, name := nm }
  | .clock m => obj% stepShape "clock" { machine := m }

/-- The target as a line names it; `within` is a response's time limit, which no other target reads. -/
def target (t : Target) (within : Int) : FieldEl n 3 k targetShape :=
  match t with
  | .fault (.invariant m r) => obj% targetShape "invariant" { machine := m, rule := r }
  | .fault (.ensures c r) => obj% targetShape "ensures" { command := c, rule := r }
  | .fault .cascade => obj% targetShape "cascade" {}
  | .fault (.effect c) => obj% targetShape "effect" { request := c }
  | .response nm => obj% targetShape "response" { response := nm, within := within }
  | .behavior (.accepted c) => obj% targetShape "accepted" { command := c }
  | .behavior (.rejected c v) => obj% targetShape "rejected" { command := c, variant := v }
  | .behavior (.invalidCaller q) => obj% targetShape "invalidCaller" { request := q }
  | .behavior (.invalid q r) => obj% targetShape "invalid" { request := q, rule := r }
  | .behavior (.answered q) => obj% targetShape "answered" { query := q }
  | .behavior (.event v) => obj% targetShape "event" { variant := v }
  | .behavior (.request x nm) => obj% targetShape "request" { external := x, name := nm }

/-- How a step ended. -/
def outcome (o : Ir.Outcome) : FieldEl n 3 k outcomeShape :=
  match o with
  | .accepted => obj% outcomeShape "accepted" {}
  | .halted (.answered _) => obj% outcomeShape "answered" {}
  | .halted (.rejected _) => obj% outcomeShape "rejected" {}
  | .halted (.invalid .callers) => obj% outcomeShape "invalid" { cause := ⟨"callers", by decide⟩ }
  | .halted (.invalid (.rules rs)) => obj% outcomeShape "invalid" { cause := ⟨"rules", by decide⟩, rules := rulesOf rs }
  | .halted (.refused w) => obj% outcomeShape "refused" { cause := ⟨w.tag.name, by cases w <;> decide⟩ }
  | .halted (.fault (.invariant bs)) =>
    obj% outcomeShape "fault" { fault := ⟨"invariant", by decide⟩, rules := invariantRules bs }
  | .halted (.fault (.ensures c rs)) =>
    obj% outcomeShape "fault" { fault := ⟨"ensures", by decide⟩, command := c, rules := rulesOf rs }
  | .halted (.fault .cascadeLimit) => obj% outcomeShape "fault" { fault := ⟨"cascadeLimit", by decide⟩ }
  | .halted (.fault (.invalidEffect r rs)) => obj% outcomeShape "fault"
    { fault := ⟨"invalidEffect", by decide⟩, request := r, cause := ⟨"rules", by decide⟩, rules := rulesOf rs }

/-- The written bounds a verdict speaks of. -/
def bounds {r : Ir.Ty} (b : Ir.BoundsV r) : FieldEl n 3 k (LineField.spec .bounds).shape :=
  obj% (LineField.spec .bounds).shape { atMost := (b.atMostNat : Int), «except» := b.except.map fun c =>
    match c.of with
    | .instances m _ _ => obj% (LineField.spec .except).shape { machine := some m, atMost := (c.atMostNat : Int) }
    | col => obj% (LineField.spec .except).shape { field := some col.reads.toList, atMost := (c.atMostNat : Int) } }

theorem outcome_after (k : Kind) (o : Ir.Outcome) (rest : Before) :
    Slot.mode k ((LineField.outcome, some ((Universe.upTo (n + 3)).render k none outcomeShape (outcome o))) :: rest)
      ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
        ([.outcome, .fault], [FaultKind.invariant.name])], none⟩ =
      bif o.settles then .present else .absent := by
  cases o with
  | accepted => rfl
  | halted h => cases h with
    | fault f => cases f with
      | invalidEffect r rs => rfl
      | _ => rfl
    | invalid w => cases w <;> rfl
    | _ => rfl

/-- A target line's head: its service, its target, and the key `--only` keeps it by. -/
structure Aim where
  service : String
  target : Target
  /-- The response's time limit, for a response target; no other target reads it. -/
  within : Int
  only : String

/-- Explore's caps, which its lines' scope names. -/
structure ExploreCaps where
  model : String
  exploreDepth : Int
  exploreStates : Int
  itemsAtMost : Int
  waits : List Int

def exploreScope {r : Ir.Ty} (caps : ExploreCaps) (b : Ir.BoundsV r) : FieldEl n 4 .exploreCoverage scopeShape :=
  obj% scopeShape { model := caps.model, bounds := bounds b, exploreDepth := caps.exploreDepth,
    exploreStates := caps.exploreStates, itemsAtMost := caps.itemsAtMost, waits := caps.waits }

/-- The target kinds whose lines name the scope. -/
inductive Scoped where
  | holds | undecided | unreachable | notFound

def Scoped.kind : Scoped → Kind
  | .holds => .target .holds
  | .undecided => .target .undecided
  | .unreachable => .target .unreachable
  | .notFound => .target .notFound

def targetScope {r : Ir.Ty} (model : String) (b : Ir.BoundsV r) (e : Scoped) : FieldEl n 4 e.kind scopeShape :=
  obj% scopeShape by cases e <;> rfl { model := model, bounds := bounds b }

def stopped (s : Explore.Stopped) : {t // t ∈ Explore.Stopped.Tag.all.map (·.name)} :=
  ⟨s.name, by cases s <;> decide⟩

def timeUse (u : Ir.TimeUse) : {t // t ∈ Ir.TimeUse.Tag.all.map (·.name)} := ⟨u.name, by cases u <;> decide⟩

def fieldPath (path : String) : List String := path.splitOn "."

def sources {α : Type} (wire : α → Trace.CanonicalWire) (path ty : String) (s : Explore.Sources α) :
    FieldEl n 2 k (.obj (Shape.slotsAt inputFieldsShape none)) :=
  obj% inputFieldsShape { field := fieldPath path, type := ty, boundaries := some (s.boundaries.map wire),
    modelValues := some (s.model.map wire) }

def fieldValues : Explore.FieldValues → FieldEl n 2 k (.obj (Shape.slotsAt inputFieldsShape none))
  | .ints path s => sources .num path "Int" s
  | .strs path s => sources (.str ·.1) path "String" s
  | .dates path s => sources .num path "Date" s

/-- What explore covered of the scope. -/
def coverage (values : List (Ir.InputKind × List Explore.FieldValues × Nat)) (c : Explore.Coverage) (uses : List Ir.TimeUse) : FieldEl n 4 k coverageShape :=
  obj% coverageShape { depth := (c.depth : Int), stopped := stopped c.stopped,
    values := values.map fun (i, fs, ids) => obj% (LineField.spec .values).shape
      { inputKind := inputKind i, inputFields := fs.map fieldValues, outsideIds := (ids : Int) },
    uncoveredTimes := uses.map timeUse }

/-- The line that refuses a model leaving the input kind `kind` of `service` with the fields `fields`, each by its path
and type, that take no value. -/
def valuesMissing (model service : String) (kind : Ir.InputKind) (fields : List (String × String)) :
    LineOf (.illegal .valuesMissing) :=
  line% (.illegal .valuesMissing) { model := model, service := service, inputKind := inputKind kind,
    inputFields := fields.map fun (path, ty) => obj% inputFieldsShape { field := fieldPath path, type := ty } }

def exploreCoverage {r : Ir.Ty} (service : String) (caps : ExploreCaps) (b : Ir.BoundsV r)
    (cov : FieldEl 4 4 .exploreCoverage coverageShape) (states : List Nat) (transitions : Nat)
    (reached : List (Ir.InputKind × Ir.InputKind × String × Nat)) (unreached : List (Ir.InputKind × Ir.InputKind))
    (as : List Assumed) : LineOf .exploreCoverage :=
  line% .exploreCoverage { service := service, scope := exploreScope caps b, coverage := cov,
    pairsReached := reached.map fun (a, b, trace, steps) => obj% (LineField.spec .pairsReached).shape
      { firstInput := inputKind a, secondInput := inputKind b, trace := trace, steps := (steps : Int) },
    pairsUnreached := unreached.map fun (a, b) => obj% (LineField.spec .pairsUnreached).shape
      { firstInput := inputKind a, secondInput := inputKind b }, assumes := assumes as,
    states := states.map fun (s : Nat) => (s : Int), transitions := (transitions : Int) }

/-- What a run explore met of the target ends in, as its line reads it: the fault, for a fault target; nothing else. -/
@[reducible] def _root_.Tazuna.Cli.Target.MetFault : Target → Type
  | .fault _ => Ir.Fault
  | _ => Unit

/-- Why a question has no answer: the solver gave up, or Lean did not take its model. -/
inductive Undecided where
  | unknown (cause : Smt.Unknown)
  | unreadModel (gap : String)

def unknownCause (c : Smt.Unknown) : {t // t ∈ Smt.Unknown.Tag.all.map (·.name)} := ⟨c.name, by cases c <;> decide⟩

/-- A counterexample to induction: the state and input of a step that breaks the target, and how it ends. -/
structure Cex where
  state : Trace.CanonicalWire
  input : Trace.CanonicalWire
  outcome : Ir.Outcome
  /-- The state the step reaches before its invariant check, which it reaches exactly where its outcome says so
  (`step_settled`, `settled_of_settles`). -/
  after : outcome.settles = true → Trace.CanonicalWire
  out : List Trace.CanonicalWire

def breakPart (p : Ir.ResponseV.Part) : {t // t ∈ Ir.ResponseV.Part.Tag.all.map (·.name)} :=
  ⟨p.tag.name, by cases p <;> decide⟩

/-- A stage that looked for a run of a target and found none, with the range it looked in. -/
inductive Looked where
  | explored (caps : ExploreCaps) (assumes : List Assumed)
  | searched (stepsAtMost : Nat) (assumes : List Assumed)

def looked (l : Looked) : FieldEl n 3 k lookedShape :=
  match l with
  | .explored c as => obj% lookedShape "explore" { exploreDepth := c.exploreDepth, exploreStates := c.exploreStates,
      itemsAtMost := c.itemsAtMost, waits := c.waits, assumes := assumes as }
  | .searched m as => obj% lookedShape "search" { stepsAtMost := (m : Int), assumes := assumes as }

/-- The stage whose question has no answer. -/
inductive Asker where
  | prove | search

def Asker.name : Asker → {t // t ∈ askers}
  | .prove => ⟨"prove", by decide⟩
  | .search => ⟨"search", by decide⟩

/-- Why the stages settled nothing of a target. -/
inductive Open where
  /-- A counterexample to induction at the input kind's step `step`, and for a response the trigger whose deadline
  the step lets go, where it is waiting, and the parts it breaks. -/
  | notInductive (kind : Ir.InputKind) (step : InputStep) (cex : Cex) (trigger : Option Trace.CanonicalWire)
    (breaks : Option (List Ir.ResponseV.Part))
  | noAnswerAtStep (kind : Ir.InputKind) (step : InputStep) (cause : Smt.Unknown)
  | noAnswer (by_ : Asker) (cause : Smt.Unknown)
  | unread (by_ : Asker) (at_ : Option (Ir.InputKind × InputStep)) (gap : String)

/-- Why a question at the input kind's step `step` has no answer, as an `open` entry. -/
def Undecided.atStep (kind : Ir.InputKind) (step : InputStep) : Undecided → Open
  | .unknown c => .noAnswerAtStep kind step c
  | .unreadModel g => .unread .prove (some (kind, step)) g

/-- Why the stage's question about the whole target has no answer, as an `open` entry. -/
def Undecided.whole (by_ : Asker) : Undecided → Open
  | .unknown c => .noAnswer by_ c
  | .unreadModel g => .unread by_ none g

def openEntry (limit : Int) (o : Open) : FieldEl n 4 k openShape :=
  match o with
  | .notInductive kind st c trigger breaks =>
    match ho : c.outcome.settles with
    | true => obj% openShape "notInductive" by (refine (outcome_after _ _ _).trans ?_; simp [ho])
      { inputKind := inputKind kind, step := step st, state := c.state, input := c.input, outcome := outcome c.outcome,
        after := c.after ho, out := c.out, trigger := trigger, breaks := breaks.map (·.map breakPart) }
    | false => obj% openShape "notInductive" by (refine (outcome_after _ _ _).trans ?_; simp [ho])
      { inputKind := inputKind kind, step := step st, state := c.state, input := c.input, outcome := outcome c.outcome,
        out := c.out, trigger := trigger, breaks := breaks.map (·.map breakPart) }
  | .noAnswerAtStep kind st c => obj% openShape "noAnswerAtStep"
      { inputKind := inputKind kind, step := step st, cause := ⟨c.name, by cases c <;> decide⟩, resourceLimit := limit }
  | .noAnswer by_ c => obj% openShape "noAnswer"
      { stage := by_.name, cause := ⟨c.name, by cases c <;> decide⟩, resourceLimit := limit }
  | .unread by_ at_ g => obj% openShape "unread"
      { stage := by_.name, inputKind := at_.map (inputKind ·.1), step := at_.map (step ·.2), gap := g }

/-- The stage that found a run of a target. -/
inductive Finder where
  | explore | search

def Finder.name : Finder → {t // t ∈ [Cli.Stage.explore.ctorName, Cli.Stage.search.ctorName]}
  | .explore => ⟨"explore", by decide⟩
  | .search => ⟨"search", by decide⟩

def holds {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (as : List Assumed) : LineOf (.target .holds) :=
  line% (.target .holds) { service := a.service, target := target a.target a.within, only := a.only,
    scope := targetScope model b .holds, assumes := assumes as }

def unreachable {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (as : List Assumed) :
    LineOf (.target .unreachable) :=
  line% (.target .unreachable) { service := a.service, target := target a.target a.within, only := a.only,
    scope := targetScope model b .unreachable, assumes := assumes as }

def notFound {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (ls : List Looked) :
    LineOf (.target .notFound) :=
  line% (.target .notFound) { service := a.service, target := target a.target a.within, only := a.only,
    scope := targetScope model b .notFound, looked := ls.map looked }

def undecided {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (limit : Int) (os : List Open)
    (ls : List Looked) : LineOf (.target .undecided) :=
  line% (.target .undecided) { service := a.service, target := target a.target a.within, only := a.only,
    scope := targetScope model b .undecided, «open» := os.map (openEntry limit), looked := ls.map looked }

/-- The line of a run a stage found of the target: for a property, which it breaks, with the fault its last step
ends in for a target a fault breaks; for an output kind, which it reaches. -/
def found (a : Aim) (by_ : Finder) (trace : String) (steps : Nat) (fault : a.target.MetFault) :
    (k : TargetKind) × LineOf (.target k) :=
  match a, fault with
  | ⟨service, .behavior g, within, only⟩, () => ⟨.reached, line% (.target .reached) { service := service,
      target := target (.behavior g) within, only := only, «by» := by_.name, trace := trace, steps := (steps : Int) }⟩
  | ⟨service, .fault g, within, only⟩, f => ⟨.violated, line% (.target .violated) by cases g <;> rfl
      { service := service, target := target (.fault g) within, only := only, «by» := by_.name, trace := trace,
        steps := (steps : Int), outcome := outcome (.halted (.fault f)) }⟩
  | ⟨service, .response n, within, only⟩, () => ⟨.violated, line% (.target .violated) { service := service,
      target := target (.response n) within, only := only, «by» := by_.name, trace := trace, steps := (steps : Int) }⟩

end Tazuna.LineOf

namespace Tazuna

/-- A line of some kind. -/
abbrev AnyLine := (kind : Kind) × LineOf kind

/-- A kind whose line, as check prints it for a gap, says what is wrong in its message alone. -/
inductive MessageKind where
  | restricted (k : Restricted) (h : k.byEngine = true)
  | illegal (k : Ir.Illegal) (h : k.messageOnly = true)

def MessageKind.line (message : String) : MessageKind → AnyLine
  | .restricted k h => ⟨_, LineOf.restricted k h none none message⟩
  | .illegal k h => ⟨_, LineOf.illegal k h message⟩

end Tazuna
