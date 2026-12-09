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
  | .pair a b => obj% targetShape "pair" { firstInput := inputKind a, secondInput := inputKind b }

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
  | .halted (.fault (.invalidEffect r (.inadmissible (.rules rs)))) => obj% outcomeShape "fault"
    { fault := ⟨"invalidEffect", by decide⟩, request := r, cause := ⟨"rules", by decide⟩, rules := rulesOf rs }
  | .halted (.fault (.invalidEffect r (.inadmissible .callers))) => obj% outcomeShape "fault"
    { fault := ⟨"invalidEffect", by decide⟩, request := r, cause := ⟨"callers", by decide⟩ }
  | .halted (.fault (.invalidEffect r .unlisted)) => obj% outcomeShape "fault"
    { fault := ⟨"invalidEffect", by decide⟩, request := r, cause := ⟨"unlisted", by decide⟩ }
  | .halted (.fault (.invalidEffect r .undeclared)) => obj% outcomeShape "fault"
    { fault := ⟨"invalidEffect", by decide⟩, request := r, cause := ⟨"undeclared", by decide⟩ }

/-- The written bounds a verdict speaks of. -/
def bounds {r : Ir.Ty} (b : Ir.BoundsV r) : FieldEl n 3 k (LineField.spec .bounds).shape :=
  obj% (LineField.spec .bounds).shape { atMost := (b.atMostNat : Int), «except» := b.except.map fun c =>
    match c.of with
    | .instances m _ _ => obj% (LineField.spec .except).shape { machine := some m, atMost := (c.atMostNat : Int) }
    | col => obj% (LineField.spec .except).shape { field := some col.reads.toList, atMost := (c.atMostNat : Int) } }

/-- Whether a step reaches a state before its invariant check by its outcome, as a line's `after` says. -/
def outcomeSettles : Ir.Outcome → Bool
  | .accepted | .halted (.fault (.invariant _)) => true
  | _ => false

theorem outcome_after (k : Kind) (o : Ir.Outcome) (rest : Before) :
    Slot.mode k ((LineField.outcome, some ((Universe.upTo (n + 3)).render k none outcomeShape (outcome o))) :: rest)
      ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
        ([.outcome, .fault], [FaultKind.invariant.name])], none⟩ =
      bif outcomeSettles o then .present else .absent := by
  cases o with
  | accepted => rfl
  | halted h => cases h with
    | fault f => cases f with
      | invalidEffect r w => cases w with
        | inadmissible w => cases w <;> rfl
        | _ => rfl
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

/-- The kinds whose scope names explore's caps. -/
inductive ExploreScoped where
  | coverage | unreached | notViolated | pairUnreached | inconclusive

def ExploreScoped.kind : ExploreScoped → Kind
  | .coverage => .explore .coverage
  | .unreached => .explore .unreached
  | .notViolated => .explore .notViolated
  | .pairUnreached => .explore .pairUnreached
  | .inconclusive => .explore .inconclusive

def exploreScope {r : Ir.Ty} (caps : ExploreCaps) (b : Ir.BoundsV r) (e : ExploreScoped) :
    FieldEl n 4 e.kind scopeShape :=
  obj% scopeShape by cases e <;> rfl { model := caps.model, bounds := bounds b, exploreDepth := caps.exploreDepth,
    exploreStates := caps.exploreStates, itemsAtMost := caps.itemsAtMost, waits := caps.waits }

/-- The kinds of a verdict within the bounds, whose scope names the written bounds alone. -/
inductive BoundsScoped where
  | withinBounds | unreachableWithinBounds

def BoundsScoped.kind : BoundsScoped → Kind
  | .withinBounds => .prove .withinBounds
  | .unreachableWithinBounds => .prove .unreachableWithinBounds

def boundsScope {r : Ir.Ty} (model : String) (b : Ir.BoundsV r) (e : BoundsScoped) : FieldEl n 4 e.kind scopeShape :=
  obj% scopeShape by cases e <;> rfl { model := model, bounds := bounds b }

/-- The kinds of search's verdict with no run, whose scope names the steps it searched. -/
inductive SearchScoped where
  | unreached | notViolated

def SearchScoped.kind' : SearchScoped → SearchKind
  | .unreached => .unreached
  | .notViolated => .notViolated

def SearchScoped.kind (e : SearchScoped) : Kind := .search e.kind'

def searchScope {r : Ir.Ty} (model : String) (b : Ir.BoundsV r) (steps : Int) (e : SearchScoped) :
    FieldEl n 4 e.kind scopeShape :=
  obj% scopeShape by cases e <;> rfl { model := model, bounds := bounds b, stepsAtMost := steps }

def unknownScope (model : String) (limit : Int) : FieldEl n 4 (.undecided .unknown) scopeShape :=
  obj% scopeShape { model := model, resourceLimit := limit }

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
def coverage (values : List (Ir.InputKind × List Explore.FieldValues × Nat)) (untried : List (Ir.InputKind × List (String × String)))
    (c : Explore.Coverage) (uses : List Ir.TimeUse) : FieldEl n 4 k coverageShape :=
  obj% coverageShape { depth := (c.depth : Int), stopped := stopped c.stopped,
    values := values.map fun (i, fs, ids) => obj% (LineField.spec .values).shape
      { inputKind := inputKind i, inputFields := fs.map fieldValues, outsideIds := (ids : Int) },
    uncoveredTimes := uses.map timeUse,
    untried := untried.map fun (i, fs) => obj% (LineField.spec .untried).shape
      { inputKind := inputKind i, inputFields := fs.map fun (path, ty) => obj% inputFieldsShape
        { field := fieldPath path, type := ty } } }

/-- What a target's line rests on, which `Target.final` repeats: its scope and its assumptions, where its kind gives
them. -/
structure Rests (k : Kind) where
  scope : Option ((Universe.upTo LineOf.depth).El k none scopeShape) := none
  assumes : Option ((Universe.upTo LineOf.depth).El k none (.list assumedShape)) := none

/-- A line and what it rests on, built from the same values. -/
abbrev Rested (k : Kind) := LineOf k × Rests k

def exploreCoverage {r : Ir.Ty} (service : String) (caps : ExploreCaps) (b : Ir.BoundsV r)
    (cov : FieldEl 4 4 (.explore .coverage) coverageShape) (states : List Nat) (transitions : Nat) :
    LineOf (.explore .coverage) :=
  line% (.explore .coverage) { service := service, scope := exploreScope caps b .coverage, coverage := cov,
    states := states.map fun (s : Nat) => (s : Int), transitions := (transitions : Int) }

/-- explore's verdict on a target it met no run of: unmet, where its theorem reads the absence, or inconclusive. -/
inductive ExploreUnmet where
  | unreached | notViolated | pairUnreached | inconclusive

def ExploreUnmet.kind : ExploreUnmet → ExploreKind
  | .unreached => .unreached
  | .notViolated => .notViolated
  | .pairUnreached => .pairUnreached
  | .inconclusive => .inconclusive

/-- explore's line on a target it met no run of, with what it rests on. -/
def exploreUnmet {r : Ir.Ty} (a : Aim) (caps : ExploreCaps) (b : Ir.BoundsV r)
    (cov : (k : Kind) → FieldEl 4 4 k coverageShape) (as : List Assumed) :
    ExploreUnmet → (k : ExploreVerdict) × Rested (.explore k.1)
  | .unreached => ⟨⟨.unreached, by decide⟩, line% (.explore .unreached) { service := a.service,
      target := target a.target a.within, only := a.only, scope := exploreScope caps b .unreached, coverage := cov _,
      assumes := assumes as }, { scope := some (exploreScope caps b .unreached), assumes := some (assumes as) }⟩
  | .notViolated => ⟨⟨.notViolated, by decide⟩, line% (.explore .notViolated) { service := a.service,
      target := target a.target a.within, only := a.only, scope := exploreScope caps b .notViolated,
      coverage := cov _, assumes := assumes as },
      { scope := some (exploreScope caps b .notViolated), assumes := some (assumes as) }⟩
  | .pairUnreached => ⟨⟨.pairUnreached, by decide⟩, line% (.explore .pairUnreached) { service := a.service,
      target := target a.target a.within, only := a.only, scope := exploreScope caps b .pairUnreached,
      coverage := cov _, assumes := assumes as },
      { scope := some (exploreScope caps b .pairUnreached), assumes := some (assumes as) }⟩
  | .inconclusive => ⟨⟨.inconclusive, by decide⟩, line% (.explore .inconclusive) { service := a.service,
      target := target a.target a.within, only := a.only, scope := exploreScope caps b .inconclusive,
      coverage := cov _ }, { scope := some (exploreScope caps b .inconclusive) }⟩

/-- explore's line on a run it met of the target: the run's trace and its inputs, and for a fault target the fault
the run ends in. -/
def exploreMet (a : Aim) (trace : String) (steps : Nat) (fault : Option Ir.Fault) :
    Except String ((k : ExploreVerdict) × LineOf (.explore k.1)) :=
  match a.target, fault with
  | .behavior _, none => .ok ⟨⟨.reached, by decide⟩, line% (.explore .reached) { service := a.service,
      target := target a.target a.within, only := a.only, trace := trace, steps := (steps : Int) }⟩
  | .pair .., none => .ok ⟨⟨.pairReached, by decide⟩, line% (.explore .pairReached) { service := a.service,
      target := target a.target a.within, only := a.only, trace := trace, steps := (steps : Int) }⟩
  | .fault g, some f => .ok ⟨⟨.violated, by decide⟩, line% (.explore .violated) by cases g <;> rfl
      { service := a.service, target := target (.fault g) a.within, only := a.only, trace := trace,
        steps := (steps : Int), outcome := outcome (.halted (.fault f)) }⟩
  | .response n, none => .ok ⟨⟨.violated, by decide⟩, line% (.explore .violated) { service := a.service,
      target := target (.response n) a.within, only := a.only, trace := trace, steps := (steps : Int) }⟩
  | t, _ => .error s!"explore met a run of {t.key} that ends in a fault exactly where the target is no fault's"

def searchReached (a : Aim) (trace : String) (steps : Nat) : LineOf (.search .reached) :=
  line% (.search .reached) { service := a.service, target := target a.target a.within, only := a.only,
    trace := trace, steps := (steps : Int) }

def searchBreaks (a : Aim) (trace : String) (steps : Nat) (f : Ir.Fault) : LineOf (.search .violated) :=
  line% (.search .violated) { service := a.service, target := target a.target a.within, only := a.only,
    trace := trace, steps := (steps : Int), outcome := outcome (.halted (.fault f)) }

def searchUnmet {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (stepsAtMost : Int) (as : List Assumed) :
    (e : SearchScoped) → Rested e.kind
  | .unreached => (line% (.search .unreached) { service := a.service, target := target a.target a.within,
      only := a.only, scope := searchScope model b stepsAtMost .unreached, assumes := assumes as },
      { scope := some (searchScope model b stepsAtMost .unreached), assumes := some (assumes as) })
  | .notViolated => (line% (.search .notViolated) { service := a.service, target := target a.target a.within,
      only := a.only, scope := searchScope model b stepsAtMost .notViolated, assumes := assumes as },
      { scope := some (searchScope model b stepsAtMost .notViolated), assumes := some (assumes as) })

/-- Why a question has no answer: the solver gave up, or Lean did not take its model. -/
inductive Undecided where
  | unknown (cause : Smt.Unknown)
  | unreadModel (gap : String)

def Undecided.verdict : Undecided → UndecidedVerdict
  | .unknown _ => ⟨.unknown, by decide⟩
  | .unreadModel _ => ⟨.unreadModel, by decide⟩

def unknownCause (c : Smt.Unknown) : {t // t ∈ Smt.Unknown.Tag.all.map (·.name)} := ⟨c.name, by cases c <;> decide⟩

/-- The question an `Undecided` line leaves open, with what names it. -/
inductive OpenQuestion where
  /-- prove's question about a step of the input kind: whether it goes past the bounds. -/
  | bounds (service : String) (kind : Ir.InputKind) (step : InputStep)
  /-- prove's question about a step of the input kind and a target: whether it breaks the target, or, for
  `responseBounds`, goes past the bounds tracking the response's trigger. -/
  | target (a : Aim) (responseBounds : Bool) (kind : Ir.InputKind) (step : InputStep)
  /-- prove's dead questions of a behavior target. -/
  | shows (a : Aim)
  /-- search's question, reach or break, over runs of `steps` inputs. -/
  | search (a : Aim) (reach : Bool) (steps : Nat)

/-- The `Undecided` line of the open question, with what it rests on. -/
def undecided (model : String) (limit : Int) : Undecided → OpenQuestion → (k : UndecidedVerdict) × Rested (.undecided k.1)
  | .unknown c, .bounds service kind st => ⟨⟨.unknown, by decide⟩, line% (.undecided .unknown) { service := service,
      stage := ⟨"prove", by decide⟩, question := ⟨"bounds", by decide⟩, step := step st, inputKind := inputKind kind,
      cause := unknownCause c, scope := unknownScope model limit }, { scope := some (unknownScope model limit) }⟩
  | .unknown c, .target a false kind st => ⟨⟨.unknown, by decide⟩, line% (.undecided .unknown) { service := a.service,
      stage := ⟨"prove", by decide⟩, question := ⟨"target", by decide⟩, target := target a.target a.within,
      only := a.only, step := step st, inputKind := inputKind kind, cause := unknownCause c,
      scope := unknownScope model limit }, { scope := some (unknownScope model limit) }⟩
  | .unknown c, .target a true kind st => ⟨⟨.unknown, by decide⟩, line% (.undecided .unknown) { service := a.service,
      stage := ⟨"prove", by decide⟩, question := ⟨"responseBounds", by decide⟩, target := target a.target a.within,
      only := a.only, step := step st, inputKind := inputKind kind, cause := unknownCause c,
      scope := unknownScope model limit }, { scope := some (unknownScope model limit) }⟩
  | .unknown c, .shows a => ⟨⟨.unknown, by decide⟩, line% (.undecided .unknown) { service := a.service, stage := ⟨"prove", by decide⟩,
      question := ⟨"shows", by decide⟩, target := target a.target a.within, only := a.only,
      cause := unknownCause c, scope := unknownScope model limit }, { scope := some (unknownScope model limit) }⟩
  | .unknown c, .search a true steps => ⟨⟨.unknown, by decide⟩, line% (.undecided .unknown) { service := a.service,
      stage := ⟨"search", by decide⟩, question := ⟨"reach", by decide⟩, target := target a.target a.within,
      only := a.only, steps := (steps : Int), cause := unknownCause c, scope := unknownScope model limit },
      { scope := some (unknownScope model limit) }⟩
  | .unknown c, .search a false steps => ⟨⟨.unknown, by decide⟩, line% (.undecided .unknown) { service := a.service,
      stage := ⟨"search", by decide⟩, question := ⟨"break", by decide⟩, target := target a.target a.within,
      only := a.only, steps := (steps : Int), cause := unknownCause c, scope := unknownScope model limit },
      { scope := some (unknownScope model limit) }⟩
  | .unreadModel g, .bounds service kind st => ⟨⟨.unreadModel, by decide⟩, line% (.undecided .unreadModel) { service := service,
      stage := ⟨"prove", by decide⟩, question := ⟨"bounds", by decide⟩, step := some (step st),
      inputKind := some (inputKind kind), gap := g }, {}⟩
  | .unreadModel g, .target a false kind st => ⟨⟨.unreadModel, by decide⟩, line% (.undecided .unreadModel) { service := a.service,
      stage := ⟨"prove", by decide⟩, question := ⟨"target", by decide⟩, target := target a.target a.within,
      only := a.only, step := some (step st), inputKind := some (inputKind kind), gap := g }, {}⟩
  | .unreadModel g, .target a true kind st => ⟨⟨.unreadModel, by decide⟩, line% (.undecided .unreadModel) { service := a.service,
      stage := ⟨"prove", by decide⟩, question := ⟨"responseBounds", by decide⟩, target := target a.target a.within,
      only := a.only, step := some (step st), inputKind := some (inputKind kind), gap := g }, {}⟩
  | .unreadModel g, .shows a => ⟨⟨.unreadModel, by decide⟩, line% (.undecided .unreadModel) { service := a.service,
      stage := ⟨"prove", by decide⟩, question := ⟨"shows", by decide⟩, target := target a.target a.within,
      only := a.only, gap := g }, {}⟩
  | .unreadModel g, .search a true steps => ⟨⟨.unreadModel, by decide⟩, line% (.undecided .unreadModel) { service := a.service,
      stage := ⟨"search", by decide⟩, question := ⟨"reach", by decide⟩, target := target a.target a.within,
      only := a.only, steps := (steps : Int), gap := g }, {}⟩
  | .unreadModel g, .search a false steps => ⟨⟨.unreadModel, by decide⟩, line% (.undecided .unreadModel) { service := a.service,
      stage := ⟨"search", by decide⟩, question := ⟨"break", by decide⟩, target := target a.target a.within,
      only := a.only, steps := (steps : Int), gap := g }, {}⟩

/-- A counterexample to induction: the state and input of a step that breaks the target, and how it ends. -/
structure Cex where
  state : Trace.CanonicalWire
  input : Trace.CanonicalWire
  outcome : Ir.Outcome
  /-- The state the step reaches before its invariant check, where it reaches one. -/
  after : Option Trace.CanonicalWire
  out : List Trace.CanonicalWire

def breakPart (p : Ir.ResponseV.Part) : {t // t ∈ Ir.ResponseV.Part.Tag.all.map (·.name)} :=
  ⟨p.tag.name, by cases p <;> decide⟩

/-- `Prove.unproved` on a target a fault breaks: the counterexample of the input kind `kind`'s step `st`. The step's
`after` is there exactly where its outcome says it settled (`step_settled` shows one direction; the other is checked
here). -/
def unprovedFault (a : Aim) (g : Ir.FaultTarget) (kind : Ir.InputKind) (st : InputStep) (c : Cex)
    (as : List Assumed) : Except String (LineOf (.prove .unproved)) :=
  match ho : outcomeSettles c.outcome, c.after with
  | true, some after => .ok (line% (.prove .unproved) by
      first | (cases g <;> rfl) | (refine (outcome_after _ _ _).trans ?_; simp [ho])
    { service := a.service, target := target (.fault g) a.within, only := a.only, inputKind := inputKind kind,
      step := step st, state := c.state, input := c.input, outcome := outcome c.outcome, after := after,
      out := c.out, assumes := assumes as })
  | false, none => .ok (line% (.prove .unproved) by
      first | (cases g <;> rfl) | (refine (outcome_after _ _ _).trans ?_; simp [ho])
    { service := a.service, target := target (.fault g) a.within, only := a.only, inputKind := inputKind kind,
      step := step st, state := c.state, input := c.input, outcome := outcome c.outcome, out := c.out,
      assumes := assumes as })
  | _, _ => .error s!"a counterexample's step reaches a state before its invariant check where its outcome, \
      {c.outcome.summary}, says otherwise"

/-- `Prove.unproved` on a response: the counterexample, the trigger whose deadline the step lets go where it is
waiting, and the parts it breaks. -/
def unprovedResponse (a : Aim) (response : String) (kind : Ir.InputKind) (st : InputStep) (c : Cex)
    (trigger : Option Trace.CanonicalWire) (breaks : List Ir.ResponseV.Part) (as : List Assumed) :
    Except String (LineOf (.prove .unproved)) :=
  match ho : outcomeSettles c.outcome, c.after with
  | true, some after => .ok (line% (.prove .unproved) by (refine (outcome_after _ _ _).trans ?_; simp [ho])
    { service := a.service, target := target (.response response) a.within, only := a.only,
      inputKind := inputKind kind, step := step st, state := c.state, input := c.input, outcome := outcome c.outcome,
      after := after, out := c.out, trigger := trigger, breaks := breaks.map breakPart, assumes := assumes as })
  | false, none => .ok (line% (.prove .unproved) by (refine (outcome_after _ _ _).trans ?_; simp [ho])
    { service := a.service, target := target (.response response) a.within, only := a.only,
      inputKind := inputKind kind, step := step st, state := c.state, input := c.input, outcome := outcome c.outcome,
      out := c.out, trigger := trigger, breaks := breaks.map breakPart, assumes := assumes as })
  | _, _ => .error s!"a counterexample's step reaches a state before its invariant check where its outcome, \
      {c.outcome.summary}, says otherwise"

def proved (a : Aim) (kind : Ir.InputKind) (as : List Assumed) : Rested (.prove .proved) :=
  (line% (.prove .proved) { service := a.service, target := target a.target a.within, only := a.only,
    inputKind := inputKind kind, assumes := assumes as }, { assumes := some (assumes as) })

def withinBounds {r : Ir.Ty} (a : Aim) (kind : Ir.InputKind) (as : List Assumed) (model : String) (b : Ir.BoundsV r) :
    Rested (.prove .withinBounds) :=
  (line% (.prove .withinBounds) { service := a.service, target := target a.target a.within, only := a.only,
    inputKind := inputKind kind, assumes := assumes as, scope := boundsScope model b .withinBounds },
    { assumes := some (assumes as), scope := some (boundsScope model b .withinBounds) })

def unreachable (a : Aim) (as : List Assumed) : Rested (.prove .unreachable) :=
  (line% (.prove .unreachable) { service := a.service, target := target a.target a.within, only := a.only,
    assumes := assumes as }, { assumes := some (assumes as) })

def unreachableWithinBounds {r : Ir.Ty} (a : Aim) (as : List Assumed) (model : String) (b : Ir.BoundsV r) :
    Rested (.prove .unreachableWithinBounds) :=
  (line% (.prove .unreachableWithinBounds) { service := a.service, target := target a.target a.within,
    only := a.only, assumes := assumes as, scope := boundsScope model b .unreachableWithinBounds },
    { assumes := some (assumes as), scope := some (boundsScope model b .unreachableWithinBounds) })

def notUnreachable (a : Aim) : LineOf (.prove .notUnreachable) :=
  line% (.prove .notUnreachable) { service := a.service, target := target a.target a.within, only := a.only }

def unasked (a : Aim) (broken : List String) : LineOf (.prove .unasked) :=
  line% (.prove .unasked) { service := a.service, target := target a.target a.within, only := a.only,
    rules := rulesOf broken }

/-- The initial state's line on the service's invariant `rule`: it breaks it, in the state, with the rules it breaks,
or keeps it. -/
def initialBroken (service rule only : String) (state : Trace.CanonicalWire) (broken : List String) :
    LineOf (.prove .violated) :=
  line% (.prove .violated) { service := service, target := target (.fault (.invariant none rule)) 0, only := only,
    state := state, rules := rulesOf broken }

def initialKept (service rule only : String) : LineOf (.prove .notViolated) :=
  line% (.prove .notViolated) { service := service, target := target (.fault (.invariant none rule)) 0,
    only := only }

theorem _root_.Tazuna.Verdict.mem_all (v : Verdict) : v ∈ Verdict.all := by
  rcases v with ⟨k, h⟩ | k | ⟨k, h⟩ | ⟨k, h⟩ <;>
    simp_all [Verdict.all, ProveKind.mem_all, SearchKind.mem_all, ExploreKind.mem_all, UndecidedKind.mem_all]

def verdictName (v : Verdict) : {s // s ∈ verdictNames} := ⟨v.kind.name, List.mem_map_of_mem (Verdict.mem_all v)⟩

/-- A `Target.final` line: its fields' presence is its verdict's kind's, whose scope and assumptions it repeats.
Only `final` makes one, so the line's `verdict` names that kind. -/
structure FinalLine where
  private mk ::
  verdict : Verdict
  line : (Universe.upTo LineOf.depth).SlotsEl verdict.kind [] Kind.targetFinal.info.slots

def final (a : Aim) (v : Verdict) (r : Rests v.kind) : FinalLine :=
  ⟨v, obj% (.obj Kind.targetFinal.info.slots) { service := a.service, target := target a.target a.within,
    only := a.only, verdict := verdictName v, scope := r.scope, assumes := r.assumes }⟩

def FinalLine.fields (l : FinalLine) : List (String × Trace.Wire) :=
  Universe.present ((Universe.upTo LineOf.depth).renderSlots l.verdict.kind [] Kind.targetFinal.info.slots l.line)

end Tazuna.LineOf

namespace Tazuna.Cli

/-- A target line's head for the target `t` of the service `v`, keyed `only`: a response's carries its `within`, read
off the service's response of its name, which every response target has (`serviceItems` makes one per response). -/
def aimOf (v : Ir.ServiceV) (t : Target) (only : String) : Except String LineOf.Aim :=
  match t with
  | .response n => match v.responses.find? (·.name == n) with
    | some r => .ok ⟨v.name, t, r.within, only⟩
    | none => .error s!"service {v.name} has no response {n}, which a target names"
  | .fault _ | .behavior _ | .pair .. => .ok ⟨v.name, t, 0, only⟩

end Tazuna.Cli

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
