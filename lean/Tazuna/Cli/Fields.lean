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

/-- The line of a command line that does not read as a command or leaves it nothing to judge, as its message says. -/
def usageArguments (message : String) : LineOf .usageArguments := line% .usageArguments { message := message }

/-- The line of what the system refused the command, as its message says. -/
def systemError (message : String) : LineOf .systemError := line% .systemError { message := message }

/-- The line that says tazuna has a bug, as its message says. -/
def internalError (message : String) : LineOf .internalError := line% .internalError { message := message }

/-- A message that starts with the spec place it is about, where it has one. -/
def placedMessage (file : Option String) (pos : Option Ir.Surface.At) (message : String) : String :=
  let at_ := match pos with
    | some p => s!"{p.line}:{p.col}: "
    | none => ""
  match file with
  | some f => s!"{f}:{at_}{message}"
  | none => at_ ++ message

def checkPassed (service : String) : LineOf .checkPassed := line% .checkPassed { service := service }

def restrictedSlots : List Slot := [Slot.req .file, Slot.req .line, Slot.req .col, Slot.req .message]

theorem restricted_slots (k : Restricted) : (Kind.restricted k).info.slots = restrictedSlots := by
  cases k <;> rfl

/-- The line of a Restricted kind the engine reports, at the place the IR names. -/
def restricted (k : Restricted) (file : String) (pos : Ir.Surface.At)
    (message : String) : LineOf (.restricted k) :=
  cast (congrArg (Universe.SlotsEl _ _ []) (restricted_slots k).symm)
    (obj% (.obj restrictedSlots) { file := file, line := (pos.line : Int), col := (pos.col : Int),
      message := message })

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
  | .stepsWithinBounds why => obj% assumedShape "stepsWithinBounds"
    { cause := ⟨why.ctorName, by cases why <;> decide⟩, checkedBy := checkedBy a.checkedBy }

/-- What a verdict assumes, each once, sorted by `Assumed.key`. -/
def assumes (as : List Assumed) : FieldEl n 2 k (.list assumedShape) :=
  let _ : ∀ {α β : Type} [Ord α] [Ord β], Ord (α × β) := lexOrd
  ((as.mergeSort fun a b => compare a.key b.key != .gt).eraseDups).map assumed

def budgetWithin (model : String) (m : Ir.Measure) (spent budget : Int) : LineOf .budgetWithin :=
  line% .budgetWithin { model := model, measure := ⟨m.name, by cases m <;> decide⟩, spent := spent, budget := budget }

def budgetOver (model : String) (m : Ir.Measure) (spent budget : Int) : LineOf .budgetOver :=
  line% .budgetOver { model := model, measure := ⟨m.name, by cases m <;> decide⟩, spent := spent, budget := budget }

def verifyPassed (file : String) : LineOf (.verify .passed) :=
  line% (.verify .passed) { trace := file, assumes := assumes verifyAssumes }

def differsWindow (file : String) (line : Int) (expected actual : List Trace.Wire) : LineOf (.verify .differs) :=
  line% (.verify .differs) { trace := file, line := line, cause := ⟨windowTag, by decide⟩,
    expected := expected.map (·.print), actual := actual.map (·.print), assumes := assumes verifyAssumes }

def differsNotEnabled (file : String) (line : Int) : Ir.NotEnabled → LineOf (.verify .differs)
    | .unmatched => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.unmatched.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .responseBreaks => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.responseBreaks.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .timerNotDue => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.timerNotDue.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .timerLate => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.timerLate.name, by decide⟩,
        assumes := assumes verifyAssumes }

def verifyUndecided (file : String) (line : Int) (model : String) (tryLimit : Int) : LineOf (.verify .undecided) :=
  line% (.verify .undecided) { trace := file, line := line, scope := obj% scopeShape { model := model, tryLimit := tryLimit } }

def unread (file : String) (line : Int) : Trace.Unread → LineOf (.verify .malformed)
  | .unlisted what name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.unlisted.name, by decide⟩, what := ⟨what.ctorName, by cases what <;> decide⟩,
      handle := name }
  | .notType part name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.notType.name, by decide⟩, part := ⟨part.ctorName, by cases part <;> decide⟩,
      handle := name }
  | .wideString str => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.wideString.name, by decide⟩, string := str }
  | .unshownId name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.unshownId.name, by decide⟩, fresh := name }
  | .outLine => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Unread.Tag.outLine.name, by decide⟩ }

def traceFileError (file : String) (line : Int) : TraceFileError → LineOf (.verify .malformed)
  | .notTraceLine .notObject => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.notObject.name, by decide⟩ }
  | .notTraceLine (.missingKey k) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.missingKey.name, by decide⟩, key := k }
  | .notTraceLine (.extraKey k) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.extraKey.name, by decide⟩, key := k }
  | .notTraceLine (.keyType k t) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.keyType.name, by decide⟩, key := k, jsonType := t }
  | .notTraceLine (.unknownTag k v) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.LineError.Tag.unknownTag.name, by decide⟩, key := k, held := v }
  | .otherFormat f => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.otherFormat.name, by decide⟩, format := f, reads := (Trace.formatVersion : Int) }
  | .unknownService name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.unknownService.name, by decide⟩, service := name }
  | .notJson m => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.notJson.name, by decide⟩, message := m }
  | .empty => line% (.verify .malformed) { trace := file, line := line, cause := ⟨TraceFileError.Tag.empty.name, by decide⟩ }
  | .noHeader => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.noHeader.name, by decide⟩ }
  | .headerOnly => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨TraceFileError.Tag.headerOnly.name, by decide⟩ }

def inputKind (i : Ir.InputKind) : FieldEl n 2 k inputKindShape :=
  match i with
  | .command nm v => obj% inputKindShape "command" { name := nm, variant := v }
  | .query nm v => obj% inputKindShape "query" { name := nm, variant := v }
  | .response x nm v => obj% inputKindShape "response" { external := x, name := nm, variant := v }
  | .event o nm v => obj% inputKindShape "event" { declaredBy := o, name := nm, variant := v }
  | .clock => obj% inputKindShape "clock" {}
  | .timer m => obj% inputKindShape "timer" { machine := m }

def step (s : InputStep) : FieldEl n 2 k stepShape :=
  match s with
  | .command nm => obj% stepShape "command" { name := nm }
  | .response x nm r p d => obj% stepShape "response" { external := x, name := nm, requester := r, payload := p, digest := d }
  | .event o nm => obj% stepShape "event" { declaredBy := o, name := nm }
  | .clock => obj% stepShape "clock" {}
  | .timer m => obj% stepShape "timer" { machine := m }

/-- The target as a line names it; `within` is a deadline's time limit, which no other target reads. -/
def target (t : Target) (within : Int) : FieldEl n 3 k targetShape :=
  match t with
  | .fault (.invariant m r) => obj% targetShape "invariant" { machine := m, rule := r }
  | .fault (.ensures c r) => obj% targetShape "ensures" { command := c, rule := r }
  | .fault .cascade => obj% targetShape "cascade" {}
  | .fault (.ownRequest c) => obj% targetShape "ownRequest" { request := c }
  | .deadline nm => obj% targetShape "deadline" { deadline := nm, within := within }
  | .behavior (.accepted c) => obj% targetShape "accepted" { command := c }
  | .behavior (.rejected c v) => obj% targetShape "rejected" { command := c, variant := v }
  | .behavior (.invalidCallers q) => obj% targetShape "invalidCallers" { request := q }
  | .behavior (.invalidRules q r) => obj% targetShape "invalidRules" { request := q, rule := r }
  | .behavior (.resolved q) => obj% targetShape "resolved" { query := q }
  | .behavior (.event v) => obj% targetShape "event" { variant := v }
  | .behavior (.request x nm) => obj% targetShape "request" { external := x, name := nm }

/-- How a step ended. -/
def outcome (o : Ir.Outcome) : FieldEl n 4 k outcomeShape :=
  match o with
  | .accepted => obj% outcomeShape "accepted" {}
  | .halted (.resolved _) => obj% outcomeShape "resolved" {}
  | .halted (.rejected _) => obj% outcomeShape "rejected" {}
  | .halted (.invalid .callers) => obj% outcomeShape "invalid" { cause := ⟨"callers", by decide⟩ }
  | .halted (.invalid (.rules rs)) => obj% outcomeShape "invalid" { cause := ⟨"rules", by decide⟩, rules := rulesOf rs }
  | .halted (.notEnabled w) => obj% outcomeShape "notEnabled" { cause := ⟨w.tag.name, by cases w <;> decide⟩ }
  | .halted (.fault (.invariant bs)) => obj% outcomeShape "fault"
      { cause := ⟨Ir.Fault.Tag.invariant.name, by decide⟩, rules := invariantRules bs }
  | .halted (.fault (.ensures c rs)) => obj% outcomeShape "fault"
      { cause := ⟨Ir.Fault.Tag.ensures.name, by decide⟩, command := c, rules := rulesOf rs }
  | .halted (.fault .cascadeLimit) => obj% outcomeShape "fault" { cause := ⟨Ir.Fault.Tag.cascadeLimit.name, by decide⟩ }
  | .halted (.fault (.invalidOwnRequest r rs)) => obj% outcomeShape "fault"
      { cause := ⟨Ir.Fault.Tag.invalidOwnRequest.name, by decide⟩, request := r, rules := rulesOf rs }

/-- The line of a fault at a trace's line: the fault as `cause`, with what it names beside, as an outcome gives it. -/
def verifyFault (file : String) (line : Int) : Ir.Fault → LineOf (.verify .fault)
  | .invariant bs => line% (.verify .fault) { trace := file, line := line,
      cause := ⟨Ir.Fault.Tag.invariant.name, by decide⟩, rules := invariantRules bs }
  | .ensures c rs => line% (.verify .fault) { trace := file, line := line,
      cause := ⟨Ir.Fault.Tag.ensures.name, by decide⟩, command := c, rules := rulesOf rs }
  | .cascadeLimit => line% (.verify .fault) { trace := file, line := line,
      cause := ⟨Ir.Fault.Tag.cascadeLimit.name, by decide⟩ }
  | .invalidOwnRequest r rs => line% (.verify .fault) { trace := file, line := line,
      cause := ⟨Ir.Fault.Tag.invalidOwnRequest.name, by decide⟩, request := r, rules := rulesOf rs }

/-- The written bounds a verdict speaks of. -/
def bounds {r : Ir.Ty} (b : Ir.BoundsV r) : FieldEl n 3 k (LineField.spec .bounds).shape :=
  obj% (LineField.spec .bounds).shape { maxItems := (b.atMostNat : Int), «except» := b.except.map fun c =>
    match c.of with
    | .instances m _ _ => obj% (LineField.spec .except).shape { machine := some m, maxItems := (c.atMostNat : Int) }
    | col => obj% (LineField.spec .except).shape { field := some col.reads.toList, maxItems := (c.atMostNat : Int) } }

theorem outcome_after (k : Kind) (o : Ir.Outcome) (rest : Before) :
    Slot.mode k ((LineField.outcome, some ((Universe.upTo (n + 4)).render k none outcomeShape (outcome o))) :: rest)
      ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
        ([.outcome, .cause], [Ir.Fault.Tag.invariant.name])], none⟩ =
      bif o.settles then .present else .absent := by
  cases o with
  | accepted => rfl
  | halted h => cases h with
    | fault f => cases f <;> rfl
    | invalid w => cases w <;> rfl
    | notEnabled w => cases w <;> rfl
    | _ => rfl

/-- A target line's head: its service, its target, and its id, which `--only` keeps it by. -/
structure Aim where
  service : String
  target : Target
  /-- The response's time limit, for a response target; no other target reads it. -/
  within : Int
  id : String

/-- Explore's caps, which its lines' scope names. -/
structure ExploreCaps where
  model : String
  maxDepth : Int
  maxStates : Int
  itemsAtMost : Int
  advances : List Int

def exploreScope {r : Ir.Ty} (caps : ExploreCaps) (b : Ir.BoundsV r) : FieldEl n 4 .exploreCoverage scopeShape :=
  obj% scopeShape { model := caps.model, bounds := bounds b, maxDepth := caps.maxDepth,
    maxStates := caps.maxStates, itemsAtMost := caps.itemsAtMost, advances := caps.advances }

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
def valuesMissing (at_ : Ir.SpecPlace) (model service : String) (kind : Ir.InputKind) (fields : List (String × String)) :
    LineOf (.illegal .valuesMissing) :=
  line% (.illegal .valuesMissing) { file := at_.file, line := (at_.line : Int), col := (at_.col : Int), model := model,
    service := service, inputKind := inputKind kind,
    inputFields := fields.map fun (path, ty) => obj% inputFieldsShape { field := fieldPath path, type := ty } }

/-- The line that refuses an initial state past the scope's written bounds. -/
def initialBounds (at_ : Ir.SpecPlace) (model service : String) : LineOf (.illegal .initialBounds) :=
  line% (.illegal .initialBounds) { file := at_.file, line := (at_.line : Int), col := (at_.col : Int), model := model,
    service := service }

def exploreCoverage {r : Ir.Ty} (service : String) (caps : ExploreCaps) (b : Ir.BoundsV r)
    (cov : FieldEl 4 4 .exploreCoverage coverageShape) (states : List Nat) (stepsRun : Nat)
    (covered : List (Ir.InputKind × Ir.InputKind × String × Nat)) (uncovered : List (Ir.InputKind × Ir.InputKind))
    (as : List Assumed) : LineOf .exploreCoverage :=
  line% .exploreCoverage { service := service, scope := exploreScope caps b, coverage := cov,
    pairsCovered := covered.map fun (a, b, trace, steps) => obj% (LineField.spec .pairsCovered).shape
      { firstInput := inputKind a, secondInput := inputKind b, trace := trace, steps := (steps : Int) },
    pairsUncovered := uncovered.map fun (a, b) => obj% (LineField.spec .pairsUncovered).shape
      { firstInput := inputKind a, secondInput := inputKind b }, assumes := assumes as,
    states := states.map fun (s : Nat) => (s : Int), stepsRun := (stepsRun : Int) }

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
  | searched (maxSteps : Nat) (assumes : List Assumed)

def looked (l : Looked) : FieldEl n 3 k lookedShape :=
  match l with
  | .explored c as => obj% lookedShape "explore" { maxDepth := c.maxDepth, maxStates := c.maxStates,
      itemsAtMost := c.itemsAtMost, advances := c.advances, assumes := assumes as }
  | .searched m as => obj% lookedShape "search" { maxSteps := (m : Int), assumes := assumes as }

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

def openEntry (limit : Int) (o : Open) : FieldEl n 5 k openShape :=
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
  line% (.target .holds) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .holds, assumes := assumes as }

def unreachable {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (as : List Assumed) :
    LineOf (.target .unreachable) :=
  line% (.target .unreachable) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .unreachable, assumes := assumes as }

def notFound {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (ls : List Looked) :
    LineOf (.target .notFound) :=
  line% (.target .notFound) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .notFound, looked := ls.map looked }

def undecided {r : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV r) (limit : Int) (os : List Open)
    (ls : List Looked) : LineOf (.target .undecided) :=
  line% (.target .undecided) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .undecided, «open» := os.map (openEntry limit), looked := ls.map looked }

/-- The line of a run a stage found of the target: for a property, which it breaks, with the fault its last step
ends in for a target a fault breaks; for an output kind, which it reaches. -/
def found (a : Aim) (by_ : Finder) (trace : String) (steps : Nat) (fault : a.target.MetFault) :
    (k : TargetKind) × LineOf (.target k) :=
  match a, fault with
  | ⟨service, .behavior g, within, id⟩, () => ⟨.reached, line% (.target .reached) { service := service,
      target := target (.behavior g) within, id := id, «by» := by_.name, trace := trace, steps := (steps : Int) }⟩
  | ⟨service, .fault g, within, id⟩, f => ⟨.violated, line% (.target .violated) by cases g <;> rfl
      { service := service, target := target (.fault g) within, id := id, «by» := by_.name, trace := trace,
        steps := (steps : Int), outcome := outcome (.halted (.fault f)) }⟩
  | ⟨service, .deadline n, within, id⟩, () => ⟨.violated, line% (.target .violated) { service := service,
      target := target (.deadline n) within, id := id, «by» := by_.name, trace := trace, steps := (steps : Int) }⟩

end Tazuna.LineOf

namespace Tazuna

/-- A line of some kind. -/
abbrev AnyLine := (kind : Kind) × LineOf kind



/-- The line of a finding of check. -/
def findingLine : Ir.Finding → AnyLine
  | .duplicateName w within name => let p := w; ⟨.illegal .duplicateName, line% (.illegal .duplicateName) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), nameScope := ⟨within.ctorName, by cases within <;> decide⟩,
      name := name }⟩
  | .caseName w name other => let p := w; ⟨.illegal .caseName, line% (.illegal .caseName) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), name := name, other := other }⟩
  | .nameCharacters w name => let p := w; ⟨.illegal .nameCharacters, line% (.illegal .nameCharacters) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), name := name }⟩
  | .tagLabel w type variant => let p := w; ⟨.illegal .tagLabel, line% (.illegal .tagLabel) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), customType := type, variant := variant }⟩
  | .nameNotLiteral w by_ => let p := w; ⟨.illegal .nameNotLiteral, line% (.illegal .nameNotLiteral) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), namedBy := ⟨by_.ctorName, by cases by_ <;> decide⟩ }⟩
  | .handleNotFunction w of => let p := w; ⟨.illegal .handleNotFunction, line% (.illegal .handleNotFunction) {
      file := p.file, line := (p.line : Int), col := (p.col : Int), handleKind := ⟨of.ctorName, by cases of <;> decide⟩ }⟩
  | .duplicateDeclaration w of name declaredBy => let p := w; ⟨.illegal .duplicateDeclaration, line% (.illegal .duplicateDeclaration) {
      file := p.file, line := (p.line : Int), col := (p.col : Int), handleKind := ⟨of.ctorName, by cases of <;> decide⟩,
      name := name, declaredBy := declaredBy }⟩
  | .unknownTopic w service source => let p := w; ⟨.illegal .unknownTopic, line% (.illegal .unknownTopic) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, name := source }⟩
  | .unknownHandle w of name => let p := w; ⟨.illegal .unknownHandle, line% (.illegal .unknownHandle) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), handleKind := ⟨of.ctorName, by cases of <;> decide⟩, name := name }⟩
  | .notPlain w role name => let p := w; ⟨.illegal .notPlain, line% (.illegal .notPlain) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), role := ⟨role.ctorName, by cases role <;> decide⟩, name := name }⟩
  | .tableKey w role name => let p := w; ⟨.illegal .tableKey, line% (.illegal .tableKey) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), role := ⟨role.ctorName, by cases role <;> decide⟩, name := name }⟩
  | .machineKey w service machine => let p := w; ⟨.illegal .machineKey, line% (.illegal .machineKey) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, machine := machine }⟩
  | .rejectionType w of name => let p := w; ⟨.illegal .rejectionType, line% (.illegal .rejectionType) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), handleKind := ⟨of.ctorName, by cases of <;> decide⟩, name := name }⟩
  | .initialInstances w service machine => let p := w; ⟨.illegal .initialInstances, line% (.illegal .initialInstances) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, machine := machine }⟩
  | .initialInvariant w service rules => let p := w; ⟨.illegal .initialInvariant, line% (.illegal .initialInvariant) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, rules := LineOf.rulesOf rules }⟩
  | .minimum r => ⟨.illegal .minimum, line% (.illegal .minimum) { file := r.place.file, line := (r.place.line : Int),
      col := (r.place.col : Int), number := r.name, value := r.value, least := r.least }⟩

/-- The line of a finding of check in the model `model`. -/
def modelFindingLine (model : String) : Ir.ModelFinding → AnyLine
  | .minimum r => ⟨.illegal .minimum, line% (.illegal .minimum) { file := r.place.file, line := (r.place.line : Int),
      col := (r.place.col : Int), model := some model, number := r.name, value := r.value, least := r.least }⟩
  | .scopePerService p service cause => ⟨.illegal .scopePerService, line% (.illegal .scopePerService) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service,
      cause := ⟨cause.ctorName, by cases cause <;> decide⟩ }⟩
  | .notInService p service setting => ⟨.illegal .notInService, line% (.illegal .notInService) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service,
      setting := ⟨setting.ctorName, by cases setting <;> decide⟩ }⟩
  | .duplicateSetting p service setting => ⟨.illegal .duplicateSetting, line% (.illegal .duplicateSetting) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service,
      setting := ⟨setting.ctorName, by cases setting <;> decide⟩ }⟩
  | .boundField p service => ⟨.illegal .boundField, line% (.illegal .boundField) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service }⟩

end Tazuna
