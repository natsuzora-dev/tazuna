import Tazuna.Cli.LineOf

namespace Tazuna

variable {T : Ir.TypeTable}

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

variable {T : Ir.TypeTable}

open Trace (Wire)
open Tazuna.Ir Tazuna.Trace Tazuna.Explore

structure SessionModel (T : Ir.TypeTable) where
  name : String
  model : ModelV T Nat

end Tazuna.Cli

namespace Tazuna.LineOf

variable {T : Ir.TypeTable}

def usageArguments (message : String) : LineOf .usageArguments := line% .usageArguments { message := message }

def systemError (message : String) : LineOf .systemError := line% .systemError { message := message }

def internalError (message : String) : LineOf .internalError := line% .internalError { message := message }

def placedMessage (place : Option Ir.SpecPlace) (message : String) : String :=
  match place with
  | some p => s!"{p.file}:{p.line}:{p.col}: {message}"
  | none => message

def checkPassed (service : String) : LineOf .checkPassed := line% .checkPassed { service := service }

def restrictedSlots : List Slot := [Slot.req .file, Slot.req .line, Slot.req .col, Slot.req .message]

theorem restricted_slots (k : Restricted) : (Kind.restricted k).info.slots = restrictedSlots := by
  cases k <;> rfl

def restricted (k : Restricted) (place : Ir.SpecPlace) (message : String) : LineOf (.restricted k) :=
  cast (congrArg (Universe.SlotsEl _ _ []) (restricted_slots k).symm)
    (obj% (.obj restrictedSlots) { file := place.file, line := (place.line : Int), col := (place.col : Int),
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
  | .traceFaithful => obj% assumedShape "traceFaithful" { checkedBy := checkedBy a.checkedBy }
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

def verifyDiffers (file : String) (line : Int) (expected actual : List Trace.Wire) : LineOf (.verify .differs) :=
  line% (.verify .differs) { trace := file, line := line, cause := ⟨windowTag, by decide⟩,
    expected := expected.map (·.print), actual := actual.map (·.print), assumes := assumes verifyAssumes }

def verifyDiffersNotEnabled (file : String) (line : Int) : Ir.NotEnabled → LineOf (.verify .differs)
    | .unmatched => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.unmatched.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .responseBreaks => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.responseBreaks.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .timerNotDue => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.timerNotDue.name, by decide⟩,
        assumes := assumes verifyAssumes }
    | .timerLate => line% (.verify .differs) { trace := file, line := line, cause := ⟨Ir.NotEnabled.Tag.timerLate.name, by decide⟩,
        assumes := assumes verifyAssumes }

def verifyUndecided (file : String) (line : Int) (model : String) (tryLimit : Int) : LineOf (.verify .undecided) :=
  line% (.verify .undecided) { trace := file, line := line, limits := obj% limitsShape { model := model, tryLimit := tryLimit } }

def verifyMalformed (file : String) (line : Int) : Trace.Malformed → LineOf (.verify .malformed)
  | .unlisted what name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Malformed.Tag.unlisted.name, by decide⟩, what := ⟨what.ctorName, by cases what <;> decide⟩,
      handle := name }
  | .notType part name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Malformed.Tag.notType.name, by decide⟩, part := ⟨part.ctorName, by cases part <;> decide⟩,
      handle := name }
  | .wideString str => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Malformed.Tag.wideString.name, by decide⟩, string := str }
  | .unshownId name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Malformed.Tag.unshownId.name, by decide⟩, idName := name }
  | .outLine => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.Malformed.Tag.outLine.name, by decide⟩ }

def verifyMalformedFile (file : String) (line : Int) : MalformedFile → LineOf (.verify .malformed)
  | .notTraceLine .notObject => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.MalformedLine.Tag.notObject.name, by decide⟩ }
  | .notTraceLine (.missingKey k) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.MalformedLine.Tag.missingKey.name, by decide⟩, key := k }
  | .notTraceLine (.extraKey k) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.MalformedLine.Tag.extraKey.name, by decide⟩, key := k }
  | .notTraceLine (.keyType k t) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.MalformedLine.Tag.keyType.name, by decide⟩, key := k,
      jsonType := ⟨t.ctorName, by cases t <;> decide⟩ }
  | .notTraceLine (.unknownTag k v) => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨Trace.MalformedLine.Tag.unknownTag.name, by decide⟩, key := k, held := v }
  | .otherFormat f => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨MalformedFile.Tag.otherFormat.name, by decide⟩, format := f, reads := (Trace.formatVersion : Int) }
  | .unknownService name => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨MalformedFile.Tag.unknownService.name, by decide⟩, service := name }
  | .notJson m => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨MalformedFile.Tag.notJson.name, by decide⟩, message := m }
  | .empty => line% (.verify .malformed) { trace := file, line := line, cause := ⟨MalformedFile.Tag.empty.name, by decide⟩ }
  | .noHeader => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨MalformedFile.Tag.noHeader.name, by decide⟩ }
  | .headerOnly => line% (.verify .malformed) { trace := file, line := line,
      cause := ⟨MalformedFile.Tag.headerOnly.name, by decide⟩ }

def inputKind (i : Ir.InputKind) : FieldEl n 2 k inputKindShape :=
  match i with
  | .command nm v => obj% inputKindShape "command" { name := nm, variant := v }
  | .query nm v => obj% inputKindShape "query" { name := nm, variant := v }
  | .response x nm v => obj% inputKindShape "response" { external := x, name := nm, variant := v }
  | .event o nm v => obj% inputKindShape "event" { declaredBy := o, name := nm, variant := v }
  | .clock => obj% inputKindShape "clock" {}
  | .timer m => obj% inputKindShape "timer" { machine := m }

def question (s : InputStep) : FieldEl n 2 k questionShape :=
  match s with
  | .command nm => obj% questionShape "command" { name := nm }
  | .response x nm r p d => obj% questionShape "response" { external := x, name := nm, requester := r, payload := p, digest := d }
  | .event o nm => obj% questionShape "event" { declaredBy := o, name := nm }
  | .clock => obj% questionShape "clock" {}
  | .timer m => obj% questionShape "timer" { machine := m }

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
  | .behavior (.invalidCallers _ q) => obj% targetShape "invalidCallers" { request := q }
  | .behavior (.invalidRules _ q r) => obj% targetShape "invalidRules" { request := q, rule := r }
  | .behavior (.resolved q) => obj% targetShape "resolved" { query := q }
  | .behavior (.event v) => obj% targetShape "event" { variant := v }
  | .behavior (.request x nm) => obj% targetShape "request" { external := x, name := nm }

/-- A fault as an outcome. -/
def faultOutcome : Ir.Fault → FieldEl n 4 k outcomeShape
  | .invariant bs => obj% outcomeShape "fault"
      { cause := ⟨Ir.Fault.Tag.invariant.name, by decide⟩, rules := invariantRules bs }
  | .ensures c rs => obj% outcomeShape "fault"
      { cause := ⟨Ir.Fault.Tag.ensures.name, by decide⟩, command := c, rules := rulesOf rs }
  | .cascadeLimit => obj% outcomeShape "fault" { cause := ⟨Ir.Fault.Tag.cascadeLimit.name, by decide⟩ }
  | .invalidOwnRequest r rs => obj% outcomeShape "fault"
      { cause := ⟨Ir.Fault.Tag.invalidOwnRequest.name, by decide⟩, request := r, rules := rulesOf rs }

def outcome (o : Ir.Outcome T) : FieldEl n 4 k outcomeShape :=
  match o with
  | .accepted => obj% outcomeShape "accepted" {}
  | .halted (.resolved _) => obj% outcomeShape "resolved" {}
  | .halted (.rejected _) => obj% outcomeShape "rejected" {}
  | .halted (.invalid .callers) => obj% outcomeShape "invalid" { cause := ⟨"callers", by decide⟩ }
  | .halted (.invalid (.rules rs)) => obj% outcomeShape "invalid" { cause := ⟨"rules", by decide⟩, rules := rulesOf rs }
  | .halted (.notEnabled w) => obj% outcomeShape "notEnabled" { cause := ⟨w.tag.name, by cases w <;> decide⟩ }
  | .halted (.fault f) => faultOutcome f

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

def bounds {d : Ir.Ty} (b : Ir.BoundsV T Nat d) : FieldEl n 3 k (LineField.spec .bounds).shape :=
  obj% (LineField.spec .bounds).shape { maxItems := (b.maxItems : Int), «except» := b.except.map fun c =>
    match c.of with
    | .instances m _ _ => obj% (LineField.spec .except).shape { machine := some m, maxItems := (c.maxItems : Int) }
    | col => obj% (LineField.spec .except).shape { field := some col.reads.toList, maxItems := (c.maxItems : Int) } }

theorem outcome_after (k : Kind) (o : Ir.Outcome T) (rest : Before) :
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
  /-- The deadline's time limit, for a deadline target; no other target reads it. -/
  within : Int
  id : String

/-- Explore's caps, which its lines' scope names. -/
structure ExploreCaps where
  model : String
  maxDepth : Int
  maxStates : Int
  advances : List Int

def exploreScope {d : Ir.Ty} (caps : ExploreCaps) (b : Ir.BoundsV T Nat d) : FieldEl n 4 .exploreCoverage scopeShape :=
  obj% scopeShape { model := caps.model, bounds := bounds b, maxDepth := caps.maxDepth,
    maxStates := caps.maxStates, advances := caps.advances }

/-- The target kinds whose lines name the scope. -/
inductive Scoped where
  | holds | undecided | unreachable | notFound

def Scoped.kind : Scoped → Kind
  | .holds => .target .holds
  | .undecided => .target .undecided
  | .unreachable => .target .unreachable
  | .notFound => .target .notFound

def targetScope {d : Ir.Ty} (model : String) (b : Ir.BoundsV T Nat d) (e : Scoped) : FieldEl n 4 e.kind scopeShape :=
  obj% scopeShape by cases e <;> rfl { model := model, bounds := bounds b }

def stopped (s : Explore.Stopped) : {t // t ∈ Explore.Stopped.Tag.all.map (·.name)} :=
  ⟨s.name, by cases s <;> decide⟩

def timeUse (u : Ir.TimeUse) : {t // t ∈ Ir.TimeUse.Tag.all.map (·.name)} := ⟨u.name, by cases u <;> decide⟩

def fieldPath (path : String) : List String := path.splitOn "."

def sources {α : Type} (wire : α → Trace.CanonicalWire) (path ty : String) (s : Explore.ValuePool α) :
    FieldEl n 2 k (.obj (Shape.slotsAt inputFieldsShape none)) :=
  obj% inputFieldsShape { field := fieldPath path, type := ty, boundaries := some (s.boundaries.map wire),
    modelValues := some (s.model.map wire) }

def fieldValues : Explore.FieldValues → FieldEl n 2 k (.obj (Shape.slotsAt inputFieldsShape none))
  | .ints path s => sources .num path "Int" s
  | .strs path s => sources (.str ·.1) path "String" s
  | .dates path s => sources .num path "Date" s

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

def initialBounds (at_ : Ir.SpecPlace) (model service : String) : LineOf (.illegal .initialBounds) :=
  line% (.illegal .initialBounds) { file := at_.file, line := (at_.line : Int), col := (at_.col : Int), model := model,
    service := service }

def exploreCoverage {d : Ir.Ty} (service : String) (caps : ExploreCaps) (b : Ir.BoundsV T Nat d)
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

/-- A counterexample to induction: the state and input of a step that breaks the target, and how it ends. -/
structure Cex (T : Ir.TypeTable) where
  state : Trace.CanonicalWire
  input : Trace.CanonicalWire
  outcome : Ir.Outcome T
  /-- The state the step reaches before its invariant check, which it reaches exactly where its outcome says so
  (`step_settled`, `settled_of_settles`). -/
  after : outcome.settles = true → Trace.CanonicalWire
  out : List Trace.CanonicalWire

def breakPart (p : Ir.DeadlineV.Part) : {t // t ∈ Ir.DeadlineV.Part.Tag.all.map (·.name)} :=
  ⟨p.tag.name, by cases p <;> decide⟩

/-- A stage that looked for a run of a target and found none, with the range it looked in. -/
inductive Looked where
  | explored (caps : ExploreCaps) (assumes : List Assumed)
  | searched (maxSteps : Nat) (assumes : List Assumed)

def looked (l : Looked) : FieldEl n 3 k lookedShape :=
  match l with
  | .explored c as => obj% lookedShape "explore" { maxDepth := c.maxDepth, maxStates := c.maxStates,
      advances := c.advances, assumes := assumes as }
  | .searched m as => obj% lookedShape "search" { maxSteps := (m : Int), assumes := assumes as }

inductive Asker where
  | prove | search

def Asker.name : Asker → {t // t ∈ askers}
  | .prove => ⟨"prove", by decide⟩
  | .search => ⟨"search", by decide⟩

/-- Why the stages settled nothing of a target. -/
inductive Open (T : Ir.TypeTable) where
  /-- A counterexample to induction at the question `step` of the input kind, and for a deadline the trigger whose
  due time the step lets go, where it is waiting, and the parts it breaks. -/
  | notInductive (kind : Ir.InputKind) (step : InputStep) (cex : Cex T) (trigger : Option Trace.CanonicalWire)
    (breaks : Option (List Ir.DeadlineV.Part))
  | noAnswerAtStep (kind : Ir.InputKind) (step : InputStep) (cause : Smt.Unknown)
  | noAnswer (by_ : Asker) (cause : Smt.Unknown)
  | unread (by_ : Asker) (at_ : Option (Ir.InputKind × InputStep)) (gap : String)

/-- Why the question `step` of the input kind has no answer, as an `open` entry. -/
def Undecided.atStep (kind : Ir.InputKind) (step : InputStep) : Undecided → Open T
  | .unknown c => .noAnswerAtStep kind step c
  | .unreadModel g => .unread .prove (some (kind, step)) g

/-- Why the stage's question about the whole target has no answer, as an `open` entry. -/
def Undecided.whole (by_ : Asker) : Undecided → Open T
  | .unknown c => .noAnswer by_ c
  | .unreadModel g => .unread by_ none g

def openEntry (limit : Int) (o : Open T) : FieldEl n 5 k openShape :=
  match o with
  | .notInductive kind st c trigger breaks =>
    match ho : c.outcome.settles with
    | true => obj% openShape "notInductive" by (refine (outcome_after _ _ _).trans ?_; simp [ho])
      { inputKind := inputKind kind, question := question st, state := c.state, input := c.input, outcome := outcome c.outcome,
        after := c.after ho, out := c.out, trigger := trigger, breaks := breaks.map (·.map breakPart) }
    | false => obj% openShape "notInductive" by (refine (outcome_after _ _ _).trans ?_; simp [ho])
      { inputKind := inputKind kind, question := question st, state := c.state, input := c.input, outcome := outcome c.outcome,
        out := c.out, trigger := trigger, breaks := breaks.map (·.map breakPart) }
  | .noAnswerAtStep kind st c => obj% openShape "noAnswerAtStep"
      { inputKind := inputKind kind, question := question st, cause := ⟨c.name, by cases c <;> decide⟩, resourceLimit := limit }
  | .noAnswer by_ c => obj% openShape "noAnswer"
      { stage := by_.name, cause := ⟨c.name, by cases c <;> decide⟩, resourceLimit := limit }
  | .unread by_ at_ g => obj% openShape "unread"
      { stage := by_.name, inputKind := at_.map (inputKind ·.1), question := at_.map (question ·.2), gap := g }

inductive Finder where
  | explore | search

def Finder.name : Finder → {t // t ∈ [Cli.Stage.explore.ctorName, Cli.Stage.search.ctorName]}
  | .explore => ⟨"explore", by decide⟩
  | .search => ⟨"search", by decide⟩

def holds {d : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV T Nat d) (as : List Assumed) : LineOf (.target .holds) :=
  line% (.target .holds) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .holds, assumes := assumes as }

def unreachable {d : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV T Nat d) (as : List Assumed) :
    LineOf (.target .unreachable) :=
  line% (.target .unreachable) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .unreachable, assumes := assumes as }

def notFound {d : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV T Nat d) (ls : List Looked) :
    LineOf (.target .notFound) :=
  line% (.target .notFound) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .notFound, looked := ls.map looked }

def undecided {d : Ir.Ty} (a : Aim) (model : String) (b : Ir.BoundsV T Nat d) (limit : Int) (os : List (Open T))
    (ls : List Looked) : LineOf (.target .undecided) :=
  line% (.target .undecided) { service := a.service, target := target a.target a.within, id := a.id,
    scope := targetScope model b .undecided, «open» := os.map (openEntry limit), looked := ls.map looked }

/-- The line of a run a stage found of the target: for a property, which it breaks, with the fault its last step
ends in for a target a fault breaks; for an output kind, which it reaches. -/
def found (a : Aim) (by_ : Finder) (trace : String) (steps : Nat) (fault : a.target.MetFault) :
    LineOf (.target (if a.target.breakable then .violated else .reached)) :=
  match a, fault with
  | ⟨service, .behavior g, within, id⟩, () => line% (.target .reached) { service := service,
      target := target (.behavior g) within, id := id, «by» := by_.name, trace := trace, steps := (steps : Int) }
  | ⟨service, .fault g, within, id⟩, f => line% (.target .violated) by cases g <;> rfl
      { service := service, target := target (.fault g) within, id := id, «by» := by_.name, trace := trace,
        steps := (steps : Int), outcome := faultOutcome f }
  | ⟨service, .deadline n, within, id⟩, () => line% (.target .violated) { service := service,
      target := target (.deadline n) within, id := id, «by» := by_.name, trace := trace, steps := (steps : Int) }

end Tazuna.LineOf

namespace Tazuna

variable {T : Ir.TypeTable}

abbrev AnyLine := (kind : Kind) × LineOf kind



/-- The line about the construct `ref`, at the place it is written. -/
def placedLine (places : Ir.SourceMap) (ref : Ir.NodeRef) (line : Ir.SpecPlace → AnyLine) : AnyLine :=
  match places.place ref with
  | some p => line p
  | none => ⟨_, LineOf.internalError (Ir.unplaced ref "check has a line about a construct it cannot place")⟩

def notFunctionBodyLine (p : Ir.SpecPlace) (call : Ir.BodyCall) : AnyLine :=
  ⟨.illegal .notFunctionBody, line% (.illegal .notFunctionBody) { file := p.file, line := (p.line : Int),
    col := (p.col : Int), call := ⟨call.ctorName, by cases call <;> decide⟩ }⟩

def findingLine (places : Ir.SourceMap) : Ir.Finding → AnyLine
  | .duplicateName w within name => placedLine places w fun p => ⟨.illegal .duplicateName, line% (.illegal .duplicateName) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), nameScope := ⟨within.ctorName, by cases within <;> decide⟩,
      name := name }⟩
  | .caseName w name other => placedLine places w fun p => ⟨.illegal .caseName, line% (.illegal .caseName) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), name := name, other := other }⟩
  | .nameCharacters w name => placedLine places w fun p => ⟨.illegal .nameCharacters, line% (.illegal .nameCharacters) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), name := name }⟩
  | .nameNotLiteral w by_ => placedLine places w fun p => ⟨.illegal .nameNotLiteral, line% (.illegal .nameNotLiteral) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), namedBy := ⟨by_.ctorName, by cases by_ <;> decide⟩ }⟩
  | .notFunctionBody w call => placedLine places w (notFunctionBodyLine · call)
  | .duplicateDeclaration w of name declaredBy => placedLine places w fun p => ⟨.illegal .duplicateDeclaration, line% (.illegal .duplicateDeclaration) {
      file := p.file, line := (p.line : Int), col := (p.col : Int), call := ⟨of.ctorName, by cases of <;> decide⟩,
      name := name, declaredBy := declaredBy }⟩
  | .unknownTopic w service topic => placedLine places w fun p => ⟨.illegal .unknownTopic, line% (.illegal .unknownTopic) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, name := topic }⟩
  | .unknownHandle w of name => placedLine places w fun p => ⟨.illegal .unknownHandle, line% (.illegal .unknownHandle) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), call := ⟨of.ctorName, by cases of <;> decide⟩, name := name }⟩
  | .notPlain w role name => placedLine places w fun p => ⟨.illegal .notPlain, line% (.illegal .notPlain) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), role := ⟨role.ctorName, by cases role <;> decide⟩, name := name }⟩
  | .tableKey w role name => placedLine places w fun p => ⟨.illegal .tableKey, line% (.illegal .tableKey) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), role := ⟨role.ctorName, by cases role <;> decide⟩, name := name }⟩
  | .machineKey w service machine => placedLine places w fun p => ⟨.illegal .machineKey, line% (.illegal .machineKey) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, machine := machine }⟩
  | .rejectionType w of name => placedLine places w fun p => ⟨.illegal .rejectionType, line% (.illegal .rejectionType) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), call := ⟨of.ctorName, by cases of <;> decide⟩, name := name }⟩
  | .initialInstances w service machine => placedLine places w fun p => ⟨.illegal .initialInstances, line% (.illegal .initialInstances) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, machine := machine }⟩
  | .initialInvariant w service rules => placedLine places w fun p => ⟨.illegal .initialInvariant, line% (.illegal .initialInvariant) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), service := service, rules := LineOf.rulesOf rules }⟩
  | .minimum r => placedLine places r.place fun p => ⟨.illegal .minimum, line% (.illegal .minimum) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), number := r.name, value := r.value, least := r.least }⟩

def modelFindingLine (places : Ir.SourceMap) (model : String) : Ir.ModelFinding → AnyLine
  | .minimum r => placedLine places r.place fun p => ⟨.illegal .minimum, line% (.illegal .minimum) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := some model, number := r.name, value := r.value, least := r.least }⟩
  | .scopePerService w service cause => placedLine places w fun p => ⟨.illegal .scopePerService, line% (.illegal .scopePerService) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service,
      cause := ⟨cause.ctorName, by cases cause <;> decide⟩ }⟩
  | .notInService w service setting => placedLine places w fun p => ⟨.illegal .notInService, line% (.illegal .notInService) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service,
      setting := ⟨setting.ctorName, by cases setting <;> decide⟩ }⟩
  | .duplicateSetting w service setting => placedLine places w fun p => ⟨.illegal .duplicateSetting, line% (.illegal .duplicateSetting) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service,
      setting := ⟨setting.ctorName, by cases setting <;> decide⟩ }⟩
  | .boundField w service => placedLine places w fun p => ⟨.illegal .boundField, line% (.illegal .boundField) { file := p.file,
      line := (p.line : Int), col := (p.col : Int), model := model, service := service }⟩

end Tazuna
