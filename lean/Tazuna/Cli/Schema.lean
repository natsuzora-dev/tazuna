import Tazuna.Cli.Assumes
import Tazuna.Cli.Target
import Tazuna.Smt.Solver
import Tazuna.Explore.Bfs
import Tazuna.Trace.Run
import Tazuna.Trace.Verify

namespace Tazuna

open Lean (Name)
open Trace (Wire)

/-- What backs a line. -/
inductive Basis where
  | theorems (names : List Name)
  /-- A Lean definition computes what the line says, `why` says which; `names` are the theorems it rests on besides,
  such as reading the spec. -/
  | definitional (why : String) (names : List Name)
  | notAVerdict
deriving BEq

ctor_tags Basis

ctor_tags Cli.Target

namespace Cli

inductive TraceFileError where
  | empty
  | headerOnly
  | noHeader
  | otherFormat (format : Int)
  | unknownService (name : String)
  | notTraceLine (why : Trace.LineError)
  | notJson (message : String)

ctor_tags TraceFileError

/-- A stage of the judging commands. -/
inductive Stage where
  | prove
  | explore
  | search

ctor_names Stage

end Cli

/-- What one line is about. The lines of one run about one thing carry the same fields that name it. -/
inductive LineUnit where
  | run
  | specPlace
  | service
  | target
  | scenario
  | traceFile
  | kind
deriving DecidableEq

enum_list LineUnit

ctor_names LineUnit

/-- What a line with the prefix is about: a prefix names one unit, so a kind's name says its unit. -/
def Prefix.unit : Prefix → LineUnit
  | .build | .budget | .usage | .internal => .run
  | .restricted | .illegal => .specPlace
  | .check | .explore => .service
  | .test => .scenario
  | .verify => .traceFile
  | .target => .target
  | .explain => .kind

def Kind.unit (k : Kind) : LineUnit := k.prefix.unit

/-- What a line about the unit is about, and the fields that name it. -/
def LineUnit.about : LineUnit → String
  | .run => "the run as a whole, which no field names"
  | .specPlace => "a place in the spec: a module's `file`, with `line` and `col` where the line has them"
  | .service => "one service, `service`"
  | .target => "one target of a service, `service` and `target`"
  | .scenario => "one scenario of a service, `service` and `scenario`"
  | .traceFile => "one trace file, `trace`"
  | .kind => "one kind of line, `explained`"

/-- The fields that name the unit: a kind about it must have a slot for each, and one it always carries names it. -/
def LineUnit.keys : LineUnit → List LineField
  | .run => []
  | .specPlace => [.file, .line, .col]
  | .service => [.service]
  | .target => [.service, .target]
  | .scenario => [.service, .scenario]
  | .traceFile => [.trace]
  | .kind => [.explained]

ctor_tags Trace.LineError
ctor_tags Trace.Unread
ctor_tags Trace.BadStep
ctor_tags Smt.Unknown
ctor_tags Explore.Stopped
ctor_tags Ir.TimeUse
ctor_tags Ir.FaultTarget
ctor_tags Ir.BehaviorTarget
ctor_tags Ir.InputKind
ctor_tags Cli.InputStep
ctor_tags Ir.ResponseV.Part

/-- When a slot's field is on its object. -/
inductive Presence where
  | always
  /-- Present exactly when, for one of the conditions, the tag at the path from the slot's object is one of the tags. -/
  | when (conds : List (List LineField × List String))
  /-- Present exactly on lines of these kinds. -/
  | forKinds (kinds : List Kind)
  /-- Present or not by a value, as the condition says in words. -/
  | optional (condition : String)

/-- A field on an object, with when it is there and, for an enumeration, the tags it takes there if fewer. -/
structure Slot where
  field : LineField
  presence : Presence := .always
  narrow : Option (List String) := none

inductive Shape where
  | str
  | int
  /-- A value of the spec, as tazuna writes it in a trace (`Trace.Wire`). -/
  | wire
  /-- Each field a line of a kind carries, keyed by its key, with what it holds, its shape and its presence. -/
  | schema
  | enum (tags : List String)
  | list (of : Shape)
  | obj (slots : List Slot)
  /-- An object whose `tag` names its arm, and whose other fields are the arm's. -/
  | union (arms : List (String × List Slot))

structure FieldSpec where
  holds : String
  shape : Shape

namespace Slot

def req (f : LineField) : Slot := ⟨f, .always, none⟩

def opt (f : LineField) (condition : String) : Slot := ⟨f, .optional condition, none⟩

def onTag (f : LineField) (path : List LineField) (tags : List String) : Slot := ⟨f, .when [(path, tags)], none⟩

def onKinds (f : LineField) (kinds : List Kind) : Slot := ⟨f, .forKinds kinds, none⟩

def narrowed (f : LineField) (tags : List String) : Slot := ⟨f, .always, some tags⟩

end Slot

open Slot Ir Trace

def inadmissibleTags : List String := Inadmissible.Tag.all.map (·.name)

def notEnabledTags : List String := NotEnabled.Tag.all.map (·.name)

def badStepTags : List String :=
  BadStep.Tag.all.flatMap fun
    | .notEnabled => notEnabledTags
    | t => [t.name]

def windowTag : String := "window"

def differsTags : List String := windowTag :: notEnabledTags

def traceInvalidTags : List String :=
  Unread.Tag.all.map (·.name) ++ Cli.TraceFileError.Tag.all.flatMap fun
    | .notTraceLine => LineError.Tag.all.map (·.name)
    | t => [t.name]

def causeTags : List String :=
  (inadmissibleTags ++ notEnabledTags ++ differsTags ++ badStepTags ++ traceInvalidTags ++
    Smt.Unknown.Tag.all.map (·.name) ++ Ir.HandleCause.ctorNames ++ Ir.ScopeCause.ctorNames ++
    Ir.OwnerCause.ctorNames).eraseDups

/-- The target kinds whose lines name the scope the verdict rests on: all but a run's. -/
def targetScoped : List Kind := [.target .holds, .target .undecided, .target .unreachable, .target .notFound]

def faultSlots : Ir.Fault.Tag → List Slot
  | .invariant => [req .rules]
  | .ensures => [req .command, req .rules]
  | .cascadeLimit => []
  | .invalidEffect => [req .request, narrowed .cause [Inadmissible.Tag.rules.name],
    onTag .rules [.cause] [Inadmissible.Tag.rules.name]]

/-- A fault, as tag (its kind) and the fields that kind names. -/
def faultShape : Shape := .union (Ir.Fault.Tag.all.map fun k => (k.name, faultSlots k))

def haltSlots : Halt.Tag → List Slot
  | .answered | .rejected => []
  | .invalid => [narrowed .cause inadmissibleTags, onTag .rules [.cause] [Inadmissible.Tag.rules.name]]
  | .notEnabled => [narrowed .cause notEnabledTags]
  | .fault => [req .fault]

def outcomeArms : List (String × List Slot) :=
  Outcome.Tag.all.flatMap fun
    | .accepted => [(Outcome.Tag.accepted.name, [])]
    | .halted => Halt.Tag.all.map fun h => (h.name, haltSlots h)

def outcomeShape : Shape := .union outcomeArms

def ruleShape : Shape := .obj [req .rule, opt .machine "for an invariant of a machine's instances"]

def variantSlot : Slot := opt .variant "for a kind of one variant of the input's type"

def inputKindShape : Shape := .union (InputKind.Tag.all.map fun t => (t.name, slots t))
where
  slots : InputKind.Tag → List Slot
    | .command | .query => [req .name, variantSlot]
    | .answer => [req .external, req .name, variantSlot]
    | .event => [req .source, req .name, variantSlot]
    | .clock => [opt .machine "for a clock line that fires a machine's timer"]

def stepShape : Shape := .union (Cli.InputStep.Tag.all.map fun t => (t.name, slots t))
where
  slots : Cli.InputStep.Tag → List Slot
    | .command => [req .name]
    | .answer => [req .external, req .name, req .requester, req .payload,
      opt .digest "where another answer kind has the same external, name, requester and payload"]
    | .event => [req .source, req .name]
    | .clock => [opt .machine "for a clock line that fires a machine's timer"]

/-- The arms of a target of each kind, by the tag a line's target carries. -/
def targetArmsOf : Cli.Target.Tag → List (String × List Slot)
  | .fault => FaultTarget.Tag.all.map fun t => (t.name, fault t)
  | .response => [(Cli.Target.Tag.response.name, [req .response, req .within])]
  | .behavior => BehaviorTarget.Tag.all.map fun t => (t.name, behavior t)
where
  fault : FaultTarget.Tag → List Slot
    | .invariant => [opt .machine "for an invariant of a machine's instances", req .rule]
    | .ensures => [req .command, req .rule]
    | .cascade => []
    | .effect => [req .request]
  behavior : BehaviorTarget.Tag → List Slot
    | .accepted => [req .command]
    | .rejected => [req .command, opt .variant "for a rejection of one variant"]
    | .invalidCallers => [req .request]
    | .invalidRules => [req .request, req .rule]
    | .answered => [req .query]
    | .event => [opt .variant "for an event of one variant"]
    | .request => [req .external, req .name]

def targetArms : List (String × List Slot) := Cli.Target.Tag.all.flatMap targetArmsOf

def targetShape : Shape := .union targetArms

/-- Every tag of a target. -/
def Cli.targetTags : List String := targetArms.map (·.1)

def assumedShape : Shape := .union (Cli.Assumed.Tag.all.flatMap fun
  | .run => Step.Assumption.Tag.all.map fun t => (t.name, [req .checkedBy])
  | .timerLate => [(Cli.Assumed.Tag.timerLate.name, [req .machine, req .lateBy, req .checkedBy])]
  | .timerUnbounded => [(Cli.Assumed.Tag.timerUnbounded.name, [req .machine, req .checkedBy])]
  | .invariantTaken => [(Cli.Assumed.Tag.invariantTaken.name,
    [opt .machine "for an invariant of a machine's instances", req .rule, req .checkedBy])]
  | t@.inputsOneAtATime | t@.timeOnClockLines | t@.stateDurable => [(t.name, [req .checkedBy])]
  | .stepsWithinBounds => [(Cli.Assumed.Tag.stepsWithinBounds.name, [req .why, req .checkedBy])])

def scopeShape : Shape := .obj [req .model, onKinds .bounds (targetScoped ++ [.exploreCoverage]),
  onKinds .tries [.verify .undecided], onKinds .exploreDepth [.exploreCoverage], onKinds .exploreStates [.exploreCoverage],
  onKinds .itemsAtMost [.exploreCoverage], onKinds .waits [.exploreCoverage]]

/-- A stage that looked for a run and found none, with the range it looked in. -/
def lookedShape : Shape := .union [
  (Cli.Stage.explore.ctorName, [req .exploreDepth, req .exploreStates, req .itemsAtMost, req .waits, req .assumes]),
  (Cli.Stage.search.ctorName, [req .stepsAtMost, req .assumes])]

/-- Why a target has no verdict. -/
inductive Cli.OpenTag where
  /-- A counterexample to induction. -/
  | notInductive
  /-- prove's question at an input kind's step has no answer. -/
  | noAnswerAtStep
  /-- prove's question about an output kind, or search's, has no answer. -/
  | noAnswer
  /-- Lean did not read a solver model. -/
  | unread

ctor_names Cli.OpenTag

def unknownTags : List String := Smt.Unknown.Tag.all.map (·.name)

def askers : List String := [Cli.Stage.prove.ctorName, Cli.Stage.search.ctorName]

def openShape : Shape := .union [
  (Cli.OpenTag.notInductive.ctorName, [req .inputKind, req .step, req .state, req .input, req .outcome,
    ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
      ([.outcome, .fault, .tag], [Ir.Fault.Tag.invariant.name])], none⟩, req .out,
    opt .trigger "for a response, unless the only part the step breaks is opensLate",
    opt .breaks "for a response"]),
  (Cli.OpenTag.noAnswerAtStep.ctorName, [req .inputKind, req .step, narrowed .cause unknownTags,
    req .resourceLimit]),
  (Cli.OpenTag.noAnswer.ctorName, [narrowed .stage askers, narrowed .cause unknownTags, req .resourceLimit]),
  (Cli.OpenTag.unread.ctorName, [narrowed .stage askers, opt .inputKind "for prove's question at an input kind's step",
    opt .step "for prove's question at an input kind's step", req .gap])]

def coverageShape : Shape := .obj [req .depth, req .stopped, req .values, req .uncoveredTimes]

def inputFieldsShape : Shape := .list (.obj [req .field, req .type,
  opt .boundaries "on Explore.coverage, not on Illegal.valuesMissing",
  opt .modelValues "on Explore.coverage, not on Illegal.valuesMissing"])

def kindNames : List String := Kind.all.map (·.name)

def Basis.Tag.slots : Basis.Tag → List Slot
  | .theorems => [req .backedBy]
  | .definitional => [req .reason, opt .backedBy "where the line rests on reading the spec"]
  | .notAVerdict => []

def basisShape : Shape := .union (Basis.Tag.all.map fun t => (t.name, t.slots))

def LineField.spec : LineField → FieldSpec
  | .message => ⟨"what is wrong, in words", .str⟩
  | .file => ⟨"the source file", .str⟩
  | .line => ⟨"the line number in the file, the trace or the snapshot, from 1", .int⟩
  | .col => ⟨"the column, from 1", .int⟩
  | .service => ⟨"the service", .str⟩
  | .scenario => ⟨"the scenario", .str⟩
  | .scenarioStep => ⟨"the scenario's step, from 1", .int⟩
  | .stage => ⟨"the stage whose question has no answer: prove or search", .enum Cli.Stage.ctorNames⟩
  | .step => ⟨"the prove step whose answer the entry gives: prove asks one question per step, coarser than an input kind and splitting answers finer: a command, an answer to an external's request from one requester with one payload, an event of a source, or a clock line, which may fire a machine's timer", stepShape⟩
  | .trace => ⟨"the trace file, as a path from the working directory: the one verify read, or the one explore or search wrote under the directory given", .str⟩
  | .snapshot => ⟨"the snapshot file", .str⟩
  | .target => ⟨"the target, as tag and fields: a fault target (invariant, ensures, cascade, effect), a response (within: its time limit in milliseconds), or a behavior target (accepted, rejected, invalidCallers, invalidRules, answered, event, request)", targetShape⟩
  | .id => ⟨"the target's id, <service>/<target>: the path of its test input file under the test input directory without .jsonl (names escaped, words joined by spaces); --only keeps the lines whose id it starts", .str⟩
  | .tag => ⟨"which arm of its object: it names the object's other fields", .str⟩
  | .rule => ⟨"a rule's name", .str⟩
  | .machine => ⟨"a machine's name", .str⟩
  | .command => ⟨"a command's name", .str⟩
  | .query => ⟨"a query's name", .str⟩
  | .request => ⟨"the name of a request: a command or query of the service, or an external's", .str⟩
  | .external => ⟨"an external's name", .str⟩
  | .requester => ⟨"the machine or reaction whose send made the request an answer answers", .str⟩
  | .name => ⟨"a name the spec gives: a handle's (a command, a query, an external's request or a source's event), or the name of what the line is about", .str⟩
  | .variant => ⟨"a variant's name", .str⟩
  | .source => ⟨"the service or external that lists an event's source", .str⟩
  | .response => ⟨"a response's name", .str⟩
  | .within => ⟨"a response's time limit, in milliseconds", .int⟩
  | .payload => ⟨"the literal parts of the payload the kind's send writes, or (_)", .str⟩
  | .digest => ⟨"the start of a digest of the kind's send site, which tells apart two kinds its other fields do not", .str⟩
  | .firstInput => ⟨"a pair's first input kind", inputKindShape⟩
  | .secondInput => ⟨"a pair's second input kind", inputKindShape⟩
  | .pairsReached => ⟨"each pair of input kinds explore reached, in the input kinds' order, first by the first: the run's test input file and its number of inputs", .list (.obj [req .firstInput, req .secondInput, req .trace, req .steps])⟩
  | .pairsUnreached => ⟨"each pair of input kinds no run explore tried reaches, in the same order", .list (.obj [req .firstInput, req .secondInput])⟩
  | .cause => ⟨"why, as a tag; each kind lists the tags it takes", .enum causeTags⟩
  | .rules => ⟨"every rule broken, each once and in byte order (the order the spec lists them in shows nowhere), each naming the rule and, for an invariant of a machine's instances, the machine", .list ruleShape⟩
  | .format => ⟨"the trace format number the trace's header names", .int⟩
  | .reads => ⟨"the trace format number this tazuna reads", .int⟩
  | .key => ⟨"the key of the trace line that is missing, extra or holds the wrong JSON type", .str⟩
  | .jsonType => ⟨"the JSON type the line's kind gives the key: string, integer or list of strings", .str⟩
  | .held => ⟨"the string a key that tells the line's kind holds", .str⟩
  | .string => ⟨"a string of the line that holds a code point above U+2FFFF, outside tazuna's strings", .str⟩
  | .fresh => ⟨"the name of a fresh id, {\"fresh\": name}, that the line holds and no out line before it showed", .str⟩
  | .time => ⟨"the time the line names", .int⟩
  | .now => ⟨"the time the trace's clock lines brought", .int⟩
  | .what => ⟨"the kind of handle a step or line names that the service does not list or gives another type: command, query, machine, source (an event's) or request (a request line's command or query)", .enum (Trace.StepHandle.ctorNames ++ Trace.LineHandle.ctorNames).eraseDups⟩
  | .part => ⟨"the part of the trace line that does not read as its type: key (a clock line's machine key), caller or input (a request line's), answer (an answer line's value) or event (an event line's value)", .enum Trace.LinePart.ctorNames⟩
  | .handle => ⟨"the name the step or line gives the handle", .str⟩
  | .count => ⟨"how many pending requests an answer step matches", .int⟩
  | .assumes => ⟨"what the verdict assumes, each with checkedBy, who checks that it holds: verify (verify replaying the implementation's traces), semantics (the spec's own semantics, judged on tazuna's other lines), recorder (nothing tazuna runs: the recorder keeps it by how it records) or unchecked (nothing: the line speaks only of the runs it lets through). Tags: idsShownBeforeUse (ids the service made are used only after an out line showed them; outside ids are unrestricted), stepsTaken (no step of the run ends in fault or notEnabled), stepsBeforeLastTaken (no step before the last ends in fault or notEnabled), lastStepTaken (the run's last step ends in neither fault nor notEnabled), timerLate (machine fires each timer at most lateBy milliseconds after its deadline), timerUnbounded (machine fires each timer at or after its deadline, however late), invariantTaken (an invariant, rule, of the service or of machine, taken as holding before the step, which the run did not prove), inputsOneAtATime (the implementation finishes an input before the trace's next in line), timeOnClockLines (time moves and timers fire only on clock lines, one timer per clock line), stateDurable (the service keeps its state for the whole run, with no restart) and stepsWithinBounds (no step of the run goes past the model's bounds, which prove did not show, as why says). Sorted in that order, then by machine and rule", .list assumedShape⟩
  | .checkedBy => ⟨"who checks that an assumption holds", .enum Cli.CheckedBy.ctorNames⟩
  | .lateBy => ⟨"the most milliseconds a machine fires a timer after its deadline", .int⟩
  | .«by» => ⟨"the stage that found the run", .enum [Cli.Stage.explore.ctorName, Cli.Stage.search.ctorName]⟩
  | .why => ⟨"why prove did not show that no step goes past the model's bounds: pastBounds (an input type holds more items than they allow, or the solver found such a step) or noAnswer (the solver gave no answer within its resource limit)", .enum Cli.BoundsGap.ctorNames⟩
  | .«open» => ⟨"why the stages settled nothing, one entry each: notInductive (a state where every invariant holds and an input whose step breaks the property, which a run may never reach; with the step's state, input, outcome, out lines and, for a response, the trigger and the parts it breaks), noAnswerAtStep (prove's question at an input kind's step has no answer within the resource limit), noAnswer (prove's question about an output kind, or search's question, has no answer within the resource limit) or unread (Lean did not take a solver model, as gap says). A property's entries from prove come one per input kind whose steps prove did not show keep it, in the input kinds' order", .list openShape⟩
  | .looked => ⟨"each later stage that looked for a run and found none, with the range it looked in: explore (its caps, items per input and waits, and the assumptions of its runs) or search (the most inputs of a run, and the assumptions of its runs); empty where prove alone ran", .list lookedShape⟩
  | .scope => ⟨"the model the line rests on and the values of it the line reads, as the model writes them", scopeShape⟩
  | .coverage => ⟨"what explore covered of the scope: its depth, why it stopped, what its inputs tried, and the time uses it does not cover", coverageShape⟩
  | .model => ⟨"the model's name", .str⟩
  | .bounds => ⟨"the written bounds the verdict speaks of (explore checks a step into a state past them but keeps no such state, so no run through one is covered)", .obj [req .atMost, req .except]⟩
  | .atMost => ⟨"the most items: of every list, bag and table a state or an input holds, or of what one bound bounds", .int⟩
  | .«except» => ⟨"each bound of the scope in its order, by the field of the records or the machine whose instances it bounds", .list (.obj [opt .field "for a bound on a field of the records", opt .machine "for a bound on a machine's instances", req .atMost])⟩
  | .field => ⟨"a field, as the names on its path from the records, or from an input's caller or input", .list .str⟩
  | .stepsAtMost => ⟨"the most inputs of a run search looked in, the model's search steps", .int⟩
  | .resourceLimit => ⟨"the model's resource limit per solver question", .int⟩
  | .tries => ⟨"the most tries verify makes on one trace, the model's tries", .int⟩
  | .depth => ⟨"the most inputs of every run explore covered", .int⟩
  | .stopped => ⟨"why explore stopped: exhausted, every state the inputs reach was seen (then runs of the scope's inputs of any length are covered), or the cap that stopped it, exploreStates, a level hit explore's states before its depth, or exploreDepth, it reached explore's depth with states left", .enum (Explore.Stopped.Tag.all.map (·.name))⟩
  | .exploreDepth => ⟨"explore's cap on the inputs of a run", .int⟩
  | .exploreStates => ⟨"explore's cap on the states it keeps", .int⟩
  | .itemsAtMost => ⟨"the most items of a list, bag or table explore's inputs hold", .int⟩
  | .waits => ⟨"the waits explore's inputs try, in milliseconds", .list .int⟩
  | .values => ⟨"what explore's inputs try, per input kind: its fields that try a value and how many outside ids the spec does not name it tries", .list (.obj [req .inputKind, req .inputFields, req .outsideIds])⟩
  | .inputKind => ⟨"an input kind", inputKindShape⟩
  | .inputFields => ⟨"an input kind's Int, String, Date and Id fields, each with its type and, on Explore.coverage, its boundaries and model values", inputFieldsShape⟩
  | .type => ⟨"a field's type", .str⟩
  | .boundaries => ⟨"the values on both sides of each literal the kind's rules compare the field with", .list .wire⟩
  | .modelValues => ⟨"the values of the field's type the model's value set lists", .list .wire⟩
  | .outsideIds => ⟨"how many outside ids the spec does not name the kind tries", .int⟩
  | .uncoveredTimes => ⟨"each way the service computes with times beyond what times_cover and clockTimes_cover cover, one step comparing the time it takes with the state's time and instants moved by at most one written length: durationFromValue (a duration of no literal amount), diff (instant.diff), sum (instant.add on an instant other than a context's now), inputTimes (an input kind that carries more than one instant) and keptTimes (the state can keep an instant to a later step, which compares it with times an earlier step took); where it lists one, explore may not try a time that tells two runs apart, and its looked entries speak only of the runs it tried", .list (.enum (Ir.TimeUse.Tag.all.map (·.name)))⟩
  | .state => ⟨"the state, as wire values", .wire⟩
  | .input => ⟨"the step's input value, as wire values", .wire⟩
  | .after => ⟨"the state the step reaches before its invariant check, which a step reaches exactly when it is accepted or breaks an invariant", .wire⟩
  | .outcome => ⟨"how the step ended, as tag (accepted, answered, rejected, invalid, notEnabled, fault) and fields: for invalid and notEnabled, cause; for a fault, fault; for explore and search, the last step of the trace", outcomeShape⟩
  | .fault => ⟨"the fault, as tag (invariant, ensures, cascadeLimit, invalidEffect) and fields: for invariant, rules; for ensures, command and rules; for invalidEffect, request, cause and rules", faultShape⟩
  | .out => ⟨"the out lines of the step", .list .wire⟩
  | .breaks => ⟨"each part of the response the step breaks: opensLate (a trigger has no deadline within its time), movesLater (an open deadline goes or moves later without its answer) or passes (a clock line passes an open deadline)", .list (.enum (Ir.ResponseV.Part.Tag.all.map (·.name)))⟩
  | .trigger => ⟨"for a response, the waiting trigger whose deadline the step lets go, moves later or passes", .wire⟩
  | .steps => ⟨"the number of inputs of the run found or written", .int⟩
  | .expected => ⟨"the trace lines, as text, the snapshot or the spec has there: for test, the snapshot's line, none where the snapshot has no line there or there is no snapshot", .list .str⟩
  | .actual => ⟨"the trace lines, as text, the run or the trace has there: for test, the run's line, none where the run has no line there", .list .str⟩
  | .gap => ⟨"why Lean did not take a solver model: Lean cannot read the model, or its evaluation rejects the state and input or the run the model decodes to", .str⟩
  | .explained => ⟨"the kind explained", .enum kindNames⟩
  | .unit => ⟨"what one line of the kind is about, which its prefix names: " ++
      ", ".intercalate (LineUnit.all.map fun u => s!"{u.ctorName} ({u.about})"), .enum LineUnit.ctorNames⟩
  | .means => ⟨"what a line of the kind says happened, in a sentence or two", .str⟩
  | .next => ⟨"what to do on a line of the kind", .str⟩
  | .contract => ⟨"exactly what a line of the kind claims", .str⟩
  | .exit => ⟨"the exit code a line of the kind gives; a command exits with its worst line's", .int⟩
  | .basis => ⟨"what backs a line of the kind, as tag and fields: theorems (backedBy), definitional (a Lean definition computes what it says, reason says which, and backedBy, where present, the theorems it rests on besides), notAVerdict (it judges nothing), or ofVerdict (byVerdict: one of the others per verdict and kind of target the line can carry)", basisShape⟩
  | .backedBy => ⟨"the theorems the line rests on, as lean/Tazuna/Axioms.lean names its roots", .list .str⟩
  | .reason => ⟨"why the kind names no theorem: what computes what its line says", .str⟩
  | .fields => ⟨"each field a line of the kind can carry, with what it holds, its shape and when it is present", .schema⟩
  | .nameScope => ⟨"what the name is one of: the spec's services and externals, a service's requests, sources, machines, reactions, deadlines (responses), scenarios or event names, an external's declarations, one owner's rules, fresh labels, or a custom type's variants", .enum Ir.NameScope.ctorNames⟩
  | .other => ⟨"the earlier name that differs from `name` only by ASCII case", .str⟩
  | .customType => ⟨"a custom type's name, with its module", .str⟩
  | .namedBy => ⟨"the call whose name is no string literal", .enum Ir.NamedBy.ctorNames⟩
  | .handleKind => ⟨"the kind of handle: command, query, externalCommand, externalQuery or source", .enum Ir.DeclKind.ctorNames⟩
  | .declaredBy => ⟨"the service or external that declares the handle", .str⟩
  | .role => ⟨"what the type is in the spec: the records, a machine's state or key, the event, the caller, a request's input, output or rejection, an external's declared types, what a kept function captures, or a table a kept function computes", .enum Ir.TypeRole.ctorNames⟩
  | .setting => ⟨"the scope's setting: a bound, a values or a machine_instances", .enum Ir.ScopeSetting.ctorNames⟩
  | .number => ⟨"the name the DSL gives the number, with the entry's place from 1 for a list's entry, as waits[2]", .str⟩
  | .value => ⟨"the number written, a duration's in milliseconds", .int⟩
  | .least => ⟨"the least value the number may take", .int⟩
  | .measure => ⟨"which measure of the run: questions (the scripts sent to the solver, an answer the cache keeps counted as sent), states (the sum of Explore.coverage's states over every service) or transitions (the sum of its transitions)", .enum (Measure.all.map (·.name))⟩
  | .spent => ⟨"the run's measure", .int⟩
  | .budget => ⟨"the budget: the most the model allows", .int⟩
  | .states => ⟨"for explore, the states first reached at each depth, from depth 0", .list .int⟩
  | .transitions => ⟨"for explore, the steps it ran and checked, a step counting once per order of its cascade it ran", .int⟩

namespace Shape

/-- The tags an enumeration takes on a slot: the slot's narrowing, or every tag where it narrows none. -/
def narrowTo : Option (List String) → List String → List String
  | some ts, _ => ts
  | none, tags => tags

/-- The fields an object of the shape names itself, not those their own shapes name. -/
def slotFields : Shape → List LineField
  | .obj slots => slots.map (·.field)
  | .union arms => .tag :: arms.flatMap fun (_, slots) => slots.map (·.field)
  | .list s => slotFields s
  | .str | .int | .wire | .schema | .enum _ => []

end Shape

/-- How deeply a field's shape nests the shapes of other fields: one more than the deepest field it names. -/
def LineField.rankWithin : Nat → LineField → Nat
  | 0, _ => 0
  | n + 1, f => ((LineField.spec f).shape.slotFields.map (rankWithin n)).foldl max 0 + 1

/-- A field's rank: no chain of fields through the table is longer than the fields, so their count is fuel enough. -/
def LineField.rank (f : LineField) : Nat := rankWithin LineField.all.length f

set_option maxRecDepth 100000 in
/-- The table is acyclic: a field's shape names only fields of lower rank. -/
theorem LineField.rank_lt {f g : LineField} (h : g ∈ (LineField.spec f).shape.slotFields) : g.rank < f.rank :=
  all f (LineField.mem_all f) g h
where
  all : ∀ f ∈ LineField.all, ∀ g ∈ (LineField.spec f).shape.slotFields, g.rank < f.rank := by decide

namespace Shape

/-- Every field the shape names itself ranks below `n`, so a walk into their shapes recurses on less. -/
def Under (n : Nat) (s : Shape) : Prop := ∀ g ∈ s.slotFields, g.rank < n

theorem lt_succ_sum {ks : List Nat} {k : Nat} (h : k ∈ ks) : k < ks.sum + 1 := by
  induction ks with
  | nil => simp at h
  | cons x ks ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- A rank every field the shape names lies below. -/
def bound (s : Shape) : { n // s.Under n } :=
  ⟨(s.slotFields.map LineField.rank).sum + 1, fun _ hg => lt_succ_sum (List.mem_map_of_mem hg)⟩

theorem under_spec (f : LineField) : (LineField.spec f).shape.Under f.rank := fun _ h => LineField.rank_lt h

theorem under_obj {n : Nat} {slots : List Slot} {s : Slot} (h : (Shape.obj slots).Under n) (hs : s ∈ slots) :
    s.field.rank < n :=
  h _ (List.mem_map_of_mem hs)

theorem under_arm {n : Nat} {arms : List (String × List Slot)} {t : String} {slots : List Slot}
    (h : (Shape.union arms).Under n) (ha : (t, slots) ∈ arms) : (Shape.obj slots).Under n := fun g hg =>
  h g (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨(t, slots), ha, hg⟩))

theorem mem_of_lookup {arms : List (String × List Slot)} {t : String} {slots : List Slot}
    (h : arms.lookup t = some slots) : (t, slots) ∈ arms := by
  induction arms with
  | nil => simp at h
  | cons a arms ih =>
    obtain ⟨k, v⟩ := a
    simp only [List.lookup] at h
    split at h
    · rename_i hk; cases h; simp at hk; subst hk; simp
    · exact List.mem_cons_of_mem _ (ih h)

/-- The tags at the end of `path` from an object of `slots`: an enumeration's, narrowed where the slot narrows it, or
a union's arms for its `tag`. -/
def tagsAt (slots : List Slot) : List LineField → Option (List String)
  | [] => none
  | f :: rest => do
    let s ← slots.find? (·.field == f)
    match (LineField.spec f).shape with
    | .enum tags => if rest.isEmpty then some (narrowTo s.narrow tags) else none
    | .obj inner => tagsAt inner rest
    | .union arms =>
      if rest == [.tag] then some (arms.map (·.1))
      else (arms.attach.findSome? fun ⟨(_, inner), _⟩ => tagsAt inner rest)
    | .list _ | .str | .int | .wire | .schema => none

/-- What is wrong with a list of slots: a field twice, or a condition whose path reaches no tag or names a tag the
field there does not take. -/
def slotProblems (slots : List Slot) : List String :=
  let fields := slots.map (·.field)
  let twice := (fields.filter fun f => (fields.filter (· == f)).length > 1).eraseDups.map
    (s!"{·.toKey} is listed twice")
  twice ++ slots.flatMap fun s => match s.presence with
    | .when conds => conds.flatMap fun (path, tags) =>
      let at_ := ".".intercalate (path.map (·.toKey))
      match tagsAt (slots ++ [Slot.req .tag]) path with
      | none => [s!"{s.field.toKey}'s condition {at_} reaches no tag"]
      | some ts => (tags.filter (!ts.contains ·)).map (s!"{s.field.toKey}'s condition names {·}, no tag of {at_}")
    | .forKinds [] => [s!"{s.field.toKey} is present on no kind"]
    | .always | .forKinds (_ :: _) | .optional _ => []

def problemsUnder (n : Nat) : (s : Shape) → s.Under n → List String
  | .obj slots, h => slotProblems slots ++ slots.attach.flatMap fun ⟨s, hs⟩ =>
    have := under_obj h hs
    problemsUnder s.field.rank (LineField.spec s.field).shape (under_spec s.field)
  | .union arms, _ =>
    (if (arms.map (·.1)).eraseDups.length != arms.length then ["a union names an arm twice"] else []) ++
      arms.flatMap fun (_, slots) => slotProblems (Slot.req .tag :: slots)
  | .list s, h => problemsUnder n s h
  | .str, _ | .int, _ | .wire, _ | .schema, _ | .enum _, _ => []
termination_by s => (n, sizeOf s)
decreasing_by
  · exact Prod.Lex.left _ _ this
  · exact Prod.Lex.right _ (by simp)

def problems (s : Shape) : List String := problemsUnder s.bound.1 s s.bound.2

def fieldsUnder (n : Nat) : (s : Shape) → s.Under n → List LineField
  | .obj slots, h => slots.attach.flatMap fun ⟨s, hs⟩ =>
    have := under_obj h hs
    s.field :: fieldsUnder s.field.rank (LineField.spec s.field).shape (under_spec s.field)
  | .union arms, h => .tag :: arms.attach.flatMap fun ⟨(t, slots), ha⟩ =>
    have : sizeOf slots < sizeOf arms := by have := List.sizeOf_lt_of_mem ha; simp at this; omega
    fieldsUnder n (.obj slots) (under_arm h ha)
  | .list s, h => fieldsUnder n s h
  | .str, _ | .int, _ | .wire, _ | .schema, _ | .enum _, _ => []
termination_by s => (n, sizeOf s)
decreasing_by
  · exact Prod.Lex.left _ _ this
  · exact Prod.Lex.right _ (by simp; omega)
  · exact Prod.Lex.right _ (by simp)

/-- Every field an object of the shape can carry, nested ones included. -/
def fields (s : Shape) : List LineField := fieldsUnder s.bound.1 s s.bound.2

end Shape

#guard LineField.all.all fun f => (Shape.problems (LineField.spec f).shape).isEmpty

/-- The string at `key` of the object `j`. -/
def strAt (j : Wire) (key : String) : Option String := (Ir.Surface.field? j key).bind Trace.Wire.str?

/-- The tag at `path` from the object `j`. -/
def tagAt (j : Wire) : List LineField → Option String
  | [] => none
  | [f] => strAt j f.toKey
  | f :: rest => (Ir.Surface.field? j f.toKey).bind (tagAt · rest)

def Presence.holds (kind : Kind) (j : Wire) : Presence → Option Bool
  | .always => some true
  | .when conds => some (conds.any fun (path, tags) => (tagAt j path).any tags.contains)
  | .forKinds ks => some (ks.any (·.name == kind.name))
  | .optional _ => none

mutual

/-- What is wrong with `j` as a value of `shape` on a line of `kind`, at `at_`. -/
def Shape.checkUnder (kind : Kind) (at_ : String) (narrow : Option (List String)) (n : Nat) :
    (s : Shape) → s.Under n → Wire → List String
  | .str, _, .str _ | .wire, _, _ | .schema, _, .obj _ => []
  | .int, _, .num _ => []
  | .enum tags, _, .str t =>
    let ts := Shape.narrowTo narrow tags
    if ts.contains t then [] else [s!"{at_} holds {t}, none of {ts}"]
  | .list s, h, .arr xs => xs.zipIdx.flatMap fun (x, i) => Shape.checkUnder kind s!"{at_}[{i}]" none n s h x
  | .obj slots, h, j@(.obj _) => checkSlotsUnder kind s!"{at_}." [] n slots h j
  | .union arms, h, j@(.obj _) => match strAt j LineField.tag.toKey with
    | some t => match hl : arms.lookup t with
      | some slots =>
        have ha := Shape.mem_of_lookup hl
        have : sizeOf slots < sizeOf arms := by have := List.sizeOf_lt_of_mem ha; simp at this; omega
        checkSlotsUnder kind s!"{at_}." [LineField.tag.toKey] n slots (Shape.under_arm h ha) j
      | none => [s!"{at_} has the tag {t}, none of {arms.map (·.1)}"]
    | none => [s!"{at_} has no tag"]
  | _, _, j => [s!"{at_} holds {j.print}, not of its shape"]
termination_by s => (n, sizeOf s)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.right; simp)

/-- What is wrong with the object `j` on a line of `kind` as an object of `slots`, whose keys `known` need no slot. -/
def checkSlotsUnder (kind : Kind) (at_ : String) (known : List String) (n : Nat) (slots : List Slot)
    (h : (Shape.obj slots).Under n) (j : Wire) : List String :=
  let keys := j.keys
  let unknown := (keys.filter fun k => !known.contains k && !slots.any (·.field.toKey == k)).map
    (s!"{at_}{·} is no field of it")
  unknown ++ slots.attach.flatMap fun ⟨s, hs⟩ =>
    have := Shape.under_obj h hs
    let key := s.field.toKey
    let check (v : Wire) := Shape.checkUnder kind s!"{at_}{key}" s.narrow s.field.rank (LineField.spec s.field).shape
      (Shape.under_spec s.field) v
    match Ir.Surface.field? j key, s.presence.holds kind j with
    | some v, some false => [s!"{at_}{key} is present where its kind leaves it out"] ++ check v
    | some v, _ => check v
    | none, some true => [s!"{at_}{key} is missing"]
    | none, _ => []
termination_by (n, sizeOf slots)
decreasing_by all_goals exact Prod.Lex.left _ _ this

end

def checkSlots (kind : Kind) (at_ : String) (known : List String) (slots : List Slot) (j : Wire) : List String :=
  let b := (Shape.obj slots).bound
  checkSlotsUnder kind at_ known b.1 slots b.2 j

end Tazuna
