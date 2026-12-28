import Tazuna.Cli.Assumes
import Tazuna.Cli.Target
import Tazuna.Smt.Solver
import Tazuna.Explore.Bfs
import Tazuna.Trace.Run
import Tazuna.Trace.Verify

namespace Tazuna

open Lean (Name)
open Trace (Wire)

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

inductive MalformedFile where
  | empty
  | headerOnly
  | noHeader
  | otherFormat (format : Int)
  | unknownService (name : String)
  | notTraceLine (why : Trace.MalformedLine)
  | notJson (message : String)

ctor_tags MalformedFile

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
  | traceFile
  | kind
deriving DecidableEq

enum_list LineUnit

ctor_names LineUnit

/-- What a line with the prefix is about: a prefix names one unit, so a kind's name says its unit. -/
def Prefix.unit : Prefix → LineUnit
  | .build | .budget | .usage | .system | .internal => .run
  | .restricted | .illegal => .specPlace
  | .check | .explore | .generate => .service
  | .verify => .traceFile
  | .target => .target
  | .explain => .kind

def Kind.unit (k : Kind) : LineUnit := k.prefix.unit

/-- What a line about the unit is about, and the fields that name it. -/
def LineUnit.about : LineUnit → String
  | .run => "the run as a whole, which no field names"
  | .specPlace => "a place in the spec: a module's `file`, `line` and `col`"
  | .service => "one service, `service`"
  | .target => "one target of a service, `service` and `target`"
  | .traceFile => "one trace file, `trace`"
  | .kind => "one kind of line, `explained`"

/-- The fields that name the unit: a kind about it must have a slot for each, and one it always carries names it. -/
def LineUnit.keys : LineUnit → List LineField
  | .run => []
  | .specPlace => [.file, .line, .col]
  | .service => [.service]
  | .target => [.service, .target]
  | .traceFile => [.trace]
  | .kind => [.explained]

ctor_tags Trace.MalformedLine
ctor_tags Trace.Malformed
ctor_tags Smt.Unknown
ctor_tags Explore.Stopped
ctor_tags Ir.TimeUse
ctor_tags Ir.FaultTarget
ctor_tags Ir.BehaviorTarget
ctor_tags Ir.InputKind
ctor_tags Cli.InputStep
ctor_tags Ir.DeadlineV.Part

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

def windowTag : String := "window"

def differsTags : List String := windowTag :: notEnabledTags

def malformedTags : List String :=
  Malformed.Tag.all.map (·.name) ++ Cli.MalformedFile.Tag.all.flatMap fun
    | .notTraceLine => MalformedLine.Tag.all.map (·.name)
    | t => [t.name]

def faultTags : List String := Ir.Fault.Tag.all.map (·.name)

def causeTags : List String :=
  (inadmissibleTags ++ notEnabledTags ++ faultTags ++ differsTags ++ malformedTags ++
    Smt.Unknown.Tag.all.map (·.name) ++ Ir.ScopeCause.ctorNames ++ Cli.BoundsGap.ctorNames).eraseDups

/-- The target kinds whose lines name the scope the verdict rests on: all but a run's. -/
def targetScoped : List Kind := [.target .holds, .target .undecided, .target .unreachable, .target .notFound]

/-- A fault on the object it ends: `cause` names the fault, and beside it are the fields that fault names, the rules
it broke and the command or request they are of. -/
def faultSlots : List Slot :=
  [narrowed .cause faultTags,
    onTag .command [.cause] [Ir.Fault.Tag.ensures.name],
    onTag .request [.cause] [Ir.Fault.Tag.invalidOwnRequest.name],
    onTag .rules [.cause] [Ir.Fault.Tag.invariant.name, Ir.Fault.Tag.ensures.name, Ir.Fault.Tag.invalidOwnRequest.name]]

def haltSlots : Halt.Tag → List Slot
  | .resolved | .rejected => []
  | .invalid => [narrowed .cause inadmissibleTags, onTag .rules [.cause] [Inadmissible.Tag.rules.name]]
  | .notEnabled => [narrowed .cause notEnabledTags]
  | .fault => faultSlots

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
    | .response => [req .external, req .name, variantSlot]
    | .event => [req .declaredBy, req .name, variantSlot]
    | .clock => []
    | .timer => [req .machine]

def questionShape : Shape := .union (Cli.InputStep.Tag.all.map fun t => (t.name, slots t))
where
  slots : Cli.InputStep.Tag → List Slot
    | .command => [req .name]
    | .response => [req .external, req .name, req .requester, req .payload,
      opt .digest "where another response kind has the same external, name, requester and payload"]
    | .event => [req .declaredBy, req .name]
    | .clock => []
    | .timer => [req .machine]

/-- The arms of a target of each kind, by the tag a line's target carries. -/
def targetArmsOf : Cli.Target.Tag → List (String × List Slot)
  | .fault => FaultTarget.Tag.all.map fun t => (t.name, fault t)
  | .deadline => [(Cli.Target.Tag.deadline.name, [req .deadline, req .within])]
  | .behavior => BehaviorTarget.Tag.all.map fun t => (t.name, behavior t)
where
  fault : FaultTarget.Tag → List Slot
    | .invariant => [opt .machine "for an invariant of a machine's instances", req .rule]
    | .ensures => [req .command, req .rule]
    | .cascade => []
    | .ownRequest => [req .request]
  behavior : BehaviorTarget.Tag → List Slot
    | .accepted => [req .command]
    | .rejected => [req .command, opt .variant "for a rejection of one variant"]
    | .invalidCallers => [req .request]
    | .invalidRules => [req .request, req .rule]
    | .resolved => [req .query]
    | .event => [opt .variant "for an event of one variant"]
    | .request => [req .external, req .name]

def targetArms : List (String × List Slot) := Cli.Target.Tag.all.flatMap targetArmsOf

def targetShape : Shape := .union targetArms

def assumedShape : Shape := .union (Cli.Assumed.Tag.all.flatMap fun
  | .run => Step.Assumption.Tag.all.map fun t => (t.name, [req .checkedBy])
  | .timerLate => [(Cli.Assumed.Tag.timerLate.name, [req .machine, req .lateBy, req .checkedBy])]
  | .timerUnbounded => [(Cli.Assumed.Tag.timerUnbounded.name, [req .machine, req .checkedBy])]
  | .invariantTaken => [(Cli.Assumed.Tag.invariantTaken.name,
    [opt .machine "for an invariant of a machine's instances", req .rule, req .checkedBy])]
  | t@.traceFaithful | t@.inputsOneAtATime | t@.timeOnClockLines | t@.stateDurable => [(t.name, [req .checkedBy])]
  | .stepsWithinBounds => [(Cli.Assumed.Tag.stepsWithinBounds.name, [narrowed .cause Cli.BoundsGap.ctorNames, req .checkedBy])])

def scopeShape : Shape := .obj [req .model, onKinds .bounds (targetScoped ++ [.exploreCoverage, .generateWritten]),
  onKinds .maxDepth [.exploreCoverage], onKinds .maxStates [.exploreCoverage], onKinds .advances [.exploreCoverage, .generateWritten],
  onKinds .values [.generateWritten]]

def limitsShape : Shape := .obj [req .model, req .tryLimit]

/-- A stage that looked for a run and found none, with the range it looked in. -/
def lookedShape : Shape := .union [
  (Cli.Stage.explore.ctorName, [req .maxDepth, req .maxStates, req .advances, req .assumes]),
  (Cli.Stage.search.ctorName, [req .maxSteps, req .assumes])]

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
  (Cli.OpenTag.notInductive.ctorName, [req .inputKind, req .question, req .state, req .input, req .outcome,
    ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
      ([.outcome, .cause], [Ir.Fault.Tag.invariant.name])], none⟩, req .out,
    opt .trigger "for a deadline, unless the only part the step breaks is opensLate",
    opt .breaks "for a deadline"]),
  (Cli.OpenTag.noAnswerAtStep.ctorName, [req .inputKind, req .question, narrowed .cause unknownTags,
    req .resourceLimit]),
  (Cli.OpenTag.noAnswer.ctorName, [narrowed .stage askers, narrowed .cause unknownTags, req .resourceLimit]),
  (Cli.OpenTag.unread.ctorName, [narrowed .stage askers, opt .inputKind "for prove's question at an input kind's step",
    opt .question "for prove's question at an input kind's steps", req .gap])]

/-- Combinations of an input's kind, the output kinds its step shows and the kinds it came right after. -/
def combinationsShape : Shape := .list (.obj [req .inputKind, req .shows, req .previous])

def coverageShape : Shape := .obj [req .depth, req .stopped, req .values, req .uncoveredTimes]

def inputFieldsShape : Shape := .list (.obj [req .field, req .type,
  opt .boundaries "on Explore.coverage and Generate.written, not on Illegal.valuesMissing",
  opt .modelValues "on Explore.coverage and Generate.written, not on Illegal.valuesMissing"])

def kindNames : List String := Kind.all.map (·.name)

def Basis.Tag.slots : Basis.Tag → List Slot
  | .theorems => [req .backedBy]
  | .definitional => [req .reason, opt .backedBy "where the line rests on reading the spec"]
  | .notAVerdict => []

def basisShape : Shape := .union (Basis.Tag.all.map fun t => (t.name, t.slots))

def LineField.spec : LineField → FieldSpec
  | .message => ⟨"what is wrong, in words", .str⟩
  | .file => ⟨"the source file", .str⟩
  | .line => ⟨"the line number in the file or the trace, from 1", .int⟩
  | .col => ⟨"the column, from 1", .int⟩
  | .service => ⟨"the service", .str⟩
  | .stage => ⟨"the stage whose question has no answer: prove or search", .enum Cli.Stage.ctorNames⟩
  | .question => ⟨"prove's question whose answer the entry gives: prove asks one question per group of steps, coarser than an input kind and splitting responses finer: the steps of a command, of a response to an external's request from one requester with one payload, of an event of a topic, of a clock line, or of a machine's timer line", questionShape⟩
  | .trace => ⟨"the trace file, as a path from the working directory: the one verify read, or the one explore or search wrote under examples/generated", .str⟩
  | .target => ⟨"the target, as tag and fields: a fault target (invariant, ensures, cascade, ownRequest), a deadline (within: its time limit in milliseconds), or a behavior target (accepted, rejected, invalidCallers, invalidRules, resolved, event, request)", targetShape⟩
  | .id => ⟨"the target's id: its service, then `properties` or `outputs`, then what it is of, an owner before what it owns, the levels joined by `/` and each level's kind and names by `.`, such as counter/outputs/command.add/accepted; it is the path of the target's test input file under examples/generated without .jsonl, and --only keeps the lines whose id it starts", .str⟩
  | .tag => ⟨"which arm of its object: it names the object's other fields", .str⟩
  | .rule => ⟨"a rule's name", .str⟩
  | .machine => ⟨"a machine's name", .str⟩
  | .command => ⟨"a command's name", .str⟩
  | .query => ⟨"a query's name", .str⟩
  | .request => ⟨"the name of a request: a command or query of the service, or an external's", .str⟩
  | .external => ⟨"an external's name", .str⟩
  | .requester => ⟨"the machine or reaction that sent the request a response is to", .str⟩
  | .name => ⟨"a name the spec gives: a handle's (a command, a query, an external's request or a topic's event), or the name of what the line is about", .str⟩
  | .variant => ⟨"a variant's name", .str⟩
  | .deadline => ⟨"a deadline's name", .str⟩
  | .within => ⟨"a deadline's time limit, in milliseconds", .int⟩
  | .payload => ⟨"the literal parts of the payload the kind's request writes, or (_)", .str⟩
  | .digest => ⟨"the start of a digest of where the spec writes the kind's request, which tells apart two kinds its other fields do not", .str⟩
  | .cause => ⟨"why, as a tag; each kind lists the tags it takes", .enum causeTags⟩
  | .rules => ⟨"every rule broken, each once and in byte order (the order the spec lists them in shows nowhere), each naming the rule and, for an invariant of a machine's instances, the machine", .list ruleShape⟩
  | .format => ⟨"the trace format number the trace's header names", .int⟩
  | .reads => ⟨"the trace format number this tazuna reads", .int⟩
  | .key => ⟨"the key of the trace line that is missing, extra or holds the wrong JSON type", .str⟩
  | .jsonType => ⟨"the type the line's kind gives the key: string, nonNegativeInteger (an integer that is not negative) or stringList (a list of strings)", .enum Trace.JsonType.ctorNames⟩
  | .held => ⟨"the string a key that tells the line's kind holds", .str⟩
  | .string => ⟨"a string of the line that holds a code point above U+2FFFF, outside tazuna's strings", .str⟩
  | .idName => ⟨"the trace's name of an id the line holds that no out line before it showed: a fresh id's, {\"fresh\": name}, or the request id a response line's `to` gives", .str⟩
  | .what => ⟨"the kind of handle a trace line names that the service does not list or gives another type: machine, topic (an event's) or request (a request line's command or query)", .enum Trace.LineHandle.ctorNames⟩
  | .part => ⟨"the part of the trace line that does not read as its type: key (a timer line's machine key), caller or payload (a request line's), response (a response line's value) or event (an event line's value)", .enum Trace.LinePart.ctorNames⟩
  | .handle => ⟨"the handle the line names: a timer line's machine, a request line's command or query, an event line's topic as <declaredBy>.<name>, or, for a response line, the request it answers as <external>.<request>", .str⟩
  | .assumes => ⟨"what the verdict assumes, each with checkedBy, who checks that it holds: verify (verify replaying the implementation's traces), semantics (the spec's own semantics, judged on tazuna's other lines), recorder (nothing tazuna runs: the recorder keeps it by how it records) or unchecked (nothing: the line speaks only of the runs it lets through). Tags: idsShownBeforeUse (ids the service made are used only after an out line showed them; outside ids are unrestricted), stepsTaken (no step of the run ends in fault or notEnabled), stepsBeforeLastTaken (no step before the last ends in fault or notEnabled), timerLate (machine fires each timer at most lateBy milliseconds after it is due), timerUnbounded (machine fires each timer once it is due, however late), invariantTaken (an invariant, rule, of the service or of machine, taken as holding before the step, which the run did not prove), traceFaithful (the trace is true to what crossed the service's boundary: an in line for every input the implementation received, none dropped, in the order received, and each line stating in the spec's terms what was received or sent), inputsOneAtATime (the implementation finishes an input before the trace's next in line), timeOnClockLines (time moves only on clock lines, and a timer fires only on its timer line), stateDurable (the run starts in the spec's initial state, and the service holds its state unbroken to the end: no data from before the trace, no restart) and stepsWithinBounds (no step of the run goes past the model's bounds, which prove did not show; cause says why: pastBounds, an input type holds more items than they allow or the solver found such a step, or noAnswer, the solver gave no answer within its resource limit). Sorted in that order, then by machine and rule", .list assumedShape⟩
  | .checkedBy => ⟨"who checks that an assumption holds", .enum Cli.CheckedBy.ctorNames⟩
  | .lateBy => ⟨"the most milliseconds a machine fires a timer after it is due", .int⟩
  | .«by» => ⟨"the stage that found the run", .enum [Cli.Stage.explore.ctorName, Cli.Stage.search.ctorName]⟩
  | .«open» => ⟨"why the stages settled nothing, one entry each: notInductive (a state where every invariant holds and an input whose step breaks the property, which a run may never reach; with the step's state, input, outcome, out lines and, for a deadline, the trigger and the parts it breaks), noAnswerAtStep (prove's question at an input kind's step has no answer within the resource limit), noAnswer (prove's question about an output kind, or search's question, has no answer within the resource limit) or unread (Lean did not take a solver model, as gap says). A property's entries from prove come one per input kind whose steps prove did not show keep it, in the input kinds' order", .list openShape⟩
  | .looked => ⟨"each later stage that looked for a run and found none, with the range it looked in: explore (its caps, items per input and advances, and the assumptions of its runs) or search (the most inputs of a run, and the assumptions of its runs); empty where prove alone ran", .list lookedShape⟩
  | .scope => ⟨"the model the line rests on and the values of it the line reads, as the model writes them", scopeShape⟩
  | .limits => ⟨"the model the line rests on and the limits of it the line reads, as the model writes them", limitsShape⟩
  | .coverage => ⟨"what explore covered of the scope: its depth, why it stopped, what its inputs tried, and the time uses it does not cover", coverageShape⟩
  | .model => ⟨"the model's name", .str⟩
  | .bounds => ⟨"the written bounds the verdict speaks of (explore checks a step into a state past them but keeps no such state, so no run through one is covered; every state of a run generate writes is within them)", .obj [req .maxItems, req .except]⟩
  | .maxItems => ⟨"the most items: of every list, bag and table a state or an input holds, or of what one bound bounds", .int⟩
  | .«except» => ⟨"each bound of the scope in its order, by the field of the data or the machine whose instances it bounds", .list (.obj [opt .field "for a bound on a field of the data", opt .machine "for a bound on a machine's instances", req .maxItems])⟩
  | .field => ⟨"a field, as the names on its path from the data, or from an input's caller or payload", .list .str⟩
  | .maxSteps => ⟨"the most inputs of a run search looked in, the model's search `max_steps`", .int⟩
  | .resourceLimit => ⟨"the model's resource limit per solver question", .int⟩
  | .tryLimit => ⟨"the most tries verify makes on one trace, the model's `try_limit`", .int⟩
  | .depth => ⟨"the most inputs of every run explore covered", .int⟩
  | .stopped => ⟨"why explore stopped: exhausted, every state the inputs reach was seen (then runs of the scope's inputs of any length are covered), or the cap that stopped it, maxStates, a level hit explore's `max_states` before its `max_depth`, or maxDepth, it reached explore's `max_depth` with states left", .enum (Explore.Stopped.Tag.all.map (·.name))⟩
  | .maxDepth => ⟨"the most inputs of a run explore tries, the model's explore `max_depth`", .int⟩
  | .maxStates => ⟨"the most states explore keeps, the model's explore `max_states`", .int⟩
  | .advances => ⟨"the lengths of time the clock lines explore and generate try advance by, in milliseconds, the model's explore `advances`", .list .int⟩
  | .values => ⟨"what the inputs of explore and generate try, per input kind: its fields that try a value and how many outside ids the spec does not name its Id fields try, 0 for a kind without one", .list (.obj [req .inputKind, req .inputFields, req .outsideIds])⟩
  | .inputKind => ⟨"an input kind", inputKindShape⟩
  | .inputFields => ⟨"an input kind's Int, String, Date and Id fields, each with its type and, but on Illegal.valuesMissing, its boundaries and model values", inputFieldsShape⟩
  | .type => ⟨"a field's type", .str⟩
  | .boundaries => ⟨"the values on both sides of each literal the kind's rules compare the field with", .list .wire⟩
  | .modelValues => ⟨"the values of the field's type the model's `values` list for the kind", .list .wire⟩
  | .outsideIds => ⟨"how many outside ids the spec does not name the kind tries", .int⟩
  | .uncoveredTimes => ⟨"each way the service computes with times beyond what times_cover and clockTimes_cover cover, one step comparing the time it takes with the state's time and instants moved by at most one written length: durationFromValue (a duration of no literal amount), diff (instant.diff), sum (instant.add on an instant other than a context's now), inputTimes (an input kind that carries more than one instant) and keptTimes (the state can keep an instant to a later step, which compares it with times an earlier step took); where it lists one, explore may not try a time that tells two runs apart, and its looked entries speak only of the runs it tried", .list (.enum (Ir.TimeUse.Tag.all.map (·.name)))⟩
  | .state => ⟨"the state, as wire values: its data, machines (each machine's instances), pending requests, now, and the counters fresh and nextId", .wire⟩
  | .input => ⟨"the in line of the step, as the step's trace writes it", .wire⟩
  | .after => ⟨"the state the step reaches before its invariant check, which a step reaches exactly when it is accepted or breaks an invariant", .wire⟩
  | .outcome => ⟨"how the step ended, as tag (accepted, resolved, rejected, invalid, notEnabled, fault) and fields: for invalid, notEnabled and fault, cause, and for a fault what it names beside (invariant: rules; ensures: command and rules; invalidOwnRequest: request and rules; cascadeLimit: nothing); for explore and search, the last step of the trace", outcomeShape⟩
  | .out => ⟨"the out lines of the step", .list .wire⟩
  | .breaks => ⟨"each part of the deadline the step breaks: opensLate (a trigger has no due time within its time), movesLater (a waiting due time goes or moves later before its event comes) or passes (a clock line passes a waiting due time)", .list (.enum (Ir.DeadlineV.Part.Tag.all.map (·.name)))⟩
  | .trigger => ⟨"for a deadline, the waiting trigger whose due time the step lets go, moves later or passes", .wire⟩
  | .steps => ⟨"the number of inputs of the run found or written", .int⟩
  | .expected => ⟨"the trace lines, as text, the spec has there", .list .str⟩
  | .actual => ⟨"the trace lines, as text, the trace has there", .list .str⟩
  | .gap => ⟨"why Lean did not take a solver model: Lean cannot read the model, or its evaluation rejects the state and input or the run the model decodes to", .str⟩
  | .explained => ⟨"the kind explained", .enum kindNames⟩
  | .unit => ⟨"what one line of the kind is about, which its prefix names: " ++
      ", ".intercalate (LineUnit.all.map fun u => s!"{u.ctorName} ({u.about})"), .enum LineUnit.ctorNames⟩
  | .means => ⟨"what a line of the kind says happened, in a sentence or two", .str⟩
  | .next => ⟨"what to do on a line of the kind", .str⟩
  | .contract => ⟨"exactly what a line of the kind claims", .str⟩
  | .exit => ⟨"the exit code a line of the kind gives; a command exits with its worst line's", .int⟩
  | .basis => ⟨"what backs a line of the kind, as tag and fields: theorems (backedBy), definitional (a Lean definition computes what it says, reason says which, and backedBy, where present, the theorems it rests on besides), or notAVerdict (it judges nothing)", basisShape⟩
  | .backedBy => ⟨"the theorems the line rests on, as lean/Tazuna/Axioms.lean names its roots", .list .str⟩
  | .reason => ⟨"why the kind names no theorem: what computes what its line says", .str⟩
  | .fields => ⟨"each field a line of the kind can carry, with what it holds, its shape and when it is present", .schema⟩
  | .seed => ⟨"the number the runs are chosen by: the same spec, model and seed give the same runs, another seed gives others", .int⟩
  | .runs => ⟨"how many runs were written, a file each, numbered from 01", .int⟩
  | .inputs => ⟨"how many inputs the runs hold together", .int⟩
  | .directory => ⟨"the directory of the service's runs, as a path from the working directory", .str⟩
  | .taken => ⟨"each combination of an input kind, what its step shows and the input kind right before it that a run holds, grouped by the input kind and by what is shown", combinationsShape⟩
  | .left => ⟨"each such combination that an input generate tried would have given and no run holds, in the same order", combinationsShape⟩
  | .kindsNotTaken => ⟨"the input kinds no run holds", .list inputKindShape⟩
  | .shows => ⟨"the output kinds the input's step shows, each once and in the order shown; none for a clock line", .list targetShape⟩
  | .previous => ⟨"the kinds of input it came right after", .list (.obj [opt .inputKind "but for the first input of a run", opt .times "in taken, not in left"])⟩
  | .times => ⟨"how often the runs hold it", .int⟩
  | .nameScope => ⟨"what the name is one of within: spec (the spec's services and externals), service (all that one service declares, of any kind, and the topics it subscribes to), external (one external's declarations), ruleList (one list of rules) or command (the labels of the fresh calls one command or own command reaches)", .enum Ir.NameScope.ctorNames⟩
  | .other => ⟨"the earlier name that differs from `name` only by ASCII case", .str⟩
  | .namedBy => ⟨"the call whose name is no string literal", .enum Ir.NamedBy.ctorNames⟩
  | .call => ⟨"the DSL call that makes the handle, machine, reaction or deadline the line is about", .enum Ir.BodyCall.ctorNames⟩
  | .declaredBy => ⟨"the service or external that declares the handle", .str⟩
  | .role => ⟨"what the type is in the spec: the data, a machine's state or key, the event, the caller, a request's payload, result or rejection, an external's declared types, or what a kept function captures", .enum Ir.TypeRole.ctorNames⟩
  | .setting => ⟨"the scope's setting: a bound, a values_for or an instances_bound", .enum Ir.ScopeSetting.ctorNames⟩
  | .number => ⟨"the name the DSL gives the number, with the entry's place from 1 for a list's entry, as advances[2]", .str⟩
  | .value => ⟨"the number written, a duration's in milliseconds", .int⟩
  | .least => ⟨"the least value the number may take", .int⟩
  | .measure => ⟨"which measure of the run: questions (the scripts sent to the solver, an answer the cache keeps counted as sent), states (the sum of Explore.coverage's states over every service) or stepsRun (the sum of its stepsRun)", .enum (Measure.all.map (·.name))⟩
  | .spent => ⟨"the run's measure", .int⟩
  | .budget => ⟨"the budget: the most the model allows", .int⟩
  | .states => ⟨"for explore, the states first reached at each depth, from depth 0", .list .int⟩
  | .stepsRun => ⟨"for explore, the steps it ran and checked", .int⟩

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
a union's arms for its `tag`; through a union, those of every arm the path reaches. -/
def tagsAt (slots : List Slot) : List LineField → Option (List String)
  | [] => none
  | f :: rest => do
    let s ← slots.find? (·.field == f)
    match (LineField.spec f).shape with
    | .enum tags => if rest.isEmpty then some (narrowTo s.narrow tags) else none
    | .obj inner => tagsAt inner rest
    | .union arms =>
      if rest == [.tag] then some (arms.map (·.1))
      else match arms.attach.filterMap fun ⟨(_, inner), _⟩ => tagsAt inner rest with
        | [] => none
        | found => some found.flatten.eraseDups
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

def strAt (j : Wire) (key : String) : Option String := (Ir.Surface.field? j key).bind Trace.Wire.str?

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
