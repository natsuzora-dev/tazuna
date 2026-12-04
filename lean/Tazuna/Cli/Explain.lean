import Tazuna.Cli.Check
import Tazuna.Trace.Verify

/-! The `explain` command: what each kind of line means. A kind's meaning is the doc comment of its constructor, read
when this module is built, so the text `explain` prints and the text a reader of the source sees are one. -/

namespace Tazuna

open Lean (Json Name)

open Lean Elab Term in
/-- The doc comment of the constructor, on one line; a constructor without one fails the build. -/
elab "docOf% " n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let some doc ← findDocString? (← getEnv) name | throwError "{name} has no doc comment for explain to print"
  return mkStrLit (" ".intercalate ((doc.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)))

/-- A field a line can carry, and what it holds. -/
structure Field where
  key : String
  holds : String

namespace Field

def message : Field := ⟨"message", "what is wrong, in words"⟩
def file : Field := ⟨"file", "the source file"⟩
def line : Field := ⟨"line", "the line number in the file, the trace or the snapshot, from 1"⟩
def col : Field := ⟨"col", "the column, from 1"⟩
def service : Field := ⟨"service", "the service"⟩
def scenario : Field := ⟨"scenario", "the scenario"⟩
def step : Field := ⟨"step", "for test, the scenario step, from 1; for prove, the input kind the question is about"⟩
def trace : Field := ⟨"trace", "the trace file"⟩
def request : Field := ⟨"request", "the request the effect asked for"⟩
def command : Field := ⟨"command", "the command whose ensures rules broke"⟩
def cause : Field := ⟨"cause", "why, as a tag. Invalid: callers (the origin is not listed) or rules (broken accepts rules, in rules). A window of a trace that differs: window (in expected and actual). A refused input, which the state does not enable, also in a trace: unmatched (an answer to no pending request of its type), answerBreaks (an answer that breaks what its query ensures, in rules), clockBackwards (a clock line before the time), timerLate (a clock line past a waiting timer's deadline plus its machine's firing bound) or timerNotDue (a clock line naming a timer not due). An own effect: also unlisted (the service lists no such command or query) or undeclared (no external lists it). A scenario step: also unlisted or otherType (it names a command, query, machine or source, in what and handle, that the service does not list or lists with another type), pendingMatches (an answer matching count pending requests, not one) or negativeWait (in ms). A trace line that does not read: also unlisted, notType (a value, in what, that does not read as handle's type), wideString (in string), unshownId (a fresh id no out line before showed, in fresh), time (the line's time, not now) or outLine (an out line where an in line belongs). A trace file: empty, headerOnly (no line after the header), noHeader, unknownService (in service) or notJson (the parser's message). A line that is JSON but no trace line, which has exactly its kind's keys: notObject, missingKey (a key its kind has, in key), keyType (key holds another JSON type than type), unknownTag (key, which tells the line's kind, holds value, no kind's name) or extraKey (a key its kind does not have, in key). A solver's unknown: resourceLimit (its resource limit ran out, so a larger one may decide the question), incomplete (its theories could not decide it) or other (any other reason it gave). A run left unfinished: timeout (its --timeout passed) or safetyNet (a solver ran past the wall-clock safety net)."⟩
def lineKey : Field := ⟨"key", "the key of the trace line that is missing, extra or holds the wrong JSON type"⟩
def type : Field := ⟨"type", "the JSON type the line's kind gives the key: string, integer or list of strings"⟩
def value : Field := ⟨"value", "the string a key that tells the line's kind holds"⟩
def string : Field := ⟨"string", "a string of the line that holds a code point above U+2FFFF, outside tazuna's strings"⟩
def freshName : Field := ⟨"fresh", "the name of a fresh id, {\"fresh\": name}, that the line holds and no out line before it showed"⟩
def time : Field := ⟨"time", "the time the line names"⟩
def now : Field := ⟨"now", "the time the trace's clock lines brought"⟩
def what : Field := ⟨"what", "the kind of handle a scenario step names: command, query, machine or source"⟩
def handle : Field := ⟨"handle", "the name a scenario step gives the handle"⟩
def count : Field := ⟨"count", "how many pending requests an answer step matches"⟩
def ms : Field := ⟨"ms", "the time a wait step waits, in milliseconds"⟩
def rules : Field := ⟨"rules", "every rule broken, each once and in byte order (the order the spec lists them in shows nowhere): for an invariant, objects naming the rule and, for a machine's, the machine; otherwise the names"⟩
def path : Field := ⟨"path", "the snapshot file"⟩
def expected : Field := ⟨"expected", "the line or lines the snapshot or the spec has there, null for none"⟩
def actual : Field := ⟨"actual", "the line or lines the run or the trace has there, null for none"⟩
def target : Field := ⟨"target", "the target, as tag and fields: invariant (rule, and machine for a machine's), ensures (command, rule), cascade, effect (request), response (response, within: its time limit in milliseconds); a behavior target: accepted (command), rejected (command, variant), invalid (request, cause callers or rules, rule), answered (query), event (variant), request (external, name); commute (first and second, each an own kind: request command or query, name, payload (the literal parts of the payload its send writes, or (_)), and digest where a kind of other content has its name and payload); pair (first and second, each an input kind: tag command, query, answer, event or clock, with name, external, source (the service or external that lists an event's source), machine and variant as it has them)"⟩
def assumes : Field := ⟨"assumes", "what the verdict assumes, each an object with a kind, what the kind is about, and checkedBy, who checks that it holds: verify (verify replaying the implementation's traces), semantics (the spec's own semantics, judged on tazuna's other lines) or none (nothing tazuna runs). Kinds: idsShownBeforeUse (ids the service made are used only after an out line showed them; outside ids are unrestricted), stepsTaken (no step of the run faults or is refused), stepsBeforeLastTaken (no step before the last faults or is refused), timerLate (machine fires each timer at most ms milliseconds after its deadline), timerUnbounded (machine fires each timer at or after its deadline, however late) and invariantTaken (an invariant, rule, of the service or of machine, taken as holding before the step, which the run did not prove). Sorted in that order, then by machine and rule"⟩
def widened : Field := ⟨"widened", "a commute line's own kinds that stand for any handle or site of their type"⟩
def scope : Field := ⟨"scope", "the model the verdict rests on and the values of it the verdict reads: model, its name; collectionsAtMost and bounds, the written bounds the verdict speaks of: the most items of every list, bag and table a state or an input holds, and each bound of the scope in its order, by the field of the records (field) or the machine whose instances (machine) it bounds, with its atMost (explore checks a step into a state past them but keeps no such state, so no run through one is covered); steps, the most inputs searched; resourceLimit, the solver's resource limit per question; for explore, depth, the most inputs of every run covered, stopped, why explore stopped: exhausted, every state the inputs reach was seen (then runs of the scope's inputs of any length are covered), or the cap that stopped it, exploreStates, a level hit explore's states before its depth, or exploreDepth, it reached explore's depth with states left; exploreDepth and exploreStates, its caps, waits, collectionsAtMost and values, what its inputs try: per input kind, its fields (each Int, String and Date field that tries a value, as its path from caller or input through field names, with its type, its boundaries, the values on both sides of each literal the kind's rules compare it with, and model, the values of its type the value set lists) and outsideIds, how many outside ids the spec does not name it tries; and untried, each input kind with the fields (path and type) that try no value, an Id field where it tries no such outside id, so explore tries no input of the kind that holds one, and uncoveredTimes, each way the service computes with times beyond what times_cover and clockTimes_cover cover, one step comparing the time it takes with the state's time and instants moved by at most one written length: toMilliseconds (duration.to_milliseconds), durationFromValue (a duration of no literal amount), diff (instant.diff), sum (instant.add on an instant other than a context's now), inputTimes (an input kind that carries more than one instant) and keptTimes (the state can keep an instant to a later step, which compares it with times an earlier step took); where it lists one, explore may not try a time that tells two runs apart, so a target it finds no run of gets Explore.inconclusive"⟩
def fromField : Field := ⟨"from", "init: from the initial state; validState: from any state of the right shape"⟩
def state : Field := ⟨"state", "the state before the step, as wire values"⟩
def input : Field := ⟨"input", "the input of the step"⟩
def after : Field := ⟨"after", "the state the step reaches before its invariant check"⟩
def outcome : Field := ⟨"outcome", "how the step ended, as tag (accepted, answered, rejected, invalid, refused, fault) and fields: for invalid and refused, cause; for a fault, fault (its kind) and the fields of that kind's line; for explore and search, the last step of the trace"⟩
def out : Field := ⟨"out", "the out lines of the step"⟩
def violated : Field := ⟨"violated", "the rules broken, each once and in byte order"⟩
def first : Field := ⟨"first", "a commute line's first own effect, as the counterexample holds it"⟩
def second : Field := ⟨"second", "a commute line's second own effect, as the counterexample holds it"⟩
def firstThenSecond : Field := ⟨"firstThenSecond", "how the first step then the second ends"⟩
def secondThenFirst : Field := ⟨"secondThenFirst", "how the second step then the first ends"⟩
def steps : Field := ⟨"steps", "the number of inputs of the run, or the most searched"⟩
def trigger : Field := ⟨"trigger", "for a response, the waiting trigger whose deadline the step lets go, moves later or passes"⟩
def written : Field := ⟨"file", "the trace file written, under the directory given"⟩
def depth : Field := ⟨"depth", "the number of inputs of the run searched when the solver gave up"⟩
def gap : Field := ⟨"gap", "what the encoding is not exact for: a construct of the spec it has no terms for, or a solver model Lean cannot read or replay"⟩
def tries : Field := ⟨"tries", s!"the most tries verify makes to bind a trace's names to the spec's ids, a fixed number: {Trace.tryLimit}"⟩
def name : Field := ⟨"name", "the kind explained"⟩
def place : Field := ⟨"where", "where the number is written, as the message says it: the service, machine or response, the model and the scope's service, or the model alone for its resource limit"⟩
def numberName : Field := ⟨"name", "the name the DSL gives the number, with the entry's place from 1 for a list's entry, as waits[2]"⟩
def model : Field := ⟨"model", "the model whose budget it is"⟩
def measure : Field := ⟨"measure", "which measure of the run: questions (the scripts sent to the solver, an answer the cache keeps counted as sent), scriptBytes (their bytes together), largestScriptBytes (the largest one's bytes), states (the sum of Explore.covered's states over every service), transitions (the sum of its transitions) or undecided (the Undecided lines)"⟩
def spent : Field := ⟨"value", "the run's measure"⟩
def atMost : Field := ⟨"atMost", "the budget: the most the model allows"⟩
def numberValue : Field := ⟨"value", "the number written, a duration in milliseconds"⟩
def least : Field := ⟨"least", "the least value the number may take"⟩
def means : Field := ⟨"means", "what a line of the kind means"⟩
def exit : Field := ⟨"exit", "the exit code a line of the kind gives; a command exits with its worst line's"⟩
def backedBy : Field := ⟨"backedBy", "the theorems the line rests on, as lean/Tazuna/Axioms.lean names its roots"⟩
def basis : Field := ⟨"basis", "what backs a line of the kind: theorems (backedBy), definitional (a Lean definition computes what it says), or notAVerdict (it judges nothing)"⟩
def reason : Field := ⟨"reason", "for a definitional basis, why the kind names no theorem"⟩
def fields : Field := ⟨"fields", "each field a line of the kind can carry, with what it holds"⟩
def version : Field := ⟨"version", "the version"⟩
def states : Field := ⟨"states", "for explore, the states first reached at each depth, from depth 0"⟩
def transitions : Field := ⟨"transitions", "for explore, the steps it ran and checked, a step counting once per order of its cascade it ran"⟩
def targets : Field := ⟨"targets", "the targets the run left unfinished, each an object with service and target"⟩
def verdict : Field := ⟨"verdict", "the kind of the target's verdict, as the lines of the last stage that took it give it: for prove, the kind every input kind's lines come to (violated, unproved, an undecided kind, within the bounds, proved; unreachable for a behavior target), else the stage's one line's; Explore.inconclusive, which judges nothing, where no stage judged the target"⟩

end Field

/-- What backs a kind of line: the theorems it rests on, or why it rests on none. Every kind says which, so a new
kind cannot ship without one (lean/Tazuna/Axioms.lean also rejects an empty list of theorems). -/
inductive Backing where
  /-- The roots of lean/Tazuna/Axioms.lean the line rests on. -/
  | theorems (names : List Name)
  /-- The line states what a Lean definition computes, so the definition is its meaning. -/
  | definitional (why : String)
  /-- The line judges nothing: it describes the run, the command or the engine. -/
  | notAVerdict

def Backing.names : Backing → List Name
  | .theorems ns => ns
  | _ => []

/-- What `explain` says of a kind besides its exit code. -/
structure Explanation where
  means : String
  backedBy : Backing
  fields : List Field

open Field

/-- The fields of a prove line or a search line before its own. -/
def questionFields : List Field := [service, target, step]

def InternalKind.explanation : InternalKind → Explanation
  | .invalidIr => ⟨docOf% InternalKind.invalidIr, .notAVerdict, [file, line, col, message]⟩
  | .convert => ⟨docOf% InternalKind.convert, .notAVerdict, [file, line, col, message]⟩
  | .engine => ⟨docOf% InternalKind.engine,
    .theorems [`Tazuna.Smt.questions_decode, `Tazuna.Smt.commute_decode, `Tazuna.Smt.resp_decode,
      `Tazuna.Smt.resp_cti, `Tazuna.Smt.commute_cti], [message]⟩

def UsageKind.explanation : UsageKind → Explanation
  | .arguments => ⟨docOf% UsageKind.arguments, .notAVerdict, [message]⟩
  | .system => ⟨docOf% UsageKind.system, .notAVerdict, [message]⟩

def Restricted.means : Restricted → String
  | .unreadSyntax => docOf% Restricted.unreadSyntax
  | .illTyped => docOf% Restricted.illTyped
  | .float => docOf% Restricted.float
  | .highCodePoint => docOf% Restricted.highCodePoint
  | .bitArray => docOf% Restricted.bitArray
  | .panic => docOf% Restricted.panic
  | .todo => docOf% Restricted.todo
  | .echo => docOf% Restricted.echo
  | .letAssert => docOf% Restricted.letAssert
  | .assert => docOf% Restricted.assert
  | .listSpread => docOf% Restricted.listSpread
  | .listPattern => docOf% Restricted.listPattern
  | .stringPrefixPattern => docOf% Restricted.stringPrefixPattern
  | .external => docOf% Restricted.external
  | .foreignFunction => docOf% Restricted.foreignFunction
  | .foreignType => docOf% Restricted.foreignType
  | .recursion => docOf% Restricted.recursion
  | .recursiveType => docOf% Restricted.recursiveType
  | .incomparable => docOf% Restricted.incomparable
  | .keptCapture => docOf% Restricted.keptCapture
  | .structureValue => docOf% Restricted.structureValue
  | .shadowedImport => docOf% Restricted.shadowedImport
  | .mixedReference => docOf% Restricted.mixedReference
  | .multiVariantUpdate => docOf% Restricted.multiVariantUpdate
  | .variantField => docOf% Restricted.variantField
  | .constructorValue => docOf% Restricted.constructorValue
  | .annotationNeeded => docOf% Restricted.annotationNeeded
  | .rootSpec => docOf% Restricted.rootSpec

def Ir.Illegal.means : Ir.Illegal → String
  | .wireName => docOf% Ir.Illegal.wireName
  | .owner => docOf% Ir.Illegal.owner
  | .unknownSource => docOf% Ir.Illegal.unknownSource
  | .bounds => docOf% Ir.Illegal.bounds
  | .wireType => docOf% Ir.Illegal.wireType
  | .stateType => docOf% Ir.Illegal.stateType
  | .minimum => docOf% Ir.Illegal.minimum
  | .scenario => docOf% Ir.Illegal.scenario
  | .rejection => docOf% Ir.Illegal.rejection
  | .machineKey => docOf% Ir.Illegal.machineKey
  | .unknownHandle => docOf% Ir.Illegal.unknownHandle
  | .handleName => docOf% Ir.Illegal.handleName
  | .tableKey => docOf% Ir.Illegal.tableKey
  | .response => docOf% Ir.Illegal.response
  | .ruleName => docOf% Ir.Illegal.ruleName
  | .computedRuleName => docOf% Ir.Illegal.computedRuleName
  | .callers => docOf% Ir.Illegal.callers
  | .tagLabel => docOf% Ir.Illegal.tagLabel
  | .caseName => docOf% Ir.Illegal.caseName
  | .initialInstances => docOf% Ir.Illegal.initialInstances
  | .outsideIdName => docOf% Ir.Illegal.outsideIdName
  | .model => docOf% Ir.Illegal.model

/-- A fault's line comes from test (at a scenario step) or verify (at a trace line). -/
def FaultKind.explanation : FaultKind → Explanation
  | .invariant => ⟨docOf% Ir.Fault.invariant, ran, at_ ++ [rules]⟩
  | .ensures => ⟨docOf% Ir.Fault.ensures, ran, at_ ++ [command, rules]⟩
  | .cascadeLimit => ⟨docOf% Ir.Fault.cascadeLimit, ran, at_⟩
  | .invalidEffect => ⟨docOf% Ir.Fault.invalidEffect, ran, at_ ++ [request, cause, rules]⟩
where
  at_ : List Field := [service, scenario, step, trace, line]
  ran : Backing := .definitional "Lean runs the step (`Step.step`), and the fault is the one it ends with, naming every rule the step broke"

def TestKind.explanation : TestKind → Explanation
  | .passed => ⟨docOf% TestKind.passed, .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Cli.scenarioTrace_reads,
      `Tazuna.Trace.replayAt_iff],
    [service, scenario]⟩
  | .changed => ⟨docOf% TestKind.changed, .theorems [`Tazuna.Trace.TraceFile.read_wires],
    [service, scenario, path, line, expected, actual]⟩
  | .written => ⟨docOf% TestKind.written, .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Cli.scenarioTrace_reads,
      `Tazuna.Trace.replayAt_iff],
    [service, scenario, path]⟩
  | .badStep => ⟨docOf% TestKind.badStep,
    .definitional "Lean runs the scenario's steps, and this one names what the service does not list, is an input the state does not enable, or carries an id no out line showed (`Trace.BadStep`)",
    [service, scenario, step, cause, what, handle, count, ms, rules]⟩

def ProveKind.explanation : ProveKind → Explanation
  | .proved => ⟨docOf% ProveKind.proved, .theorems [`Tazuna.Smt.line_proved, `Tazuna.Smt.resp_line_proved],
    questionFields ++ [assumes]⟩
  | .withinBounds => ⟨docOf% ProveKind.withinBounds,
    .theorems [`Tazuna.Smt.line_within, `Tazuna.Smt.run_lines, `Tazuna.Smt.resp_line_within],
    questionFields ++ [assumes, scope, widened]⟩
  | .violated => ⟨docOf% ProveKind.violated, initEvaluated, questionFields ++ [fromField, state, Field.violated, assumes]⟩
  | .notViolated => ⟨docOf% ProveKind.notViolated, initEvaluated, questionFields ++ [assumes]⟩
  | .unproved => ⟨docOf% ProveKind.unproved,
    .theorems [`Tazuna.Smt.cti_sound, `Tazuna.Ir.step_settled, `Tazuna.Smt.resp_cti, `Tazuna.Smt.commute_cti,
      `Tazuna.Ir.commute_violates],
    questionFields ++ [fromField, state, input, after, outcome, out, first, second,
      firstThenSecond, secondThenFirst, trigger, Field.violated, assumes, widened]⟩
  | .unreachable => ⟨docOf% ProveKind.unreachable, .theorems [`Tazuna.Smt.unshown_sound], [service, target, assumes]⟩
  | .unreachableWithinBounds => ⟨docOf% ProveKind.unreachableWithinBounds, .theorems [`Tazuna.Smt.unshown_within],
    [service, target, assumes, scope]⟩
where
  initEvaluated : Backing := .definitional
    "Lean evaluates the service's invariants at its initial state (`Step.invariants`), where every run starts"


def SearchKind.explanation : SearchKind → Explanation
  | .reached => ⟨docOf% SearchKind.reached,
    .theorems [`Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover, `Tazuna.Cli.traceFile_inj],
    [service, target, written, steps]⟩
  | .unreached => ⟨docOf% SearchKind.unreached, .theorems [`Tazuna.Smt.reachCert_sound],
    [service, target, scope, assumes]⟩
  | .violated => ⟨docOf% SearchKind.violated, .theorems [`Tazuna.Cli.break_trace, `Tazuna.Cli.traceFile_inj],
    [service, target, written, steps, outcome]⟩
  | .unsettled => ⟨docOf% SearchKind.unsettled, .theorems [`Tazuna.Smt.breakCert_sound],
    [service, target, scope, assumes]⟩

def ExploreKind.explanation : ExploreKind → Explanation
  | .reached => ⟨docOf% ExploreKind.reached, .theorems [`Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover,
    `Tazuna.Cli.traceFile_inj], [service, target, written, steps]⟩
  | .unreached => ⟨docOf% ExploreKind.unreached, .theorems [`Tazuna.Explore.explore_sound, `Tazuna.Explore.times_cover,
    `Tazuna.Explore.clockTimes_cover], [service, target, scope, assumes]⟩
  | .violated => ⟨docOf% ExploreKind.violated, .theorems [`Tazuna.Cli.break_trace, `Tazuna.Cli.response_trace,
    `Tazuna.Cli.commute_trace, `Tazuna.Ir.commute_violates, `Tazuna.Cli.traceFile_inj],
    [service, target, written, steps, outcome]⟩
  | .notViolated => ⟨docOf% ExploreKind.notViolated,
    .theorems [`Tazuna.Explore.explore_sound, `Tazuna.Explore.explore_response_sound,
      `Tazuna.Explore.explore_cascades_agree, `Tazuna.Explore.times_cover, `Tazuna.Explore.clockTimes_cover],
    [service, target, scope, assumes]⟩
  | .pairReached => ⟨docOf% ExploreKind.pairReached, .theorems [`Tazuna.Cli.pair_trace, `Tazuna.Cli.traceFile_inj],
    [service, target, written, steps]⟩
  | .pairUnreached => ⟨docOf% ExploreKind.pairUnreached, .theorems [`Tazuna.Explore.explore_pairs_sound, `Tazuna.Explore.times_cover,
    `Tazuna.Explore.clockTimes_cover],
    [service, target, scope, assumes]⟩
  | .inconclusive => ⟨docOf% ExploreKind.inconclusive, .notAVerdict, [service, target, scope]⟩
  | .covered => ⟨docOf% ExploreKind.covered, .notAVerdict, [service, scope, states, transitions]⟩

def UndecidedKind.explanation : UndecidedKind → Explanation
  | .unknown => ⟨docOf% UndecidedKind.unknown, .notAVerdict, questionFields ++ [depth, cause, scope]⟩
  | .unencodable => ⟨docOf% UndecidedKind.unencodable, .notAVerdict, questionFields ++ [Field.gap]⟩
  | .tryLimit => ⟨docOf% UndecidedKind.tryLimit, .theorems [`Tazuna.Trace.replayAt_iff], [trace, line, tries]⟩

namespace Kind

def explanation : Kind → Explanation
  | internal k => k.explanation
  | usage k => k.explanation
  | restricted k => ⟨k.means,
    .definitional (if k.byEngine then "elaboration refuses the program where it gives the spec no meaning"
      else "the launcher reads the Gleam source against its table of what the spec subset leaves out"),
    [file, line, col, message]⟩
  | illegal k => ⟨k.means, if k = .wireType then .theorems [`Tazuna.Ir.wireTys_wire]
    else .definitional "the rule's definition in `Tazuna.Ir.Illegal` is its meaning",
    if k = .minimum then [message, place, numberName, numberValue, least] else [message]⟩
  | checkPassed => ⟨docOf% Kind.checkPassed, .theorems [`Tazuna.Ir.wireTys_wire], [service]⟩
  | fault k => k.explanation
  | test k => k.explanation
  | verifyPassed => ⟨docOf% Kind.verifyPassed, .theorems [`Tazuna.Trace.replayAt_iff], [trace]⟩
  | verifyDiffers => ⟨docOf% Kind.verifyDiffers, .theorems [`Tazuna.Trace.replayAt_iff],
    [trace, line, cause, expected, actual, rules]⟩
  | traceInvalid => ⟨docOf% Kind.traceInvalid, .theorems [`Tazuna.Trace.replayAt_iff],
    [trace, line, cause, what, handle, string, freshName, time, now, service, message, lineKey, type, value]⟩
  | prove k => k.explanation
  | search k => k.explanation
  | explore k => k.explanation
  | undecided k => k.explanation
  | explainKind => ⟨docOf% Kind.explainKind, .notAVerdict,
    [Field.name, Field.means, Field.exit, Field.basis, Field.backedBy, Field.reason, Field.fields]⟩
  | engineVersion => ⟨docOf% Kind.engineVersion, .notAVerdict, [Field.version]⟩
  | budgetWithin => ⟨docOf% Kind.budgetWithin, .definitional "the line compares the run's measure with the model's budget",
    [Field.model, Field.measure, Field.spent, Field.atMost]⟩
  | budgetOver => ⟨docOf% Kind.budgetOver, .definitional "the line compares the run's measure with the model's budget",
    [Field.model, Field.measure, Field.spent, Field.atMost]⟩
  | runUnfinished => ⟨docOf% Kind.runUnfinished, .notAVerdict, [Field.cause, Field.targets]⟩
  | targetFinal => ⟨docOf% Kind.targetFinal, .theorems [`Tazuna.Smt.faultVerdict_proved, `Tazuna.Smt.faultVerdict_within,
      `Tazuna.Smt.commuteVerdict_within, `Tazuna.Smt.responseVerdict_proved, `Tazuna.Smt.responseVerdict_within],
      [Field.service, Field.target, Field.verdict]⟩

/-- Every theorem `explain` names: lean/Tazuna/Axioms.lean fails the build unless each is one of its roots. -/
def backing : List Name := all.flatMap (·.explanation.backedBy.names)

/-- The kinds with nothing behind them: an empty list of theorems or reason, or a violation that claims to judge
nothing. lean/Tazuna/Axioms.lean fails the build unless there is none. -/
def bare : List String := all.filterMap fun k =>
  match k.explanation.backedBy, k.exit with
  | .theorems [], _ | .definitional "", _ | .notAVerdict, .violation => some k.name
  | _, _ => none

def explainFields (k : Kind) : List (String × Json) :=
  let e := k.explanation
  let (basis, reason) : String × Option String := match e.backedBy with
    | .theorems _ => ("theorems", none)
    | .definitional why => ("definitional", some why)
    | .notAVerdict => ("notAVerdict", none)
  [("name", Json.str k.name), ("means", Json.str e.means), ("exit", Json.num k.exit.code.toNat),
    ("basis", Json.str basis), ("backedBy", Json.arr (e.backedBy.names.map (Json.str ·.toString)).toArray)] ++
    (reason.map fun r => ("reason", Json.str r)).toList ++
    [("fields", Json.mkObj (e.fields.map fun f => (f.key, Json.str f.holds)))]

end Kind

namespace Cli

def explain : Option String → CliM Unit
  | none => Kind.all.forM fun k => printLine .explainKind k.explainFields
  | some name => match Kind.all.find? (·.name == name) with
    | some k => printLine .explainKind k.explainFields
    | none => printLine (.usage .arguments)
      [("message", Json.str s!"no kind is named {name}; explain with no kind prints every kind")]

end Cli

end Tazuna
