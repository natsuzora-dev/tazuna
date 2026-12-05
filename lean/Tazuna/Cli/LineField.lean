import Tazuna.Trace.Verify

/-! The fields an output line can carry. `printLine` takes them and `explain` describes them, so a field's key is
written once. -/

namespace Tazuna

/-- A field a line can carry, and what it holds. -/
structure LineField where
  key : String
  holds : String

namespace LineField

open Lean (Json)

/-- The fields as an object's keys: an object a line nests, such as an outcome, carries a line's fields too. -/
def keys (fs : List (LineField × Json)) : List (String × Json) := fs.map fun (f, j) => (f.key, j)

def message : LineField := ⟨"message", "what is wrong, in words"⟩
def file : LineField := ⟨"file", "the source file"⟩
def line : LineField := ⟨"line", "the line number in the file, the trace or the snapshot, from 1"⟩
def col : LineField := ⟨"col", "the column, from 1"⟩
def service : LineField := ⟨"service", "the service"⟩
def scenario : LineField := ⟨"scenario", "the scenario"⟩
def step : LineField := ⟨"step", "for test, the scenario step, from 1; for prove, the input kind the question is about"⟩
def trace : LineField := ⟨"trace", "the trace file"⟩
def request : LineField := ⟨"request", "the request the effect asked for"⟩
def command : LineField := ⟨"command", "the command whose ensures rules broke"⟩
def cause : LineField := ⟨"cause", "why, as a tag. Invalid: callers (the origin is not listed) or rules (broken accepts rules, in rules). A window of a trace that differs: window (in expected and actual). A refused input, which the state does not enable, also in a trace: unmatched (an answer to no pending request of its type), answerBreaks (an answer that breaks what its query ensures, in rules), clockBackwards (a clock line before the time), timerLate (a clock line past a waiting timer's deadline plus its machine's firing bound) or timerNotDue (a clock line naming a timer not due). An own effect: also unlisted (the service lists no such command or query) or undeclared (no external lists it). A scenario step: also unlisted or otherType (it names a command, query, machine or source, in what and handle, that the service does not list or lists with another type), pendingMatches (an answer matching count pending requests, not one) or negativeWait (in ms). A trace line that does not read: also unlisted, notType (a value, in what, that does not read as handle's type), wideString (in string), unshownId (a fresh id no out line before showed, in fresh), time (the line's time, not now) or outLine (an out line where an in line belongs). A trace file: empty, headerOnly (no line after the header), noHeader, unknownService (in service) or notJson (the parser's message). A line that is JSON but no trace line, which has exactly its kind's keys: notObject, missingKey (a key its kind has, in key), keyType (key holds another JSON type than type), unknownTag (key, which tells the line's kind, holds value, no kind's name) or extraKey (a key its kind does not have, in key). A solver's unknown: resourceLimit (its resource limit ran out, so a larger one may decide the question), incomplete (its theories could not decide it) or other (any other reason it gave). A run left unfinished: timeout (its --timeout passed) or safetyNet (a solver ran past the wall-clock safety net)."⟩
def lineKey : LineField := ⟨"key", "the key of the trace line that is missing, extra or holds the wrong JSON type"⟩
def type : LineField := ⟨"type", "the JSON type the line's kind gives the key: string, integer or list of strings"⟩
def value : LineField := ⟨"value", "the string a key that tells the line's kind holds"⟩
def string : LineField := ⟨"string", "a string of the line that holds a code point above U+2FFFF, outside tazuna's strings"⟩
def freshName : LineField := ⟨"fresh", "the name of a fresh id, {\"fresh\": name}, that the line holds and no out line before it showed"⟩
def time : LineField := ⟨"time", "the time the line names"⟩
def now : LineField := ⟨"now", "the time the trace's clock lines brought"⟩
def what : LineField := ⟨"what", "the kind of handle a scenario step names: command, query, machine or source"⟩
def handle : LineField := ⟨"handle", "the name a scenario step gives the handle"⟩
def count : LineField := ⟨"count", "how many pending requests an answer step matches"⟩
def ms : LineField := ⟨"ms", "the time a wait step waits, in milliseconds"⟩
def rules : LineField := ⟨"rules", "every rule broken, each once and in byte order (the order the spec lists them in shows nowhere): for an invariant, objects naming the rule and, for a machine's, the machine; otherwise the names"⟩
def path : LineField := ⟨"path", "the snapshot file"⟩
def expected : LineField := ⟨"expected", "the line or lines the snapshot or the spec has there, null for none"⟩
def actual : LineField := ⟨"actual", "the line or lines the run or the trace has there, null for none"⟩
def target : LineField := ⟨"target", "the target, as tag and fields: invariant (rule, and machine for a machine's), ensures (command, rule), cascade, effect (request), response (response, within: its time limit in milliseconds); a behavior target: accepted (command), rejected (command, variant), invalid (request, cause callers or rules, rule), answered (query), event (variant), request (external, name); commute (first and second, each an own kind: request command or query, name, payload (the literal parts of the payload its send writes, or (_)), and digest where a kind of other content has its name and payload); pair (first and second, each an input kind: tag command, query, answer, event or clock, with name, external, source (the service or external that lists an event's source), machine and variant as it has them)"⟩
def assumes : LineField := ⟨"assumes", "what the verdict assumes, each an object with a kind, what the kind is about, and checkedBy, who checks that it holds: verify (verify replaying the implementation's traces) or semantics (the spec's own semantics, judged on tazuna's other lines). Kinds: idsShownBeforeUse (ids the service made are used only after an out line showed them; outside ids are unrestricted), stepsTaken (no step of the run faults or is refused), stepsBeforeLastTaken (no step before the last faults or is refused), timerLate (machine fires each timer at most ms milliseconds after its deadline), timerUnbounded (machine fires each timer at or after its deadline, however late) and invariantTaken (an invariant, rule, of the service or of machine, taken as holding before the step, which the run did not prove). Sorted in that order, then by machine and rule"⟩
def widened : LineField := ⟨"widened", "a commute line's own kinds that stand for any handle or site of their type"⟩
def scope : LineField := ⟨"scope", "the model the verdict rests on and the values of it the verdict reads: model, its name; bounds, the written bounds the verdict speaks of: atMost, the most items of every list, bag and table a state or an input holds, and except, each bound of the scope in its order, by the field of the records (field) or the machine whose instances (machine) it bounds, with its atMost (explore checks a step into a state past them but keeps no such state, so no run through one is covered); steps, the most inputs searched; resourceLimit, the solver's resource limit per question; for explore, depth, the most inputs of every run covered, stopped, why explore stopped: exhausted, every state the inputs reach was seen (then runs of the scope's inputs of any length are covered), or the cap that stopped it, exploreStates, a level hit explore's states before its depth, or exploreDepth, it reached explore's depth with states left; exploreDepth and exploreStates, its caps, itemsAtMost, the most items of a list, bag or table its inputs hold, waits and values, what its inputs try: per input kind, its fields (each Int, String and Date field that tries a value, as its path from caller or input through field names, with its type, its boundaries, the values on both sides of each literal the kind's rules compare it with, and model, the values of its type the value set lists) and outsideIds, how many outside ids the spec does not name it tries; and untried, each input kind with the fields (path and type) that try no value, an Id field where it tries no such outside id, so explore tries no input of the kind that holds one, and uncoveredTimes, each way the service computes with times beyond what times_cover and clockTimes_cover cover, one step comparing the time it takes with the state's time and instants moved by at most one written length: toMilliseconds (duration.to_milliseconds), durationFromValue (a duration of no literal amount), diff (instant.diff), sum (instant.add on an instant other than a context's now), inputTimes (an input kind that carries more than one instant) and keptTimes (the state can keep an instant to a later step, which compares it with times an earlier step took); where it lists one, explore may not try a time that tells two runs apart, so a target it finds no run of gets Explore.inconclusive"⟩
def fromField : LineField := ⟨"from", "initial: from the initial state; validState: from any state of the right shape"⟩
def state : LineField := ⟨"state", "the state before the step, as wire values"⟩
def input : LineField := ⟨"input", "the input of the step"⟩
def after : LineField := ⟨"after", "the state the step reaches before its invariant check"⟩
def outcome : LineField := ⟨"outcome", "how the step ended, as tag (accepted, answered, rejected, invalid, refused, fault) and fields: for invalid and refused, cause; for a fault, fault (its kind) and the fields of that kind's line; for explore and search, the last step of the trace"⟩
def out : LineField := ⟨"out", "the out lines of the step"⟩
def violated : LineField := ⟨"violated", "the rules broken, each once and in byte order"⟩
def first : LineField := ⟨"first", "a commute line's first own effect, as the counterexample holds it"⟩
def second : LineField := ⟨"second", "a commute line's second own effect, as the counterexample holds it"⟩
def firstThenSecond : LineField := ⟨"firstThenSecond", "how the first step then the second ends"⟩
def secondThenFirst : LineField := ⟨"secondThenFirst", "how the second step then the first ends"⟩
def steps : LineField := ⟨"steps", "the number of inputs of the run, or the most searched"⟩
def trigger : LineField := ⟨"trigger", "for a response, the waiting trigger whose deadline the step lets go, moves later or passes"⟩
def written : LineField := ⟨"file", "the trace file written, under the directory given"⟩
def depth : LineField := ⟨"depth", "the number of inputs of the run searched when the solver gave up"⟩
def gap : LineField := ⟨"gap", "what the encoding is not exact for: a construct of the spec it has no terms for, or a solver model Lean cannot read or replay"⟩
def tries : LineField := ⟨"tries", s!"the most tries verify makes to bind a trace's names to the spec's ids, a fixed number: {Trace.tryLimit}"⟩
def name : LineField := ⟨"name", "the kind explained"⟩
def place : LineField := ⟨"where", "where the number is written, as the message says it: the service, machine or response, the model and the scope's service, or the model alone for its resource limit"⟩
def numberName : LineField := ⟨"name", "the name the DSL gives the number, with the entry's place from 1 for a list's entry, as waits[2]"⟩
def model : LineField := ⟨"model", "the model whose budget it is"⟩
def measure : LineField := ⟨"measure", "which measure of the run: questions (the scripts sent to the solver, an answer the cache keeps counted as sent), scriptBytes (their bytes together), largestScriptBytes (the largest one's bytes), states (the sum of Explore.covered's states over every service), transitions (the sum of its transitions) or undecided (the Undecided lines)"⟩
def spent : LineField := ⟨"value", "the run's measure"⟩
def atMost : LineField := ⟨"atMost", "the budget: the most the model allows"⟩
def numberValue : LineField := ⟨"value", "the number written, a duration in milliseconds"⟩
def least : LineField := ⟨"least", "the least value the number may take"⟩
def means : LineField := ⟨"means", "what a line of the kind means"⟩
def exit : LineField := ⟨"exit", "the exit code a line of the kind gives; a command exits with its worst line's"⟩
def backedBy : LineField := ⟨"backedBy", "the theorems the line rests on, as lean/Tazuna/Axioms.lean names its roots"⟩
def basis : LineField := ⟨"basis", "what backs a line of the kind: theorems (backedBy), definitional (a Lean definition computes what it says), or notAVerdict (it judges nothing)"⟩
def reason : LineField := ⟨"reason", "for a definitional basis, why the kind names no theorem"⟩
def fields : LineField := ⟨"fields", "each field a line of the kind can carry, with what it holds"⟩
def version : LineField := ⟨"version", "the version"⟩
def states : LineField := ⟨"states", "for explore, the states first reached at each depth, from depth 0"⟩
def transitions : LineField := ⟨"transitions", "for explore, the steps it ran and checked, a step counting once per order of its cascade it ran"⟩
def targets : LineField := ⟨"targets", "the targets the run left unfinished, each an object with service and target"⟩
def verdict : LineField := ⟨"verdict", "the kind of the target's verdict, as the lines of the last stage that took it give it: for prove, the kind every input kind's lines come to (violated, unproved, an undecided kind, within the bounds, proved; unreachable for a behavior target), else the stage's one line's; Explore.inconclusive, which judges nothing, where no stage judged the target"⟩

end LineField

end Tazuna
