import Tazuna.Check
import Tazuna.Explore.Generate
import Tazuna.Prove.Shown
import Tazuna.Prove.Spec
import Tazuna.Say.Step
import Tazuna.Verify

/-! **Every kind of line that a command prints**, in one table: its name, its exit code, what it claims, what to do
next, its fields, and which theorem says what it claims. A line is a kind and a value of the type that its fields give
(`OutputLine`), so it has each field of its kind and no other. `explain`, the exit code of a run and the tables of the
documents are read from here. -/

namespace Tazuna.Kinds

open Tazuna.Trace (Json InLine OutLine)
open Tazuna.Meaning (Parts)
open Tazuna.Say

/-- From the best to the worst: a run ends with the worst of its lines. -/
inductive Exit where
  | ok | undecided | failure | cannotRun | internal
  deriving DecidableEq

def Exit.code : Exit → UInt32
  | .ok => 0
  | .failure => 1
  | .undecided => 2
  | .cannotRun => 3
  | .internal => 4

def Exit.all : List Exit := [.ok, .failure, .undecided, .cannotRun, .internal]

theorem Exit.mem_all (e : Exit) : e ∈ all := by cases e <;> decide

def Exit.worse (a b : Exit) : Exit := if a.ctorIdx < b.ctorIdx then b else a

inductive About where
  | rule | external | service | trace | spec | place | run | kind

def About.name : About → String
  | .rule => "a rule"
  | .external => "an external"
  | .service => "a service"
  | .trace => "a trace"
  | .spec => "the spec"
  | .place => "a place in the code"
  | .run => "the run of tazuna"
  | .kind => "a kind of line"

inductive Basis where
  /-- `besides` tells what these theorems do not say -/
  | theorems (names : List Lean.Name) (besides : Option String := none)
  | notProved (why : String)
  | claimsNothing

structure Info where
  name : String
  exit : Exit
  about : About
  claims : String
  /-- one thing after the other, each for who reads the line -/
  next : List String
  basis : Basis
  fields : List Part

inductive Kind where
  | holds | holdsIf | undecided | broken
  | assumed
  | tried
  | written
  | passed | differs | verifyBroken | malformed | verifyUndecided
  | checkPassed
  | unreadSyntax
  | refused (why : Check.FindingKind) (isOne : why ≠ .bug)
  | buildFailed | arguments | system | internal
  | explain
  deriving DecidableEq

def ruleName : Shape Parts := .of Parts.text .text
def ruleNames : Shape (List Parts) := .list ruleName

private def rule := field "rule" "the name of the rule. tazuna itself adds three. `late_by.<timer>`: no row is ever \
  overdue by more than the timer may be late. `time_goes_on`: a timer that fires does not leave its row due at once again. \
  `can_keep.<deadline>`: the external can meet this deadline and keep its promises" ruleName
private def service := field "service" "the name of the service" .text
private def model := field "model" "the name of the model" .text
private def trace := field "trace" "the file that was read" .text
private def message := field "message" "what is wrong, and what to do" .text
private def place : List Part := [
  field "file" "the file" .text, field "line" "the line in it, the first is 1" .count,
  field "column" "the character in the line, the first is 1" .count, message]

def atInputFields : List Part := [
  trace, service, field "line" "the line of the trace, the first is 1" .count,
  field "now" "the time before this line, in milliseconds" .number, field "input" "what the line says" inputShape]

def tooLateFields : List Part := field "rule" "the name of what says so" ruleName :: lateFields

private def late := field "late" "what was not done in time" (.list (.object tooLateFields))

def gaveUpFields : List Part := [
  field "input" "the kind of step that was asked about" (.of (fun (x : String × String) =>
    Json.obj ([("in", .str x.1)] ++ if x.2 = "" then [] else [("name", .str x.2)])) .json),
  field "why" "the limit that was reached" .text]

@[reducible] def openLists : List (String × String × ((α : Type) × Shape α)) := [
  ("brokenFrom", "states in which every rule holds, and from which a step breaks this one. An id with `made` is one that this \
    step makes. Any other is a text, also where the service made it before", ⟨_, .object stepFields⟩),
  ("noMessageFound", "states in which a message of the external is due, and none was found that keeps its promises. Each id is a text",
    ⟨_, .object Prove.noMessageFields⟩),
  ("gaveUp", "steps of which tazuna found out nothing", ⟨_, .object gaveUpFields⟩)]

abbrev OpenEntry : Type := (i : Fin openLists.length) × Named openLists[i].1 openLists[i].2.2.1

private def everyRun := "In every run in which the externals keep their promises and deadlines, and messages and timers \
  come within their `late_by`,"

private def believed := "That z3 is right where it finds no way to break a rule is believed, not proved. That tazuna reads a \
  spec as Gleam runs it is tested, not proved. `docs/guarantees.md` in tazuna's repository lists all that is trusted."

private def read := "The code was looked at, and no theorem says that this is so."

private def asItSays := ["Do what `message` says."]

private def ofRefused : Check.FindingKind → String × String
  | .bug => ("", "")
  | .float => ("The spec uses a Float. Two machines can round one differently, so nothing exact can be proved of it.",
      "Count in an Int of the smallest unit, such as cents or milliseconds.")
  | .highCodePoint => ("A text has a character above U+2FFFF, which z3 has no text for.", "Write another character.")
  | .bitArray => ("The spec uses a bit array, which has no meaning in a proof.", "Keep the value as an Int, a String or a type of your own.")
  | .panic => ("The spec calls `panic`. A spec gives an answer in every case.", "Give an answer for this case too, such as an `Error`.")
  | .todo => ("The spec has a `todo`, so a part of it is not written.", "Write that part.")
  | .echo => ("The spec uses `echo`, and a spec does nothing but give a value.", "Take the `echo` away.")
  | .letAssert => ("The spec uses `let assert`, which stops where the pattern does not match. A spec never stops.",
      "Use `case`, and give an answer for the other values too.")
  | .assert => ("The spec uses `assert`, which stops where it is not true. A spec never stops.", "Write what must hold as a rule.")
  | .listPattern => ("A list is taken apart. How many items it has shows only when the spec runs, and a proof is about every length.",
      "Ask of all items with `list.any` or `list.all`, or keep them in a `Table` or a `Bag`.")
  | .stringPrefixPattern => ("A text is taken apart by a pattern, which a proof cannot follow.", "Keep what the text says as a type of your own.")
  | .external => ("A function of the spec is written in another language, so nothing says what it gives.",
      "Write in Gleam what a proof needs to know of it.")
  | .foreignFunction => ("A function of a library is used that has no meaning in a spec.", "Use the function that `message` names, or write it in the spec.")
  | .foreignType => ("A type of a library is used that says nothing of what it holds.", "Define a type of your own that does.")
  | .recursion => ("A function calls itself, or two call each other, and a proof cannot follow that to an end.",
      "Ask of a whole collection at once, with `list.any`, `bag.sum` or `table.filter`.")
  | .recursiveType => ("A type holds itself, so its values can be of any depth.", "Keep the parts in a `Table` by id, and let one name another by its id.")
  | .incomparable => ("Two functions are compared, and nothing can tell whether two functions are the same.", "Compare what they give.")
  | .functionInData => ("A function is kept in a value.", "Keep a value that says which function is meant, and choose with `case` where it is used.")
  | .structureValue => ("A part of the spec, such as an input or a rule, is used as a value or is chosen with `case`.",
      "Return each part from a function of its own, and write its call in the list where the part belongs.")
  | .annotationNeeded => ("Nothing says what type something has.", "Write the type.")
  | .unwrittenEvents => ("How many events a step gives shows only when it runs. A proof goes through them one by one.",
      "Let one event hold the whole list, or write the events out.")
  | .noSpec => ("The root module has no function `spec`.", "Write `pub fn spec() -> tazuna.Spec`, or name another module.")
  | .notFunctionBody => ("A part of the spec is written in place, so it has no name for a verdict to use.",
      "Write a function that returns it, and call that function here.")
  | .nameNotLiteral => ("A name or a label is computed. Which one it is has to stand in the text.", "Write it as a text between quotes.")
  | .nameCharacters => ("A name is not in snake case, as the names of functions are that stand beside it in a verdict.",
      "Use small letters, digits and `_`, and a letter first.")
  | .duplicateName => ("Two things have one name, or names that a disk may take for one. A verdict could not say which of them it speaks of.",
      "Rename one of them.")
  | .tableKey => ("The key of a table holds a list, a table or a bag. Two such keys can be equal without being alike.",
      "Use an id for the key, or a type without those.")
  | .notPlain => ("A `Step` is kept in data, an event, a message or an ask. Ids made from it later would not be new.",
      "Keep the id itself, or the time.")
  | .duplicateSender => ("A topic is sent by more than one output, so nobody could tell whose promises its messages have.",
      "Give each sender a topic of its own.")
  | .heardTwice => ("A service hears one topic in two inputs. A message reaches a service once.", "Do both in one input.")
  | .hearsItself => ("A service hears a topic that it sends on.", "Do it in the step that sends, or later by a timer.")
  | .nobodyHears => ("Messages are sent on a topic, and no service and no external hears them.",
      "Add the missing `on_message` to a service, or write in an external that it `receives` them.")
  | .nobodySends => ("A topic is heard, received by an external or waited for by a deadline, and no service and no external sends on it. \
      What is said of its messages holds for none.",
      "Add the missing `send` to a service, or write in an external that it `sends` them. Or take away what waits for them.")
  | .otherEvent => ("An own deadline after `own_events` takes them for events of another type than those of its service.",
      "Take the type of the service's events, or let the deadline be after a topic.")
  | .unheard => ("A rule asks what was heard on a topic that the service has no `on_message` for.", "Add the input, or ask `sent`.")
  | .noDelay => ("A message has to be heard in the instant it is sent. Two services that answer each other would stop the clock.",
      "Give `late_by` a duration above zero.")
  | .minimum => ("A number is below the least that it can be.", "Write the number that `message` names, or more.")
  | .startBreaks => ("What a service starts with breaks a rule, before anything has happened.", "Start with other data, or change the rule.")
  | .limit => ("A `limit` of a model is not on one collection of the data of a service, two are on the same one, or `OutsideIds` stands twice.",
      "Read one field in it and nothing else, and write one limit for each collection and one `OutsideIds`.")
  | .pastBounds => ("What a service starts with is more than the model lets it have.", "Raise `at_most`, or give that collection a `limit`.")

def info : Kind → Info
  | .holds => {
      name := "Rule.holds", exit := .ok, about := .rule
      claims := everyRun ++ " the rule is never broken, whatever happens to the other rules of the spec. For a name with \
        `can_keep`: whenever this deadline of the external is due, there is a message that it can send to keep the \
        deadline, and that breaks none of its promises. Where every rule of the spec holds, time can also go on from each moment of such a run."
      next := ["Nothing."]
      basis := .theorems [``Prove.holds_always, ``Prove.holds_in_step_if, ``Prove.word_if, ``Prove.all_hold] believed
      fields := [rule] }
  | .holdsIf => {
      name := "Rule.holdsIf", exit := .undecided, about := .rule
      claims := "The rule holds as long as the rules in `theseHold` do. " ++ everyRun ++ " and in which none of those is broken, \
        this one is never broken. In the step that breaks one of them it may be broken too. For a name with `can_keep`, \
        `Rule.holds` says what it means that it holds."
      next := ["Settle the rules in `theseHold`. Each has a line of its own."]
      basis := .theorems [``Prove.holds_if, ``Prove.holds_in_step_if, ``Prove.word_if] believed
      fields := [rule, field "theseHold" "the names of the rules that it needs" ruleNames] }
  | .undecided => {
      name := "Rule.undecided", exit := .undecided, about := .rule
      claims := "Neither a proof nor a run that breaks the rule was found. From each state in `brokenFrom`, one step breaks it, \
        and all that is known of every state holds there; whether any run comes to that state is not known. Of a kind of \
        step that is not named here, it is shown that it keeps the rule, or keeps it as long as the other rules hold. \
        `noMessageFound` does not say that there is no such message."
      next := [
        "If the line has `brokenFrom`: look at `state`, and ask whether the service can ever be in it.",
        "If it cannot, write an `always` rule that says so, and run `prove` again.",
        "If it can, the spec is wrong. Change the service or the rule.",
        "If you do not know, run `explore`. It looks for a run that breaks the rule.",
        "If the line has `noMessageFound`: let the external promise less, or give it more time.",
        "If the line has `gaveUp`: split the rule in two, or write what the step needs as an `always` rule of its own.",
        "If the line has `gaveUp` and the rule adds up sums: keep each inner sum in the data, with an `always` rule that says what \
          it is, and add up what is kept."]
      basis := .theorems [``Prove.open_not_true] "The theorem is about the state as z3 found it, made smaller by tazuna. The step \
        from it was run, and it breaks the rule."
      fields := [rule, anyOf openLists,
        perhaps [field "noRunFound" "`true` where `explore` looked for a run too; it does not say that there is none" .bool]] }
  | .broken => {
      name := "Rule.broken", exit := .failure, about := .rule
      claims := "The run in `trace` begins at the start of the service. The other services and the externals keep their promises and deadlines before its \
        last step, and their promises in it. The last step breaks the rule."
      next := ["Read `lastStep`, and then the run.", "Change the service or the rule.", "Run `explore` again."]
      basis := .theorems [``Explore.Broken.not_right]
      fields := [rule, field "trace" "the file with the run" .text, field "lastStep" "the step that breaks the rule" (.object stepFields)] }
  | .assumed => {
      name := "External.assumed", exit := .ok, about := .external
      claims := "Nothing. It says what every claim about a rule counts on."
      next := ["Make sure that the external really promises this.", "Watch whether it keeps to it once the program runs."]
      basis := .claimsNothing
      fields := [field "external" "the name of the external" .text,
        field "rules" "the names of what it promises" ruleNames] }
  | .tried => {
      name := "Explore.tried", exit := .ok, about := .service
      claims := "Each thing in `seen` happens at the end of a run of this service, in the file with its name in \
        `examples/generated`. Nothing is claimed of what is in `notSeen`: these runs did not show it, and another run may."
      next := ["For each thing in `notSeen`, ask whether it should happen.", "If it should, look for what keeps the service from it.",
        "If nothing does, give the model more `values` or more room."]
      basis := .theorems [``Explore.Shown.reached] "The theorem says that each run ends where a run of the spec can end. What \
        happens at its end was found by running it."
      fields := [service, model, field "newRuns" "how many runs were tried, beside those of an earlier `explore` that still serve" .count,
        field "steps" "how many steps they had in all" .count,
        field "seen" "what happened in a run. `met.<deadline>`: the time of this deadline came, and it was met" ruleNames,
        field "notSeen" "what happened in none" ruleNames,
        some? "stoppedBy" "rules that a run broke; no run goes on after that, so more may be in `notSeen` than should be" ruleName] }
  | .written => {
      name := "Generate.written", exit := .ok, about := .service
      claims := "Each file in `directory` is a run of the service from its start, and `verify` passes it."
      next := ["Play the inputs of each run to your program, and record what it does.", "Run `verify` on what was recorded."]
      basis := .theorems [``Verify.verify_passed] "The theorem says what it means that `verify` passes a run. Each run was given to it \
        before it was written, and none is written that it does not pass."
      fields := [service, model, field "seed" "the number that the runs were drawn from" .count,
        field "directory" "where the files are" .text, field "runs" "how many runs there are" .count,
        field "inputs" "how many inputs they have in all" .count,
        field "notSeen" "what happens in none of them, so a test that plays them says nothing of it. Some of it may be what never happens" ruleNames] }
  | .passed => {
      name := "Verify.passed", exit := .ok, about := .trace
      claims := "The trace tells of one run of the service, from its start on: each input can happen then, and what comes out is what \
        the spec does. No rule of the service is broken in it, but perhaps those in `notJudged`. Whether the other services \
        and the externals keep their promises in it is not looked at. All this is true of the real program as long as its recorder writes down \
        every input and output, one input after the other, writes down the time that goes by, and the program loses none of its data."
      next := ["Nothing."]
      basis := .theorems [``Verify.verify_passed] "The theorem is about the trace. What the recorder has to do, no theorem can say."
      fields := [trace, service,
        some? "notJudged" "rules that ask about messages of others that this trace may lack; nothing is said of them" ruleName,
        some? "judgedOnlyForLoggedMessages" "deadlines after messages of others; a message that is not in the trace may be past its deadline" ruleName,
        some? "delayNotKnown" "the lines `sent` that do not say how long before them it was sent; whether those came in time is not known" .count] }
  | .differs => {
      name := "Verify.differs", exit := .failure, about := .trace
      claims := "Up to this line the trace agrees with the spec. Here the trace says one thing and the spec another."
      next := ["Decide which of the two is right, and change the other.",
        "If `cause` is `late` and its `rule` has `late_by` in it: the program was slower than the spec lets it be."]
      basis := .notProved "The spec was run on the inputs, and what came out was compared."
      fields := atInputFields ++ [oneOf "cause" "what differs" [
        ("outputs", [field "onlyInSpec" "what the spec does here and the trace has not. `{\"new\":\"task\"}` in it is an id \
            that `new_id` makes with this label, and that the trace has not named yet" (.list outputShape),
          field "onlyInTrace" "what the trace has here and the spec does not do" (.list outputShape)]),
        ("notDue", [perhaps [field "due" "when this row is due; not there where the timer has no such row" .number]]),
        ("late", [late]),
        ("notPossible", [])]] }
  | .verifyBroken => {
      name := "Verify.broken", exit := .failure, about := .trace
      claims := "Up to this line the service did what the spec says, and by doing so it breaks these rules here."
      next := ["See whether the other services and the externals kept their promises in this trace.",
        "If they did, the spec is wrong and not the program. Run `prove`."]
      basis := .theorems [``Verify.own_judges, ``Verify.other_judges, ``Verify.wait_judges] "The theorems say that a rule named here is broken. \
        That the trace agrees with the spec up to this line was found by running the spec."
      fields := atInputFields ++ [field "rules" "the names of the rules" ruleNames,
        some? "late" "for a deadline or a timer, what was not done in time" (.object tooLateFields)] }
  | .malformed => {
      name := "Verify.malformed", exit := .failure, about := .trace
      claims := "This line cannot stand in a trace of this spec. Nothing is said of the program."
      next := ["Change what records the trace, as `message` says."]
      basis := .notProved "The line was read by the trace format and the types of the spec."
      fields := [trace, field "line" "the line of the trace, the first is 1" .count, message] }
  | .verifyUndecided => {
      name := "Verify.undecided", exit := .undecided, about := .trace
      claims := "Nothing. tazuna reached its limit at this line before it knew which name of the trace is which id of the spec."
      next := ["Record a shorter trace."]
      basis := .claimsNothing
      fields := [trace, service, field "line" "the line of the trace, the first is 1" .count] }
  | .checkPassed => {
      name := "Check.passed", exit := .ok, about := .spec
      claims := "The spec can be read, and its parts fit together. Nothing is said of its rules."
      next := ["Run `prove`."]
      basis := .notProved "That tazuna reads a spec as Gleam runs it is tested."
      fields := [field "root" "the module with the function `spec`" .text, field "services" "the names of its services" (.list .text),
        field "externals" "the names of its externals" (.list .text),
        field "models" "the names that `--model` takes" (.list .text)] }
  | .unreadSyntax => {
      name := "Restricted.unreadSyntax", exit := .failure, about := .place
      claims := "Gleam takes this code, and the parser that tazuna reads specs with does not."
      next := ["Write that code in another way. What older Gleam takes is read."]
      basis := .notProved read, fields := place }
  | .refused k _ => {
      name := k.name, exit := .failure, about := .place
      claims := (ofRefused k).1, next := [(ofRefused k).2]
      basis := .notProved read, fields := place }
  | .buildFailed => {
      name := "Build.failed", exit := .failure, about := .run
      claims := "`gleam build` refused the code. What it says is on the standard error output."
      next := ["Change what Gleam names.", "Run the command again."]
      basis := .claimsNothing, fields := [] }
  | .arguments => {
      name := "Usage.arguments", exit := .cannotRun, about := .run
      claims := "The command cannot be run as it was written. Nothing was judged."
      next := asItSays, basis := .claimsNothing, fields := [message] }
  | .system => {
      name := "System.error", exit := .cannotRun, about := .run
      claims := "A file, a program or a download that the command needs was refused, or z3 took ten minutes for one question. \
        Lines printed before this one stand."
      next := asItSays, basis := .claimsNothing, fields := [message] }
  | .internal => {
      name := "Internal.error", exit := .internal, about := .run
      claims := "tazuna has a bug. Lines printed before this one stand."
      next := ["Report it, with the spec and the command, at github.com/natsuzora-dev/tazuna/issues."]
      basis := .claimsNothing, fields := [message] }
  | .explain => {
      name := "Explain.kind", exit := .ok, about := .kind
      claims := "What a line of the kind `name` says."
      next := ["Nothing."], basis := .claimsNothing
      fields := [field "name" "the name of the kind" .text, field "exit" "the exit code that a run has for it, where no line is worse" .count,
        field "about" "what such a line is about" .text, field "claims" "all that such a line claims" .text,
        field "next" "what to do then, one thing after the other" (.list .text), field "fields" "each field with what it says; a dot stands before a field within another" (.byName .text),
        field "theorems" "the theorems in tazuna's Lean code that say what it claims" (.list .text),
        perhaps [field "notProved" "what no theorem says, and why it is claimed all the same" .text]] }

def all : List Kind :=
  [.holds, .holdsIf, .undecided, .broken, .assumed, .tried, .written, .passed, .differs, .verifyBroken, .malformed,
    .verifyUndecided, .checkPassed, .unreadSyntax] ++
  Check.FindingKind.all.map (fun k => .refused k.1 k.2) ++ [.buildFailed, .arguments, .system, .internal, .explain]

theorem mem_all (k : Kind) : k ∈ all := by
  cases k with
  | refused k h => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨⟨k, h⟩, Check.FindingKind.mem_all k h, rfl⟩))
  | _ => simp [all]

structure OutputLine where
  kind : Kind
  holds : Row (info kind).fields

def OutputLine.json (l : OutputLine) : Json := .obj (("kind", .str (info l.kind).name) :: l.holds.write (info l.kind).fields)

def explained (k : Kind) : OutputLine :=
  let i : Info := info k
  let (theorems, notProved) : List String × Option String := match i.basis with
    | .theorems names besides => (names.map fun (n : Lean.Name) => toString n, besides)
    | .notProved why => ([], some why)
    | .claimsNothing => ([], none)
  ⟨.explain, "name" .= i.name, "exit" .= i.exit.code.toNat, "about" .= i.about.name, "claims" .= i.claims, "next" .= i.next,
    "fields" .= i.fields.flatMap (fun (p : Part) => p.fields), "theorems" .= theorems, notProved.map ("notProved" .= ·, ()), ()⟩

end Tazuna.Kinds
