import Tazuna.Cli.Schema
import Tazuna.Semantics.Rules

namespace Tazuna

open Lean (Name)

open Lean Elab Term in
/-- The doc comment of the constructor, on one line; a constructor without one fails the build. -/
elab "docOf% " n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let some doc ← findDocString? (← getEnv) name | throwError "{name} has no doc comment for explain to print"
  return mkStrLit (" ".intercalate ((doc.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)))

/-- Everything a line of one kind tells its reader, and who prints it. `explain`, the schema, the SKILL.md table and the
launcher's kinds are read from it. `β` is what backs the line: only `Target.final`'s backing is per verdict. -/
structure KindInfo (β : Type) where
  /-- What happened, in a sentence or two: what one reads before acting. -/
  means : String
  /-- What to do on a line of the kind. -/
  next : String
  /-- Exactly what a line of the kind claims. -/
  contract : String
  /-- Each thing a line of the kind is printed about, by the emitters that print it. -/
  units : List LineUnit
  exit : Exit
  /-- How far a line of the kind settles its target, which `Target.final` reads; none where the kind judges no target.
  -/
  standing : Option Standing := none
  basis : β
  /-- The fields a line of the kind carries. -/
  slots : List Slot
  reporter : Reporter := .engine
  /-- Whether a test/e2e case must print a line of the kind. -/
  e2e : Bool := true

def KindInfo.lift (i : KindInfo Basis) : KindInfo Backing := { i with basis := .basis i.basis }

open Slot

def reportBug : String := "Report a bug in tazuna with the spec that shows it."

def position : List Slot := [opt .line "where the error has a position", opt .col "where the error has a position"]

def targetQuestions : List String :=
  (Cli.LineQuestion.ctorNames.filter (· != "bounds")) ++ Cli.SearchQuestion.ctorNames

def steppedQuestions : List String := ["bounds", "target", "responseBounds"]

def undecidedSlots : List Slot :=
  [req .service, req .stage, req .question, onTag .target [.question] targetQuestions,
    onTag .only [.question] targetQuestions, onTag .steps [.stage] [Cli.Stage.search.ctorName]]

def InternalKind.info : InternalKind → KindInfo Basis
  | .invalidIr => {
      means := "The engine could not load the IR the converter wrote, though the spec breaks no rule: a converter bug."
      next := reportBug
      contract := "The IR the launcher handed over does not load, though it breaks no rule of the spec subset: a \
        converter bug."
      units := [.specPlace, .run]
      exit := .internal
      basis := .notAVerdict
      slots := [opt .file "where the error is in a module's file"] ++ position ++ [req .message] }
  | .convert => {
      means := "The converter could not read a module that `gleam build` accepted: a converter bug."
      next := reportBug
      contract := "The converter could not make sense of a module that `gleam build` accepted: a converter bug."
      units := [.specPlace, .run]
      exit := .internal
      basis := .notAVerdict
      slots := [opt .file "where the error is in a module's file, not a crash"] ++ position ++ [req .message]
      reporter := .launcher
      e2e := false }
  | .engine => {
      means := "The engine or the launcher crashed, a solver question ran past ten minutes, or the engine reached a \
        state it rules out, as `message` says."
      next := reportBug
      contract := "The engine reached a state its proofs or its run-time checks rule out: the solver printed no \
        answer (it crashed or ran out of memory) or ran past the safety net of ten minutes per question, a function's \
        body needs reductions nested deeper than the engine follows to give its sites their digests, or the engine \
        has a bug. The launcher prints it too, where the engine stopped with no line, in the middle of a \
        line or with an exit code no kind gives (it crashed or was killed), and where the launcher crashed while \
        fetching or running it. The message says which."
      units := [.run]
      exit := .internal
      basis := .notAVerdict
      slots := [req .message]
      reporter := .both
      e2e := false }

def UsageKind.info : UsageKind → KindInfo Basis
  | .arguments => {
      means := "The command line does not read as a command, or leaves the command nothing to judge."
      next := "Fix the command line as `message` says."
      contract := "The command line names no command, or its arguments do not read as the command's: a missing \
        root, an unknown option or kind. Or they leave the command nothing to judge, which would read as a pass: \
        `test` on a spec with no scenario, `verify` on a directory with no `.jsonl` file, or an `--only` prefix \
        that keeps no target."
      units := [.run]
      exit := .usage
      basis := .notAVerdict
      slots := [req .message]
      reporter := .both }
  | .system => {
      means := "The system refused a file, a program or a download the command needs."
      next := "Fix what `message` names, such as a missing directory or a failed download, and run the command again."
      contract := "The system refused what the command needs: a file or directory to read or write, a program to \
        run (gleam, the engine, z3), or the engine and z3 the launcher fetches on first run from the release of its \
        version (none for the platform, a failed download, or a SHA-256 other than the one the package pins). Or \
        the engine, `TAZUNA_ENGINE`'s included, is not of the package's version."
      units := [.run]
      exit := .usage
      basis := .notAVerdict
      slots := [req .message]
      reporter := .both }

/-- A Restricted kind's line: its means, next and the rule's own doc comment as its contract, by the rule. -/
def Restricted.info (k : Restricted) : KindInfo Basis :=
  let (means, next, contract) : String × String × String := match k with
    | .unreadSyntax => ("The spec uses Gleam syntax that the converter's parser does not read.",
      "Write that code another way, as older Gleam writes it.", docOf% Restricted.unreadSyntax)
    | .float => ("The spec uses a Float.", "Count in Int, such as cents or milliseconds.", docOf% Restricted.float)
    | .highCodePoint => ("A String literal holds a code point above U+2FFFF.",
      "Keep the literal's code points at or below U+2FFFF.", docOf% Restricted.highCodePoint)
    | .bitArray => ("The spec uses a bit array, as a value or a pattern.",
      "Hold the data as an Int, a String or a custom type.", docOf% Restricted.bitArray)
    | .panic => ("The spec calls `panic`.", "Name the failure as a rejection of the command.", docOf% Restricted.panic)
    | .todo => ("The spec holds `todo` or a function with an empty body.", "Finish the function.",
      docOf% Restricted.todo)
    | .echo => ("The spec uses `echo`.", "Remove the `echo`.", docOf% Restricted.echo)
    | .letAssert => ("The spec uses `let assert`.", "Match the value with `case`, and name the failure as a rejection.",
      docOf% Restricted.letAssert)
    | .assert => ("The spec uses `assert`.", "State the property as an invariant or an `ensures` rule.",
      docOf% Restricted.assert)
    | .listSpread => ("The spec builds a list with a spread, `[x, ..xs]`.", "Write the list as a literal.",
      docOf% Restricted.listSpread)
    | .listPattern => ("The spec matches a list with a pattern.",
      "Read the list as a bag, `bag.from_list(items)`, with the functions of `tazuna/bag`.",
      docOf% Restricted.listPattern)
    | .stringPrefixPattern => ("The spec matches a string prefix, `\"a\" <> rest`.",
      "Compare whole strings with `==`, or keep the parts in fields of their own.",
      docOf% Restricted.stringPrefixPattern)
    | .external => ("The spec defines an `@external` function.", "Write the function's body in Gleam in `src/`.",
      docOf% Restricted.external)
    | .foreignFunction => ("The spec calls a function of a module outside its `src/` and tazuna's, such as the \
        standard library's.",
      "Use `tazuna/bag`, `tazuna/table`, `tazuna/string`, `tazuna/date`, `tazuna/duration` or `tazuna/instant`, or \
        write the function in `src/`.", docOf% Restricted.foreignFunction)
    | .foreignType => ("The spec uses a type of a module outside its `src/` and tazuna's.", "Define the type in `src/`.",
      docOf% Restricted.foreignType)
    | .recursion => ("A function calls itself, directly or through others.",
      "Compute over a bag or a table with the functions of `tazuna/bag` and `tazuna/table`, such as `bag.sum`, \
        instead.", docOf% Restricted.recursion)
    | .recursiveType => ("A type or a type alias holds itself, directly or through others.",
      "Keep the nested values in a table keyed by an id.", docOf% Restricted.recursiveType)
    | .incomparable => ("The spec compares values of a type that holds functions.",
      "Compare data instead, such as an id the value carries.", docOf% Restricted.incomparable)
    | .keptCapture => ("A function the spec keeps captures a value it cannot keep as data, or is a local function.",
      "Do what the message says, such as define the function at the top level and call it by name.",
      docOf% Restricted.keptCapture)
    | .keepingBuiltinValue => ("A built-in that keeps a function it is given is named without being called.",
      "Call the built-in where it is named, with the function it keeps written at the call.",
      docOf% Restricted.keepingBuiltinValue)
    | .structureValue => ("A structure value, such as a `Service`, stands where data is needed, or a function the spec \
        keeps computes one.",
      "Give built-ins types that hold only data, and build structure values only in the functions that assemble the \
        spec.", docOf% Restricted.structureValue)
    | .functionChoice => ("A function value depends on the state or the input: a `case` or an `if` picks it, or it is \
        read out of data.",
      "Call each function by name in its own branch, and pick the result instead of the function.",
      docOf% Restricted.functionChoice)
    | .shadowedImport => ("A module defines a value and also imports one of that name unqualified.",
      "Rename the local value, or drop the unqualified import.", docOf% Restricted.shadowedImport)
    | .mixedReference => ("A module refers to another module's value or type both qualified and unqualified.",
      "Refer to the value or type one way in the module.", docOf% Restricted.mixedReference)
    | .multiVariantUpdate => ("A record update is on a type with several variants.",
      "Build the variant with its constructor.", docOf% Restricted.multiVariantUpdate)
    | .variantField => ("A field access `.label` reads a label that not every variant has at the same place.",
      "Match the variant with `case`, then read the field.", docOf% Restricted.variantField)
    | .constructorValue => ("A constructor is called through a pipe or `use`, or used as a function value.",
      "Write the constructor applied to every argument.", docOf% Restricted.constructorValue)
    | .annotationNeeded => ("A type the spec must write is missing, or a constant's value leaves its type open.",
      "Annotate the parameter, return type or constant the message names.", docOf% Restricted.annotationNeeded)
    | .rootSpec => ("The root module defines no `spec() -> tazuna.Spec`.",
      "Define `pub fn spec() -> tazuna.Spec` in the root module.", docOf% Restricted.rootSpec)
  let launcher := "the launcher reads the Gleam source against its table of what the spec subset leaves out"
  { means, next, contract
    units := [.specPlace]
    exit := .violation
    basis := .definitional (match k.reporter with
      | .engine => "elaboration refuses the program where it gives the spec no meaning, and check refuses a model \
          where an encoding prove or search builds has no terms (`Tazuna.Smt.encodes_of_gaps`)"
      | .launcher => launcher
      | .both => launcher ++ ", and inference refuses what needs a type the source leaves open") []
    slots := [if k.byEngine then opt .file "where the IR names the module's file" else req .file] ++ position ++
      [req .message]
    reporter := k.reporter
    e2e := k.byEngine }

/-- An Illegal kind's line: its means, next and the rule's own doc comment as its contract, by the rule. -/
def Ir.Illegal.info (k : Ir.Illegal) : KindInfo Basis :=
  let (means, next, contract) : String × String × String := match k with
    | .wireName => ("Two things a line names by name share one, such as two services or two commands of a service.",
      "Rename one of the two things the message names.", docOf% Ir.Illegal.wireName)
    | .owner => ("A handle carries another owner type than its declarer's, an external's owner type is no type of its \
        own, or two owners declare one handle.",
      "Take the handle from the module that defines it for its owner, give each external a custom type of its own, \
        and give two owners' handles different names.", docOf% Ir.Illegal.owner)
    | .unknownSource => ("A subscription names a source that no service or external lists with that name and event \
        type.",
      "Fix the source's name or event type, or list the source where its events come from.",
      docOf% Ir.Illegal.unknownSource)
    | .bounds => ("A scope's bound repeats a collection, reads it other than by a field, names no machine, or is \
        smaller than a value the spec writes.",
      "Fix the bound the message names: one `bound` per collection, read as `fn(r) { r.field }`, at least as large \
        as what the spec writes.", docOf% Ir.Illegal.bounds)
    | .wireType => ("A type that crosses the wire holds a function or a fresh-id source.",
      "Carry data on the wire instead, such as an id.", docOf% Ir.Illegal.wireType)
    | .stateType => ("The records type or a machine's state type holds a function or a fresh-id source.",
      "Keep only data in the state, such as an id.", docOf% Ir.Illegal.stateType)
    | .minimum => ("A number the spec or the model writes is below its least value.",
      "Set the number at `where` to `least` or more.", docOf% Ir.Illegal.minimum)
    | .scenario => ("A scenario sends a request its service does not declare, shares its name, has a name that is no \
        file name, or has no step.", "Fix the scenario the message names.", docOf% Ir.Illegal.scenario)
    | .rejection => ("A command's rejection type is not a custom type, Nil or Never.",
      "Name the reasons in a custom type, or write Never for a command that never rejects.",
      docOf% Ir.Illegal.rejection)
    | .machineKey => ("A machine's instance key type has no order the solver can encode.",
      "Key the instances by an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant record of \
        these.", docOf% Ir.Illegal.machineKey)
    | .unknownHandle => ("The spec sends a request no declaration allows: none declares it with that name and types, \
        or its service sends it but its callers lack own.",
      "Declare the request on an external or in the service's declares, or fix its name or types; for an own send, \
        give the declaration own() or outside_and_own().", docOf% Ir.Illegal.unknownHandle)
    | .handleName => ("A handle's name is not a string literal.", "Write the name as a string literal.",
      docOf% Ir.Illegal.handleName)
    | .tableKey => ("A table's key holds a list, bag, table, function or type parameter.",
      "Key the table by plain values, such as an id or a tuple of them.", docOf% Ir.Illegal.tableKey)
    | .response => ("Two responses of a service share a name.", "Rename one of the two responses.",
      docOf% Ir.Illegal.response)
    | .ruleName => ("Two rules of one owner share a name.", "Rename one of the two rules the message names.",
      docOf% Ir.Illegal.ruleName)
    | .tagLabel => ("A field of a custom type is labelled `tag`, the key a variant's name takes on the wire.",
      "Rename the field labelled `tag`.", docOf% Ir.Illegal.tagLabel)
    | .caseName => ("Two names a file path holds differ only by ASCII case, or a name folds to `event`, `then` or \
        `and`.", "Rename one of the two names so they differ by more than case.", docOf% Ir.Illegal.caseName)
    | .initialInstances => ("A machine's `instances` gives a key at the initial records, where no instance can exist \
        yet.", "Make the initial records give the machine no key; an instance starts when an event is applied.",
      docOf% Ir.Illegal.initialInstances)
    | .outsideIdName => ("A name passed to `outside_id` is not a string literal.", "Write the name as a string literal.",
      docOf% Ir.Illegal.outsideIdName)
    | .freshName => ("A `fresh` call's name is not a string literal, or two `fresh` calls write the same name.",
      "Write each name as a literal once, in a function the other places call.", docOf% Ir.Illegal.freshName)
    | .model => ("The model's scopes, value sets or budgets do not match the spec.",
      "Fix the model as the message says: one scope per service, and each input kind, leaf type and budget listed \
        once.", docOf% Ir.Illegal.model)
  { means, next, contract
    units := [.specPlace]
    exit := .violation
    basis := if k = .wireType then .theorems [`Tazuna.Ir.Checked.wireTys_wire]
      else .definitional "the rule's definition in `Tazuna.Ir.Illegal` is its meaning" []
    slots := if k = .minimum then [req .where, req .number, req .value, req .least] else [req .message] }

/-- A fault's line: its means and next, and the fault's own doc comment as its contract, by the fault. -/
def FaultKind.info (k : FaultKind) : KindInfo Basis :=
  let decide (what : String) : String :=
    s!"Decide whether the step's behavior or the {what} is wrong, and fix that one. Never weaken the {what} only to \
      silence the line."
  let (means, next, contract) : String × String × String := match k with
    | .invariant => ("A step of a scenario or a trace broke an invariant, which `rules` names.", decide "invariant",
      docOf% Ir.Fault.invariant)
    | .ensures => ("A command's step broke one of its `ensures` rules, which `rules` names.", decide "rule",
      docOf% Ir.Fault.ensures)
    | .cascadeLimit => ("A step's cascade of effects ran past the service's `cascade` bound.",
      "Stop the effects that keep starting each other, or raise `cascade` if the chain is meant to be that long.",
      docOf% Ir.Fault.cascadeLimit)
    | .invalidEffect => ("An own effect sent an input that its receiver's rules refuse, which `rules` names.",
      decide "receiver's rule", docOf% Ir.Fault.invalidEffect)
  { means, next, contract
    units := [.scenario, .traceFile]
    exit := .violation
    basis := .definitional ("Lean runs the step (`Step.step`), and the fault is the one it ends with, naming every \
      rule the step broke; from verify, under a binding of the trace's names the lines before the step read")
      [`Tazuna.Trace.replayAt_fault]
    slots := [opt .service "from test", opt .scenario "from test", opt .scenarioStep "from test",
      opt .trace "from verify", opt .line "from verify"] ++ faultSlots k }

def TestKind.info : TestKind → KindInfo Basis
  | .passed => {
      means := "The scenario's trace equals its snapshot."
      next := "Nothing."
      contract := "The trace equals the snapshot, and verify passes it."
      units := [.scenario]
      exit := .ok
      basis := .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Trace.Line.parse_print,
        `Tazuna.Trace.dec_parse_print_enc, `Tazuna.Cli.scenarioTrace_reads, `Tazuna.Trace.replayAt_iff]
      slots := [req .service, req .scenario] }
  | .changed => {
      means := "The scenario's trace differs from its snapshot at `line`, or the scenario has no snapshot."
      next := "Compare `expected` with `actual`. Run `test --update` only when every change is intended; else fix the \
        spec."
      contract := "The trace differs from the snapshot, or there is no snapshot."
      units := [.scenario]
      exit := .violation
      basis := .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Trace.Line.parse_print]
      slots := [req .service, req .scenario, req .snapshot, req .line, req .expected, req .actual] }
  | .written => {
      means := "`test --update` wrote the scenario's snapshot."
      next := "Read the snapshot, and keep it only if it shows what you meant."
      contract := "`test --update` wrote the snapshot, a trace verify passes."
      units := [.scenario]
      exit := .ok
      basis := .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Trace.Line.parse_print,
        `Tazuna.Trace.dec_parse_print_enc, `Tazuna.Cli.scenarioTrace_reads, `Tazuna.Trace.replayAt_iff]
      slots := [req .service, req .scenario, req .snapshot] }
  | .badStep =>
    let named : List String := [Trace.BadStep.Tag.unlisted.name, Trace.BadStep.Tag.otherType.name]
    { means := "A scenario step cannot run, as `cause` says."
      next := "Fix step `scenarioStep` of the scenario as `cause` says."
      contract := "A step cannot run: it names what the service does not list, matches no single pending request, \
        waits a negative time, is an input the state does not enable, such as a timer that is not due, or carries \
        an id the service made that no out line has shown yet."
      units := [.scenario]
      exit := .violation
      basis := .definitional "Lean runs the scenario's steps, and this one names what the service does not list, is \
        an input the state does not enable, or carries an id no out line showed (`Trace.BadStep`)" []
      slots := [req .service, req .scenario, req .scenarioStep, narrowed .cause badStepTags,
        ⟨.what, .when [([.cause], named)],
          some Trace.StepHandle.ctorNames⟩,
        onTag .handle [.cause] (named ++ [Trace.BadStep.Tag.pendingMatches.name]),
        onTag .count [.cause] [Trace.BadStep.Tag.pendingMatches.name],
        onTag .ms [.cause] [Trace.BadStep.Tag.negativeWait.name]] }

def ProveKind.info : ProveKind → KindInfo Basis
  | .proved => {
      means := "The target holds in every run on inputs within the written bounds, at any length."
      next := "Nothing."
      contract := "No step on an input of the line's input kind from a state of the right shape within the scope's \
        written bounds breaks the target, and no step of any kind from such a state, on an input within them, goes \
        past them, and check keeps the initial state within them; so every state a run on inputs within the written \
        bounds reaches is within them, and the line speaks of every such run. For a response: a step on an input of \
        the kind opens each trigger it does not answer with a deadline in time, keeps each waiting deadline no \
        later until its answer, and as a clock line passes no waiting deadline; where every kind's line reads so, \
        no run on valid inputs violates the response, at any length. A run's clock lines keep the machines' firing \
        bounds, which the line's `assumes` lists, since the step refuses one that does not."
      units := [.targetInputKind]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.Answered.faultLine_proved, `Tazuna.Cli.Answered.respLine_proved,
        `Tazuna.Smt.inputKinds_covered]
      slots := [req .service, req .target, req .only, req .inputKind, req .assumes] }
  | .withinBounds => {
      means := "The target holds in every run whose states stay within the written bounds, which `scope` names."
      next := "Nothing, if the bounds in `scope` are large enough for the service; else raise them."
      contract := "No step on an input of the line's input kind within the scope's written bounds, from a state of \
        the right shape within them, breaks the target while it stays within the bounds, and prove did not show \
        that no such step goes past them: a bound question has a model or no answer. The line names the written \
        bounds, the same for every run. A step goes past the bounds where the state it leaves is past a written \
        bound, or where a value it computes on the way has more items than its type's slots: the most items any \
        written bound of the type gives, or a longer literal or captured value of it, and for a list type no state \
        or input holds, the longest literal of it. For a response, the same of every run whose steps, the \
        response's functions included, stay within the bounds."
      units := [.targetInputKind]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.Answered.faultLine_within, `Tazuna.Cli.Answered.respLine_within,
        `Tazuna.Smt.inputKinds_covered]
      slots := [req .service, req .target, req .only, req .inputKind, req .assumes, req .scope] }
  | .violated => {
      means := "The initial state breaks the target, an invariant."
      next := "Decide whether the initial records or the invariant is wrong, and fix that one."
      contract := "The initial state breaks the target, an invariant of the service: every run starts there, so the \
        line needs no search."
      units := [.targetInputKind]
      exit := .violation
      standing := some .witnessed
      basis := initEvaluated
      slots := [req .service, req .target, req .only, req .state, req .rules] }
  | .notViolated => {
      means := "The initial state keeps the target, an invariant."
      next := "Nothing."
      contract := "The initial state keeps the target, an invariant of the service. The line speaks of that one \
        state, where every run starts; the input kinds' lines speak of the steps from it."
      units := [.targetInputKind]
      exit := .ok
      basis := initEvaluated
      slots := [req .service, req .target, req .only] }
  | .unproved => {
      means := "A step breaks the target from `state`, which holds every invariant, but a run may never reach it."
      next := "If a run reaches `state`, fix the behavior; if none does, state why as another invariant. Run `explore` \
        to look for the run."
      contract := "A state of the right shape whose invariants hold, and an input whose step from it breaks the \
        target; for a response, also the trigger whose deadline the step breaks and which part it breaks. The \
        question about the prove step `step` names found them; that step takes every variant of the line's input \
        kind, so the input may be of another variant. A counterexample to induction, not a violation: no run may \
        reach the state. For a target a fault breaks (an invariant, an `ensures` rule, an own effect's acceptance, \
        the cascade bound), explore and then search look for a run that does."
      units := [.targetInputKind]
      exit := .undecided
      standing := some .unsettled
      basis := .theorems [`Tazuna.Smt.cti_sound, `Tazuna.Ir.step_settled, `Tazuna.Smt.resp_cti]
      slots := [req .service, req .target, req .only, req .inputKind, req .step, req .state, onTag .input target stepped,
        onTag .outcome target stepped, ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
          ([.outcome, .fault], [FaultKind.invariant.name])], none⟩, onTag .out target stepped, opt .trigger "for a response, unless the only part the step breaks is opensLate",
        onTag .breaks target [Cli.Target.Tag.response.name], req .assumes] }
  | .unasked => {
      means := "prove asked nothing about the target, since the initial state breaks an invariant `rules` names."
      next := "Fix the initial state's `Prove.violated` line first; then prove asks about the target."
      contract := "prove asked no step question about the target, an invariant the initial state keeps or a fault \
        or response target: the initial state breaks another invariant, whose `Prove.violated` line `rules` names, \
        and an input kind's line speaks of runs only from an initial state that keeps every invariant. explore and \
        then search still look for a run that breaks the target."
      units := [.target]
      exit := .undecided
      standing := some .unsettled
      basis := initEvaluated
      slots := [req .service, req .target, req .only, req .rules] }
  | .unreachable => {
      means := "No run that faults nowhere shows the behavior target's out line."
      next := "Nothing, if the branch is meant never to run; else fix the behavior that should show it."
      contract := "No step from a state of the right shape whose invariants hold, of any input kind, shows the \
        class of out line the behavior target aims at unless it faults, no step of any kind goes past the bounds \
        the model's scope gives: no run on valid inputs within the written bounds that faults nowhere ever shows \
        it, at any depth. A fact about the spec, not a violation: a defensive branch may be meant never to run."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.Answered.dead_sound]
      slots := [req .service, req .target, req .only, req .assumes] }
  | .unreachableWithinBounds => {
      means := "No run within the written bounds that faults nowhere shows the behavior target's out line."
      next := "Nothing, if the branch is meant never to run; else fix the behavior, or raise a bound `scope` names."
      contract := "As `unreachable`, but only within the bounds: prove did not show that no step goes past them, as \
        a bound question has a model or no answer, and the line names the written bounds. No run on valid inputs \
        that faults nowhere shows the class while its steps' evaluation stays within them; a run past them may, so \
        raising a bound the line names can make the target reachable."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.Answered.dead_within]
      slots := [req .service, req .target, req .only, req .assumes, req .scope] }
  | .notUnreachable => {
      means := "prove did not show that no run shows the behavior target's out line."
      next := "Nothing; run `explore` to look for a run that shows it."
      contract := "prove did not show the behavior target unreachable: a step's question about it has a model, \
        which may start from a state no run reaches; only a query's answer shows the target, which prove asks \
        nothing about; or the initial state breaks an invariant, so prove asked nothing. Not \"reachable\": explore \
        and then search look for a run that shows it. Where no step's question has a model but one of them has no \
        answer, the target's line is an `Undecided` one instead."
      units := [.target]
      exit := .ok
      standing := some .unsettled
      basis := .definitional "Lean reads the solver's answers to the target's questions; the line claims no proof" []
      slots := [req .service, req .target, req .only] }
where
  initEvaluated : Basis := .definitional
    "Lean evaluates the service's invariants at its initial state (`Step.invariants`), where every run starts" []
  target : List LineField := [.target, .tag]
  stepped : List String := Ir.FaultTarget.Tag.all.map (·.name) ++ [Cli.Target.Tag.response.name]

def addScenario : String :=
  "Add the run in `trace` as a scenario, then decide whether the behavior or the target is wrong and fix that one."

def SearchKind.info : SearchKind → KindInfo Basis
  | .reached => {
      means := "search found a run that shows the target, and wrote it to `trace`."
      next := "Nothing; `trace` is a test input for an implementation."
      contract := "A run from the initial state whose last step shows the target's class of out line: its trace is \
        written."
      units := [.target]
      exit := .ok
      standing := some .witnessed
      basis := .theorems [`Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover, `Tazuna.Cli.traceFile_inj]
      slots := [req .service, req .target, req .only, req .trace, req .steps] }
  | .unreached => {
      means := "No run of at most the scope's steps within the bounds shows the target."
      next := "Nothing, if no run is meant to show the target; else fix the behavior, or raise `steps` or the bounds."
      contract := "No run of at most the scope's steps within the bounds, on which its `assumes` hold (valid \
        inputs, no step faults or is refused), shows the target's class at any step. Not \"unreachable\": a longer \
        run or larger bounds may reach it."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.NoModel.reach_sound]
      slots := [req .service, req .target, req .only, req .scope, req .assumes] }
  | .violated => {
      means := "A run from the initial state breaks the target, and search wrote it to `trace`."
      next := addScenario
      contract := "A run from the initial state on valid inputs whose steps before the last take place (none faults \
        or is refused), and whose last step faults by a fault the target covers: prove's target is broken in a \
        state a run reaches. Its trace is written: read with the names its lines show, each line before the last \
        takes place, and the last faults by that fault. Where the last line is a request, verify on the trace gives \
        a fault there unless it runs out of tries."
      units := [.target]
      exit := .violation
      standing := some .witnessed
      basis := .theorems [`Tazuna.Cli.break_trace, `Tazuna.Cli.traceFile_inj, `Tazuna.Trace.replayAt_of_faultReads]
      slots := [req .service, req .target, req .only, req .trace, req .steps, req .outcome] }
  | .notViolated => {
      means := "No run of at most the scope's steps within the bounds breaks the target."
      next := "Nothing; for longer runs or larger bounds, decide the prove line that left the target open or raise \
        `steps` or the bounds."
      contract := "No run of at most the scope's steps within the bounds, on valid inputs, whose steps before the \
        last take place (none faults or is refused), faults by a fault the target covers at its last step. Not \
        \"proved\": a longer run or larger bounds may break the target. search asks only where prove left the \
        target open, and the prove line that left it open (`Prove.unproved`, `Prove.unasked` or an `Undecided` \
        line) keeps the command undecided."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.NoModel.break_sound, `Tazuna.Cli.Target.route_open]
      slots := [req .service, req .target, req .only, req .scope, req .assumes] }

def ExploreKind.info : ExploreKind → KindInfo Basis
  | .reached => {
      means := "explore found a run that shows the target, and wrote it to `trace`."
      next := "Nothing; `trace` is a test input for an implementation."
      contract := "A run from the initial state on the scope's inputs whose last step shows the target's class of \
        out line: its trace is written."
      units := [.target]
      exit := .ok
      standing := some .witnessed
      basis := .theorems [`Tazuna.Cli.BfsRun.reached_trace, `Tazuna.Ir.targets_cover, `Tazuna.Cli.traceFile_inj]
      slots := [req .service, req .target, req .only, req .trace, req .steps] }
  | .unreached => {
      means := "No run explore covered shows the target."
      next := "Nothing, if no run is meant to show the target; else fix the behavior, or give explore the `values` or \
        `depth` that reach it."
      contract := "No run explore covered shows the target's class at any step: every run from the initial state of \
        at most `depth` inputs, or of any length where it stopped `exhausted`, on the inputs the scope generates, \
        whose states stay within the written bounds and on which its `assumes` hold. Not \"unreachable\": other \
        inputs, a longer run or larger bounds may reach it. Only a service whose coverage lists no `uncoveredTimes` \
        and no `untried` gets it, as `notViolated` and `pairUnreached`: elsewhere explore prints `inconclusive`."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.BfsRun.unreached_sound, `Tazuna.Explore.times_cover,
        `Tazuna.Explore.clockTimes_cover]
      slots := [req .service, req .target, req .only, req .scope, req .coverage, req .assumes] }
  | .violated => {
      means := "A run from the initial state breaks the target, and explore wrote it to `trace`."
      next := addScenario
      contract := "A run from the initial state on the scope's inputs whose steps before the last take place (none \
        faults or is refused) and whose last step faults by a fault the target covers, or, for a response, a run \
        whose clock lines pass no waiting timer and whose steps violate it: its trace is written, and for a fault, \
        read with the names its lines show, each line before the last takes place and the last faults by that \
        fault. Where the last line is a request, verify on the trace gives a fault there unless it runs out of \
        tries."
      units := [.target]
      exit := .violation
      standing := some .witnessed
      basis := .theorems [`Tazuna.Cli.BfsRun.broken_trace, `Tazuna.Cli.BfsRun.violated_trace, `Tazuna.Cli.traceFile_inj,
        `Tazuna.Trace.replayAt_of_faultReads]
      slots := [req .service, req .target, req .only, req .trace, req .steps,
        onTag .outcome [.target, .tag] (Ir.FaultTarget.Tag.all.map (·.name))] }
  | .notViolated => {
      means := "No run explore covered breaks the target."
      next := "Nothing; for runs explore did not cover, decide the prove line that left the target open or run \
        `search`."
      contract := "No run explore covered breaks the target: as `unreached`, of the runs whose steps before the \
        last take place, and for a response of those whose clock lines pass no waiting timer. Not \"proved\": other \
        inputs or a longer run may break it. Only where explore judges the service, as for `unreached`."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.BfsRun.notBroken_sound, `Tazuna.Cli.BfsRun.respNotViolated_sound,
        `Tazuna.Explore.times_cover, `Tazuna.Explore.clockTimes_cover, `Tazuna.Cli.Target.route_open]
      slots := [req .service, req .target, req .only, req .scope, req .coverage, req .assumes] }
  | .pairReached => {
      means := "explore wrote a run whose last two steps take the pair's two input kinds, to `trace`."
      next := "Nothing; `trace` is a test input for an implementation."
      contract := "A run from the initial state on the scope's inputs whose last two steps take an input of the \
        pair's first kind, which the service accepts and which changes its state (no renaming of ids and instants \
        relates the states before and after it), and then one of its second kind, and every step of which takes \
        place (none faults or is refused): its trace is written, so an implementation sees both orders of two kinds \
        of input."
      units := [.target]
      exit := .ok
      standing := some .witnessed
      basis := .theorems [`Tazuna.Cli.BfsRun.pairReached_trace, `Tazuna.Cli.traceFile_inj]
      slots := [req .service, req .target, req .only, req .trace, req .steps] }
  | .pairUnreached => {
      means := "No run explore covered takes the pair's first input kind and right after it the second."
      next := "Nothing, if the pair cannot happen; else give explore the `values` that reach it."
      contract := "No run of the line's coverage within the written bounds, on which its `assumes` hold (valid \
        inputs, no step faults or is refused), takes an input of the pair's first kind, which the service accepts \
        and which changes its state (no renaming of ids and instants relates the states before and after it), and \
        right after it one of the second kind. A first kind whose inputs never change the state, such as an event \
        the service ignores, has no such run, nor has a second kind whose inputs the state never enables there, \
        such as an answer that breaks its query's ensures. Not \"never\": other inputs or a longer run may take the \
        pair. Only where explore judges the service, as for `unreached`."
      units := [.target]
      exit := .ok
      standing := some .judged
      basis := .theorems [`Tazuna.Cli.BfsRun.pairUnreached_sound, `Tazuna.Explore.times_cover,
        `Tazuna.Explore.clockTimes_cover]
      slots := [req .service, req .target, req .only, req .scope, req .coverage, req .assumes] }
  | .inconclusive => {
      means := "explore judges nothing of the target: `coverage` lists `uncoveredTimes` or `untried`."
      next := "Give the fields `untried` lists values in the scope's `values`; for `uncoveredTimes`, act on \
        `Target.final`."
      contract := "explore found no run that reaches or breaks the target, but judges nothing of it: the service \
        computes with times in ways its tries are not shown to cover (the coverage's `uncoveredTimes`), or an input \
        field takes no value or no outside id explore tries (the coverage's `untried`), so a run it never tried may \
        reach or break it. A target the run was asked about is left with no verdict where the model can close the \
        gap, as with an `Undecided` line: the line keeps the command undecided and counts toward the `undecided` \
        budget. `Target.final` repeats it only where the target had no verdict before it and search does not go on; \
        a pair of input kinds, which no other stage judges, always ends so."
      units := [.target]
      exit := .undecided
      standing := some .unsettled
      basis := .notAVerdict
      slots := [req .service, req .target, req .only, req .scope, req .coverage] }
  | .coverage => {
      means := "What explore covered of the service, which its other lines rest on."
      next := "Give the input fields `untried` lists values in the scope's `values`, so explore tries them."
      contract := "What explore covered of the service. Every other line explore prints for the service rests on \
        this coverage."
      units := [.service]
      exit := .ok
      basis := .notAVerdict
      slots := [req .service, req .scope, req .coverage, req .states, req .transitions] }

def UndecidedKind.info : UndecidedKind → KindInfo Basis
  | .unknown => {
      means := "The solver answered unknown, as `cause` says: its resource limit ran out, or the question is too hard \
        for it."
      next := "Narrow the scope or raise `resource_limit`. Change the spec only where it is wrong, never only to \
        decide the line."
      contract := "The solver answered unknown: its resource limit ran out, or it could not decide the question. \
        What makes a question hard is in the spec: `*`, `/` or `%` between two values neither of which is a literal \
        (nonlinear arithmetic), and strings joined with `<>`, measured with `string.length` or put in order (bag \
        items, machine keys). A smaller scope or a larger `resource_limit` may decide it."
      units := [.targetInputKind, .serviceInputKind, .target]
      exit := .undecided
      standing := some .unsettled
      basis := .notAVerdict
      slots := undecidedSlots ++ [onTag .step [.question] steppedQuestions,
        onTag .inputKind [.question] steppedQuestions, narrowed .cause (Smt.Unknown.Tag.all.map (·.name)),
        req .scope] }
  | .unreadModel => {
      means := "Lean rejects the solver's model, as `gap` says, so the question has no verdict."
      next := "Report `gap` as a limit of tazuna. Change the spec only where it is wrong, never only to decide the \
        line."
      contract := "A solver model has no reading in Lean. check refuses a spec with a construct the encoding has no \
        terms for (`Restricted.functionChoice` and the kinds `Tazuna.Smt.Unencodable.kind` gives), so no line is \
        for one. search's solver model failed its replay in Lean: the run it decodes to does not reach the target, \
        because the goal read z3's own values for division by zero, a declared function or a selector on another \
        constructor. Or a solver model holds a string with a surrogate code point, which no Lean string holds, so \
        Lean has no state or run to read from it."
      units := [.targetInputKind, .serviceInputKind, .target]
      exit := .undecided
      standing := some .unsettled
      basis := .notAVerdict
      slots := undecidedSlots ++ [opt .step "for prove, exactly when question is bounds, target or responseBounds",
        opt .inputKind "with step", req .gap]
      -- A replay fails only where the encoding is not exact, and a spec forces a surrogate only through machine-key
      -- order (a key strictly between U+D7FF and U+E000), on which the solver gives up.
      e2e := false }
  | .tryLimit => {
      means := "verify used up the model's `tries` before it bound the trace's names to the spec's ids."
      next := "Raise the model's `tries`, or record a shorter trace."
      contract := "verify made as many tries as the model's `tries` allows on the trace to bind its names to the \
        spec's ids, and no binding read every window, or, where the last line is a request, faulted there."
      units := [.traceFile]
      exit := .undecided
      basis := .theorems [`Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line, req .scope] }

theorem UndecidedKind.info_exit (k : UndecidedKind) : k.info.exit = .undecided := by cases k <;> rfl

/-- The theorems that the engine reads the spec's IR as the converter printed it, and no other way. -/
def readingSpec : List Name := [`Tazuna.Ir.Surface.readProgram_print, `Tazuna.Ir.Surface.readProgram_unique]

/-- The basis of a line that rests on reading the spec: its own, and the reading theorems. -/
def Basis.reading : Basis → Basis
  | .theorems ns => .theorems (ns ++ readingSpec)
  | .definitional why ns => .definitional why (ns ++ readingSpec)
  | .notAVerdict => .notAVerdict

def Backing.reading : Backing → Backing
  | .basis b => .basis b.reading
  | .ofVerdict byVerdict => .ofVerdict fun t v => (byVerdict t v).map Basis.reading

/-- The row of a line of the verdict's kind. -/
def Verdict.info : Verdict → KindInfo Basis
  | .prove k => ProveKind.info k.1
  | .search k => SearchKind.info k
  | .explore k => ExploreKind.info k.1
  | .undecided k => UndecidedKind.info k.1

def Verdict.standing (v : Verdict) : Standing :=
  v.info.standing.get <| by
    rcases v with ⟨k, h⟩ | k | ⟨k, h⟩ | ⟨k, h⟩ <;> cases k <;> first | rfl | exact absurd rfl h

/-- What backs a `Target.final` line with the verdict on a target of kind `t`: the line it repeats, the theorem that it
repeats one of the target's lines, the theorem that a later line of no higher standing does not take its place, and
for a run that breaks or shows the target the theorem that such a run is never hidden. Where
prove's proved or withinBounds aggregates input kind lines, the theorem that does so for that kind of target stands for
the line; none where prove gives no such target the verdict. -/
def Verdict.finalBasis (t : Cli.Target.Tag) (v : Verdict) : Option Basis :=
  let kept : List Name := `Tazuna.Cli.finalLine_keeps :: match v.standing with
    | .witnessed => [`Tazuna.Cli.finalLine_witnessed]
    | .unsettled | .judged => []
  let final (ns : List Name) : Option Basis := some (.theorems (ns ++ `Tazuna.Cli.finalLine_mem :: kept))
  match v, t, v.info.basis with
  | .prove ⟨.proved, _⟩, .fault, _ => final [`Tazuna.Cli.Answered.proves_fault]
  | .prove ⟨.proved, _⟩, .response, _ => final [`Tazuna.Cli.Answered.proves_response]
  | .prove ⟨.proved, _⟩, _, _ => none
  | .prove ⟨.withinBounds, _⟩, .fault, _ => final [`Tazuna.Cli.Answered.within_fault]
  | .prove ⟨.withinBounds, _⟩, .response, _ => final [`Tazuna.Cli.Answered.within_response]
  | .prove ⟨.withinBounds, _⟩, _, _ => none
  | _, _, .theorems ns => final ns
  | _, _, b => some b

namespace Kind

def ownInfo : Kind → KindInfo Backing
  | internal k => k.info.lift
  | usage k => k.info.lift
  | buildFailed => {
      means := "`gleam build` rejected the spec's package, and Gleam's errors are on standard error."
      next := "Fix the errors Gleam printed, then run `check` again."
      contract := "`gleam build` rejected the spec's package, which the launcher builds before it reads the spec: \
        Gleam's errors are on standard error, as Gleam prints them, and tazuna judged nothing."
      units := [.run]
      exit := .violation
      basis := .definitional "Gleam's compiler, which tazuna trusts with Gleam's rules, exited with an error"
      slots := []
      reporter := .launcher }
  | restricted k => k.info.lift
  | illegal k => k.info.lift
  | checkPassed => {
      means := "The service breaks no structure rule."
      next := "Run `test` once the spec has scenarios."
      contract := "The spec breaks no structure rule; `check` prints one line per service."
      units := [.service]
      exit := .ok
      basis := .theorems [`Tazuna.Ir.Checked.wireTys_wire]
      slots := [req .service] }
  | fault k => k.info.lift
  | test k => k.info.lift
  | verifyPassed => {
      means := "Every out line of the trace equals the spec's."
      next := "Nothing."
      contract := "Every window of the trace equals the spec's out lines."
      units := [.traceFile]
      exit := .ok
      basis := .theorems [`Tazuna.Trace.Line.ofWire_unique, `Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .assumes] }
  | verifyDiffers => {
      means := "The implementation's trace differs from the spec at `line`, as `cause` says."
      next := "Decide whether the implementation or the spec is wrong, and fix that one."
      contract := "The trace is not consistent with the spec: a window differs from the spec's out lines, or an in \
        line is one the state does not enable, which the spec refuses."
      units := [.traceFile]
      exit := .violation
      basis := .theorems [`Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line, narrowed .cause differsTags, onTag .expected [.cause] [windowTag],
        onTag .actual [.cause] [windowTag], req .assumes] }
  | traceInvalid =>
    let lineKey := ([.missingKey, .keyType, .unknownTag, .extraKey] : List Trace.LineError.Tag).map (·.name)
    { means := "Line `line` of the trace cannot be read, as `cause` says."
      next := "Fix the recorder so it writes the trace format; for `otherFormat`, record in format `reads`, or run a \
        tazuna that reads `format`."
      contract := "A trace line cannot be read: it is no JSON, has other keys than its kind, names what the service \
        does not list, holds a value not of its type or a fresh id no out line before it showed, or names another \
        time than the clock lines brought. A trace with no line after its header is one too, as it gives verify \
        nothing to compare."
      units := [.traceFile]
      exit := .violation
      basis := .theorems [`Tazuna.Trace.Line.ofWire_unique, `Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line, narrowed .cause traceInvalidTags,
        ⟨.what, .when [([.cause], [Trace.Unread.Tag.unlisted.name])],
          some ([Trace.LineHandle.machine, .request, .source].map (·.ctorName))⟩,
        onTag .part [.cause] [Trace.Unread.Tag.notType.name],
        onTag .handle [.cause] [Trace.Unread.Tag.unlisted.name, Trace.Unread.Tag.notType.name],
        onTag .string [.cause] [Trace.Unread.Tag.wideString.name], onTag .fresh [.cause] [Trace.Unread.Tag.unshownId.name],
        onTag .time [.cause] [Trace.Unread.Tag.time.name], onTag .now [.cause] [Trace.Unread.Tag.time.name],
        onTag .service [.cause] [Cli.TraceFileError.Tag.unknownService.name],
        onTag .format [.cause] [Cli.TraceFileError.Tag.otherFormat.name],
        onTag .reads [.cause] [Cli.TraceFileError.Tag.otherFormat.name],
        onTag .message [.cause] [Cli.TraceFileError.Tag.notJson.name], onTag .key [.cause] lineKey,
        onTag .jsonType [.cause] [Trace.LineError.Tag.keyType.name],
        onTag .held [.cause] [Trace.LineError.Tag.unknownTag.name]] }
  | prove k => k.info.lift
  | search k => k.info.lift
  | explore k => k.info.lift
  | undecided k => k.info.lift
  | explainKind => {
      means := "What one kind of line means, and what to do on one."
      next := "Nothing."
      contract := "One kind's meaning, from `explain <kind>`, or every kind's, from `explain` alone."
      units := [.kind]
      exit := .ok
      basis := .notAVerdict
      slots := [req .explained, req .unit, req .means, req .next, req .contract, req .exit, req .basis, req .fields] }
  | engineVersion => {
      means := "The engine's version, which is the Gleam package's."
      next := "Nothing."
      contract := "The engine's version, which is the Gleam package's: `tazuna-engine` with no arguments prints it."
      units := [.run]
      exit := .ok
      basis := .notAVerdict
      slots := [req .version] }
  | budgetWithin => {
      means := "A measure of the run is within the model's budget for it."
      next := "Nothing."
      contract := "A measure of the run is within the model's budget for it. A measure depends on the spec, the \
        model, `--only`, the engine and the Z3 version, never on the machine, the schedule or the cache. A run \
        prints one Budget line per budget it measures, before its `Target.final` lines."
      units := [.run]
      exit := .ok
      basis := .definitional "the line compares the run's measure with the model's budget"
      slots := [req .model, req .measure, req .spent, req .budget] }
  | budgetOver => {
      means := "A measure of the run is over the model's budget for it, so the run fails."
      next := "Narrow the scope or change the spec so the run spends less, or raise the budget, and say which you \
        chose."
      contract := "A measure of the run is over the model's budget for it, so the run fails."
      units := [.run]
      exit := .violation
      basis := .definitional "the line compares the run's measure with the model's budget"
      slots := [req .model, req .measure, req .spent, req .budget] }
  | targetFinal => {
      means := "A target's verdict as the run leaves it, the kind in `verdict`."
      next := "Act on the verdict as `explain` says for its kind."
      contract := "A target's verdict as the run leaves it. A command ends with one such line per target a stage it \
        ran judged or explore took, after every other line, and none for a target `--only` kept only some lines of. \
        It repeats one of the target's verdicts, read in the order the stages gave them: a line holds no verdict \
        (an `Undecided` kind, `Prove.unproved`, `Prove.unasked`, `Prove.notUnreachable` or `Explore.inconclusive`), \
        a verdict with no run, or a run that breaks or shows the target, in that order, and a later stage's line \
        takes the place of the one so far only from higher in that order. So a later stage that finds no run within \
        its own scope keeps prove's verdict within the bounds, and `Explore.inconclusive` keeps prove's \
        `Prove.unproved` with its counterexample to induction. For a target a fault breaks, `prove`'s verdict is \
        the one every input kind's lines and the initial state's come to together; for a response, the one every \
        input kind's two questions about it and every input kind's encoding come to together; any other is its \
        stage's line's kind. It carries the `scope` and `assumes` of a line of that stage with that kind, where the \
        line has them, so the line says what the verdict rests on."
      units := [.target]
      exit := .ok
      basis := .ofVerdict Verdict.finalBasis
      slots := [req .service, req .target, req .only, req .verdict,
        opt .scope "where a line of the stage that gave the verdict, with its kind, carries one",
        opt .assumes "where a line of the stage that gave the verdict, with its kind, carries them"] }

/-- A kind's row. A line the engine prints rests on its reading of the spec's IR too; one only the launcher prints
does not. -/
def info (k : Kind) : KindInfo Backing :=
  let i := k.ownInfo
  if i.reporter = .launcher then i else { i with basis := i.basis.reading }

-- Each is short, what one reads before acting, and holds no `|`, which would break the table gen-dsl writes.
#guard all.all fun k =>
  let i := k.info
  0 < i.means.length && i.means.length ≤ 140 && 0 < i.next.length && i.next.length ≤ 160 &&
    !i.means.contains '|' && !i.next.contains '|'

/-- The kinds `Prove.initialLine` prints: about a target at the initial state, which `only` names with `initial` where
another prove line names an input kind. -/
def initialKinds : List Kind := [.prove .violated, .prove .notViolated]

-- Each kind is about at least one thing, each once, and its lines can carry the fields that name each. A unit is the
-- finest its lines always name: a kind whose lines always name a target at an input kind is not about the target alone.
#guard all.all fun k =>
  let i := k.info
  let atInitial := initialKinds.any (·.name == k.name)
  let can f := i.slots.any (·.field == f) || (atInitial && f == .inputKind)
  let always f := i.slots.any (fun s => s.field == f && s.presence matches .always) || (atInitial && f == .inputKind)
  !i.units.isEmpty && i.units.eraseDups.length == i.units.length &&
    i.units.all fun u => u.keys.all can &&
      LineUnit.all.all fun v => u.keys.length < v.keys.length && u.keys.all v.keys.contains → !v.keys.all always

-- The kinds that settle a target to some standing are exactly the verdicts `Target.final` can repeat.
#guard (all.filter (·.info.standing.isSome)).map (·.name) == Verdict.all.map (·.kind.name)

end Kind

end Tazuna
