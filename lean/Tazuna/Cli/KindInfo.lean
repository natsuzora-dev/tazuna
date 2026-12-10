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
launcher's kinds are read from it. -/
structure KindInfo where
  /-- What happened, in a sentence or two: what one reads before acting. -/
  means : String
  /-- What to do on a line of the kind. -/
  next : String
  /-- Exactly what a line of the kind claims. -/
  contract : String
  /-- Each thing a line of the kind is printed about, by the emitters that print it. -/
  units : List LineUnit
  exit : Exit
  basis : Basis
  /-- The fields a line of the kind carries. -/
  slots : List Slot
  reporter : Reporter := .engine
  /-- Whether a test/e2e case must print a line of the kind. -/
  e2e : Bool := true

open Slot

def reportBug : String := "Report a bug in tazuna with the spec that shows it."

def position : List Slot := [opt .line "where the error has a position", opt .col "where the error has a position"]

def InternalKind.info : InternalKind → KindInfo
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

def UsageKind.info : UsageKind → KindInfo
  | .arguments => {
      means := "The command line does not read as a command, or leaves the command nothing to judge."
      next := "Fix the command line as `message` says."
      contract := "The command line names no command, or its arguments do not read as the command's: a missing \
        root, a root module with no `spec() -> tazuna.Spec`, a `--model` naming no model, an unknown option or \
        kind. Or they leave the command nothing to judge, which would read as a pass: `test` on a spec with no \
        scenario, `verify` on a directory with no `.jsonl` file, or an `--only` prefix that keeps no target."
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
def Restricted.info (k : Restricted) : KindInfo :=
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
    | .multiVariantUpdate => ("A record update is on a type with several variants, and the code does not show the \
        record's variant.",
      "Match the record with `case` and `V(..) as x`, then update `x`.", docOf% Restricted.multiVariantUpdate)
    | .variantField => ("A field access `.label` reads a label that not every variant has at the same place, and the \
        code does not show the value's variant.",
      "Match the value with `case` and `V(..) as x`, then read the field of `x`.", docOf% Restricted.variantField)
    | .annotationNeeded => ("A type the spec must write is missing, or a constant's value leaves its type open.",
      "Annotate the parameter, return type or constant the message names.", docOf% Restricted.annotationNeeded)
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
def Ir.Illegal.info (k : Ir.Illegal) : KindInfo :=
  let (means, next, contract) : String × String × String := match k with
    | .duplicateName => ("Two things a line or a file names share one name within `nameScope`, such as two commands of a \
        service.", "Rename the one at the line's place, or the other one of that name.",
      docOf% Ir.Illegal.duplicateName)
    | .caseName => ("Two names a file path holds differ only by ASCII case within `nameScope`.",
      "Rename one of `name` and `other` so they differ by more than case.", docOf% Ir.Illegal.caseName)
    | .reservedName => ("A name folds to `event`, `then` or `and` but is not written in lower case.",
      "Write the name in lower case, or rename it.", docOf% Ir.Illegal.reservedName)
    | .tagLabel => ("A field of a custom type is labelled `tag`, the key a variant's name takes on the wire.",
      "Rename the field labelled `tag`.", docOf% Ir.Illegal.tagLabel)
    | .scenarioName => ("A scenario's name is empty, holds `/` or starts with `.`, so it names no snapshot file.",
      "Rename the scenario.", docOf% Ir.Illegal.scenarioName)
    | .nameNotLiteral => ("A name the spec must write as a string literal is computed.",
      "Write the name as a string literal at the call.", docOf% Ir.Illegal.nameNotLiteral)
    | .ownerType => ("A handle carries another owner type than the service or external that declares it.",
      "Give the handle the owner type of `declaredBy`, or take it from the module that declares it.",
      docOf% Ir.Illegal.ownerType)
    | .ownerDistinct => ("An external's owner type is no custom type of the spec's own, or is another owner's.",
      "Give the external a custom type of its own, such as `pub type Gateway { Gateway }`.",
      docOf% Ir.Illegal.ownerDistinct)
    | .duplicateDeclaration => ("Two owners declare a handle of one kind, name and types.",
      "Rename one of the two handles.", docOf% Ir.Illegal.duplicateDeclaration)
    | .unknownSource => ("A subscription names a source no service or external lists with that name and event type.",
      "Fix the source's name or event type, or list the source where its events come from.",
      docOf% Ir.Illegal.unknownSource)
    | .unknownHandle => ("No external declares the external request with its name and types, or a service sends itself a request it does not declare open to own.",
      "Declare an external request on an external; declare a request the service sends itself in its declares with own() or outside_and_own().", docOf% Ir.Illegal.unknownHandle)
    | .unlistedInput => ("A step written in a scenario names a command, query, machine, source or request its service \
        does not have.", "Name one the service's spec has, or add it to the spec.", docOf% Ir.Illegal.unlistedInput)
    | .inputType => ("A step written in a scenario carries a value of another type than the spec gives what it names.",
      "Give the step a value of the type the spec gives it.", docOf% Ir.Illegal.inputType)
    | .notData => ("A type a line or the state writes down holds a function or a fresh-id source.",
      "Keep only data in the type, such as an id.", docOf% Ir.Illegal.notData)
    | .tableKey => ("A table's key holds a list, bag, table, function or type parameter.",
      "Key the table by plain values, such as an id or a tuple of them.", docOf% Ir.Illegal.tableKey)
    | .machineKey => ("A machine's instance key type has no order the solver can encode.",
      "Key the instances by an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant record of \
        these.", docOf% Ir.Illegal.machineKey)
    | .rejectionType => ("A command's or external command's rejection type is not a custom type, Nil or Never.",
      "Name the reasons in a custom type, or write Never for a command that never rejects.",
      docOf% Ir.Illegal.rejectionType)
    | .initialInstances => ("A machine's `instances` gives a key at the initial records, where no instance can exist \
        yet.", "Make the initial records give the machine no key; an instance starts when an event is applied.",
      docOf% Ir.Illegal.initialInstances)
    | .initialInvariant => ("The initial state breaks an invariant of the service, which `rules` names.",
      "Decide whether the initial records or the invariant is wrong, and fix that one.",
      docOf% Ir.Illegal.initialInvariant)
    | .initialBounds => ("The initial state, or a value the spec writes, holds more items than the scope's bounds.",
      "Raise the bound at the line's place, or write a smaller value.", docOf% Ir.Illegal.initialBounds)
    | .minimum => ("A number the spec or the model writes is below its least value.",
      "Set `number` at the line's place to `least` or more.", docOf% Ir.Illegal.minimum)
    | .scopePerService => ("A model gives a service no scope or several, or gives one to a service the spec does not \
        have.", "Give each service of the spec exactly one scope in the model's scopes.",
      docOf% Ir.Illegal.scopePerService)
    | .notInService => ("A setting of a scope names something its service does not have.",
      "Name an input kind, collection or machine of the scope's service.", docOf% Ir.Illegal.notInService)
    | .duplicateSetting => ("A scope holds two `values` of one input kind or two `bound`s of one collection.",
      "Merge the two settings into one.", docOf% Ir.Illegal.duplicateSetting)
    | .boundField => ("A bound's field function does not read one field of the records as `fn(r) { r.field }`.",
      "Write the function as `fn(r) { r.field }` for a table, bag or list field of the records.",
      docOf% Ir.Illegal.boundField)
    | .valuesMissing => ("The model gives the fields `inputFields` of an input kind no value to try.",
      "List values of the fields' types in the scope's `values` for the kind, or `outside_ids` for an Id field.",
      docOf% Ir.Illegal.valuesMissing)
  { means, next, contract
    units := [.specPlace]
    exit := .violation
    basis := if k = .notData then .theorems [`Tazuna.Ir.Checked.wireTys_wire]
      else .definitional "the rule's definition in `Tazuna.Ir.Illegal` is its meaning" []
    slots := match k with
      | .duplicateName => [req .file, req .line, req .col, req .nameScope, req .name]
      | .caseName => [req .file, req .line, req .col, req .nameScope, req .name, req .other]
      | .reservedName => [req .file, req .line, req .col, req .name]
      | .tagLabel => [req .file, req .line, req .col, req .customType, req .variant]
      | .scenarioName => [req .file, req .line, req .col, req .service, req .scenario]
      | .nameNotLiteral => [req .file, req .line, req .col, req .namedBy]
      | .ownerType => [req .file, req .line, req .col, req .handleKind, req .name, req .declaredBy]
      | .ownerDistinct => [req .file, req .line, req .col, req .external, narrowed .cause OwnerCause.ctorNames]
      | .duplicateDeclaration => [req .file, req .line, req .col, req .handleKind, req .name, req .declaredBy]
      | .unknownSource => [req .file, req .line, req .col, req .service, req .name]
      | .unknownHandle => [req .file, req .line, req .col, req .handleKind, req .name, narrowed .cause HandleCause.ctorNames]
      | .unlistedInput | .inputType => [req .file, req .line, req .col, req .service, req .scenario, req .scenarioStep,
          ⟨.what, .always, some Trace.StepHandle.ctorNames⟩, req .name]
      | .notData | .tableKey => [req .file, req .line, req .col, req .role, req .name]
      | .machineKey | .initialInstances => [req .file, req .line, req .col, req .service, req .machine]
      | .rejectionType => [req .file, req .line, req .col, req .handleKind, req .name]
      | .initialInvariant => [req .file, req .line, req .col, req .service, req .rules]
      | .initialBounds => [req .file, req .line, req .col, req .model, req .service]
      | .minimum => [req .file, req .line, req .col, opt .model "when the model writes the number", req .number, req .value, req .least]
      | .scopePerService => [req .file, req .line, req .col, req .model, req .service, narrowed .cause ScopeCause.ctorNames]
      | .notInService | .duplicateSetting => [req .file, req .line, req .col, req .model, req .service, req .setting]
      | .boundField => [req .file, req .line, req .col, req .model, req .service]
      | .valuesMissing => [req .file, req .line, req .col, req .model, req .service, req .inputKind, req .inputFields] }

/-- A fault's line: its means and next, and the fault's own doc comment as its contract, by the fault. -/
def FaultKind.info (k : FaultKind) : KindInfo :=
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

def TestKind.info : TestKind → KindInfo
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
      contract := "A step cannot run: a step a `step_command_then` continuation returns names what the service does \
        not list or gives it another type, or a step matches no single pending request, is an input the state does \
        not enable, such as a timer that is not due or a wait back in time, or carries an id the service made that no \
        out line has shown yet."
      units := [.scenario]
      exit := .violation
      basis := .definitional "Lean runs the scenario's steps, and this one names what the service does not list, is \
        an input the state does not enable, or carries an id no out line showed (`Trace.BadStep`)" []
      slots := [req .service, req .scenario, req .scenarioStep, narrowed .cause badStepTags,
        ⟨.what, .when [([.cause], named)],
          some Trace.StepHandle.ctorNames⟩,
        onTag .handle [.cause] (named ++ [Trace.BadStep.Tag.pendingMatches.name]),
        onTag .count [.cause] [Trace.BadStep.Tag.pendingMatches.name]] }

def addScenario : String :=
  "Add the run in `trace` as a scenario, then decide whether the behavior or the target is wrong and fix that one."

def TargetKind.info : TargetKind → KindInfo
  | .holds => {
      means := "The property holds in every run on inputs within the model's bounds, at any length, as `assumes` limits."
      next := "Nothing, if `assumes` lists what you expect; for `stepsWithinBounds`, raise the bounds in `scope` if \
        they are too small."
      contract := "prove showed that no run from the initial state on valid inputs within the scope's written bounds, \
        on which `assumes` holds, breaks the property, at any length: no step of any input kind from a state of the \
        right shape whose invariants hold breaks it, and check keeps the initial state within the bounds and every \
        invariant. For a response: every step opens each trigger it does not answer with a deadline in time, keeps \
        each waiting deadline no later until its answer, and as a clock line passes no waiting deadline. Where \
        `assumes` lists `stepsWithinBounds`, prove did not show that no step goes past the bounds, for the reason \
        `why` gives, and the claim speaks only of runs whose every step stays within them; explore found no run of \
        those it tried that breaks it."
      units := [.target]
      exit := .ok
      basis := .theorems [`Tazuna.Cli.Answered.proves_fault, `Tazuna.Cli.Answered.proves_response,
        `Tazuna.Cli.Answered.within_fault, `Tazuna.Cli.Answered.within_response, `Tazuna.Smt.inputKinds_covered,
        `Tazuna.Cli.Flow.result_proof, `Tazuna.Cli.Result.line_kind]
      slots := [req .service, req .target, req .only, req .scope, req .assumes] }
  | .violated => {
      means := "A run from the initial state breaks the property, and the stage `by` names wrote it to `trace`."
      next := addScenario
      contract := "A run from the initial state on valid inputs whose steps before the last take place (none faults \
        or is refused) and whose last step faults by a fault the property covers, which `outcome` gives; or, for a \
        response, a run whose clock lines pass no waiting timer and whose steps violate it. Its trace is written at \
        `trace`: read with the names its lines show, each line before the last takes place, and for a fault the last \
        faults by that fault. Where the last line is a request, verify on the trace gives a fault there unless it \
        runs out of tries. explore finds it among the runs it tries, search among the runs of at most the scope's \
        steps; no later line hides it."
      units := [.target]
      exit := .violation
      basis := .theorems [`Tazuna.Cli.BfsRun.broken_trace, `Tazuna.Cli.BfsRun.violated_trace, `Tazuna.Cli.break_trace,
        `Tazuna.Cli.traceFile_inj, `Tazuna.Trace.replayAt_of_faultReads, `Tazuna.Cli.Flow.result_met,
        `Tazuna.Cli.Result.line_kind]
      slots := [req .service, req .target, req .only, req .«by», req .trace, req .steps,
        onTag .outcome [.target, .tag] (Ir.FaultTarget.Tag.all.map (·.name))] }
  | .undecided => {
      means := "No stage settled the target, as `open` says."
      next := "For each entry of `open`: look for a run, state an invariant, or shrink the bounds or raise \
        `resource_limit`."
      contract := "Neither a proof that no run breaks the property or reaches the output kind, nor a run that does. \
        For a property, prove's entries in `open` are one per input kind whose steps it did not show keep the \
        property, in the input kinds' order, and prove showed that the steps of every other input kind keep it. \
        `notInductive` gives a state where every invariant holds and an input whose step breaks the property; a run \
        may never reach the state, so it is no counterexample. `noAnswerAtStep` and `noAnswer` name a question the \
        solver did not answer within the resource limit, and `unread` a solver model Lean did not take. Each entry \
        of `looked` claims what `Target.notFound` says of it. Change the spec only where it is wrong, never only to \
        settle the line."
      units := [.target]
      exit := .undecided
      basis := .theorems [`Tazuna.Smt.cti_sound, `Tazuna.Ir.step_settled, `Tazuna.Smt.resp_cti,
        `Tazuna.Cli.Answered.faultLine_proved, `Tazuna.Cli.Answered.faultLine_within,
        `Tazuna.Cli.Answered.respLine_proved, `Tazuna.Cli.Answered.respLine_within,
        `Tazuna.Cli.BfsRun.notBroken_sound, `Tazuna.Cli.BfsRun.respNotViolated_sound,
        `Tazuna.Cli.NoModel.break_sound, `Tazuna.Cli.BfsRun.unreached_sound, `Tazuna.Cli.NoModel.reach_sound,
        `Tazuna.Cli.Target.route_open, `Tazuna.Cli.Result.line_kind]
      slots := [req .service, req .target, req .only, req .scope, req .«open», req .looked] }
  | .unreachable => {
      means := "No run that faults nowhere shows the output kind, within the model's bounds, at any length."
      next := "Nothing, if the branch is meant never to run; else fix the behavior that should show it."
      contract := "prove showed that no step of any input kind from a state of the right shape whose invariants hold \
        shows the output kind unless it faults: no run on valid inputs within the scope's written bounds that faults \
        nowhere ever shows it, at any length. A fact about the spec, not a violation: a defensive branch may be \
        meant never to run. Where `assumes` lists `stepsWithinBounds`, the claim speaks only of runs whose every \
        step stays within the bounds, so raising a bound can make the output kind reachable."
      units := [.target]
      exit := .ok
      basis := .theorems [`Tazuna.Cli.Answered.dead_sound, `Tazuna.Cli.Answered.dead_within,
        `Tazuna.Cli.Flow.result_proof, `Tazuna.Cli.Result.line_kind]
      slots := [req .service, req .target, req .only, req .scope, req .assumes] }
  | .reached => {
      means := "The stage `by` names found a run that shows the output kind, and wrote it to `trace`."
      next := "Nothing; `trace` is a test input for an implementation."
      contract := "A run from the initial state whose last step shows the output kind, its steps before the last \
        taking place: its trace is written at `trace`."
      units := [.target]
      exit := .ok
      basis := .theorems [`Tazuna.Cli.BfsRun.reached_trace, `Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover, `Tazuna.Cli.traceFile_inj, `Tazuna.Cli.Flow.result_met,
        `Tazuna.Cli.Result.line_kind]
      slots := [req .service, req .target, req .only, req .«by», req .trace, req .steps] }
  | .notFound => {
      means := "No stage found a run that shows the output kind, in the ranges `looked` gives."
      next := "Nothing, if no run is meant to show it; else fix the behavior, or widen what `looked` names."
      contract := "prove did not show the output kind unreachable, every question about it has an answer, and no \
        stage found a run that shows it. An `explore` entry claims that no run explore tried shows it: every run \
        from the initial state of at most the depth `Explore.coverage` gives, or of any length where it stopped \
        exhausted, on the inputs the scope generates, whose states stay within the written bounds and on which its \
        `assumes` hold. A `search` entry claims that no run of at most `stepsAtMost` inputs within the bounds, on \
        which its `assumes` hold, shows it. Not unreachable: other inputs, a longer run or larger bounds may show \
        it. With `looked` empty, prove alone ran."
      units := [.target]
      exit := .ok
      basis := .theorems [`Tazuna.Cli.BfsRun.unreached_sound, `Tazuna.Cli.NoModel.reach_sound, `Tazuna.Explore.times_cover, `Tazuna.Explore.clockTimes_cover,
        `Tazuna.Cli.Target.route_open, `Tazuna.Cli.Result.line_kind]
      slots := [req .service, req .target, req .only, req .scope, req .looked] }

def readingSpec : List Name := [`Tazuna.Ir.Surface.readProgram_print, `Tazuna.Ir.Surface.readProgram_unique]

/-- The basis of a line that rests on reading the spec: its own, and the reading theorems. -/
def Basis.reading : Basis → Basis
  | .theorems ns => .theorems (ns ++ readingSpec)
  | .definitional why ns => .definitional why (ns ++ readingSpec)
  | .notAVerdict => .notAVerdict

namespace Kind

def ownInfo : Kind → KindInfo
  | internal k => k.info
  | usage k => k.info
  | buildFailed => {
      means := "`gleam build` rejected the spec's package, and Gleam's errors are on standard error."
      next := "Fix the errors Gleam printed, then run `check` again."
      contract := "`gleam build` rejected the spec's package, which the launcher builds before it reads the spec: \
        Gleam's errors are on standard error, as Gleam prints them, and tazuna judged nothing."
      units := [.run]
      exit := .violation
      basis := .definitional "Gleam's compiler, which tazuna trusts with Gleam's rules, exited with an error" []
      slots := []
      reporter := .launcher }
  | restricted k => k.info
  | illegal k => k.info
  | checkPassed => {
      means := "The service breaks no structure rule."
      next := "Run `test` once the spec has scenarios."
      contract := "The spec breaks no structure rule; `check` prints one line per service."
      units := [.service]
      exit := .ok
      basis := .theorems [`Tazuna.Ir.Checked.wireTys_wire]
      slots := [req .service] }
  | fault k => k.info
  | test k => k.info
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
  | tryLimit => {
      means := "verify used up the model's `tries` before it bound the trace's names to the spec's ids."
      next := "Raise the model's `tries`, or record a shorter trace."
      contract := "verify made as many tries as the model's `tries` allows on the trace to bind its names to the \
        spec's ids, and no binding read every window, or, where the last line is a request, faulted there."
      units := [.traceFile]
      exit := .undecided
      basis := .theorems [`Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line, req .scope] }
  | target k => k.info
  | exploreCoverage => {
      means := "What explore covered of the service, and the pairs of input kinds it reached and did not."
      next := "Nothing, if no run is meant to take an unreached pair; else give explore the `values` that reach it."
      contract := "What explore covered of the service: the depth it reached and why it stopped, the values its \
        inputs tried, the time uses its tries do not cover, the states first reached at each depth and the steps \
        it ran. Every `explore` entry of a target's `looked` speaks of the runs this coverage gives. Each pair in \
        `pairsReached` has a run written to its `trace` whose last two steps take an input of the first kind, \
        which the service accepts and which changes its state (no renaming of ids and instants relates the states \
        before and after it), and then one of the second, every step taking place, so an implementation sees both \
        orders of two kinds of input. For each pair in `pairsUnreached`, no run of this coverage within the written \
        bounds, on which `assumes` holds, takes an input of the first kind that the service accepts and that changes \
        its state, and right after it one of the second; not never: other inputs or a longer run may take it."
      units := [.service]
      exit := .ok
      basis := .theorems [`Tazuna.Cli.BfsRun.pairReached_trace, `Tazuna.Cli.BfsRun.pairUnreached_sound,
        `Tazuna.Cli.traceFile_inj, `Tazuna.Explore.times_cover, `Tazuna.Explore.clockTimes_cover]
      slots := [req .service, req .scope, req .coverage, req .states, req .transitions, req .pairsReached,
        req .pairsUnreached, req .assumes] }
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
        prints one Budget line per budget it measures, before its `Target` lines."
      units := [.run]
      exit := .ok
      basis := .definitional "the line compares the run's measure with the model's budget" []
      slots := [req .model, req .measure, req .spent, req .budget] }
  | budgetOver => {
      means := "A measure of the run is over the model's budget for it, so the run fails."
      next := "Narrow the scope or change the spec so the run spends less, or raise the budget, and say which you \
        chose."
      contract := "A measure of the run is over the model's budget for it, so the run fails."
      units := [.run]
      exit := .violation
      basis := .definitional "the line compares the run's measure with the model's budget" []
      slots := [req .model, req .measure, req .spent, req .budget] }

/-- A kind's row. A line the engine prints rests on its reading of the spec's IR too; one only the launcher prints
does not. -/
def info (k : Kind) : KindInfo :=
  let i := k.ownInfo
  if i.reporter = .launcher then i else { i with basis := i.basis.reading }

-- Each is short, what one reads before acting, and holds no `|`, which would break the table gen-dsl writes.
#guard all.all fun k =>
  let i := k.info
  0 < i.means.length && i.means.length ≤ 140 && 0 < i.next.length && i.next.length ≤ 160 &&
    !i.means.contains '|' && !i.next.contains '|'

-- Each kind is about at least one thing, each once, and its lines can carry the fields that name each. A unit is the
-- finest its lines always name: a kind whose lines always name a target at an input kind is not about the target alone.
#guard all.all fun k =>
  let i := k.info
  let can f := i.slots.any (·.field == f)
  let always f := i.slots.any fun s => s.field == f && s.presence matches .always
  !i.units.isEmpty && i.units.eraseDups.length == i.units.length &&
    i.units.all fun u => u.keys.all can &&
      LineUnit.all.all fun v => u.keys.length < v.keys.length && u.keys.all v.keys.contains → !v.keys.all always

end Kind

end Tazuna
