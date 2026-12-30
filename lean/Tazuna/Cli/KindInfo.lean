import Tazuna.Cli.Schema
import Tazuna.Explore.Walk
import Tazuna.Semantics.Rules
import Tazuna.Trace.Verify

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
  exit : Exit
  basis : Basis
  slots : List Slot
  reporter : Reporter := .engine

open Slot

def reportBug : String := "Report a bug in tazuna with the spec that shows it."

def usageArgumentsInfo : KindInfo := {
  means := "The command line does not read as a command, or leaves the command nothing to judge."
  next := "Fix the command line as `message` says."
  contract := "The command line names no command, or its words do not read as the command's: a wrong \
    number of arguments, a flag the command does not take, a flag given twice or with no value, no \
    `--model` where the command needs one, or an unknown kind, all found before anything is built, so the line judges no spec; or a root module that is \
    not there or has no `spec() -> tazuna.Spec`, or a `--model` naming no model. Or they leave the command \
    nothing to judge, which would read as a pass: `verify` on a traces directory that is not there or holds no \
    `.jsonl` file, an `--only` prefix that keeps no target, or any command that reads a spec on one that lists no service."
  exit := .cannotRun
  basis := .notAVerdict
  slots := [req .message]
  reporter := .both }

def systemErrorInfo : KindInfo := {
  means := "The system refused a file, a program or a download the command needs."
  next := "Fix what `message` names, such as a missing directory or a failed download, and run the command again."
  contract := "The system refused what the command needs: a file or directory to read or write, a program to \
    run (gleam, the engine, z3), or the engine and z3 the launcher fetches on first run from the release of its \
    version (none for the platform, a failed download, or a SHA-256 other than the one the package pins). Or \
    the engine, `TAZUNA_ENGINE`'s included, is not of the package's version. Or one solver question ran past \
    ten minutes, which depends on the machine and `--jobs`: run fewer questions at once with `--jobs`, or shrink the model's bounds."
  exit := .cannotRun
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
      "Hold the value as an Int, a String or a custom type.", docOf% Restricted.bitArray)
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
    | .recursiveType => ("A type holds itself, directly or through others.",
      "Keep the nested values in a table keyed by an id.", docOf% Restricted.recursiveType)
    | .incomparable => ("The spec compares values of a type that holds functions.",
      "Compare values that hold no function instead, such as an id the value carries.", docOf% Restricted.incomparable)
    | .keptCapture => ("A function the spec keeps captures a value it cannot hold, or is a local function.",
      "Do what the message says, such as define the function at the top level and call it by name.",
      docOf% Restricted.keptCapture)
    | .keepingBuiltinValue => ("A built-in that keeps a function it is given is named without being called.",
      "Call the built-in where it is named, with the function it keeps written at the call.",
      docOf% Restricted.keepingBuiltinValue)
    | .structureValue => ("A structure value, such as a `Service`, is where a built-in takes none, or a function the spec \
        keeps, other than a `query`'s, computes one.",
      "Give built-ins types that hold no structure value, and build structure values only in the functions that assemble the \
        spec.", docOf% Restricted.structureValue)
    | .functionChoice => ("Outside a `query`, a function value depends on the state or the input: a `case` or an `if` picks \
        it, or it is read out of a value.",
      "Call each function by name in its own branch, and pick the result instead of the function.",
      docOf% Restricted.functionChoice)
    | .unqualifiedImport => ("An import names a type or a value unqualified.",
      "Drop the braces from the import and write each name qualified, as `option.Option(Int)` and `option.Some`.",
      docOf% Restricted.unqualifiedImport)
    | .multiVariantUpdate => ("A record update is on a type with several variants.",
      "Match the record with `case`, bind its fields in the pattern, and build the new value with the constructor.", docOf% Restricted.multiVariantUpdate)
    | .variantField => ("A field access `.label` reads a label that not every variant has at the same place.",
      "Match the value with `case` and bind the field in the pattern.", docOf% Restricted.variantField)
    | .annotationNeeded => ("A type the spec must write is missing.",
      "Annotate the parameter, return type or constant the message names.", docOf% Restricted.annotationNeeded)
    | .typeAlias => ("The spec declares a type alias.",
      "Write the aliased type where the alias is used, or declare a custom type with one variant.",
      docOf% Restricted.typeAlias)
  let launcher := "the launcher reads the Gleam source against its table of what the spec subset leaves out"
  { means, next, contract
    exit := .failure
    basis := .definitional (if k.byEngine then
        "elaboration refuses the program where it gives the spec no meaning, and check refuses a model \
          whose handler definitions or service-type checks fail (`Tazuna.Cli.checkService`)"
      else launcher) []
    slots := [req .file, req .line, req .col, req .message]
    reporter := k.reporter }

/-- An Illegal kind's line: its means, next and the rule's own doc comment as its contract, by the rule. -/
def Ir.Illegal.info (k : Ir.Illegal) : KindInfo :=
  let (means, next, contract) : String × String × String := match k with
    | .duplicateName => ("Two things a line or a file names share one name within `nameScope`, such as a command and a \
        machine of one service.", "Rename the one at the line's place, or the other one of that name.",
      docOf% Ir.Illegal.duplicateName)
    | .caseName => ("Two variants of one custom type differ only by ASCII case.",
      "Rename one of `name` and `other` so they differ by more than case.", docOf% Ir.Illegal.caseName)
    | .nameCharacters => ("A name the spec gives holds a character an id cannot: it is not a lower-case letter \
        followed by lower-case letters, digits and `_`.",
      "Write `name` in snake case, such as `no_empty_title`.", docOf% Ir.Illegal.nameCharacters)
    | .nameNotLiteral => ("A name the spec must write as a string literal is computed.",
      "Write the name as a string literal at the call.", docOf% Ir.Illegal.nameNotLiteral)
    | .notFunctionBody => ("A handle, a machine, a reaction or a deadline is made somewhere other than as the whole body of a function without parameters.",
      "Define a function without parameters whose whole body is the call, and call that function where it is used.",
      docOf% Ir.Illegal.notFunctionBody)
    | .duplicateDeclaration => ("Two services or externals list one handle.",
      "List the handle in the one that owns it, and define another handle for the other.", docOf% Ir.Illegal.duplicateDeclaration)
    | .unknownTopic => ("A subscription names a topic no service or external lists.",
      "List the topic where its events come from, or subscribe to the one that is listed.",
      docOf% Ir.Illegal.unknownTopic)
    | .unknownHandle => ("No external lists the external command or query a request names, or a service requests of itself one it does not list.",
      "List an external command or query on its external; list what the service requests of itself in its declarations.", docOf% Ir.Illegal.unknownHandle)
    | .notPlain => ("A type a line or the state writes down holds a function or a `Fresh`.",
      "Keep only plain values in the type, such as an id.", docOf% Ir.Illegal.notPlain)
    | .tableKey => ("A table's key holds a list, bag, table, function or type parameter.",
      "Key the table by values that hold none of these, such as an id or a tuple of ids.", docOf% Ir.Illegal.tableKey)
    | .machineKey => ("A machine's instance key type has no order the solver can encode.",
      "Key the instances by an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant record of \
        these.", docOf% Ir.Illegal.machineKey)
    | .rejectionType => ("A command's or external command's rejection type is neither a custom type nor Never.",
      "Name the reasons in a custom type, or write Never for a command that never rejects.",
      docOf% Ir.Illegal.rejectionType)
    | .initialInstances => ("A machine's `instances` gives a key at the initial data, where no instance can exist \
        yet.", "Make the initial data give the machine no key; an instance starts when an event is applied.",
      docOf% Ir.Illegal.initialInstances)
    | .initialInvariant => ("The initial state breaks an invariant of the service, which `rules` names.",
      "Decide whether the initial data or the invariant is wrong, and fix that one.",
      docOf% Ir.Illegal.initialInvariant)
    | .pastBounds => ("A value the spec writes, the one `role`, `name`, `field` and `position` name, holds more than \
        `maxItems` items, the bound on it.",
      "Write fewer items, or raise the bound in `model`: the `bound` of `field` if it has one, else `max_items`, \
        which also bounds collections in a field's items.", docOf% Ir.Illegal.pastBounds)
    | .minimum => ("A number the spec or the model writes that counts something is below 0.",
      "Set `number` at the line's place to 0 or more.", docOf% Ir.Illegal.minimum)
    | .scopePerService => ("A model gives a service no scope or several, or a scope to a service the spec does not \
        have or of another data type.", "Give each service of the spec exactly one scope in the model's scopes.",
      docOf% Ir.Illegal.scopePerService)
    | .notInService => ("An `instances_bound` names a machine the scope's service does not have.",
      "Name a machine of the scope's service.", docOf% Ir.Illegal.notInService)
    | .duplicateBound => ("A scope holds two bounds of one collection.",
      "Keep one of the two.", docOf% Ir.Illegal.duplicateBound)
    | .boundField => ("A bound's function does not read one table, bag or list field of the data as `fn(d) { d.field }`.",
      "Write the function as `fn(d) { d.field }` for a table, bag or list field of the data.",
      docOf% Ir.Illegal.boundField)
  { means, next, contract
    exit := .failure
    basis := if k = .notPlain then .theorems [`Tazuna.Ir.Checked.wireTys_isPlain]
      else .definitional "the rule's definition in `Tazuna.Ir.Illegal` is its meaning" []
    slots := match k with
      | .duplicateName => [req .file, req .line, req .col, req .nameScope, req .name]
      | .caseName => [req .file, req .line, req .col, req .name, req .other]
      | .nameCharacters => [req .file, req .line, req .col, req .name]
      | .nameNotLiteral => [req .file, req .line, req .col, req .namedBy]
      | .notFunctionBody => [req .file, req .line, req .col, req .call]
      | .duplicateDeclaration => [req .file, req .line, req .col, req .call, req .name, req .declaredBy]
      | .unknownTopic => [req .file, req .line, req .col, req .service, req .name]
      | .unknownHandle => [req .file, req .line, req .col, req .call, req .name]
      | .notPlain | .tableKey => [req .file, req .line, req .col, req .role, req .name]
      | .machineKey | .initialInstances => [req .file, req .line, req .col, req .service, req .machine]
      | .rejectionType => [req .file, req .line, req .col, req .call, req .name]
      | .initialInvariant => [req .file, req .line, req .col, req .service, req .rules]
      | .pastBounds => [req .file, req .line, req .col, req .model, req .service,
        narrowed .role [Ir.TypeRole.data.ctorName, Ir.TypeRole.state.ctorName, Ir.TypeRole.caller.ctorName], req .name,
        opt .field "when `role` is data and the data is of a custom type",
        onTag .position [.role] [Ir.TypeRole.caller.ctorName], req .maxItems]
      | .minimum => [req .file, req .line, req .col, opt .model "when the model writes the number", req .number, req .value]
      | .scopePerService => [req .file, req .line, req .col, req .model, req .service, narrowed .cause ScopeCause.ctorNames]
      | .notInService => [req .file, req .line, req .col, req .model, req .service, req .machine]
      | .duplicateBound | .boundField => [req .file, req .line, req .col, req .model, req .service] }

/-- What a fault line claims: the step ends in its fault, one of these. -/
def faultContract : String :=
  "The step ends in the fault `cause` names. invariant: " ++ docOf% Ir.Fault.invariant ++ " ensures: " ++
    docOf% Ir.Fault.ensures ++ " cascadeLimit: " ++ docOf% Ir.Fault.cascadeLimit ++ " invalidOwnRequest: " ++
    docOf% Ir.Fault.invalidOwnRequest

/-- The turns explore took, on a line of a target it looked for and did not find. -/
def lookedIn : Slot := opt .turns "where explore looked"

def TargetKind.info : TargetKind → KindInfo
  | .holds => {
      means := "The property holds in every run on inputs within the model's bounds, at any length, as `assumes` limits."
      next := "Nothing, if `assumes` lists what you expect; for `stepsWithinBounds`, raise the bounds in `scope` if \
        they are too small."
      contract := "prove showed that no run from the initial state on valid inputs within the scope's written bounds, \
        on which `assumes` holds, breaks the property, at any length: no step of any input kind from a state of the \
        right shape whose invariants hold breaks it, and check keeps the initial state within the bounds and every \
        invariant. For a deadline: every step gives each trigger it does not meet a due time in time, keeps \
        each waiting due time no later until its event comes, and as a clock line passes no waiting due time. Where \
        `assumes` lists `stepsWithinBounds`, prove did not show that no step goes past the bounds, for the reason \
        `cause` gives, and the claim speaks only of runs whose every step stays within them."
      exit := .ok
      basis := .theorems [`Tazuna.Cli.Answered.proves_fault, `Tazuna.Cli.Answered.proves_deadline,
        `Tazuna.Cli.Answered.within_fault, `Tazuna.Cli.Answered.within_deadline, `Tazuna.Smt.inputKinds_covered,
        `Tazuna.Cli.ProveVerdict.settled_proof, `Tazuna.Cli.Explored.settled_proof]
      slots := [req .service, req .target, req .id, req .scope, req .assumes] }
  | .violated => {
      means := "A run from the initial state breaks the property, and explore wrote it to `trace`."
      next := "Read the run in `trace`, then decide whether the behavior or the property is wrong and fix that one."
      contract := "A run from the initial state on valid inputs whose steps before the last take place (none ends \
        in fault or notEnabled) and whose last step faults by a fault the property covers, which `outcome` gives; or, for a \
        deadline, a run whose clock lines pass no waiting timer and whose steps violate it. Its trace is written at \
        `trace`: read with the names its lines show, each line before the last takes place, and for a fault the last \
        faults by that fault. Where the last line is a request, verify on the trace gives a fault there unless it \
        runs out of tries. Whatever chose the run, it was run again from the start before this line was printed."
      exit := .failure
      basis := .theorems [`Tazuna.Cli.break_trace, `Tazuna.Cli.late_trace,
        `Tazuna.Cli.Target.file_inj, `Tazuna.Trace.replayAt_of_faultReads, `Tazuna.Cli.ProveVerdict.settled_ne_run, `Tazuna.Cli.Explored.settled_run]
      slots := [req .service, req .target, req .id, req .trace, req .steps,
        onTag .outcome [.target, .tag] (Ir.FaultTarget.Tag.all.map (·.name))] }
  | .undecided => {
      means := "Neither a proof nor a run settles the target."
      next := "Run `explore` if `turns` is absent. If `open` shows a number the code never writes, add it to `values` \
        and rerun. Else state an invariant or shrink the bounds."
      contract := "Neither a proof that no run breaks the property or reaches the output kind, nor a run that does. \
        For a property, prove's entries in `open` are one per input kind whose steps it did not show keep the \
        property, in the input kinds' order, and prove showed that the steps of every other input kind keep it, of \
        some kinds only the steps that stay within the scope's bounds. \
        `notInductive` gives a state where every invariant holds and an input whose step breaks the property; a run \
        may never reach the state, so it is no counterexample. `noAnswerAtStep` and `noAnswer` name a question the \
        solver did not answer within its resource limit, which is the same for every question and every machine, and `unread` a solver model Lean did not take. `turns` \
        says what it says on `Target.notFound`. Change the spec only where it is wrong, never only to \
        settle the line."
      exit := .undecided
      basis := .theorems [`Tazuna.Smt.cti_sound, `Tazuna.Ir.step_settled, `Tazuna.Smt.deadline_cti,
        `Tazuna.Cli.Answered.faultProof_proved, `Tazuna.Cli.Answered.faultProof_within,
        `Tazuna.Cli.Answered.deadlineProof_proved, `Tazuna.Cli.Answered.deadlineProof_within,
        `Tazuna.Cli.ProveVerdict.settled_neither, `Tazuna.Cli.Explored.settled_neither]
      slots := [req .service, req .target, req .id, req .scope, req .«open», lookedIn] }
  | .unreachable => {
      means := "No run that faults nowhere shows the output kind, within the model's bounds, at any length."
      next := "Nothing, if the branch is meant never to run; else fix the behavior that should show it."
      contract := "prove showed that no step of any input kind from a state of the right shape whose invariants hold \
        shows the output kind unless it faults: no run on valid inputs within the scope's written bounds that faults \
        nowhere ever shows it, at any length. A fact about the spec, not a failure: a defensive branch may be \
        meant never to run. Where `assumes` lists `stepsWithinBounds`, the claim speaks only of runs whose every \
        step stays within the bounds, so raising a bound can make the output kind reachable."
      exit := .ok
      basis := .theorems [`Tazuna.Cli.Answered.dead_sound, `Tazuna.Cli.Answered.dead_within,
        `Tazuna.Cli.ProveVerdict.settled_proof, `Tazuna.Cli.Explored.settled_proof]
      slots := [req .service, req .target, req .id, req .scope, req .assumes] }
  | .reached => {
      means := "explore found a run that shows the output kind, and wrote it to `trace`."
      next := "Nothing; `trace` is a test input for an implementation."
      contract := "A run from the initial state whose last step shows the output kind, its steps before the last \
        taking place: its trace is written at `trace`."
      exit := .ok
      basis := .theorems [`Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover, `Tazuna.Cli.Target.file_inj, `Tazuna.Cli.ProveVerdict.settled_ne_run, `Tazuna.Cli.Explored.settled_run]
      slots := [req .service, req .target, req .id, req .trace, req .steps] }
  | .notFound => {
      means := "No run that shows the output kind was found, and prove did not show that there is none."
      next := "Run `explore`, if `turns` is absent. Else nothing, if no run is meant to show it; or fix the behavior, or give explore more `values`."
      contract := "prove did not show the output kind unreachable, and every question about it has an answer. \
        `turns` says how many turns explore took without meeting a run that shows it, and claims nothing of the runs \
        it did not try, short ones included; without `turns`, prove alone ran. Not unreachable: other inputs, a \
        longer run or larger bounds may show it."
      exit := .ok
      basis := .theorems [`Tazuna.Cli.ProveVerdict.settled_neither, `Tazuna.Cli.Explored.settled_neither]
      slots := [req .service, req .target, req .id, req .scope, lookedIn] }

def readingSpec : List Name := [`Tazuna.Ir.Surface.readProgram_print, `Tazuna.Ir.Surface.readProgram_unique]

/-- The basis of a line that rests on reading the spec: its own, and the reading theorems. -/
def Basis.reading : Basis → Basis
  | .theorems ns => .theorems (ns ++ readingSpec)
  | .definitional why ns => .definitional why (ns ++ readingSpec)
  | .notAVerdict => .notAVerdict

namespace Kind

def ownInfo : Kind → KindInfo
  | internalError => {
      means := "tazuna has a bug: the engine, the converter or the launcher failed, as `message` says."
      next := reportBug
      contract := "tazuna has a bug. The converter could not read a module `gleam build` accepted, or wrote IR the \
        engine could not load though the spec breaks no rule; the engine reached a state its proofs or its \
        run-time checks rule out, such as a solver that printed no answer, or a function body whose reductions nest \
        deeper than the engine follows to give its sites their digests; or the engine or the launcher crashed, or \
        the engine stopped with no line, in the middle of a line or with an exit code no kind gives. `message` says \
        which, starting with the spec place where there is one."
      exit := .internal
      basis := .notAVerdict
      slots := [req .message]
      reporter := .both }
  | usageArguments => usageArgumentsInfo
  | systemError => systemErrorInfo
  | buildFailed => {
      means := "`gleam build` rejected the spec's package, and Gleam's errors are on standard error."
      next := "Fix the errors Gleam printed, then run `check` again."
      contract := "`gleam build` rejected the spec's package, which the launcher builds before it reads the spec: \
        Gleam's errors are on standard error, as Gleam prints them, and tazuna judged nothing."
      exit := .failure
      basis := .definitional "Gleam's compiler, which tazuna trusts with Gleam's rules, exited with an error" []
      slots := []
      reporter := .launcher }
  | restricted k => k.info
  | illegal k => k.info
  | checkPassed => {
      means := "The service breaks no structure rule."
      next := "Run `verify` on your examples, then `prove`."
      contract := "The spec breaks no structure rule; `check` prints one line per service."
      exit := .ok
      basis := .theorems [`Tazuna.Ir.Checked.wireTys_isPlain]
      slots := [req .service] }
  | verify .passed => {
      means := "Every out line of the trace equals the spec's."
      next := "Nothing."
      contract := "Every window of the trace equals the spec's out lines."
      exit := .ok
      basis := .theorems [`Tazuna.Trace.Line.ofWire_unique, `Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .assumes] }
  | verify .differs => {
      means := "The implementation's trace differs from the spec at `line`, as `cause` says."
      next := "Decide whether the implementation or the spec is wrong, and fix that one."
      contract := "The trace is wrong in a way only the spec's state shows: a window differs from the spec's out \
        lines, or an in line is one the state does not enable, which the spec refuses."
      exit := .failure
      basis := .theorems [`Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line, narrowed .cause differsTags, onTag .expected [.cause] [windowTag],
        onTag .actual [.cause] [windowTag], req .assumes] }
  | verify .fault => {
      means := "A line of the trace faulted, as `cause` says."
      next := "Decide whether the implementation, the step's behavior in the spec or the property `cause` names is \
        wrong, and fix that one."
      contract := faultContract ++ " Under a binding of the trace's names, the lines before it read as the spec's."
      exit := .failure
      basis := .definitional "Lean runs the step (`Step.step`), and the fault is the one it ends with, naming every \
        rule the step broke, under a binding of the trace's names the lines before the step read"
        [`Tazuna.Trace.replayAt_fault]
      slots := [req .trace, req .line] ++ faultSlots }
  | verify .malformed =>
    let lineKey := ([.missingKey, .keyType, .unknownTag, .extraKey] : List Trace.MalformedLine.Tag).map (·.name)
    { means := "Line `line` of the trace cannot be read, as `cause` says."
      next := "Fix the recorder so it writes the trace format; for `otherFormat`, record in format `reads`, or run a \
        tazuna that reads `format`."
      contract := "A trace line is wrong in a way the trace alone shows: it is no JSON, has other keys than its kind, \
        names what the service does not list, or holds a value not of its type or an id no out line before it showed. \
        A trace with no line after its header is one too, as it gives verify nothing to compare."
      exit := .failure
      basis := .theorems [`Tazuna.Trace.Line.ofWire_unique, `Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line, narrowed .cause malformedTags,
        ⟨.what, .when [([.cause], [Trace.Malformed.Tag.unlisted.name])],
          some ([Trace.LineHandle.machine, .request, .topic].map (·.ctorName))⟩,
        onTag .part [.cause] [Trace.Malformed.Tag.notType.name],
        onTag .handle [.cause] [Trace.Malformed.Tag.unlisted.name, Trace.Malformed.Tag.notType.name],
        onTag .string [.cause] [Trace.Malformed.Tag.wideString.name], onTag .idName [.cause] [Trace.Malformed.Tag.unshownId.name],
        onTag .service [.cause] [Cli.MalformedFile.Tag.unknownService.name],
        onTag .format [.cause] [Cli.MalformedFile.Tag.otherFormat.name],
        onTag .reads [.cause] [Cli.MalformedFile.Tag.otherFormat.name],
        onTag .message [.cause] [Cli.MalformedFile.Tag.notJson.name], onTag .key [.cause] lineKey,
        onTag .jsonType [.cause] [Trace.MalformedLine.Tag.keyType.name],
        onTag .held [.cause] [Trace.MalformedLine.Tag.unknownTag.name]] }
  | verify .undecided => {
      means := s!"verify used up its {Trace.tryLimit} tries before it bound the trace's names to the spec's ids."
      next := "Record a shorter trace, or fewer ids that a line can hold in any order."
      contract := s!"verify made {Trace.tryLimit} tries on the trace to bind its names to the spec's ids, a try deciding one id \
        where a line needs it, and no binding read every window, or, where the last line is a request, faulted there."
      exit := .undecided
      basis := .theorems [`Tazuna.Trace.replayAt_iff]
      slots := [req .trace, req .line] }
  | target k => k.info
  | exploreTried => {
      means := "The values that explore's inputs in the service take theirs from, and how many turns it took."
      next := "Nothing; where explore missed a run that needs another value, list the value in the scope's `values`."
      contract := s!"What explore did in the service, counted and not proved: the turns its runs took. `values` lists what \
        its inputs take their values from, whether or not a run came to one. It stopped once every target it looked for was found, or after {Explore.quietTurns} turns that found none. It tries \
        a choice of runs and not all of any length, so it can miss a run, a short one too. The same spec, model, \
        `--only`, engine and files in `examples/generated/` give the same runs: explore looks for no target that a file \
        there still shows."
      exit := .ok
      basis := .definitional "explore counts what it did" []
      slots := [req .service, req .scope, req .values, req .turns] }
  | generateWritten => {
      means := "Long runs of the service are written to `directory`, a file each."
      next := "Run them on your implementation and `verify` the traces it records. Another `--seed` gives other runs."
      contract := s!"Each file of `directory` holds a run of the spec in the trace format: inputs with the out lines \
        the spec answers them with. This is proved: each file is the text of a trace that `verify`'s comparison with \
        the spec passes, unless the comparison uses up its {Trace.tryLimit} tries. The rest is counted and not proved. \
        `taken`, `runs` and `inputs` count what the files hold, `kindsNotTaken` lists the input kinds none holds, and \
        every state of a run is within the bounds, but for its waiting requests, which only prove counts. `left` lists what an input tried would have given and no run took. \
        A combination in neither `taken` nor `left` never came up among the inputs tried, which is no claim that it \
        cannot. The line answers no question about the spec."
      exit := .ok
      basis := .theorems [`Tazuna.Cli.writtenRuns_pass]
      slots := [req .service, req .scope, req .values, req .seed, req .runs, req .inputs, req .directory, req .taken, req .left,
        req .kindsNotTaken] }
  | explainKind => {
      means := "What one kind of line means, and what to do on one."
      next := "Nothing."
      contract := "One kind's meaning, from `explain <kind>`, or every kind's, from `explain` alone."
      exit := .ok
      basis := .notAVerdict
      slots := [req .explained, req .unit, req .means, req .next, req .contract, req .exit, req .basis, req .fields] }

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

-- A kind's lines can carry the fields that name its unit, and no finer unit's fields are all always on them: a kind
-- whose lines always name a target is not about its service alone.
#guard all.all fun k =>
  let i := k.info
  let can f := i.slots.any (·.field == f)
  let always f := i.slots.any fun s => s.field == f && s.presence matches .always
  k.unit.keys.all can &&
    LineUnit.all.all fun v => k.unit.keys.length < v.keys.length && k.unit.keys.all v.keys.contains → !v.keys.all always

end Kind

end Tazuna
