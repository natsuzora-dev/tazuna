import Tazuna.Cli.Kind

namespace Tazuna

/-- What a reader of one line needs: what happened, in a sentence or two, and what to do next. The kind's doc comment
is the full contract, which `explain` prints apart. -/
structure Guide where
  means : String
  next : String

def Restricted.guide : Restricted → Guide
  | .unreadSyntax => ⟨"The spec uses Gleam syntax that the converter's parser does not read.",
    "Write that code another way, as older Gleam writes it."⟩
  | .float => ⟨"The spec uses a Float.", "Count in Int, such as cents or milliseconds."⟩
  | .highCodePoint => ⟨"A String literal holds a code point above U+2FFFF.",
    "Keep the literal's code points at or below U+2FFFF."⟩
  | .bitArray => ⟨"The spec uses a bit array, as a value or a pattern.",
    "Hold the data as an Int, a String or a custom type."⟩
  | .panic => ⟨"The spec calls `panic`.", "Name the failure as a rejection of the command."⟩
  | .todo => ⟨"The spec holds `todo` or a function with an empty body.", "Finish the function."⟩
  | .echo => ⟨"The spec uses `echo`.", "Remove the `echo`."⟩
  | .letAssert => ⟨"The spec uses `let assert`.", "Match the value with `case`, and name the failure as a rejection."⟩
  | .assert => ⟨"The spec uses `assert`.", "State the property as an invariant or an `ensures` rule."⟩
  | .listSpread => ⟨"The spec builds a list with a spread, `[x, ..xs]`.", "Write the list as a literal."⟩
  | .listPattern => ⟨"The spec matches a list with a pattern.",
    "Read the list as a bag, `bag.from_list(items)`, with the functions of `tazuna/bag`."⟩
  | .stringPrefixPattern => ⟨"The spec matches a string prefix, `\"a\" <> rest`.",
    "Compare whole strings with `==`, or keep the parts in fields of their own."⟩
  | .external => ⟨"The spec defines an `@external` function.", "Write the function's body in Gleam in `src/`."⟩
  | .foreignFunction => ⟨"The spec calls a function of a module outside its `src/` and tazuna's, such as the standard library's.",
    "Use `tazuna/bag`, `tazuna/table`, `tazuna/string`, `tazuna/date`, `tazuna/duration` or `tazuna/instant`, or write the function in `src/`."⟩
  | .foreignType => ⟨"The spec uses a type of a module outside its `src/` and tazuna's.", "Define the type in `src/`."⟩
  | .recursion => ⟨"A function calls itself, directly or through others.",
    "Compute over a bag or a table with the functions of `tazuna/bag` and `tazuna/table`, such as `bag.sum`, instead."⟩
  | .recursiveType => ⟨"A type or a type alias holds itself, directly or through others.",
    "Keep the nested values in a table keyed by an id."⟩
  | .incomparable => ⟨"The spec compares values of a type that holds functions.",
    "Compare data instead, such as an id the value carries."⟩
  | .keptCapture => ⟨"A function the spec keeps captures a value it cannot keep as data, or is a local function.",
    "Do what the message says, such as define the function at the top level and call it by name."⟩
  | .structureValue => ⟨"A structure value, such as a `Service`, stands where data is needed, or a function the spec keeps computes one.",
    "Give built-ins types that hold only data, and build structure values only in the functions that assemble the spec."⟩
  | .functionChoice => ⟨"A function value depends on the state or the input: a `case` or an `if` picks it, or it is read out of data.",
    "Call each function by name in its own branch, and pick the result instead of the function."⟩
  | .shadowedImport => ⟨"A module defines a value and also imports one of that name unqualified.",
    "Rename the local value, or drop the unqualified import."⟩
  | .mixedReference => ⟨"A module refers to another module's value or type both qualified and unqualified.",
    "Refer to the value or type one way in the module."⟩
  | .multiVariantUpdate => ⟨"A record update is on a type with several variants.", "Build the variant with its constructor."⟩
  | .variantField => ⟨"A field access `.label` reads a label that not every variant has at the same place.",
    "Match the variant with `case`, then read the field."⟩
  | .constructorValue => ⟨"A constructor is called through a pipe or `use`, or used as a function value.",
    "Write the constructor applied to every argument."⟩
  | .annotationNeeded => ⟨"A type the spec must write is missing, or a constant's value leaves its type open.",
    "Annotate the parameter, return type or constant the message names."⟩
  | .rootSpec => ⟨"The root module defines no `spec() -> tazuna.Spec`.",
    "Define `pub fn spec() -> tazuna.Spec` in the root module."⟩

def Ir.Illegal.guide : Ir.Illegal → Guide
  | .wireName => ⟨"Two things a line names by name share one, such as two services or two commands of a service.",
    "Rename one of the two things the message names."⟩
  | .owner => ⟨"A handle carries another owner type than its declarer's, an external's owner type is no type of its own, or two owners declare one handle.",
    "Take the handle from the module that defines it for its owner, give each external a custom type of its own, and give two owners' handles different names."⟩
  | .unknownSource => ⟨"A subscription names a source that no service or external lists with that name and event type.",
    "Fix the source's name or event type, or list the source where its events come from."⟩
  | .bounds => ⟨"A scope's bound repeats a collection, reads it other than by a field, names no machine, or is smaller than a value the spec writes.",
    "Fix the bound the message names: one `bound` per collection, read as `fn(r) { r.field }`, at least as large as what the spec writes."⟩
  | .wireType => ⟨"A type that crosses the wire holds a function or a fresh-id source.",
    "Carry data on the wire instead, such as an id."⟩
  | .stateType => ⟨"The records type or a machine's state type holds a function or a fresh-id source.",
    "Keep only data in the state, such as an id."⟩
  | .minimum => ⟨"A number the spec or the model writes is below its least value.",
    "Set the number at `where` to `least` or more."⟩
  | .scenario => ⟨"A scenario sends a request its service does not declare, shares its name, has a name that is no file name, or has no step.",
    "Fix the scenario the message names."⟩
  | .rejection => ⟨"A command's rejection type is not a custom type, Nil or Never.",
    "Name the reasons in a custom type, or write Never for a command that never rejects."⟩
  | .machineKey => ⟨"A machine's instance key type has no order the solver can encode.",
    "Key the instances by an Int, String, Date, Id or Bool, an enumeration, or a tuple or one-variant record of these."⟩
  | .unknownHandle => ⟨"The spec makes an external request that no external declares with that name and types.",
    "Declare the request on the external, or fix its name or types."⟩
  | .handleName => ⟨"A handle's name is not a string literal.", "Write the name as a string literal."⟩
  | .tableKey => ⟨"A table's key holds a list, bag, table, function or type parameter.",
    "Key the table by plain values, such as an id or a tuple of them."⟩
  | .response => ⟨"Two responses of a service share a name.", "Rename one of the two responses."⟩
  | .ruleName => ⟨"Two rules of one owner share a name.", "Rename one of the two rules the message names."⟩
  | .tagLabel => ⟨"A field of a custom type is labelled `tag`, the key a variant's name takes on the wire.",
    "Rename the field labelled `tag`."⟩
  | .caseName => ⟨"Two names a file path holds differ only by ASCII case, or a name folds to `event`, `then` or `and`.",
    "Rename one of the two names so they differ by more than case."⟩
  | .initialInstances => ⟨"A machine's `instances` gives a key at the initial records, where no instance can exist yet.",
    "Make the initial records give the machine no key; an instance starts when an event is applied."⟩
  | .outsideIdName => ⟨"A name passed to `outside_id` is not a string literal.", "Write the name as a string literal."⟩
  | .freshName => ⟨"A `fresh` call's name is not a string literal, or two `fresh` calls write the same name.",
    "Write each name as a literal once, in a function the other places call."⟩
  | .model => ⟨"The model's scopes, value sets or budgets do not match the spec.",
    "Fix the model as the message says: one scope per service, and each input kind, leaf type and budget listed once."⟩

def FaultKind.guide : FaultKind → Guide
  | .invariant => ⟨"A step of a scenario or a trace broke an invariant, which `rules` names.", decide "invariant"⟩
  | .ensures => ⟨"A command's step broke one of its `ensures` rules, which `rules` names.", decide "rule"⟩
  | .cascadeLimit => ⟨"A step's cascade of effects ran past the service's `cascade` bound.",
    "Stop the effects that keep starting each other, or raise `cascade` if the chain is meant to be that long."⟩
  | .invalidEffect => ⟨"An effect sent a request that its receiver refuses, as `cause` says.", decide "receiver's rule"⟩
where
  decide (what : String) : String :=
    s!"Decide whether the step's behavior or the {what} is wrong, and fix that one. Never weaken the {what} only to silence the line."

def TestKind.guide : TestKind → Guide
  | .passed => ⟨"The scenario's trace equals its snapshot.", "Nothing."⟩
  | .changed => ⟨"The scenario's trace differs from its snapshot at `line`, or the scenario has no snapshot.",
    "Compare `expected` with `actual`. Run `test --update` only when every change is intended; else fix the spec."⟩
  | .written => ⟨"`test --update` wrote the scenario's snapshot.", "Read the snapshot, and keep it only if it shows what you meant."⟩
  | .badStep => ⟨"A scenario step cannot run, as `cause` says.", "Fix step `scenarioStep` of the scenario as `cause` says."⟩

def ProveKind.guide : ProveKind → Guide
  | .proved => ⟨"The target holds in every run on inputs within the written bounds, at any length.", "Nothing."⟩
  | .withinBounds => ⟨"The target holds in every run whose states stay within the written bounds, which `scope` names.",
    "Nothing, if the bounds in `scope` are large enough for the service; else raise them."⟩
  | .violated => ⟨"The initial state breaks the target, an invariant.",
    "Decide whether the initial records or the invariant is wrong, and fix that one."⟩
  | .notViolated => ⟨"The initial state keeps the target, an invariant.", "Nothing."⟩
  | .unproved => ⟨"A step breaks the target from `state`, which holds every invariant, but a run may never reach it.",
    "If a run reaches `state`, fix the behavior; if none does, state why as another invariant. Run `explore` to look for the run."⟩
  | .unasked => ⟨"prove asked nothing about the target, since the initial state breaks an invariant `rules` names.",
    "Fix the initial state's `Prove.violated` line first; then prove asks about the target."⟩
  | .unreachable => ⟨"No run that faults nowhere shows the behavior target's out line.",
    "Nothing, if the branch is meant never to run; else fix the behavior that should show it."⟩
  | .unreachableWithinBounds => ⟨"No run within the written bounds that faults nowhere shows the behavior target's out line.",
    "Nothing, if the branch is meant never to run; else fix the behavior, or raise a bound `scope` names."⟩
  | .notUnreachable => ⟨"prove did not show that no run shows the behavior target's out line.",
    "Nothing; run `explore` to look for a run that shows it."⟩

def addScenario : String :=
  "Add the run in `trace` as a scenario, then decide whether the behavior or the target is wrong and fix that one."

def SearchKind.guide : SearchKind → Guide
  | .reached => ⟨"search found a run that shows the target, and wrote it to `trace`.", "Nothing; `trace` is a test input for an implementation."⟩
  | .unreached => ⟨"No run of at most the scope's steps within the bounds shows the target.",
    "Nothing, if no run is meant to show the target; else fix the behavior, or raise `steps` or the bounds."⟩
  | .violated => ⟨"A run from the initial state breaks the target, and search wrote it to `trace`.", addScenario⟩
  | .notViolated => ⟨"No run of at most the scope's steps within the bounds breaks the target.",
    "Nothing; for longer runs or larger bounds, decide the prove line that left the target open or raise `steps` or the bounds."⟩

def ExploreKind.guide : ExploreKind → Guide
  | .reached => ⟨"explore found a run that shows the target, and wrote it to `trace`.", "Nothing; `trace` is a test input for an implementation."⟩
  | .unreached => ⟨"No run explore covered shows the target.",
    "Nothing, if no run is meant to show the target; else fix the behavior, or give explore the `values` or `depth` that reach it."⟩
  | .violated => ⟨"A run from the initial state breaks the target, and explore wrote it to `trace`.", addScenario⟩
  | .notViolated => ⟨"No run explore covered breaks the target.",
    "Nothing; for runs explore did not cover, decide the prove line that left the target open or run `search`."⟩
  | .pairReached => ⟨"explore wrote a run whose last two steps take the pair's two input kinds, to `trace`.",
    "Nothing; `trace` is a test input for an implementation."⟩
  | .pairUnreached => ⟨"No run explore covered takes the pair's first input kind and right after it the second.",
    "Nothing, if the pair cannot happen; else give explore the `values` that reach it."⟩
  | .inconclusive => ⟨"explore judges nothing of the target: `coverage` lists `uncoveredTimes` or `untried`.",
    "Give the fields `untried` lists values in the scope's `values`; for `uncoveredTimes`, act on `Target.final`."⟩
  | .coverage => ⟨"What explore covered of the service, which its other lines rest on.",
    "Give the input fields `untried` lists values in the scope's `values`, so explore tries them."⟩

def UndecidedKind.guide : UndecidedKind → Guide
  | .unknown => ⟨"The solver answered unknown, as `cause` says: its resource limit ran out, or the question is too hard for it.",
    "Narrow the scope or raise `resource_limit`. Change the spec only where it is wrong, never only to decide the line."⟩
  | .unreadModel => ⟨"Lean rejects the solver's model, as `gap` says, so the question has no verdict.",
    "Report `gap` as a limit of tazuna. Change the spec only where it is wrong, never only to decide the line."⟩
  | .tryLimit => ⟨"verify used up the model's `tries` before it bound the trace's names to the spec's ids.",
    "Raise the model's `tries`, or record a shorter trace."⟩

namespace Kind

def guide : Kind → Guide
  | internal .invalidIr => ⟨"The engine could not load the IR the converter wrote, though the spec breaks no rule: a converter bug.", reportBug⟩
  | internal .convert => ⟨"The converter could not read a module that `gleam build` accepted: a converter bug.", reportBug⟩
  | internal .engine => ⟨"The engine or the launcher crashed, a solver question ran past ten minutes, or the engine reached a state it rules out, as `message` says.", reportBug⟩
  | usage .arguments => ⟨"The command line does not read as a command, or leaves the command nothing to judge.",
    "Fix the command line as `message` says."⟩
  | usage .system => ⟨"The system refused a file, a program or a download the command needs.",
    "Fix what `message` names, such as a missing directory or a failed download, and run the command again."⟩
  | buildFailed => ⟨"`gleam build` rejected the spec's package, and Gleam's errors are on standard error.",
    "Fix the errors Gleam printed, then run `check` again."⟩
  | restricted k => k.guide
  | illegal k => k.guide
  | checkPassed => ⟨"The service breaks no structure rule.", "Run `test` once the spec has scenarios."⟩
  | fault k => k.guide
  | test k => k.guide
  | verifyPassed => ⟨"Every out line of the trace equals the spec's.", "Nothing."⟩
  | verifyDiffers => ⟨"The implementation's trace differs from the spec at `line`, as `cause` says.",
    "Decide whether the implementation or the spec is wrong, and fix that one."⟩
  | traceInvalid => ⟨"Line `line` of the trace cannot be read, as `cause` says.",
    "Fix the recorder so it writes the trace format; for `otherFormat`, record in format `reads`, or run a tazuna \
      that reads `format`."⟩
  | prove k => k.guide
  | search k => k.guide
  | explore k => k.guide
  | undecided k => k.guide
  | explainKind => ⟨"What one kind of line means, and what to do on one.", "Nothing."⟩
  | engineVersion => ⟨"The engine's version, which is the Gleam package's.", "Nothing."⟩
  | budgetWithin => ⟨"A measure of the run is within the model's budget for it.", "Nothing."⟩
  | budgetOver => ⟨"A measure of the run is over the model's budget for it, so the run fails.",
    "Narrow the scope or change the spec so the run spends less, or raise the budget, and say which you chose."⟩
  | targetFinal => ⟨"A target's verdict as the run leaves it, the kind in `verdict`.",
    "Act on the verdict as `explain` says for its kind."⟩
where
  reportBug : String := "Report a bug in tazuna with the spec that shows it."

-- Each is short, what one reads before acting, and holds no `|`, which would break the table gen-dsl writes.
#guard all.all fun k =>
  let g := k.guide
  0 < g.means.length && g.means.length ≤ 140 && 0 < g.next.length && g.next.length ≤ 160 &&
    !g.means.contains '|' && !g.next.contains '|'

end Kind

end Tazuna
