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
  fields : List LineField

open LineField

/-- The fields of a prove line or a search line before its own. -/
def questionFields : List LineField := [service, target, step]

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
  at_ : List LineField := [service, scenario, step, trace, line]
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
  | .violated => ⟨docOf% ProveKind.violated, initEvaluated, questionFields ++ [fromField, state, LineField.violated, assumes]⟩
  | .notViolated => ⟨docOf% ProveKind.notViolated, initEvaluated, questionFields ++ [assumes]⟩
  | .unproved => ⟨docOf% ProveKind.unproved,
    .theorems [`Tazuna.Smt.cti_sound, `Tazuna.Ir.step_settled, `Tazuna.Smt.resp_cti, `Tazuna.Smt.commute_cti,
      `Tazuna.Ir.commute_violates],
    questionFields ++ [fromField, state, input, after, outcome, out, first, second,
      firstThenSecond, secondThenFirst, trigger, LineField.violated, assumes, widened]⟩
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
  | .unencodable => ⟨docOf% UndecidedKind.unencodable, .notAVerdict, questionFields ++ [LineField.gap]⟩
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
    [LineField.name, LineField.means, LineField.exit, LineField.basis, LineField.backedBy, LineField.reason, LineField.fields]⟩
  | engineVersion => ⟨docOf% Kind.engineVersion, .notAVerdict, [LineField.version]⟩
  | budgetWithin => ⟨docOf% Kind.budgetWithin, .definitional "the line compares the run's measure with the model's budget",
    [LineField.model, LineField.measure, LineField.spent, LineField.atMost]⟩
  | budgetOver => ⟨docOf% Kind.budgetOver, .definitional "the line compares the run's measure with the model's budget",
    [LineField.model, LineField.measure, LineField.spent, LineField.atMost]⟩
  | runUnfinished => ⟨docOf% Kind.runUnfinished, .notAVerdict, [LineField.cause, LineField.targets]⟩
  | targetFinal => ⟨docOf% Kind.targetFinal, .theorems [`Tazuna.Smt.faultVerdict_proved, `Tazuna.Smt.faultVerdict_within,
      `Tazuna.Smt.commuteVerdict_within, `Tazuna.Smt.responseVerdict_proved, `Tazuna.Smt.responseVerdict_within],
      [LineField.service, LineField.target, LineField.verdict]⟩

/-- Every theorem `explain` names: lean/Tazuna/Axioms.lean fails the build unless each is one of its roots. -/
def backing : List Name := all.flatMap (·.explanation.backedBy.names)

/-- The kinds with nothing behind them: an empty list of theorems or reason, or a violation that claims to judge
nothing. lean/Tazuna/Axioms.lean fails the build unless there is none. -/
def bare : List String := all.filterMap fun k =>
  match k.explanation.backedBy, k.exit with
  | .theorems [], _ | .definitional "", _ | .notAVerdict, .violation => some k.name
  | _, _ => none

def explainFields (k : Kind) : List (LineField × Json) :=
  let e := k.explanation
  let (basis, reason) : String × Option String := match e.backedBy with
    | .theorems _ => ("theorems", none)
    | .definitional why => ("definitional", some why)
    | .notAVerdict => ("notAVerdict", none)
  [(.name, Json.str k.name), (.means, Json.str e.means), (.exit, Json.num k.exit.code.toNat),
    (.basis, Json.str basis), (.backedBy, Json.arr (e.backedBy.names.map (Json.str ·.toString)).toArray)] ++
    (reason.map fun r => (.reason, Json.str r)).toList ++
    [(.fields, Json.mkObj (e.fields.map fun f => (f.key, Json.str f.holds)))]

end Kind

namespace Cli

def explain : Option String → CliM Unit
  | none => Kind.all.forM fun k => printLine .explainKind k.explainFields
  | some name => match Kind.all.find? (·.name == name) with
    | some k => printLine .explainKind k.explainFields
    | none => printLine (.usage .arguments)
      [(.message, Json.str s!"no kind is named {name}; explain with no kind prints every kind")]

end Cli

end Tazuna
