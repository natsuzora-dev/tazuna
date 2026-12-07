import Tazuna.Cli.Guide
import Tazuna.Cli.Schema
import Tazuna.Semantics.Rules

namespace Tazuna

open Lean (Json Name)

open Lean Elab Term in
/-- The doc comment of the constructor, on one line; a constructor without one fails the build. -/
elab "docOf% " n:ident : term => do
  let name ← realizeGlobalConstNoOverloadWithInfo n
  let some doc ← findDocString? (← getEnv) name | throwError "{name} has no doc comment for explain to print"
  return mkStrLit (" ".intercalate ((doc.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)))

def Basis.names : Basis → List Name
  | .theorems ns | .definitional _ ns => ns
  | .notAVerdict => []

/-- The theorems that the engine reads the spec's IR as the converter printed it, and no other way. -/
def readingSpec : List Name := [`Tazuna.Ir.Surface.readProgram_print, `Tazuna.Ir.Surface.readProgram_unique]

/-- The basis of a line that rests on reading the spec: its own, and the reading theorems. -/
def Basis.reading : Basis → Basis
  | .theorems ns => .theorems (ns ++ readingSpec)
  | .definitional why ns => .definitional why (ns ++ readingSpec)
  | .notAVerdict => .notAVerdict

def Backing.names : Backing → List Name
  | .basis b => b.names
  | .ofVerdict byVerdict => Verdict.all.flatMap fun v => Cli.Target.Tag.all.flatMap fun t =>
    ((byVerdict t v).map (·.names)).toList.flatten

/-- A kind's contract, what backs its lines, and the fields they carry. Only `Target.final`'s backing is per verdict, so
every other kind's explanation is an `Explanation Basis`. -/
structure Explanation (β : Type) where
  contract : String
  backedBy : β
  slots : List Slot

def Explanation.lift (e : Explanation Basis) : Explanation Backing := { e with backedBy := .basis e.backedBy }

open Slot

def position : List Slot := [opt .line "where the error has a position", opt .col "where the error has a position"]

def widenedSlot : Slot := onTag .widened [.target, .tag] [Cli.Target.Tag.commute.name]

def stepSlot : Slot := onTag .step [.target, .tag] (Cli.targetTags.filter (· != Cli.Target.Tag.commute.name))

def targetQuestions : List String :=
  (Cli.LineQuestion.ctorNames.filter (· != "bounds")) ++ Cli.SearchQuestion.ctorNames

def steppedQuestions : List String := ["bounds", "target", "responseBounds"]

def undecidedSlots : List Slot :=
  [req .service, req .stage, req .question, onTag .target [.question] targetQuestions,
    onTag .only [.question] targetQuestions, onTag .steps [.stage] [Cli.Stage.search.ctorName], widenedSlot]

def InternalKind.explanation : InternalKind → Explanation Basis
  | .invalidIr => ⟨docOf% InternalKind.invalidIr, .notAVerdict,
    [opt .file "where the error is in a module's file"] ++ position ++ [req .message]⟩
  | .convert => ⟨docOf% InternalKind.convert, .notAVerdict,
    [opt .file "where the error is in a module's file, not a crash"] ++ position ++ [req .message]⟩
  | .engine => ⟨docOf% InternalKind.engine, .notAVerdict, [req .message]⟩

def UsageKind.explanation : UsageKind → Explanation Basis
  | .arguments => ⟨docOf% UsageKind.arguments, .notAVerdict, [req .message]⟩
  | .system => ⟨docOf% UsageKind.system, .notAVerdict, [req .message]⟩

def Restricted.contract : Restricted → String
  | .unreadSyntax => docOf% Restricted.unreadSyntax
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
  | .functionChoice => docOf% Restricted.functionChoice
  | .shadowedImport => docOf% Restricted.shadowedImport
  | .mixedReference => docOf% Restricted.mixedReference
  | .multiVariantUpdate => docOf% Restricted.multiVariantUpdate
  | .variantField => docOf% Restricted.variantField
  | .constructorValue => docOf% Restricted.constructorValue
  | .annotationNeeded => docOf% Restricted.annotationNeeded
  | .rootSpec => docOf% Restricted.rootSpec

def Ir.Illegal.contract : Ir.Illegal → String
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
  | .freshName => docOf% Ir.Illegal.freshName
  | .model => docOf% Ir.Illegal.model

def FaultKind.explanation (k : FaultKind) : Explanation Basis :=
  let contract := match k with
    | .invariant => docOf% Ir.Fault.invariant
    | .ensures => docOf% Ir.Fault.ensures
    | .cascadeLimit => docOf% Ir.Fault.cascadeLimit
    | .invalidEffect => docOf% Ir.Fault.invalidEffect
  ⟨contract, .definitional "Lean runs the step (`Step.step`), and the fault is the one it ends with, naming every rule the step broke" [],
    [opt .service "from test", opt .scenario "from test", opt .scenarioStep "from test", opt .trace "from verify",
      opt .line "from verify"] ++ faultSlots k⟩

def TestKind.explanation : TestKind → Explanation Basis
  | .passed => ⟨docOf% TestKind.passed, .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Trace.Line.parse_print,
      `Tazuna.Trace.dec_parse_print_enc, `Tazuna.Cli.scenarioTrace_reads, `Tazuna.Trace.replayAt_iff],
    [req .service, req .scenario]⟩
  | .changed => ⟨docOf% TestKind.changed, .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Trace.Line.parse_print],
    [req .service, req .scenario, req .snapshot, req .line, req .expected, req .actual]⟩
  | .written => ⟨docOf% TestKind.written, .theorems [`Tazuna.Trace.TraceFile.read_wires, `Tazuna.Trace.Line.parse_print,
      `Tazuna.Trace.dec_parse_print_enc, `Tazuna.Cli.scenarioTrace_reads, `Tazuna.Trace.replayAt_iff],
    [req .service, req .scenario, req .snapshot]⟩
  | .badStep => ⟨docOf% TestKind.badStep,
    .definitional "Lean runs the scenario's steps, and this one names what the service does not list, is an input the state does not enable, or carries an id no out line showed (`Trace.BadStep`)" [],
    [req .service, req .scenario, req .scenarioStep, narrowed .cause badStepTags,
      ⟨.what, .when [([.cause], named)], some (([.command, .query, .machine, .source] : List Trace.HandleKind).map (·.ctorName))⟩, onTag .handle [.cause] (named ++ [Trace.BadStep.Tag.pendingMatches.name]),
      onTag .count [.cause] [Trace.BadStep.Tag.pendingMatches.name],
      onTag .ms [.cause] [Trace.BadStep.Tag.negativeWait.name],
      onTag .rules [.cause] [Ir.NotEnabled.Tag.answerBreaks.name]]⟩
where
  named : List String := [Trace.BadStep.Tag.unlisted.name, Trace.BadStep.Tag.otherType.name]

def ProveKind.explanation : ProveKind → Explanation Basis
  | .proved => ⟨docOf% ProveKind.proved, .theorems [`Tazuna.Cli.Answered.faultLine_proved, `Tazuna.Cli.Answered.respLine_proved],
    [req .service, req .target, req .only, stepSlot, req .assumes]⟩
  | .withinBounds => ⟨docOf% ProveKind.withinBounds,
    .theorems [`Tazuna.Cli.Answered.faultLine_within, `Tazuna.Cli.Answered.respLine_within,
      `Tazuna.Cli.Answered.within_commute],
    [req .service, req .target, req .only, stepSlot, req .assumes, req .scope, widenedSlot]⟩
  | .violated => ⟨docOf% ProveKind.violated, initEvaluated,
    [req .service, req .target, req .only, req .state, req .rules]⟩
  | .notViolated => ⟨docOf% ProveKind.notViolated, initEvaluated, [req .service, req .target, req .only]⟩
  | .unproved => ⟨docOf% ProveKind.unproved,
    .theorems [`Tazuna.Smt.cti_sound, `Tazuna.Ir.step_settled, `Tazuna.Smt.resp_cti, `Tazuna.Smt.commute_cti,
      `Tazuna.Ir.commute_violates],
    [req .service, req .target, req .only, stepSlot, req .state, onTag .input target stepped,
      ⟨.after, .when [([.outcome, .tag], [Ir.Outcome.Tag.accepted.name]),
        ([.outcome, .fault], [FaultKind.invariant.name])], none⟩, onTag .outcome target stepped, onTag .out target stepped,
      onTag .firstEffect target commute, onTag .secondEffect target commute,
      onTag .firstThenSecond target commute, onTag .secondThenFirst target commute,
      opt .trigger "for a response, unless the only part the step breaks is opensLate",
      onTag .breaks target [Cli.Target.Tag.response.name], onTag .differs target commute, req .assumes, widenedSlot]⟩
  | .unreachable => ⟨docOf% ProveKind.unreachable, .theorems [`Tazuna.Cli.Answered.dead_sound],
    [req .service, req .target, req .only, req .assumes]⟩
  | .unreachableWithinBounds => ⟨docOf% ProveKind.unreachableWithinBounds, .theorems [`Tazuna.Cli.Answered.dead_within],
    [req .service, req .target, req .only, req .assumes, req .scope]⟩
where
  initEvaluated : Basis := .definitional
    "Lean evaluates the service's invariants at its initial state (`Step.invariants`), where every run starts" []
  target : List LineField := [.target, .tag]
  commute : List String := [Cli.Target.Tag.commute.name]
  stepped : List String := Ir.FaultTarget.Tag.all.map (·.name) ++ [Cli.Target.Tag.response.name]

def SearchKind.explanation : SearchKind → Explanation Basis
  | .reached => ⟨docOf% SearchKind.reached,
    .theorems [`Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover, `Tazuna.Cli.traceFile_inj],
    [req .service, req .target, req .only, req .trace, req .steps]⟩
  | .unreached => ⟨docOf% SearchKind.unreached, .theorems [`Tazuna.Cli.NoModel.reach_sound],
    [req .service, req .target, req .only, req .scope, req .assumes]⟩
  | .violated => ⟨docOf% SearchKind.violated, .theorems [`Tazuna.Cli.break_trace, `Tazuna.Cli.traceFile_inj],
    [req .service, req .target, req .only, req .trace, req .steps, req .outcome]⟩
  | .unsettled => ⟨docOf% SearchKind.unsettled, .theorems [`Tazuna.Cli.NoModel.break_sound],
    [req .service, req .target, req .only, req .scope, req .assumes]⟩

def ExploreKind.explanation : ExploreKind → Explanation Basis
  | .reached => ⟨docOf% ExploreKind.reached, .theorems [`Tazuna.Cli.reach_trace, `Tazuna.Ir.targets_cover,
    `Tazuna.Cli.traceFile_inj], [req .service, req .target, req .only, req .trace, req .steps]⟩
  | .unreached => ⟨docOf% ExploreKind.unreached, .theorems [`Tazuna.Cli.BfsRun.unreached_sound, `Tazuna.Explore.times_cover,
    `Tazuna.Explore.clockTimes_cover], [req .service, req .target, req .only, req .scope, req .coverage, req .assumes]⟩
  | .violated => ⟨docOf% ExploreKind.violated, .theorems [`Tazuna.Cli.break_trace, `Tazuna.Cli.response_trace,
    `Tazuna.Cli.commute_trace, `Tazuna.Ir.commute_violates, `Tazuna.Cli.traceFile_inj],
    [req .service, req .target, req .only, req .trace, req .steps,
      onTag .outcome [.target, .tag] (Ir.FaultTarget.Tag.all.map (·.name))]⟩
  | .notViolated => ⟨docOf% ExploreKind.notViolated,
    .theorems [`Tazuna.Cli.BfsRun.notBroken_sound, `Tazuna.Cli.BfsRun.respNotViolated_sound,
      `Tazuna.Cli.BfsRun.commuteNotViolated_sound, `Tazuna.Explore.explore_cascades_agree, `Tazuna.Explore.times_cover, `Tazuna.Explore.clockTimes_cover],
    [req .service, req .target, req .only, req .scope, req .coverage, req .assumes]⟩
  | .pairReached => ⟨docOf% ExploreKind.pairReached, .theorems [`Tazuna.Cli.pair_trace, `Tazuna.Cli.traceFile_inj],
    [req .service, req .target, req .only, req .trace, req .steps]⟩
  | .pairUnreached => ⟨docOf% ExploreKind.pairUnreached, .theorems [`Tazuna.Cli.BfsRun.pairUnreached_sound, `Tazuna.Explore.times_cover,
    `Tazuna.Explore.clockTimes_cover],
    [req .service, req .target, req .only, req .scope, req .coverage, req .assumes]⟩
  | .inconclusive => ⟨docOf% ExploreKind.inconclusive, .notAVerdict, [req .service, req .target, req .only, req .scope, req .coverage]⟩
  | .covered => ⟨docOf% ExploreKind.covered, .notAVerdict, [req .service, req .scope, req .coverage, req .states, req .transitions]⟩

def UndecidedKind.explanation : UndecidedKind → Explanation Basis
  | .unknown => ⟨docOf% UndecidedKind.unknown, .notAVerdict,
    undecidedSlots ++ [onTag .step [.question] steppedQuestions, narrowed .cause (Smt.Unknown.Tag.all.map (·.name)),
      req .scope]⟩
  | .unreadModel => ⟨docOf% UndecidedKind.unreadModel, .notAVerdict,
    undecidedSlots ++ [opt .step "for prove, exactly when question is bounds, target or responseBounds", req .gap]⟩
  | .tryLimit => ⟨docOf% UndecidedKind.tryLimit, .theorems [`Tazuna.Trace.replayAt_iff],
    [req .trace, req .line, req .scope]⟩

/-- What backs a line of the verdict's kind. -/
def Verdict.lineBasis : Verdict → Basis
  | .prove k => (ProveKind.explanation k.1).backedBy
  | .search k => (SearchKind.explanation k).backedBy
  | .explore k => (ExploreKind.explanation k.1).backedBy
  | .undecided k => (UndecidedKind.explanation k.1).backedBy

/-- What backs a `Target.final` line with the verdict on a target of kind `t`: the line it repeats and, for prove's
verdicts, the theorem that keeps it past later lines that judge nothing; for a later stage's, the one that gives each
target that stage took a final line. Where prove's proved or withinBounds aggregates input kind or commute place lines,
the theorem that does so for that kind of target stands for the line; none where prove gives no such target the verdict. -/
def Verdict.finalBasis (t : Cli.Target.Tag) (v : Verdict) : Option Basis :=
  let prove (n : Name) : Option Basis := some (.theorems [n, `Tazuna.Cli.finalKind_inconclusive])
  match v, t, v.lineBasis with
  | .prove ⟨.proved, _⟩, .fault, _ => prove `Tazuna.Cli.Answered.proves_fault
  | .prove ⟨.proved, _⟩, .response, _ => prove `Tazuna.Cli.Answered.proves_response
  | .prove ⟨.proved, _⟩, _, _ => none
  | .prove ⟨.withinBounds, _⟩, .fault, _ => prove `Tazuna.Cli.Answered.within_fault
  | .prove ⟨.withinBounds, _⟩, .response, _ => prove `Tazuna.Cli.Answered.within_response
  | .prove ⟨.withinBounds, _⟩, .commute, _ => prove `Tazuna.Cli.Answered.within_commute
  | .prove ⟨.withinBounds, _⟩, _, _ => none
  | .prove _, _, .theorems ns => some (.theorems (ns ++ [`Tazuna.Cli.finalKind_inconclusive]))
  | _, _, .theorems ns => some (.theorems (ns ++ [`Tazuna.Cli.finalKind_isSome]))
  | _, _, b => some b

def Backing.reading : Backing → Backing
  | .basis b => .basis b.reading
  | .ofVerdict byVerdict => .ofVerdict fun t v => (byVerdict t v).map Basis.reading

namespace Kind

/-- Whether a line of the kind rests on the engine's reading of the spec's IR: all but the launcher's own. -/
def readsSpec : Kind → Bool
  | buildFailed => false
  | restricted k => k.byEngine
  | _ => true

def ownExplanation : Kind → Explanation Backing
  | internal k => k.explanation.lift
  | usage k => k.explanation.lift
  | buildFailed => ⟨docOf% Kind.buildFailed,
    .definitional "Gleam's compiler, which tazuna trusts with Gleam's rules, exited with an error", []⟩
  | restricted k => ⟨k.contract,
    let launcher := "the launcher reads the Gleam source against its table of what the spec subset leaves out"
    .definitional (match k.reporter with
      | .engine => "elaboration refuses the program where it gives the spec no meaning, and check refuses a model \
          where an encoding prove or search builds has no terms (`Tazuna.Smt.encodes_of_gaps`)"
      | .launcher => launcher
      | .both => launcher ++ ", and inference refuses what needs a type the source leaves open"),
    [if k.byEngine then opt .file "where the IR names the module's file" else req .file] ++ position ++ [req .message]⟩
  | illegal k => ⟨k.contract, if k = .wireType then .theorems [`Tazuna.Ir.wireTys_wire]
    else .definitional "the rule's definition in `Tazuna.Ir.Illegal` is its meaning",
    if k = .minimum then [req .where, req .number, req .value, req .least] else [req .message]⟩
  | checkPassed => ⟨docOf% Kind.checkPassed, .theorems [`Tazuna.Ir.wireTys_wire], [req .service]⟩
  | fault k => k.explanation.lift
  | test k => k.explanation.lift
  | verifyPassed => ⟨docOf% Kind.verifyPassed, .theorems [`Tazuna.Trace.Line.ofWire_unique, `Tazuna.Trace.replayAt_iff],
    [req .trace, req .assumes]⟩
  | verifyDiffers => ⟨docOf% Kind.verifyDiffers, .theorems [`Tazuna.Trace.replayAt_iff],
    [req .trace, req .line, narrowed .cause differsTags, onTag .expected [.cause] [windowTag],
      onTag .actual [.cause] [windowTag], onTag .rules [.cause] [Ir.NotEnabled.Tag.answerBreaks.name], req .assumes]⟩
  | traceInvalid => ⟨docOf% Kind.traceInvalid, .theorems [`Tazuna.Trace.Line.ofWire_unique, `Tazuna.Trace.replayAt_iff],
    let lineKey := ([.missingKey, .keyType, .unknownTag, .extraKey] : List Trace.LineError.Tag).map (·.name)
    [req .trace, req .line, narrowed .cause traceInvalidTags,
      ⟨.what, .when [([.cause], [Trace.Unread.Tag.unlisted.name])],
        some (([.machine, .request, .source] : List Trace.HandleKind).map (·.ctorName))⟩,
      onTag .part [.cause] [Trace.Unread.Tag.notType.name],
      onTag .handle [.cause] [Trace.Unread.Tag.unlisted.name, Trace.Unread.Tag.notType.name],
      onTag .string [.cause] [Trace.Unread.Tag.wideString.name], onTag .fresh [.cause] [Trace.Unread.Tag.unshownId.name],
      onTag .time [.cause] [Trace.Unread.Tag.time.name], onTag .now [.cause] [Trace.Unread.Tag.time.name],
      onTag .service [.cause] [Cli.TraceFileError.Tag.unknownService.name],
      onTag .format [.cause] [Cli.TraceFileError.Tag.otherFormat.name],
      onTag .reads [.cause] [Cli.TraceFileError.Tag.otherFormat.name],
      onTag .message [.cause] [Cli.TraceFileError.Tag.notJson.name], onTag .key [.cause] lineKey,
      onTag .jsonType [.cause] [Trace.LineError.Tag.keyType.name], onTag .held [.cause] [Trace.LineError.Tag.unknownTag.name]]⟩
  | prove k => k.explanation.lift
  | search k => k.explanation.lift
  | explore k => k.explanation.lift
  | undecided k => k.explanation.lift
  | explainKind => ⟨docOf% Kind.explainKind, .notAVerdict,
    [req .explained, req .means, req .next, req .contract, req .exit, req .basis, req .fields]⟩
  | engineVersion => ⟨docOf% Kind.engineVersion, .notAVerdict, [req .version]⟩
  | budgetWithin => ⟨docOf% Kind.budgetWithin, .definitional "the line compares the run's measure with the model's budget",
    [req .model, req .measure, req .spent, req .budget]⟩
  | budgetOver => ⟨docOf% Kind.budgetOver, .definitional "the line compares the run's measure with the model's budget",
    [req .model, req .measure, req .spent, req .budget]⟩
  | runUnfinished => ⟨docOf% Kind.runUnfinished, .notAVerdict,
    [narrowed .cause (Smt.RunStop.Cause.Tag.all.map (·.name)), req .targets]⟩
  | targetFinal => ⟨docOf% Kind.targetFinal, .ofVerdict Verdict.finalBasis,
      [req .service, req .target, req .only, req .verdict,
        opt .scope "where a line of the stage that gave the verdict, with its kind, carries one",
        opt .assumes "where a line of the stage that gave the verdict, with its kind, carries them"]⟩

def explanation (k : Kind) : Explanation Backing :=
  let e := k.ownExplanation
  if k.readsSpec then { e with backedBy := e.backedBy.reading } else e

#guard all.all fun k => (Shape.slotProblems k.explanation.slots).isEmpty

#guard let used := all.flatMap fun k => (Shape.obj k.explanation.slots).fields
  LineField.all.all used.contains

def backing : List Name := all.flatMap (·.explanation.backedBy.names)

def bare : List String := all.filterMap fun k =>
  let backsNothing (b : Basis) (exit : Exit) : Bool := match b, exit with
    | .theorems [], _ | .definitional "" _, _ | .notAVerdict, .violation => true
    | _, _ => false
  let bare := match k.explanation.backedBy with
    | .basis b => backsNothing b k.exit
    | .ofVerdict byVerdict => Verdict.all.any fun v => Cli.Target.Tag.all.any fun t =>
      (byVerdict t v).any (backsNothing · v.kind.exit)
  if bare then some k.name else none

/-- What is wrong with `j` as a line: its kind's fields, their shapes and their presence. A `Target.final` line's
fields are present as on a line of its verdict's kind, whose `scope` and `assumes` it repeats. -/
def validate (j : Json) : List String :=
  match j.getObjValAs? String "kind" with
  | .error _ => ["no kind"]
  | .ok name => match all.find? (·.name == name) with
    | none => [s!"no kind is named {name}"]
    | some k =>
      let verdict := (j.getObjValAs? String LineField.verdict.toKey).toOption.bind fun v => all.find? (·.name == v)
      let presence := match k, verdict with
        | .targetFinal, some v => v
        | _, _ => k
      checkSlots presence "" ["kind"] k.explanation.slots j

def _root_.Tazuna.Presence.json : Presence → Json
  | .always => Json.str "always"
  | .when [(path, tags)] => cond path tags
  | .when conds => Json.arr (conds.map fun (path, tags) => cond path tags).toArray
  | .forKinds ks => Json.mkObj [("kinds", Json.arr (ks.map (Json.str ·.name)).toArray)]
  | .optional c => Json.mkObj [("optional", Json.str c)]
where
  cond (path : List LineField) (tags : List String) : Json :=
    Json.mkObj [("when", Json.str (".".intercalate (path.map (·.toKey)))), ("is", Json.arr (tags.map Json.str).toArray)]

mutual

def _root_.Tazuna.Shape.jsonUnder (narrow : Option (List String)) (n : Nat) : (s : Shape) → s.Under n → Json
  | .str, _ => Json.str "string"
  | .int, _ => Json.str "integer"
  | .wire, _ => Json.str "wire"
  | .schema, _ => Json.str "schema"
  | .enum tags, _ => Json.mkObj [("enum", Json.arr ((Shape.narrowTo narrow tags).map Json.str).toArray)]
  | .list s, h => Json.mkObj [("list", Shape.jsonUnder none n s h)]
  | .obj slots, h => Json.mkObj [("object", slotsJsonUnder n slots h)]
  | .union arms, h => Json.mkObj [("union", Json.mkObj (arms.attach.map fun ⟨(t, slots), ha⟩ =>
    have : sizeOf slots < sizeOf arms := by have := List.sizeOf_lt_of_mem ha; simp at this; omega
    (t, slotsJsonUnder n slots (Shape.under_arm h ha))))]
termination_by s => (n, sizeOf s)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.right; simp)

/-- Each slot's field by its key, with what it holds, its shape and its presence. -/
def slotsJsonUnder (n : Nat) (slots : List Slot) (h : (Shape.obj slots).Under n) : Json :=
  Json.mkObj (slots.attach.map fun ⟨s, hs⟩ =>
    have := Shape.under_obj h hs
    (s.field.toKey, Json.mkObj [("holds", Json.str (LineField.spec s.field).holds),
      ("shape", Shape.jsonUnder s.narrow s.field.rank (LineField.spec s.field).shape (Shape.under_spec s.field)),
      ("presence", s.presence.json)]))
termination_by (n, sizeOf slots)
decreasing_by all_goals exact Prod.Lex.left _ _ this

end

def slotsJson (slots : List Slot) : Json :=
  let b := (Shape.obj slots).bound
  slotsJsonUnder b.1 slots b.2

def explainFields (k : Kind) : List (LineField × Json) :=
  let e := k.explanation
  let basisFields (b : Basis) : List (LineField × Json) := (.tag, Json.str b.tag.name) :: match b with
    | .theorems ns => [(.backedBy, Json.arr (ns.map (Json.str ·.toString)).toArray)]
    | .definitional why [] => [(.reason, Json.str why)]
    | .definitional why ns => [(.reason, Json.str why), (.backedBy, Json.arr (ns.map (Json.str ·.toString)).toArray)]
    | .notAVerdict => []
  let basis := match e.backedBy with
    | .basis b => basisFields b
    | .ofVerdict byVerdict => [(.tag, Json.str Backing.Tag.ofVerdict.name),
        (.byVerdict, Json.arr (Verdict.all.flatMap (fun v =>
          let backed := Cli.Target.Tag.all.filterMap fun t => (byVerdict t v).map (t, ·)
          (backed.map (·.2)).eraseDups.map fun b =>
            let tags := (backed.filter (·.2 == b)).flatMap fun (t, _) => (targetArmsOf t).map (·.1)
            LineField.object ((.verdict, Json.str v.kind.name) ::
              (.targetTags, Json.arr (tags.map Json.str).toArray) :: basisFields b))).toArray)]
  [(.explained, Json.str k.name), (.means, Json.str k.guide.means), (.next, Json.str k.guide.next),
    (.contract, Json.str e.contract), (.exit, Json.num k.exit.code.toNat),
    (.basis, LineField.object basis), (.fields, slotsJson e.slots)]

end Kind

end Tazuna
