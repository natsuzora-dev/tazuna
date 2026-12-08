import Tazuna.Semantics.Step
import Tazuna.Enum
import Tazuna.Ir.Restricted
import Tazuna.Cli.LineField

inductive Tazuna.FaultKind : Type
  | invariant | ensures | cascadeLimit | invalidEffect
deriving DecidableEq

inductive Tazuna.TestKind : Type
  /-- The trace equals the snapshot, and verify passes it. -/
  | passed
  /-- The trace differs from the snapshot, or there is no snapshot. -/
  | changed
  /-- `test --update` wrote the snapshot, a trace verify passes. -/
  | written
  /-- A step cannot run: it names what the service does not list, matches no single pending request, waits a
  negative time, is an input the state does not enable, such as a timer that is not due, or carries an id the service
  made that no out line has shown yet. -/
  | badStep
deriving DecidableEq

inductive Tazuna.ProveKind : Type
  /-- No step on an input of the line's input kind from a state of the right shape within the scope's written bounds
  breaks the target,
  and no step of any kind from such a state, on an input within them, goes past them, and check keeps the initial state
  within them; so every state a run on inputs within the written bounds reaches is within them, and the line speaks of every
  such run. For a response: a step on an input of the kind opens each trigger it does not answer
  with a deadline in time, keeps each waiting deadline no later until its answer, and as a clock line passes no
  waiting deadline; where every kind's line reads so, no run on valid inputs violates the response, at any length. A
  run's clock lines keep the machines' firing bounds, which the line's `assumes` lists, since the step refuses one that
  does not. -/
  | proved
  /-- No step on an input of the line's input kind within the scope's written bounds, from a state of the right shape
  within them, breaks the target while it stays within the bounds, and prove did not show that no such step goes past them: a
  bound question has a model or no answer. The line names the written bounds, the same for every run. A step goes past the bounds where the
  state it leaves is past a written bound, or where a value it computes on the way has more items than its type's
  slots: the most items any written bound of the type gives, or a longer literal or captured value of it, and for a
  list type no state or input holds, the longest literal of it. For a response, the same of every run whose steps,
  the response's functions included, stay within the bounds. -/
  | withinBounds
  /-- The initial state breaks the target, an invariant of the service: every run starts there, so the line needs no
  search. -/
  | violated
  /-- The initial state keeps the target, an invariant of the service. The line speaks of that one state, where every
  run starts; the input kinds' lines speak of the steps from it. -/
  | notViolated
  /-- A state of the right shape whose invariants hold, and an input whose step from it breaks the target; for a
  response, also the trigger whose deadline the step breaks and which part it breaks. The question about the prove step
  `step` names found them; that step takes every variant of the line's input kind, so the input may be of another
  variant. A counterexample to induction,
  not a violation: no run may reach the state. For a target a fault breaks (an invariant, an `ensures` rule, an own
  effect's acceptance, the cascade bound), explore and then search look for a run that does. -/
  | unproved
  /-- prove asked no step question about the target, an invariant the initial state keeps or a fault or response
  target: the initial state breaks another invariant, whose `Prove.violated` line `rules` names, and an input kind's line speaks
  of runs only from an initial state that keeps every invariant. explore and then search still look for a run that
  breaks the target. -/
  | unasked
  /-- No step from a state of the right shape whose invariants hold, of any input kind, shows the class of out line
  the behavior target aims at unless it faults, no step of any kind goes past the bounds the model's scope gives: no run on valid inputs within the written bounds that faults nowhere ever shows it, at
  any depth. A fact
  about the spec, not a violation: a defensive branch may be meant never to run. -/
  | unreachable
  /-- As `unreachable`, but only within the bounds: prove did not show that no step goes past them, as a bound question
  has a model or no answer, and the line names the written bounds. No run on valid inputs that faults nowhere shows the class while its
  steps' evaluation stays within them; a run past them may, so raising a bound the line names can make the target reachable. -/
  | unreachableWithinBounds
  /-- prove did not show the behavior target unreachable: a step's question about it has a model, which may start
  from a state no run reaches; only a query's answer shows the target, which prove asks nothing about; or the initial
  state breaks an invariant, so prove asked nothing. Not "reachable": explore and then search look for a run that shows
  it. Where no step's question has a model but one of them has no answer, the target's line is an `Undecided` one
  instead. -/
  | notUnreachable
deriving DecidableEq

inductive Tazuna.SearchKind : Type
  /-- A run from the initial state whose last step shows the target's class of out line: its trace is written. -/
  | reached
  /-- No run of at most the scope's steps within the bounds, on which its `assumes` hold (valid inputs, no step faults or
  is refused), shows the target's class at any step. Not "unreachable": a longer run or larger bounds may reach it. -/
  | unreached
  /-- A run from the initial state on valid inputs whose steps before the last take place (none faults or is refused),
  and whose last step faults by a fault the target covers: prove's target is broken in a state a run reaches. Its
  trace is written: read with the names its lines show, each line before the last takes place, and the last faults by
  that fault. Where the last line is a request, verify on the trace gives a fault there unless it runs out of tries. -/
  | violated
  /-- No run of at most the scope's steps within the bounds, on valid inputs, whose steps before the last take place
  (none faults or is refused), faults by a fault the target covers at its last step. Not "proved": a longer run or
  larger bounds may break the target. search asks only where prove left the target open, and the prove line that left
  it open (`Prove.unproved`, `Prove.unasked` or an `Undecided` line) keeps the command undecided. -/
  | notViolated
deriving DecidableEq

inductive Tazuna.ExploreKind : Type
  /-- A run from the initial state on the scope's inputs whose last step shows the target's class of out line: its
  trace is written. -/
  | reached
  /-- No run explore covered shows the target's class at any step: every run from the initial state of at most `depth`
  inputs, or of any length where it stopped `exhausted`, on the inputs the scope generates, whose states stay within
  the written bounds and on which its `assumes` hold. Not "unreachable": other inputs, a longer run or larger bounds may
  reach it. Only a service whose coverage lists no `uncoveredTimes` and no `untried`
  gets it, as `notViolated` and `pairUnreached`: elsewhere explore prints `inconclusive`. -/
  | unreached
  /-- A run from the initial state on the scope's inputs whose steps before the last take place (none faults or is
  refused) and whose last step faults by a fault the target covers, or, for a response, a run whose clock lines pass
  no waiting timer and whose steps violate it: its trace is written, and for a fault, read with the names its lines
  show, each line before the last takes place and the last faults by that fault. Where the last line is a request,
  verify on the trace gives a fault there unless it runs out of tries. -/
  | violated
  /-- No run explore covered breaks the target: as `unreached`, of the runs whose steps before the last take
  place, and for a response of those whose clock lines pass no waiting timer. Not "proved": other inputs or a
  longer run may break it. Only where explore judges the service, as for `unreached`. -/
  | notViolated
  /-- A run from the initial state on the scope's inputs whose last two steps take an input of the pair's first kind,
  which the service accepts and which changes its state, and then one of its second kind, and every step of which
  takes place (none faults or is refused):
  its trace is written, so an implementation sees both orders of two kinds of input. -/
  | pairReached
  /-- No run of the line's coverage within the written bounds, on which its `assumes` hold (valid inputs, no step faults or is refused), takes
  an input of the pair's first kind, which the service accepts and which changes its state (no renaming of ids and
  instants relates the states before and after it), and right after it one of the second kind. A first kind whose
  inputs never change the state, such as an event the service ignores, has no such run, nor has a second kind whose
  inputs the state never enables there, such as an answer that breaks its query's ensures. Not "never": other inputs or a longer run may take the pair. Only where explore judges the service, as for `unreached`. -/
  | pairUnreached
  /-- explore found no run that reaches or breaks the target, but judges nothing of it: the service computes with times
  in ways its tries are not shown to cover (the coverage's `uncoveredTimes`), or an input field takes no value or no
  outside id explore tries (the coverage's `untried`), so a run it never tried may reach or break it. A target the run
  was asked about is left with no verdict where the model can close the gap, as with an `Undecided` line: the line keeps
  the command undecided and counts toward the `undecided` budget. `Target.final` repeats it only where the target had no
  verdict before it and search does not go on; a pair of input kinds, which no other stage judges, always ends so. -/
  | inconclusive
  /-- What explore covered of the service. Every other line explore prints for the service rests on this coverage. -/
  | coverage
deriving DecidableEq

inductive Tazuna.UndecidedKind : Type
  /-- The solver answered unknown: its resource limit ran out, or it could not decide the question. What makes a
  question hard is in the spec: `*`, `/` or `%` between two values neither of which is a literal (nonlinear
  arithmetic), and strings joined with `<>`, measured with `string.length` or put in order (bag items, machine keys). A
  smaller scope or a larger `resource_limit` may decide it. -/
  | unknown
  /-- A solver model has no reading in Lean. check refuses a spec with a construct the encoding has no terms for
  (`Restricted.functionChoice` and the kinds `Tazuna.Smt.Unencodable.kind` gives), so no line is for one. search's
  solver model failed its replay in Lean: the run it decodes to does not reach
  the target, because the goal read z3's own values for division by zero, a declared function or a selector on another
  constructor. Or a solver model holds a string with a surrogate code point, which no Lean string holds, so Lean has
  no state or run to read from it. -/
  | unreadModel
  /-- verify made as many tries as the model's `tries` allows on the trace to bind its names to the spec's ids,
  and no binding read every window, or, where the last line is a request, faulted there. -/
  | tryLimit
deriving DecidableEq

inductive Tazuna.InternalKind : Type
  /-- The IR the launcher handed over does not load, though it breaks no rule of the spec subset: a converter bug. -/
  | invalidIr
  /-- The converter could not make sense of a module that `gleam build` accepted: a converter bug. -/
  | convert
  /-- The engine reached a state its proofs or its run-time checks rule out: the solver printed no answer (it crashed
  or ran out of memory) or ran past the safety net of ten minutes per question, or the engine has a bug. The launcher
  prints it too, where the engine stopped with no line, in the middle of a line or with an exit code outside 0–4 (it crashed or was killed), and where the launcher crashed
  while fetching or running it. The message says which. -/
  | engine
deriving DecidableEq

inductive Tazuna.UsageKind : Type
  /-- The command line names no command, or its arguments do not read as the command's: a missing root, an unknown
  option or kind. Or they leave the command nothing to judge, which would read as a pass: `test` on a spec with no
  scenario, `verify` on a directory with no `.jsonl` file, or an `--only` prefix that keeps no target. -/
  | arguments
  /-- The system refused what the command needs: a file or directory to read or write, a program to run (gleam, the
  engine, z3), or the engine and z3 the launcher fetches on first run from the release of its version (none for the
  platform, a failed download, or a SHA-256 other than the one the package pins). Or the engine, `TAZUNA_ENGINE`'s
  included, is not of the package's version. -/
  | system
deriving DecidableEq

inductive Tazuna.Kind : Type
  | internal (k : Tazuna.InternalKind)
  | usage (k : Tazuna.UsageKind)
  /-- `gleam build` rejected the spec's package, which the launcher builds before it reads the spec: Gleam's errors are
  on standard error, as Gleam prints them, and tazuna judged nothing. -/
  | buildFailed
  /-- Gleam outside the spec subset, which the launcher reports before Lean sees the spec, or elaboration where meaning
  decides it. -/
  | restricted (k : Tazuna.Restricted)
  /-- The spec's structure breaks a rule. -/
  | illegal (k : Tazuna.Ir.Illegal)
  /-- The spec breaks no structure rule; `check` prints one line per service. -/
  | checkPassed
  /-- A scenario or a trace made the spec fault. -/
  | fault (k : Tazuna.FaultKind)
  | test (k : Tazuna.TestKind)
  /-- Every window of the trace equals the spec's out lines. -/
  | verifyPassed
  /-- The trace is not consistent with the spec: a window differs from the spec's out lines, or an in line is one
  the state does not enable, which the spec refuses. -/
  | verifyDiffers
  /-- A trace line cannot be read: it is no JSON, has other keys than its kind, names what the service does not list,
  holds a value not of its type or a fresh id no out line before it showed, or names another time than the clock
  lines brought. A trace with no line after its header is one too, as it gives verify nothing to compare. -/
  | traceInvalid
  | prove (k : Tazuna.ProveKind)
  | search (k : Tazuna.SearchKind)
  | explore (k : Tazuna.ExploreKind)
  | undecided (k : Tazuna.UndecidedKind)
  /-- One kind's meaning, from `explain <kind>`, or every kind's, from `explain` alone. -/
  | explainKind
  /-- The engine's version, which is the Gleam package's: `tazuna-engine` with no arguments prints it. -/
  | engineVersion
  /-- A measure of the run is within the model's budget for it. A measure depends on the spec, the model, `--only`,
  the engine and the Z3 version, never on the machine, the schedule or the cache. A run prints one Budget line per budget it
  measures, before its `Target.final` lines. -/
  | budgetWithin
  /-- A measure of the run is over the model's budget for it, so the run fails. -/
  | budgetOver
  /-- A target's verdict as the run leaves it. A command ends with one such line per target a stage it ran judged or
  explore took, after every other line, and none for a target `--only` kept only some lines of. It repeats one of the
  target's verdicts, read in the order the stages gave them: a line holds no verdict (an `Undecided` kind,
  `Prove.unproved`, `Prove.unasked`, `Prove.notUnreachable` or `Explore.inconclusive`), a verdict with no run, or a run
  that breaks or shows the target, in that order, and a later stage's line takes the place of the one so far only from
  higher in that order. So a later stage that finds no run within its own scope keeps prove's verdict within the
  bounds, and `Explore.inconclusive` keeps prove's `Prove.unproved` with its counterexample to induction. For a target a fault breaks, `prove`'s verdict is
  the one every input kind's lines and the initial state's come to together; for a response, the one every input
  kind's two questions about it and every input kind's encoding come to together; any other is its stage's line's
  kind. It carries the `scope` and `assumes` of a line of that stage with that kind, where the line has them, so the
  line says what the verdict rests on. -/
  | targetFinal

namespace Tazuna

enum_table InternalKind

enum_table UsageKind

inductive Exit : Type
  | ok | undecided | violation | usage | internal

def Exit.code : Exit → UInt32
  | .ok => 0
  | .violation => 1
  | .undecided => 2
  | .usage => 3
  | .internal => 4

/-- How bad an exit is: a run exits with the worst of its lines' exits. -/
def Exit.rank : Exit → Nat
  | .ok => 0
  | .undecided => 1
  | .violation => 2
  | .usage => 3
  | .internal => 4

def Exit.max (a b : Exit) : Exit := if a.rank < b.rank then b else a

enum_table FaultKind

def Ir.Fault.kind : Ir.Fault → FaultKind
  | .invariant _ => .invariant
  | .ensures .. => .ensures
  | .cascadeLimit => .cascadeLimit
  | .invalidEffect .. => .invalidEffect

section
open Lean (Json)

def nameSet (ns : List String) : List String := (ns.mergeSort (· ≤ ·)).eraseDups

def Ir.InvariantRule.set (bs : List Ir.InvariantRule) : List Ir.InvariantRule :=
  let le (a b : Ir.InvariantRule) : Bool := match a.machine, b.machine with
    | none, some _ => true
    | some _, none => false
    | none, none => a.rule ≤ b.rule
    | some m, some m' => m < m' || (m == m' && a.rule ≤ b.rule)
  (bs.mergeSort le).eraseDups

def Ir.InvariantRule.json (b : Ir.InvariantRule) : Json :=
  LineField.object ((b.machine.map ((.machine, Json.str ·))).toList ++ [(.rule, Json.str b.rule)])

/-- Rules by name, each once and in byte order, as objects as an invariant's are. -/
def rulesJson (ns : List String) : Json := Json.arr ((nameSet ns).map fun r => LineField.object [(.rule, Json.str r)]).toArray

ctor_tags Ir.Inadmissible

ctor_tags Ir.NotEnabled

ctor_tags Ir.Unaccepted

ctor_tags Ir.Halt

ctor_tags Ir.Outcome

def Ir.Inadmissible.fields (w : Ir.Inadmissible) : List (LineField × Json) :=
  (.cause, Json.str w.tag.name) :: match w with
    | .callers => []
    | .rules rs => [(.rules, rulesJson rs)]

def Ir.NotEnabled.fields (w : Ir.NotEnabled) : List (LineField × Json) :=
  (.cause, Json.str w.tag.name) :: match w with
    | .answerBreaks | .unmatched | .clockBackwards | .timerNotDue | .timerLate => []

def Ir.Unaccepted.fields : Ir.Unaccepted → List (LineField × Json)
  | .inadmissible w => w.fields
  | w => [(.cause, Json.str w.tag.name)]

def Ir.Fault.fields : Ir.Fault → List (LineField × Json)
  | .invariant bs => [(.rules, Json.arr ((Ir.InvariantRule.set bs).map (·.json)).toArray)]
  | .ensures c rs => [(.command, Json.str c), (.rules, rulesJson rs)]
  | .cascadeLimit => []
  | .invalidEffect n w => (.request, Json.str n) :: w.fields

def Ir.Halt.json (h : Ir.Halt) : Json :=
  LineField.object ((.tag, Json.str h.tag.name) :: match h with
    | .answered _ | .rejected _ => []
    | .invalid w => w.fields
    | .refused w => w.fields
    | .fault f => (.fault, Json.str f.kind.name) :: f.fields)

def Ir.Outcome.json : Ir.Outcome → Json
  | .accepted => LineField.object [(.tag, Json.str Ir.Outcome.Tag.accepted.name)]
  | .halted h => h.json

end

enum_table TestKind

enum_table ProveKind

enum_table SearchKind

enum_table ExploreKind

enum_table UndecidedKind

namespace Kind

def name : Kind → String
  | internal k => "Internal." ++ k.name
  | usage k => "Usage." ++ k.name
  | buildFailed => "Build.failed"
  | restricted k => "Restricted." ++ k.name
  | illegal k => "Illegal." ++ k.name
  | checkPassed => "Check.passed"
  | fault k => "Fault." ++ k.name
  | test k => "Test." ++ k.name
  | verifyPassed => "Verify.passed"
  | verifyDiffers => "Verify.differs"
  | traceInvalid => "Trace.invalid"
  | prove k => "Prove." ++ k.name
  | search k => "Search." ++ k.name
  | explore k => "Explore." ++ k.name
  | undecided k => "Undecided." ++ k.name
  | explainKind => "Explain.kind"
  | engineVersion => "Engine.version"
  | budgetWithin => "Budget.within"
  | budgetOver => "Budget.over"
  | targetFinal => "Target.final"

def all : List Kind :=
  InternalKind.all.map internal ++ UsageKind.all.map usage ++ [buildFailed] ++ Restricted.all.map restricted ++ Ir.Illegal.all.map illegal ++ [checkPassed] ++ FaultKind.all.map fault ++ TestKind.all.map test ++
    [verifyPassed, verifyDiffers, traceInvalid] ++ ProveKind.all.map prove ++
    SearchKind.all.map search ++ ExploreKind.all.map explore ++ UndecidedKind.all.map undecided ++ [explainKind, engineVersion, budgetWithin, budgetOver, targetFinal]

theorem mem_all (k : Kind) : k ∈ all := by
  cases k with
  | internal k => simp [all, InternalKind.mem_all]
  | usage k => simp [all, UsageKind.mem_all]
  | restricted k => simp [all, Restricted.mem_all]
  | illegal k => simp [all, Ir.Illegal.mem_all]
  | fault k => simp [all, FaultKind.mem_all]
  | test k => simp [all, TestKind.mem_all]
  | prove k => simp [all, ProveKind.mem_all]
  | search k => simp [all, SearchKind.mem_all]
  | explore k => simp [all, ExploreKind.mem_all]
  | undecided k => simp [all, UndecidedKind.mem_all]
  | _ => simp [all]

def e2e : Kind → Bool
  | restricted k => k.byEngine
  | internal .convert | internal .engine => false
  -- A solver model Lean rejects: a replay fails only where the encoding is not exact, and a spec forces a surrogate
  -- only through machine-key order (a key strictly between U+D7FF and U+E000), on which the solver gives up.
  | undecided .unreadModel => false
  | internal .invalidIr | usage _ | buildFailed | illegal _ | checkPassed | fault _ | test _ | verifyPassed | verifyDiffers | traceInvalid | prove _
  | search _ | explore _ | undecided .unknown | undecided .tryLimit
  | explainKind | engineVersion | budgetWithin | budgetOver | targetFinal => true

def exit : Kind → Exit
  | internal _ => .internal
  | usage _ => .usage
  | buildFailed | restricted _ | illegal _ | fault _ | verifyDiffers | traceInvalid => .violation
  | test .passed | test .written => .ok
  | test .changed | test .badStep => .violation
  | checkPassed | verifyPassed | explainKind | engineVersion => .ok
  | prove .proved | prove .withinBounds | prove .notViolated | prove .unreachable | prove .unreachableWithinBounds
  | prove .notUnreachable => .ok
  | prove .violated => .violation
  | prove .unproved | prove .unasked => .undecided
  | search .reached | search .unreached | search .notViolated => .ok
  | search .violated => .violation
  | explore .reached | explore .unreached | explore .notViolated | explore .pairReached | explore .pairUnreached
  | explore .coverage => .ok
  | explore .violated => .violation
  | explore .inconclusive => .undecided
  | undecided _ => .undecided
  | budgetWithin => .ok
  | budgetOver => .violation
  | targetFinal => .ok

end Kind

/-- The explore kinds a target's verdict can be: every one but `coverage`, which judges no target. -/
abbrev ExploreVerdict := {k : ExploreKind // k ≠ .coverage}

/-- The undecided kinds a target's verdict can be: every one but verify's `tryLimit`, which judges no target. -/
abbrev UndecidedVerdict := {k : UndecidedKind // k ≠ .tryLimit}

/-- A target's verdict: the kind of a stage's line that judges the target, or `Explore.inconclusive` where no stage
did. The initial state's `Prove.notViolated` speaks of one state, not the target. -/
inductive Verdict : Type
  | prove (k : {k : ProveKind // k ≠ .notViolated})
  | search (k : SearchKind)
  | explore (k : ExploreVerdict)
  | undecided (k : UndecidedVerdict)

def Verdict.kind : Verdict → Kind
  | .prove k => .prove k.1
  | .search k => .search k
  | .explore k => .explore k.1
  | .undecided k => .undecided k.1

def Verdict.all : List Verdict :=
  ProveKind.all.filterMap (fun k => if h : k ≠ .notViolated then some (.prove ⟨k, h⟩) else none) ++
    SearchKind.all.map .search ++
    ExploreKind.all.filterMap (fun k => if h : k ≠ .coverage then some (.explore ⟨k, h⟩) else none) ++
    UndecidedKind.all.filterMap fun k => if h : k ≠ .tryLimit then some (.undecided ⟨k, h⟩) else none

/-- How far a line settles its target, which decides the line `Target.final` repeats (`Standing.replaces`). -/
inductive Standing : Type
  /-- The line holds no verdict: a question has no answer or only a counterexample to induction, prove asked nothing,
  prove did not show a behavior target unreachable, or explore covered too little to judge. -/
  | unsettled
  /-- The line holds a verdict and no run: a proof, or no run found within a scope. -/
  | judged
  /-- The line holds a run from the initial state, the empty one included, that breaks or shows the target. -/
  | witnessed
deriving DecidableEq

def Verdict.standing : Verdict → Standing
  | .prove ⟨k, h⟩ => match k, h with
    | .proved, _ | .withinBounds, _ | .unreachable, _ | .unreachableWithinBounds, _ => .judged
    | .violated, _ => .witnessed
    | .unproved, _ | .unasked, _ | .notUnreachable, _ => .unsettled
    | .notViolated, h => absurd rfl h
  | .search .reached | .search .violated => .witnessed
  | .search .unreached | .search .notViolated => .judged
  | .explore ⟨k, h⟩ => match k, h with
    | .reached, _ | .violated, _ | .pairReached, _ => .witnessed
    | .unreached, _ | .notViolated, _ | .pairUnreached, _ => .judged
    | .inconclusive, _ => .unsettled
    | .coverage, h => absurd rfl h
  | .undecided _ => .unsettled

/-- How far a standing settles a target, none below a verdict below a run. -/
def Standing.rank : Standing → Nat
  | .unsettled => 0
  | .judged => 1
  | .witnessed => 2

/-- Whether a later line on a target takes the place of the earlier one on the `Target.final` line: only where it
settles the target further. A line of equal standing does not: a later stage's verdict and an earlier one are
incomparable, such as prove's within the bounds at every depth and explore's within its depth, and prove's
counterexample to induction says more than explore's too little covered, so the earlier one stays and no claim a line
justified is lost. -/
def Standing.replaces (later earlier : Standing) : Bool :=
  earlier.rank < later.rank

end Tazuna
