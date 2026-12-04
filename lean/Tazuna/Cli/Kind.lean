import Tazuna.Semantics.Step
import Tazuna.Enum
import Tazuna.Ir.Restricted
import Tazuna.Cli.LineField

/-- A step that cannot happen in a correct spec, by kind (`Tazuna.Ir.Fault` without its details). -/
inductive Tazuna.FaultKind : Type
  | invariant | ensures | cascadeLimit | invalidEffect
deriving DecidableEq

/-- What `test` found for one scenario. -/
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

/-- What `prove` found for one question. -/
inductive Tazuna.ProveKind : Type
  /-- No step of the input kind from a state of the right shape within the scope's written bounds breaks the target,
  and no step of any kind from such a state, on an input within them, goes past them, while the initial state is within
  them; so every state a run on inputs within the written bounds reaches is within them, and the line speaks of every
  such run. For a response: the line's step opens each trigger it does not answer
  with a deadline in time, keeps each waiting deadline no later until its answer, and as a clock line passes no
  waiting deadline; where every kind's line reads so, no run on valid inputs violates the response, at any length. A
  run's clock lines keep the machines' firing bounds, which the line's `assumes` lists, since the step refuses one that
  does not. -/
  | proved
  /-- No step of the input kind from a state of the right shape within the scope's written bounds, on an input within
  them, breaks the target while it stays within the bounds, but such a step can go past them, or the initial state is
  not within them: the line names the written bounds, the same for every run. A step goes past the bounds where the
  state it leaves is past a written bound, or where a value it computes on the way has more items than its type's
  slots: the most items any written bound of the type gives, or a longer literal or captured value of it, and for a
  list type no state or input holds, the longest literal of it. For a response, the same of every run whose steps,
  the response's functions included, stay within the bounds. For a
  commute target, the two orders end
  alike wherever every order of the cascade stays within the bounds, which no question proves, so a commute line
  names every bound of the service and never reads proved. -/
  | withinBounds
  /-- The initial state breaks the target, an invariant of the service: every run starts there, so the line needs no
  search. -/
  | violated
  /-- The initial state keeps the target, an invariant of the service. The line speaks of that one state, where every
  run starts; the step lines speak of the steps from it. -/
  | notViolated
  /-- A state of the right shape whose invariants hold, and an input whose step from it breaks the target; for a
  response, also the trigger whose deadline the step breaks and which part it breaks. A counterexample to induction,
  not a violation: no run may reach the state. For a target a fault breaks (an invariant, an `ensures` rule, an own
  effect's acceptance, the cascade bound), explore and then search look for a run that does. A commute line's state is any
  state of the right shape, invariants or not. -/
  | unproved
  /-- No step from a state of the right shape whose invariants hold, of any input kind, shows the class of out line
  the behavior target aims at unless it faults, no step of any kind goes past the bounds the model's scope gives, and the
  initial state is within them: no run on valid inputs within the written bounds that faults nowhere ever shows it, at
  any depth. A fact
  about the spec, not a violation: a defensive branch may be meant never to run. A target only a query's answer shows
  gets no line, nor does a target whose question has a model, which may be a state no run reaches. -/
  | unreachable
  /-- As `unreachable`, but only within the bounds: a step can go past them, or the initial state is not within them,
  and the line names the written bounds. No run on valid inputs that faults nowhere shows the class while its
  steps' evaluation stays within them; a run past them may, so raising a bound the line names can make the target reachable. -/
  | unreachableWithinBounds
deriving DecidableEq

/-- What `search` found for one target explore left to it. -/
inductive Tazuna.SearchKind : Type
  /-- A run from the initial state whose last step shows the target's class of out line: its trace is written. -/
  | reached
  /-- No run of at most the scope's steps within the bounds, on which its `assumes` hold (valid inputs, no step faults or
  is refused), shows the target's class at any step. Not "unreachable": a longer run or larger bounds may reach it. -/
  | unreached
  /-- A run from the initial state on valid inputs whose steps before the last take place (none faults or is refused),
  and whose last step faults by a fault the target covers: prove's target is broken in a state a run reaches. Its
  trace is written, and verify replays it to that fault at its last line. -/
  | violated
  /-- prove left the target open (a step breaks it from a state whose invariants hold, or a question has no answer),
  explore broke it in no run it covered, and no run of at most the scope's steps within the bounds, on valid inputs,
  whose steps before the last take place, faults by it at its last step. Not settled: a longer run or larger bounds
  may break the target, or no run may. -/
  | unsettled
deriving DecidableEq

/-- What `explore` found for one target, or covered of one service. -/
inductive Tazuna.ExploreKind : Type
  /-- A run from the initial state on the scope's inputs whose last step shows the target's class of out line: its
  trace is written, the first such run explore met, so one of the fewest inputs. -/
  | reached
  /-- No run explore covered shows the target's class at any step: every run of at most `depth` inputs, or of any
  length where it stopped `exhausted`, on the inputs the scope generates, on which its `assumes` hold. Not
  "unreachable": other inputs or a longer run may reach it. Only a service whose scope lists no `uncoveredTimes` gets
  it, as `notViolated` and `pairUnreached`: elsewhere explore prints `inconclusive`. -/
  | unreached
  /-- A run from the initial state on the scope's inputs whose steps before the last take place (none faults or is
  refused) and whose last step faults by a fault the target covers, or, for a response, a run whose clock lines pass
  no waiting timer and whose steps violate it, or, for a commute target, a run whose steps take place and whose last
  step's cascade, in some order, reaches two waiting own effects of the target's kinds whose two orders end
  differently: its trace is written, and verify replays it, to that fault at its last line for a fault. -/
  | violated
  /-- No run explore covered breaks the target: as `unreached`, of the runs whose steps before the last take
  place, and for a response of those whose clock lines pass no waiting timer. For a commute target, explore checked
  the cascade of every accepted transition it ran from a state it kept, at every step in progress that some order of
  the cascade reaches within its fuel, and a run through a state it did not keep is checked at the kept state it
  renames to. A covered cascade whose every two waiting own effects are of commute targets explore reports so ends
  alike in every order, up to renaming the names it made, or faults in every order. Not "proved": other inputs or a
  longer run may break it. Only where the scope lists no `uncoveredTimes`, as for `unreached`. -/
  | notViolated
  /-- A run from the initial state on the scope's inputs whose last two steps take an input of the pair's first kind,
  which the service accepts and which changes its state, and then one of its second kind, and every step of which
  takes place (none faults or is refused):
  its trace is written, so an implementation sees both orders of two kinds of input. Of the runs explore met, one of
  the fewest inputs; its last input changes the state where one of its kind can. -/
  | pairReached
  /-- No run of the line's coverage, on which its `assumes` hold (valid inputs, no step faults or is refused), takes
  an input of the pair's first kind, which the service accepts and which changes its state (no renaming of ids and
  instants relates the states before and after it), and right after it one of the second kind. A first kind whose
  inputs never change the state, such as an event the service ignores, has no such run, nor has a second kind whose
  inputs the state never enables there, such as an answer that breaks its request's rules. Not "never": other inputs or a longer run may take the pair. Only where the
  scope lists no `uncoveredTimes`, as for `unreached`. -/
  | pairUnreached
  /-- explore found no run that reaches or breaks the target, but judges nothing of it: the service computes with times
  in ways its tries are not shown to cover (the scope's `uncoveredTimes`), so a run it never tried may reach or break
  it. The target's verdict is what another stage says of it: search's line where it goes on there, else prove's; only
  a target no stage judged, such as a pair of input kinds, ends with this kind. -/
  | inconclusive
  /-- What explore covered of the service. Every other line explore prints for the service rests on this coverage. -/
  | covered
deriving DecidableEq

/-- Why a question or a trace has no verdict. -/
inductive Tazuna.UndecidedKind : Type
  /-- The solver answered unknown: its resource limit ran out, or it could not decide the question. What makes a
  question hard is in the spec: `*`, `/` or `%` between two values neither of which is a literal (nonlinear
  arithmetic), and strings joined with `<>`, measured with `string.length` or put in order (bag items, machine keys). A
  smaller scope or a larger `resource_limit` may decide it. -/
  | unknown
  /-- The encoding is not exact for what the spec uses: it has no terms for a construct of the spec, or a solver
  model has no reading in Lean. search's solver model failed its replay in Lean: the run it decodes to does not reach
  the target, because the goal read z3's own values for division by zero, a declared function or a selector on another
  constructor. Or a solver model holds a string with a surrogate code point, which no Lean string holds, so Lean has
  no state or run to read from it. -/
  | unencodable
  /-- verify made as many tries as it may to bind the trace's names to the spec's ids, and no binding read every
  window. -/
  | tryLimit
deriving DecidableEq

/-- A bug of tazuna's own: a spec that reaches it has found a tazuna bug, to report. -/
inductive Tazuna.InternalKind : Type
  /-- The IR the launcher handed over does not load, though it breaks no rule of the spec subset: a converter bug. -/
  | invalidIr
  /-- The converter could not make sense of a module that `gleam build` accepted: a converter bug. -/
  | convert
  /-- The engine reached a state its proofs or its run-time checks rule out: the solver printed no answer (it crashed
  or ran out of memory), or the engine has a bug. The message says which; report a bug with the spec that shows it. -/
  | engine
deriving DecidableEq

/-- Why a command did not run as asked; the spec is not judged. -/
inductive Tazuna.UsageKind : Type
  /-- The command line names no command, or its arguments do not read as the command's: a missing root, an unknown
  option or kind. Or they leave the command nothing to judge, which would read as a pass: `test` on a spec with no
  scenario, `verify` on a directory with no `.jsonl` file, or an `--only` prefix that keeps no target. -/
  | arguments
  /-- The system refused what the command needs: a file or directory to read or write, a program to run (the engine,
  z3), or the engine and z3 the launcher fetches on first run from the release of its version (none for the platform,
  a failed download, or a SHA-256 other than the one the package pins). -/
  | system
deriving DecidableEq

/-- Every kind of line tazuna writes to stdout, the launcher's included. -/
inductive Tazuna.Kind : Type
  | internal (k : Tazuna.InternalKind)
  | usage (k : Tazuna.UsageKind)
  /-- Gleam outside the spec subset, which the launcher reports before Lean sees the spec, or elaboration where meaning
  decides it: the spec must change. -/
  | restricted (k : Tazuna.Restricted)
  /-- The spec's structure breaks a rule: the spec must change. -/
  | illegal (k : Tazuna.Ir.Illegal)
  /-- The spec breaks no structure rule; `check` prints one line per service. -/
  | checkPassed
  /-- A scenario or a trace made the spec fault: the spec must change. -/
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
  the engine and the Z3 build, never on the machine, the schedule or the cache. A run prints one Budget line per budget it
  measures, before its `Target.final` lines, and none when it is left unfinished. -/
  | budgetWithin
  /-- A measure of the run is over the model's budget for it, so the run fails: change the spec or the model so the
  run spends less, or raise the budget. -/
  | budgetOver
  /-- The run's `--timeout` passed, or a solver ran past the wall-clock safety net of ten minutes per question, before
  every target was done: the lines before this one are the ones a run without either prints for the finished targets.
  Which targets finish depends on the machine; what a printed line says does not. -/
  | runUnfinished
  /-- A target's verdict as the run leaves it. A command ends with one such line per target a stage it ran judged or
  explore took, after every other line, and none for a target `--only` kept only some lines of or the run left
  unfinished. It repeats the verdict of the last stage that judged the target: for a target a fault breaks, `prove`'s
  is the one every input kind's lines and the initial state's come to together; for a response, the one every input
  kind's two questions about it and every input kind's encoding come to together; for a commute target, the one every
  commute place's lines and every input kind's encoding come to together, with none from `prove` where another commute
  target's line has a counterexample, as the theorem behind it rests on every place; any other is its stage's line's
  kind. -/
  | targetFinal

namespace Tazuna

enum_table InternalKind

enum_table UsageKind

/-- What a command's run comes to, by its worst line: the exit code. A later constructor outranks an earlier one.
Undecided ranks below a violation: one violated line decides the run. An unfinished run ranks above both, as its lines
leave targets out: a violation it printed still stands, but no line speaks for the targets it left. -/
inductive Exit : Type
  | ok | undecided | violation | unfinished | usage | internal

def Exit.code : Exit → UInt32
  | .ok => 0
  | .violation => 1
  | .undecided => 2
  | .usage => 3
  | .internal => 4
  | .unfinished => 5

def Exit.max (a b : Exit) : Exit := if a.ctorIdx < b.ctorIdx then b else a

enum_table FaultKind

def Ir.Fault.kind : Ir.Fault → FaultKind
  | .invariant _ => .invariant
  | .ensures .. => .ensures
  | .cascadeLimit => .cascadeLimit
  | .invalidEffect .. => .invalidEffect

section
open Lean (Json)

/-- Names each once, in byte order: a fault and a refusal name rules as a set, so the order a spec lists its rules in
shows in no output. -/
def nameSet (ns : List String) : List String := (ns.mergeSort (· ≤ ·)).eraseDups

/-- Broken invariant rules each once, the service's first, then by machine and name. -/
def Ir.InvariantRule.set (bs : List Ir.InvariantRule) : List Ir.InvariantRule :=
  let le (a b : Ir.InvariantRule) : Bool := match a.machine, b.machine with
    | none, some _ => true
    | some _, none => false
    | none, none => a.rule ≤ b.rule
    | some m, some m' => m < m' || (m == m' && a.rule ≤ b.rule)
  (bs.mergeSort le).eraseDups

def Ir.InvariantRule.json (b : Ir.InvariantRule) : Json := match b.machine with
  | some m => .mkObj [("machine", Json.str m), ("rule", Json.str b.rule)]
  | none => .mkObj [("rule", Json.str b.rule)]

def namesJson (ns : List String) : Json := Json.arr ((nameSet ns).map Json.str).toArray

/-- Why a request is Invalid, as fields: `cause` and, for rules, `rules`. -/
def Ir.Inadmissible.fields : Ir.Inadmissible → List (LineField × Json)
  | .callers => [(.cause, Json.str "callers")]
  | .rules rs => [(.cause, Json.str "rules"), (.rules, namesJson rs)]

/-- Why a step refuses an input, as fields: `cause` and, for an answer that breaks its query's ensures, `rules`. -/
def Ir.NotEnabled.fields : Ir.NotEnabled → List (LineField × Json)
  | .unmatched => [(.cause, Json.str "unmatched")]
  | .answerBreaks rs => [(.cause, Json.str "answerBreaks"), (.rules, namesJson rs)]
  | .clockBackwards => [(.cause, Json.str "clockBackwards")]
  | .timerNotDue => [(.cause, Json.str "timerNotDue")]
  | .timerLate => [(.cause, Json.str "timerLate")]

/-- What a fault names, as fields beside its kind. -/
def Ir.Fault.fields : Ir.Fault → List (LineField × Json)
  | .invariant bs => [(.rules, Json.arr ((Ir.InvariantRule.set bs).map (·.json)).toArray)]
  | .ensures c rs => [(.command, Json.str c), (.rules, namesJson rs)]
  | .cascadeLimit => []
  | .invalidEffect n (.inadmissible w) => [(.request, Json.str n)] ++ w.fields
  | .invalidEffect n .unlisted => [(.request, Json.str n), (.cause, Json.str "unlisted")]
  | .invalidEffect n .undeclared => [(.request, Json.str n), (.cause, Json.str "undeclared")]

/-- A step's outcome as an output line shows it: a tag and its fields. An answer's value shows on its out line. -/
def Ir.Halt.json : Ir.Halt → Json
  | .answered _ => .mkObj [("tag", Json.str "answered")]
  | .rejected _ => .mkObj [("tag", Json.str "rejected")]
  | .invalid w => .mkObj ([("tag", Json.str "invalid")] ++ LineField.keys w.fields)
  | .refused w => .mkObj ([("tag", Json.str "refused")] ++ LineField.keys w.fields)
  | .fault f => .mkObj ([("tag", Json.str "fault"), ("fault", Json.str f.kind.name)] ++ LineField.keys f.fields)

def Ir.Outcome.json : Ir.Outcome → Json
  | .accepted => .mkObj [("tag", Json.str "accepted")]
  | .halted h => h.json

end

enum_table TestKind

enum_table ProveKind

enum_table SearchKind

enum_table ExploreKind

enum_table UndecidedKind

namespace Kind

/-- The name a line carries as its `kind`, such as `Illegal.wireName`. -/
def name : Kind → String
  | internal k => "Internal." ++ k.name
  | usage k => "Usage." ++ k.name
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
  | runUnfinished => "Run.unfinished"
  | targetFinal => "Target.final"

def all : List Kind :=
  InternalKind.all.map internal ++ UsageKind.all.map usage ++ Restricted.all.map restricted ++ Ir.Illegal.all.map illegal ++ [checkPassed] ++ FaultKind.all.map fault ++ TestKind.all.map test ++
    [verifyPassed, verifyDiffers, traceInvalid] ++ ProveKind.all.map prove ++
    SearchKind.all.map search ++ ExploreKind.all.map explore ++ UndecidedKind.all.map undecided ++ [explainKind, engineVersion, budgetWithin, budgetOver, runUnfinished, targetFinal]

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

/-- Whether some test/e2e case prints a line of the kind. A Restricted kind the converter reports has its unit test in
gleam/test/convert_test.gleam instead, one per kind of the launcher's generated table; a converter bug has no input that
reaches it. -/
def e2e : Kind → Bool
  -- An ill-typed spec also has a case, run through the launcher as `gleam run -m tazuna` runs it, without compiling it.
  | restricted k => k.byEngine || k == .illTyped
  | internal .convert | internal .engine => false
  | internal .invalidIr | usage _ | illegal _ | checkPassed | fault _ | test _ | verifyPassed | verifyDiffers | traceInvalid | prove _
  | search _ | explore _ | undecided _
  | explainKind | engineVersion | budgetWithin | budgetOver | runUnfinished | targetFinal => true

/-- The outcome a line of the kind gives its command; the command exits with its worst line's (`Exit.max`). -/
def exit : Kind → Exit
  | internal _ => .internal
  | usage _ => .usage
  | restricted _ | illegal _ | fault _ | verifyDiffers | traceInvalid => .violation
  | test .passed | test .written => .ok
  | test .changed | test .badStep => .violation
  | checkPassed | verifyPassed | explainKind | engineVersion => .ok
  | prove .proved | prove .withinBounds | prove .notViolated | prove .unreachable | prove .unreachableWithinBounds => .ok
  | prove .violated => .violation
  | prove .unproved => .undecided
  | search .reached | search .unreached => .ok
  | search .violated => .violation
  | search .unsettled => .undecided
  | explore .reached | explore .unreached | explore .notViolated | explore .pairReached | explore .pairUnreached
  | explore .inconclusive | explore .covered => .ok
  | explore .violated => .violation
  | undecided _ => .undecided
  | budgetWithin => .ok
  | budgetOver => .violation
  | runUnfinished => .unfinished
  | targetFinal => .ok

end Kind

end Tazuna
