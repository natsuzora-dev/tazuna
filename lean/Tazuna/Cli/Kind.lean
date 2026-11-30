import Tazuna.Semantics.Step
import Tazuna.Ir.Restricted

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
  /-- No step of the input kind from a state of the right shape breaks the target, and no step of any kind goes past
  the slots the model's scope gives, while every input and the initial state fit them; so every state a run reaches is within
  the slots, and the line speaks of every run. For a response: the line's step opens each trigger it does not answer
  with a deadline in time, keeps each waiting deadline no later until its answer, and as a clock line passes no
  waiting deadline; where every kind's line reads so, no run on valid inputs violates the response, at any length. A
  run's clock lines keep the machines' firing bounds, which the line's `assumes` lists, since the step refuses one that
  does not. -/
  | proved
  /-- No step of the input kind from a state of the right shape breaks the target while its evaluation stays within
  the slots, but such a step can go past them: the line names every bound a step of the service can go past (its
  tables, bags and list types, and its pending requests where it sends any), the same for every run. For a response,
  the same of every run whose steps' evaluation, the response's functions' included, stays within the slots. For a
  commute target, the two orders end
  alike wherever every order of the cascade stays within the slots, which no theorem yet shows, so a commute line
  names every bound of the service and never reads proved. -/
  | withinBounds
  /-- The initial state breaks the target, an invariant of the service: every run starts there, so the line needs no
  search. -/
  | violated
  /-- A state of the right shape whose invariants hold, and an input whose step from it breaks the target; for a
  response, also the trigger whose deadline the step breaks and which part it breaks. A counterexample to induction,
  not a violation: no run may reach the state. For a target a fault breaks (an invariant, an `ensures` rule, an own
  effect's acceptance, the cascade bound), explore and then search look for a run that does. A commute line's state is any
  state of the right shape, invariants or not. -/
  | unproved
  /-- No step from a state of the right shape whose invariants hold, of any input kind, shows the class of out line
  the behavior target aims at unless it faults, no step of any kind goes past the slots the model's scope gives, and every
  input and the initial state fit them: no run on valid inputs that faults nowhere ever shows it, at any depth. A fact
  about the spec, not a violation: a defensive branch may be meant never to run. A target only a query's answer shows
  gets no line, nor does a target whose question has a model, which may be a state no run reaches. -/
  | unreachable
  /-- As `unreachable`, but only within the slots: a step can go past them, or an input or the initial state does not
  fit them, and the line names those bounds. No run on valid inputs that faults nowhere shows the class while its
  steps' evaluation stays within them; a run past them may, so raising a bound the line names can make the target reachable. -/
  | unreachableWithinBounds
deriving DecidableEq

/-- What `search` found for one target explore left to it. -/
inductive Tazuna.SearchKind : Type
  /-- A run from the initial state whose last step shows the target's class of out line: its trace is written. -/
  | reached
  /-- No run of at most the scope's steps within the slots, on which its `assumes` hold (valid inputs, no step faults),
  shows the target's class at any step. Not "unreachable": a longer run or larger slots may reach it. -/
  | unreached
  /-- A run from the initial state on valid inputs whose steps before the last fault nowhere, and whose last step
  faults by a fault the target covers: prove's target is broken in a state a run reaches. Its trace is written, and
  verify replays it to that fault at its last line. -/
  | violated
  /-- prove left the target open (a step breaks it from a state whose invariants hold, or a question has no answer),
  explore broke it in no run it covered, and no run of at most the scope's steps within the slots, on valid inputs,
  whose steps before the last fault nowhere, faults by it at its last step. Not settled: a longer run or larger slots
  may break the target, or no run may. -/
  | unsettled
deriving DecidableEq

/-- What `explore` found for one target, or covered of one service. -/
inductive Tazuna.ExploreKind : Type
  /-- A run from the initial state on the scope's inputs whose last step shows the target's class of out line: its
  trace is written, the first such run explore met, so one of the fewest inputs. -/
  | reached
  /-- No run explore covered shows the target's class at any step: every run of at most `depth` inputs, or of any
  length where `exhausted`, on the inputs the scope generates (the line's `scope`), on which its `assumes` hold. Not
  "unreachable": other inputs or a longer run may reach it. -/
  | unreached
  /-- A run from the initial state on the scope's inputs whose steps before the last fault nowhere and whose last
  step faults by a fault the target covers, or, for a response, a run whose clock lines pass no waiting timer and
  whose steps violate it, or, for a commute target, a run that faults nowhere and whose last step's cascade, in the
  semantics' order, has two waiting own effects of the target's kinds whose two orders end differently: its trace is
  written, and verify replays it, to that fault at its last line for a fault. -/
  | violated
  /-- No run explore covered breaks the target: as `unreached`, of the runs whose steps before the last fault
  nowhere, and for a response of those whose clock lines pass no waiting timer. For a commute target, explore checked
  the cascade of every accepted transition it ran from a state it kept, and a run through a state it did not keep is
  checked at the kept state it renames to. Not "proved": other inputs or a longer run may break it. -/
  | notViolated
  /-- A run from the initial state on the scope's inputs whose last two steps take an input of the pair's first kind,
  which the service accepts and which changes its state, and then one of its second kind, and no step of which faults:
  its trace is written, so an implementation sees both orders of two kinds of input. Of the runs explore met, one of
  the fewest inputs; its last input changes the state where one of its kind can. -/
  | pairReached
  /-- No run of the line's coverage, on which no step faults, takes an input of the pair's first kind, which the
  service accepts and which changes its state (no renaming of ids and instants relates the states before and after
  it), and right after it one of the second kind. A first kind whose inputs never change the state, such as an event
  the service ignores, has no such run. Not "never": other inputs or a longer run may take the pair. -/
  | pairUnseen
  /-- What explore covered of the service: the states it first reached at each depth (`states`, from the initial
  state's 1), the transitions it checked, and whether it saw every state the scope's inputs reach (`exhausted`) or
  the state cap stopped it before its depth (`capped`). Every other line of the service names the same coverage. -/
  | covered
deriving DecidableEq

/-- Why a question or a trace has no verdict. -/
inductive Tazuna.UndecidedKind : Type
  /-- The solver answered unknown: its resource limit, which stops it at the same point on every machine, ran out
  (`canceled`), or it could not decide the question. What makes a question hard is in the spec: `*`, `/` or `%`
  between two values neither of which is a literal (nonlinear arithmetic), and strings joined with `<>`, measured with
  `length` or put in order (bag items, machine keys). A smaller scope or a larger `resource_limit` may decide it. -/
  | unknown
  /-- The spec uses what the encoding has no terms for, verify ran out of tries to bind the trace's names to the
  spec's ids, or search's solver model failed its replay in Lean: the run it decodes to does not reach the target,
  because the goal read z3's own values for division by zero, a declared function or a selector on another
  constructor. -/
  | limit
deriving DecidableEq

/-- A bug of tazuna's own: a spec that reaches it has found a tazuna bug, to report. -/
inductive Tazuna.InternalKind : Type
  /-- The IR the launcher handed over does not load, though it breaks no rule of the spec subset: a converter bug. -/
  | invalidIr
  /-- The converter could not make sense of a module that `gleam build` accepted: a converter bug. -/
  | convert
  /-- The engine met a state its proofs rule out, or that it checks at run time where no proof exists yet: the solver
  printed what does not read as an answer (it crashed or ran out of memory), a search's job never ran, an encoder refused for a case the loaded program's types rule out
  (`Smt.Unexpected`), or loading built types or sites that check validates and no theorem yet derives: two kept
  functions with one site, or a type no rule of check's reads that has no SMT value. -/
  | engine
deriving DecidableEq

/-- Why a command did not run as asked; the spec is not judged. -/
inductive Tazuna.UsageKind : Type
  /-- The command line names no command, or its arguments do not read as the command's: a missing root, an unknown
  option or kind. -/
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
  lines brought. -/
  | traceInvalid
  | prove (k : Tazuna.ProveKind)
  | search (k : Tazuna.SearchKind)
  | explore (k : Tazuna.ExploreKind)
  | undecided (k : Tazuna.UndecidedKind)
  /-- What a kind of line means, as `explain` prints it. -/
  | explain
  /-- The engine's version, which is the Gleam package's: `tazuna-engine` with no arguments prints it. -/
  | version
  /-- The run's `--timeout` passed, or a solver ran past the wall-clock safety net of ten minutes per question, before
  every target was done: the lines before this one are the ones a run without either prints for the finished targets,
  and this line lists the targets left. Which targets finish depends on the machine; what a printed line says does
  not. -/
  | unfinished
  /-- A target's verdict as the run leaves it: the kind its lines in the last stage that took it give it. A command
  ends with one such line per target a stage it ran judged, after every other line, and none for a target `--only`
  kept only some lines of or the run left unfinished. -/
  | final

namespace Tazuna

def InternalKind.all : List InternalKind := [.invalidIr, .convert, .engine]

theorem InternalKind.mem_all (k : InternalKind) : k ∈ InternalKind.all := by cases k <;> simp [InternalKind.all]

def InternalKind.name : InternalKind → String
  | .invalidIr => "invalidIr"
  | .convert => "convert"
  | .engine => "engine"

def UsageKind.all : List UsageKind := [.arguments, .system]

theorem UsageKind.mem_all (k : UsageKind) : k ∈ UsageKind.all := by cases k <;> simp [UsageKind.all]

def UsageKind.name : UsageKind → String
  | .arguments => "arguments"
  | .system => "system"

/-- What a command's run comes to, by its worst line: the exit code. -/
inductive Exit : Type
  | ok | undecided | violation | unfinished | usage | internal

/-- Undecided ranks below a violation: one violated line decides the run. An unfinished run ranks above both, as its
lines leave targets out: a violation it printed still stands, but no line speaks for the targets it left. -/
def Exit.code : Exit → UInt32
  | .ok => 0
  | .violation => 1
  | .undecided => 2
  | .usage => 3
  | .internal => 4
  | .unfinished => 5

def Exit.rank : Exit → Nat
  | .ok => 0
  | .undecided => 1
  | .violation => 2
  | .unfinished => 3
  | .usage => 4
  | .internal => 5

/-- The worse of two outcomes. -/
def Exit.max (a b : Exit) : Exit := if a.rank < b.rank then b else a

def FaultKind.all : List FaultKind := [.invariant, .ensures, .cascadeLimit, .invalidEffect]

theorem FaultKind.mem_all (k : FaultKind) : k ∈ FaultKind.all := by cases k <;> simp [FaultKind.all]

def FaultKind.name : FaultKind → String
  | .invariant => "invariant"
  | .ensures => "ensures"
  | .cascadeLimit => "cascadeLimit"
  | .invalidEffect => "invalidEffect"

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
def Ir.Inadmissible.fields : Ir.Inadmissible → List (String × Json)
  | .callers => [("cause", Json.str "callers")]
  | .rules rs => [("cause", Json.str "rules"), ("rules", namesJson rs)]

/-- Why a step refuses an input, as fields: `cause` and, for an answer that breaks its query's ensures, `rules`. -/
def Ir.NotEnabled.fields : Ir.NotEnabled → List (String × Json)
  | .unmatched => [("cause", Json.str "unmatched")]
  | .answerBreaks rs => [("cause", Json.str "answerBreaks"), ("rules", namesJson rs)]
  | .clockBackwards => [("cause", Json.str "clockBackwards")]
  | .timerNotDue => [("cause", Json.str "timerNotDue")]
  | .timerLate => [("cause", Json.str "timerLate")]

/-- What a fault names, as fields beside its kind. -/
def Ir.Fault.fields : Ir.Fault → List (String × Json)
  | .invariant bs => [("rules", Json.arr ((Ir.InvariantRule.set bs).map (·.json)).toArray)]
  | .ensures c rs => [("command", Json.str c), ("rules", namesJson rs)]
  | .cascadeLimit => []
  | .invalidEffect n (.inadmissible w) => [("request", Json.str n)] ++ w.fields
  | .invalidEffect n .unlisted => [("request", Json.str n), ("cause", Json.str "unlisted")]
  | .invalidEffect n .undeclared => [("request", Json.str n), ("cause", Json.str "undeclared")]

/-- A step's outcome as an output line shows it: a tag and its fields. An answer's value shows on its out line. -/
def Ir.Outcome.json : Ir.Outcome → Json
  | .accepted => .mkObj [("tag", Json.str "accepted")]
  | .answered _ => .mkObj [("tag", Json.str "answered")]
  | .rejected _ => .mkObj [("tag", Json.str "rejected")]
  | .invalid w => .mkObj ([("tag", Json.str "invalid")] ++ w.fields)
  | .refused w => .mkObj ([("tag", Json.str "refused")] ++ w.fields)
  | .fault f => .mkObj ([("tag", Json.str "fault"), ("fault", Json.str f.kind.name)] ++ f.fields)

end

def TestKind.all : List TestKind := [.passed, .changed, .written, .badStep]

theorem TestKind.mem_all (k : TestKind) : k ∈ TestKind.all := by cases k <;> simp [TestKind.all]

def TestKind.name : TestKind → String
  | .passed => "passed"
  | .changed => "changed"
  | .written => "written"
  | .badStep => "badStep"

def ProveKind.all : List ProveKind :=
  [.proved, .withinBounds, .violated, .unproved, .unreachable, .unreachableWithinBounds]

theorem ProveKind.mem_all (k : ProveKind) : k ∈ ProveKind.all := by cases k <;> simp [ProveKind.all]

def ProveKind.name : ProveKind → String
  | .proved => "proved"
  | .withinBounds => "withinBounds"
  | .violated => "violated"
  | .unproved => "unproved"
  | .unreachable => "unreachable"
  | .unreachableWithinBounds => "unreachableWithinBounds"

def SearchKind.all : List SearchKind := [.reached, .unreached, .violated, .unsettled]

theorem SearchKind.mem_all (k : SearchKind) : k ∈ SearchKind.all := by cases k <;> simp [SearchKind.all]

def SearchKind.name : SearchKind → String
  | .reached => "reached"
  | .unreached => "unreached"
  | .violated => "violated"
  | .unsettled => "unsettled"

def ExploreKind.all : List ExploreKind := [.reached, .unreached, .violated, .notViolated, .pairReached, .pairUnseen, .covered]

theorem ExploreKind.mem_all (k : ExploreKind) : k ∈ ExploreKind.all := by cases k <;> simp [ExploreKind.all]

def ExploreKind.name : ExploreKind → String
  | .reached => "reached"
  | .unreached => "unreached"
  | .violated => "violated"
  | .notViolated => "notViolated"
  | .pairReached => "pairReached"
  | .pairUnseen => "pairUnseen"
  | .covered => "covered"

def UndecidedKind.all : List UndecidedKind := [.unknown, .limit]

theorem UndecidedKind.mem_all (k : UndecidedKind) : k ∈ UndecidedKind.all := by cases k <;> simp [UndecidedKind.all]

def UndecidedKind.name : UndecidedKind → String
  | .unknown => "unknown"
  | .limit => "limit"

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
  | explain => "Explain.kind"
  | version => "Engine.version"
  | unfinished => "Run.unfinished"
  | final => "Target.final"

def all : List Kind :=
  InternalKind.all.map internal ++ UsageKind.all.map usage ++ Restricted.all.map restricted ++ Ir.Illegal.all.map illegal ++ [checkPassed] ++ FaultKind.all.map fault ++ TestKind.all.map test ++
    [verifyPassed, verifyDiffers, traceInvalid] ++ ProveKind.all.map prove ++
    SearchKind.all.map search ++ ExploreKind.all.map explore ++ UndecidedKind.all.map undecided ++ [explain, version, unfinished, final]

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

/-- Whether test/e2e has a case of the kind. A Restricted kind the converter reports has its unit test in
gleam/test/convert_test.gleam instead, one per kind of the launcher's generated table; a converter bug has no input that
reaches it. -/
def e2e : Kind → Bool
  | restricted k => k.byEngine
  | internal .convert | internal .engine => false
  | internal .invalidIr | usage _ | illegal _ | checkPassed | fault _ | test _ | verifyPassed | verifyDiffers | traceInvalid | prove _
  | search _ | explore _ | undecided .unknown | undecided .limit
  | explain | version | unfinished | final => true

/-- The outcome a line of the kind gives its command; the command exits with its worst line's (`Exit.max`). -/
def exit : Kind → Exit
  | internal _ => .internal
  | usage _ => .usage
  | restricted _ | illegal _ | fault _ | verifyDiffers | traceInvalid => .violation
  | test .passed | test .written => .ok
  | test .changed | test .badStep => .violation
  | checkPassed | verifyPassed | explain | version => .ok
  | prove .proved | prove .withinBounds | prove .unreachable | prove .unreachableWithinBounds => .ok
  | prove .violated => .violation
  | prove .unproved => .undecided
  | search .reached | search .unreached => .ok
  | search .violated => .violation
  | search .unsettled => .undecided
  | explore .reached | explore .unreached | explore .notViolated | explore .pairReached | explore .pairUnseen
  | explore .covered => .ok
  | explore .violated => .violation
  | undecided _ => .undecided
  | unfinished => .unfinished
  | final => .ok

end Kind

end Tazuna
