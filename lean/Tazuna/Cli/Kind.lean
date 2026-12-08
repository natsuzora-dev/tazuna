import Tazuna.Semantics.Step
import Tazuna.Enum
import Tazuna.Ir.Restricted
import Tazuna.Cli.LineField

inductive Tazuna.FaultKind : Type
  | invariant | ensures | cascadeLimit | invalidEffect
deriving DecidableEq

inductive Tazuna.TestKind : Type
  | passed
  | changed
  | written
  | badStep
deriving DecidableEq

inductive Tazuna.ProveKind : Type
  | proved
  | withinBounds
  | violated
  | notViolated
  | unproved
  | unasked
  | unreachable
  | unreachableWithinBounds
  | notUnreachable
deriving DecidableEq

inductive Tazuna.SearchKind : Type
  | reached
  | unreached
  | violated
  | notViolated
deriving DecidableEq

inductive Tazuna.ExploreKind : Type
  | reached
  | unreached
  | violated
  | notViolated
  | pairReached
  | pairUnreached
  | inconclusive
  | coverage
deriving DecidableEq

inductive Tazuna.UndecidedKind : Type
  | unknown
  | unreadModel
  | tryLimit
deriving DecidableEq

inductive Tazuna.InternalKind : Type
  | invalidIr
  | convert
  | engine
deriving DecidableEq

inductive Tazuna.UsageKind : Type
  | arguments
  | system
deriving DecidableEq

/-- A kind of output line. What each kind means, what to do on it, its exit code, its standing, what backs it and
its fields are its row of `Kind.info`. -/
inductive Tazuna.Kind : Type
  | internal (k : Tazuna.InternalKind)
  | usage (k : Tazuna.UsageKind)
  | buildFailed
  /-- Gleam outside the spec subset, which the launcher reports before Lean sees the spec, or elaboration where meaning
  decides it. -/
  | restricted (k : Tazuna.Restricted)
  /-- The spec's structure breaks a rule. -/
  | illegal (k : Tazuna.Ir.Illegal)
  | checkPassed
  /-- A scenario or a trace made the spec fault. -/
  | fault (k : Tazuna.FaultKind)
  | test (k : Tazuna.TestKind)
  | verifyPassed
  | verifyDiffers
  | traceInvalid
  | prove (k : Tazuna.ProveKind)
  | search (k : Tazuna.SearchKind)
  | explore (k : Tazuna.ExploreKind)
  | undecided (k : Tazuna.UndecidedKind)
  | explainKind
  | engineVersion
  | budgetWithin
  | budgetOver
  | targetFinal
deriving DecidableEq

namespace Tazuna

enum_table InternalKind

enum_table UsageKind

inductive Exit : Type
  | ok | undecided | violation | usage | internal
deriving DecidableEq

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

/-- What a run's exit code tells its reader. -/
def Exit.meaning : Exit → String
  | .ok => "ok: every line is a success."
  | .violation => "violation: a line is a violation."
  | .undecided => "undecided: a line is not settled and none is a violation."
  | .usage => "usage: the command did not run as asked, or it had nothing to judge. The spec is not judged."
  | .internal => "internal: tazuna has a bug. A spec that reaches it has found one: report it."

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
