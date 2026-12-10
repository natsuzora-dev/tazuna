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

/-- A target's verdict, which the target's one line names: the answer the stages gave to whether a run breaks the
property or reaches the output kind. -/
inductive Tazuna.TargetKind : Type
  | holds
  | violated
  | undecided
  | unreachable
  | reached
  | notFound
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
  /-- verify ran out of the model's tries on a trace. -/
  | tryLimit
  /-- A target's one line. -/
  | target (k : Tazuna.TargetKind)
  | exploreCoverage
  | explainKind
  | engineVersion
  | budgetWithin
  | budgetOver
deriving DecidableEq

namespace Tazuna

enum_table InternalKind

enum_table UsageKind

/-- How a run ends, from the best exit to the worst: a run exits with the worst of its lines' exits. -/
inductive Exit : Type
  | ok | undecided | violation | usage | internal
deriving DecidableEq

def Exit.code : Exit → UInt32
  | .ok => 0
  | .violation => 1
  | .undecided => 2
  | .usage => 3
  | .internal => 4

def Exit.max (a b : Exit) : Exit := if a.ctorIdx < b.ctorIdx then b else a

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

ctor_tags Ir.Inadmissible

ctor_tags Ir.NotEnabled

ctor_tags Ir.Halt

ctor_tags Ir.Outcome

enum_table TestKind

enum_table TargetKind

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
  | tryLimit => "Undecided.tryLimit"
  | target k => "Target." ++ k.name
  | exploreCoverage => "Explore.coverage"
  | explainKind => "Explain.kind"
  | engineVersion => "Engine.version"
  | budgetWithin => "Budget.within"
  | budgetOver => "Budget.over"

def all : List Kind :=
  InternalKind.all.map internal ++ UsageKind.all.map usage ++ [buildFailed] ++ Restricted.all.map restricted ++ Ir.Illegal.all.map illegal ++ [checkPassed] ++ FaultKind.all.map fault ++ TestKind.all.map test ++
    [verifyPassed, verifyDiffers, traceInvalid, tryLimit] ++ TargetKind.all.map target ++
    [exploreCoverage, explainKind, engineVersion, budgetWithin, budgetOver]

theorem mem_all (k : Kind) : k ∈ all := by
  cases k with
  | internal k => simp [all, InternalKind.mem_all]
  | usage k => simp [all, UsageKind.mem_all]
  | restricted k => simp [all, Restricted.mem_all]
  | illegal k => simp [all, Ir.Illegal.mem_all]
  | fault k => simp [all, FaultKind.mem_all]
  | test k => simp [all, TestKind.mem_all]
  | target k => simp [all, TargetKind.mem_all]
  | _ => simp [all]

end Kind

end Tazuna
