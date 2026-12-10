import Tazuna.Semantics.Step
import Tazuna.Enum
import Tazuna.Ir.Restricted
import Tazuna.Cli.LineField

inductive Tazuna.TestKind : Type
  | passed
  | changed
  | written
  | badStep
  /-- A step of the scenario faulted. -/
  | fault
deriving DecidableEq

inductive Tazuna.VerifyKind : Type
  | passed
  | differs
  /-- A line of the trace faulted. -/
  | fault
  | invalid
  /-- verify ran out of the model's tries on the trace. -/
  | undecided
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

inductive Tazuna.UsageKind : Type
  | arguments
  | system
deriving DecidableEq

/-- A kind of output line. What each kind means, what to do on it, its exit code, its standing, what backs it and
its fields are its row of `Kind.info`. -/
inductive Tazuna.Kind : Type
  /-- tazuna has a bug, or the engine reached a state its proofs or run-time checks rule out. -/
  | internalError
  | usage (k : Tazuna.UsageKind)
  | buildFailed
  /-- Gleam outside the spec subset, which the launcher reports before Lean sees the spec, or elaboration where meaning
  decides it. -/
  | restricted (k : Tazuna.Restricted)
  /-- The spec's structure breaks a rule. -/
  | illegal (k : Tazuna.Ir.Illegal)
  | checkPassed
  | test (k : Tazuna.TestKind)
  | verify (k : Tazuna.VerifyKind)
  /-- A target's one line. -/
  | target (k : Tazuna.TargetKind)
  | exploreCoverage
  | explainKind
  | budgetWithin
  | budgetOver
deriving DecidableEq

namespace Tazuna

/-- What a line is about, the first part of its kind's name. -/
inductive Prefix : Type
  | build | restricted | illegal | check | explore | test | verify | target | budget | usage | internal | explain
deriving DecidableEq

def Prefix.name : Prefix → String
  | .build => "Build"
  | .restricted => "Restricted"
  | .illegal => "Illegal"
  | .check => "Check"
  | .explore => "Explore"
  | .test => "Test"
  | .verify => "Verify"
  | .target => "Target"
  | .budget => "Budget"
  | .usage => "Usage"
  | .internal => "Internal"
  | .explain => "Explain"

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

ctor_tags Ir.Fault

ctor_tags Ir.Inadmissible

ctor_tags Ir.NotEnabled

ctor_tags Ir.Halt

ctor_tags Ir.Outcome

enum_table TestKind

enum_table VerifyKind

enum_table TargetKind

namespace Kind

/-- What a line of the kind is about, which its name starts with. -/
def «prefix» : Kind → Prefix
  | internalError => .internal
  | usage _ => .usage
  | buildFailed => .build
  | restricted _ => .restricted
  | illegal _ => .illegal
  | checkPassed => .check
  | test _ => .test
  | verify _ => .verify
  | target _ => .target
  | exploreCoverage => .explore
  | explainKind => .explain
  | budgetWithin | budgetOver => .budget

/-- What the line says of the thing its prefix names. -/
def suffix : Kind → String
  | internalError => "error"
  | usage k => k.name
  | buildFailed => "failed"
  | restricted k => k.name
  | illegal k => k.name
  | checkPassed => "passed"
  | test k => k.name
  | verify k => k.name
  | target k => k.name
  | exploreCoverage => "coverage"
  | explainKind => "kind"
  | budgetWithin => "within"
  | budgetOver => "over"

def name (k : Kind) : String := k.prefix.name ++ "." ++ k.suffix

def all : List Kind :=
  [internalError] ++ UsageKind.all.map usage ++ [buildFailed] ++ Restricted.all.map restricted ++ Ir.Illegal.all.map illegal ++ [checkPassed] ++ TestKind.all.map test ++
    VerifyKind.all.map verify ++ TargetKind.all.map target ++
    [exploreCoverage, explainKind, budgetWithin, budgetOver]

theorem mem_all (k : Kind) : k ∈ all := by
  cases k with
  | usage k => simp [all, UsageKind.mem_all]
  | restricted k => simp [all, Restricted.mem_all]
  | illegal k => simp [all, Ir.Illegal.mem_all]
  | test k => simp [all, TestKind.mem_all]
  | verify k => simp [all, VerifyKind.mem_all]
  | target k => simp [all, TargetKind.mem_all]
  | _ => simp [all]

end Kind

end Tazuna
