import Tazuna.Explore.Choose

/-! The runs `generate` writes. A mistake here gives poorer runs and never a false one: every run is run again from its
start before it is written. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- The most inputs of one kind tried for a step: fewer miss outcomes, and more take longer and find no more mistakes
of an implementation. -/
def mostTried : Nat := 60

/-- The inputs of a run of `length` steps from the node, or of fewer where no input takes place. -/
def chooseRun {v : ServiceV T} [Runnable v] (g : Ground v) (n : Node v) (before : Option InputKind) :
    (length : Nat) → StateT OutcomesAfter Random (List (Input v))
  | 0 => return []
  | length + 1 => do
    let outcomes ← get
    match (← chooseStep g mostTried (outcomes.at before) n).2 with
    | some s =>
      set ((s.options.foldl (fun outcomes o => outcomes.count before s.kind o.shows 0) outcomes).count before s.kind s.taken.shows 1)
      return s.taken.input :: (← chooseRun g s.taken.next (some s.kind) length)
    | none => return []

/-! How many runs and how long is a compromise with the time they take and the size of their files. No measure says that
these two are right: more or longer runs find more mistakes of an implementation, and a big service needs more of them
than a small one. -/

def runCount : Nat := 50

def runLength : Nat := 40

/-- The runs of a seed, and what their steps and the inputs tried for them show. A service's runs read nothing of
another's, so a service added to the spec changes none. -/
def runsOf {v : ServiceV T} [Runnable v] (g : Ground v) (seed : UInt64) : List (List (Input v)) × OutcomesAfter :=
  (((List.replicate runCount ()).mapM fun _ => chooseRun g (Node.init v) none runLength).run {}).run' seed |>.run

/-- The entries of `outcomes` whose count `keep` keeps, by input kind and by what the step shows, each with the kinds
before it, all kinds in the order of `kinds`. -/
def groups (kinds : List InputKind) (outcomes : OutcomesAfter) (keep : Nat → Bool) :
    List (InputKind × List BehaviorTarget × List (Option InputKind × Nat)) :=
  kinds.flatMap fun kind =>
    let entries := (none :: kinds.map some).flatMap fun before =>
      ((outcomes.at before kind).filter (keep ·.2)).map fun (shows, n) => (shows, before, n)
    (dedupBy (· == ·) (entries.map (·.1))).map fun shows => (kind, shows, (entries.filter (·.1 == shows)).map (·.2))

end Tazuna.Explore
