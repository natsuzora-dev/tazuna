import Tazuna.Cli.Output
import Tazuna.Smt.Prove
import Std.Sync.Semaphore

namespace Tazuna.Cli

open Tazuna.Smt

def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

/-- A job of the solver pool: its argument and its work, which gives an `α`. A job whose pure work is its point
(building a depth) takes what it builds from as its argument: a job closed over it would have that work floated out of
the job by the compiler, onto the thread that makes the jobs. -/
abbrev Job (α : Type) := Nat × (Nat → IO α)

def Job.of {α : Type} (f : IO α) : Job α := (0, fun _ => f)

/-- Runs the jobs `first`, then each group's jobs, on `jobs` workers, and gives each group with what its jobs came to, in
their order. None where a question ran past the solver's safety net: then every job stopped, and the internal line that
says so is printed. -/
def runAll {β : Type} {α : β → Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (first : Array (Job Unit))
    (groups : Array ((b : β) × Array (Job (α b)))) : CliM (Option (Array ((b : β) × Array (α b)))) := do
  let outs : Array ((b : β) × Array (Job (α b)) × IO.Ref (Array (Option (α b)))) ← groups.mapM fun ⟨b, js⟩ =>
    return ⟨b, js, ← IO.mkRef (Array.replicate js.size none)⟩
  let all : Array (Job Unit) := first ++ outs.flatMap fun ⟨_, js, out⟩ => js.mapIdx fun i (a, f) =>
    (a, fun a => do
      let v ← f a
      out.modify (·.set! i (some v)))
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      if ← solver.overran.get then break
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < all.size then
        try all[i].2 all[i].1
        catch e => if ← solver.overran.get then break else throw e
      else break
  let tasks ← (List.range jobs.1).mapM fun _ => IO.asTask worker (prio := .dedicated)
  while !(← tasks.allM fun t => IO.hasFinished t) && !(← solver.overran.get) do
    IO.sleep 20
  if ← solver.overran.get then
    solver.drain
    internal overranMessage
    return none
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => throw e
  -- Every worker took jobs until none was left, and none threw, so each job ran.
  let got ← outs.mapM fun ⟨b, _, out⟩ => return (Sigma.mk b ·) <$> (← out.get).mapM id
  match got.mapM id with
  | some rs => return some rs
  | none =>
    internal "a job of the solver pool never ran"
    return none

def waitAll {α : Type} (ts : List (Task (Except IO.Error α))) : IO (List α) := do
  let rs ← ts.mapM fun t => (IO.wait t : IO _)
  rs.mapM IO.ofExcept

def withPermit {α : Type} (pool : Std.Semaphore) (f : IO α) : IO α := do
  IO.wait (← pool.acquire).result!
  try f finally pool.release

/-- What the questions come to together: the first that has a model, with no question after it asked; else the first
that has no answer (unknown, or a model Lean cannot read); else unsat. A question with no script is unsat. -/
def answerAll (solver : Solver) (inputs : List String)
    (qs : List (List String × Thunk (Option TypedScript))) : IO (Except String Smt.Answer) :=
  go qs none
where
  go : List (List String × Thunk (Option TypedScript)) → Option Smt.Answer → IO (Except String Smt.Answer)
  | [], none => pure (.ok .unsat)
  | [], some a => pure (.ok a)
  | (name, q) :: rest, open? => do
    let key := directKey inputs name
    let answer ← match ← solver.cached key with
      | some (a, t) =>
        solver.count t
        pure (some a)
      | none => match q.get with
        | some q => some <$> solver.ask key q.script
        | none => pure none
    match answer with
    | none | some .unsat => go rest open?
    | some (.failed out) => pure (.error (solverFailed out))
    | some (.sat vs) => pure (.ok (.sat vs))
    | some a => go rest (open? <|> some a)

def allUnsat (solver : Solver) (inputs : List String)
    (qs : List (List String × Thunk (Option TypedScript))) : IO (Except String Bool) :=
  return (← answerAll solver inputs qs).map (· matches .unsat)

end Tazuna.Cli
