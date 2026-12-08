import Tazuna.Cli.Output
import Tazuna.Smt.Prove
import Std.Sync.Semaphore

namespace Tazuna.Cli

open Tazuna.Smt

def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

/-- A job of the solver pool: its argument and its work. A job whose pure work is its point (building a depth) takes
what it builds from as its argument: a job closed over it would have that work floated out of the job by the compiler,
onto the thread that makes the jobs. -/
abbrev Job := Nat × (Nat → IO Unit)

def Job.of {α : Type} (f : IO α) : IO (Job × IO.Ref (Option α)) := do
  let r ← IO.mkRef none
  pure ((0, fun _ => do r.set (some (← f))), r)

/-- Runs the jobs on `jobs` workers. False where a question ran past the solver's safety net: then every job stopped,
and the internal line that says so is printed. -/
def runAll (solver : Solver) (jobs : { n : Nat // 0 < n }) (xs : Array Job) : CliM Bool := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    repeat
      if ← solver.overran.get then break
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < xs.size then
        try xs[i].2 xs[i].1
        catch e => if ← solver.overran.get then break else throw e
      else break
  let tasks ← (List.range jobs.1).mapM fun _ => IO.asTask worker (prio := .dedicated)
  while !(← tasks.allM fun t => IO.hasFinished t) && !(← solver.overran.get) do
    IO.sleep 20
  if ← solver.overran.get then
    solver.drain
    internal overranMessage
    return false
  for t in tasks do
    match ← IO.wait t with
    | .ok () => pure ()
    | .error e => throw e
  return true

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
