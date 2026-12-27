import Tazuna.Cli.Output
import Tazuna.Smt.Prove
import Std.Sync.Semaphore

namespace Tazuna.Cli

open Tazuna.Smt

def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

/-- The solver pool: its workers' permits, which jobs take in the order they start, and the solver whose overrun stops
it. A job that waits on another job's run waits only on one started before it, which took its permit first. -/
structure Pool where
  permits : Std.Semaphore
  solver : Solver

/-- Starts a job on the pool. Its task holds the job's result once a permit was free and the job ran; it holds the
overrun's error where the solver overran before the job began. -/
def Pool.start {α : Type} (p : Pool) (run : IO α) : BaseIO (Task (Except IO.Error α)) := do
  let permit ← p.permits.acquire
  BaseIO.mapTask (prio := .dedicated) (fun _ => EIO.toBaseIO do
    try
      if ← p.solver.overran.get then throw (.userError overranMessage)
      run
    finally p.permits.release) permit.result!

/-- Waits until `done` holds, and says whether it did. Where a question ran past the solver's safety net it is false:
then no job starts after it, and the `System.error` line that says so is printed. -/
def awaitPool (solver : Solver) (done : IO Bool) : CliM Bool := do
  while !(← done) && !(← solver.overran.get) do
    IO.sleep 20
  if ← solver.overran.get then
    solver.drain
    emit (LineOf.systemError overranMessage)
    return false
  return true

/-- Questions asked in order, as they stand: decided by the first that has a model or does not read, with no question
after it asked; else open, with the first that has no answer (unknown, or a model Lean cannot read). -/
inductive Firsts where
  | decided (a : Smt.Answer)
  | open (first? : Option Smt.Answer)

def Firsts.add : Firsts → Smt.Answer → Firsts
  | .decided a, _ => .decided a
  | .open o, .unsat => .open o
  | .open _, .sat vs => .decided (.sat vs)
  | .open _, .failed out => .decided (.failed out)
  | .open o, a => .open (o <|> some a)

/-- What the questions came to together: the answer that decided; else the first with no answer; else unsat. -/
def Firsts.answer : Firsts → Smt.Answer
  | .decided a | .open (some a) => a
  | .open none => .unsat

/-- A question with its answer and how many scripts that took, or as it is to be sent. -/
inductive Asked where
  | known (scripts : Nat) (a : Smt.Answer)
  | send (r : Request) (first : {k? : Option Keyed // k? = r.firstKeyed?})

def Asked.of (solver : Solver) (r : Request) : IO Asked :=
  let first : {k? // k? = r.firstKeyed?} := ⟨_, rfl⟩
  return match ← solver.recallStages first.1 fun _ => r.prefixed with
  | some (a, scripts) => .known scripts a
  | none => .send r first

def askFirsts (solver : Solver) : List Asked → Firsts → IO Smt.Answer
  | [], f => pure f.answer
  | _, .decided a => pure a
  | q :: rest, f => do
    let a ← match q with
      | .known scripts a => do solver.count scripts; pure a
      | .send r first => askStages solver.runKeyed first.1 fun _ => r.prefixed
    askFirsts solver rest (f.add a)

def sends : List Asked → Firsts → Bool
  | [], _ | _, .decided _ => false
  | .known _ a :: rest, f => sends rest (f.add a)
  | .send .. :: _, _ => true

/-- Jobs of the solver pool with what their results make together: starting the batch starts its jobs in order, and
its task holds what they make, else the first error in the jobs' order: one a job threw, or else one a job found in an
answer. -/
structure Batch (α : Type) where
  start : Pool → BaseIO (Task (Except IO.Error (Except String α)))

instance : Applicative Batch where
  pure a := ⟨fun _ => pure (.pure (.ok (.ok a)))⟩
  seq f x := ⟨fun p => do
    let tf ← f.start p
    let tx ← (x ()).start p
    return tf.bind (sync := true) fun ef => tx.map (sync := true) fun ex => do
      let f ← ef
      let x ← ex
      return f <*> x⟩

def Batch.one {α : Type} (j : IO (Except String α)) : Batch α := ⟨(·.start j)⟩

/-- Questions asked in order up to one that decides, and what their answer together reads as. Where none is to be
sent, the job needs no worker and runs as the batch starts. -/
def Batch.first {α : Type} (qs : List Asked) (read : Smt.Answer → Except String α) : Batch α := ⟨fun p => do
  let job := read <$> askFirsts p.solver qs (.open none)
  if sends qs (.open none) then p.start job else return .pure (← job.toBaseIO)⟩

/-- The jobs, whose results make an array in their order. Each result joins the list of the results after it, which no
other value holds: pushed onto the array of the results before it, which the batch's earlier task holds, it would copy
that array. -/
def Batch.all {α : Type} (js : Array (IO (Except String α))) : Batch (Array α) :=
  List.toArray <$> js.foldr (fun j b => List.cons <$> Batch.one j <*> b) (pure [])

/-- Runs the batch's jobs on `jobs` workers, and gives what they came to; none where a question ran past the solver's
safety net (`awaitPool`) or an answer does not read. -/
def runAll {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (b : Batch α) : CliM (Option α) := do
  let t ← b.start ⟨← Std.Semaphore.new jobs.1, solver⟩
  unless ← awaitPool solver (IO.hasFinished t) do return none
  match ← IO.ofExcept (← IO.wait t) with
  | .ok a => return some a
  | .error m => stop m

def waitAll {α : Type} (ts : List (Task (Except IO.Error α))) : IO (List α) := do
  let rs ← ts.mapM fun t => (IO.wait t : IO _)
  rs.mapM IO.ofExcept

/-- `f ()` within one of the semaphore's permits. `f` is a function, so the work it does starts once the permit is
taken: a value would be computed before the call. -/
def withPermit {α : Type} (pool : Std.Semaphore) (f : Unit → α) : IO α := do
  IO.wait (← pool.acquire).result!
  let a := f ()
  pool.release
  return a

end Tazuna.Cli
