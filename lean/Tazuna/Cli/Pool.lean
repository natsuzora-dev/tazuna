import Tazuna.Cli.Output
import Tazuna.Smt.Prove
import Std.Sync.Semaphore

namespace Tazuna.Cli

open Tazuna.Smt

def solverFailed (output : String) : String :=
  s!"the solver printed what does not read as an answer: {output.trimAscii}"

/-- The solver pool: its workers' permits, which jobs take in the order they start, and the solver, which stops
the pool once it is stopped. -/
structure Pool where
  permits : Std.Semaphore
  solver : Solver

/-- Starts a job on the pool. Its task holds the job's result once a permit was free and the job ran; it holds the
overrun's error where the solver was stopped before the job began. -/
def Pool.start {α : Type} (p : Pool) (run : IO α) : BaseIO (Task (Except IO.Error α)) := do
  let permit ← p.permits.acquire
  BaseIO.mapTask (prio := .dedicated) (fun _ => EIO.toBaseIO do
    try
      if ← p.solver.stopped.get then throw (.userError overranMessage)
      run
    finally p.permits.release) permit.result!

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

/-- A question with its answer, or as it is to be sent. -/
inductive Asked where
  | known (a : Smt.Answer)
  | send (r : Request)

def Asked.of (solver : Solver) (r : Request) : IO Asked :=
  return (← solver.recallStages r).elim (.send r) .known

def askFirsts (solver : Solver) : List Asked → Firsts → IO Smt.Answer
  | [], f => pure f.answer
  | _, .decided a => pure a
  | q :: rest, f => do
    let a ← match q with
      | .known a => pure a
      | .send r => askStages solver.runKeyed r
    askFirsts solver rest (f.add a)

def sends : List Asked → Firsts → Bool
  | [], _ | _, .decided _ => false
  | .known a :: rest, f => sends rest (f.add a)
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

/-- Runs the batch's jobs on `jobs` workers, and gives what they came to; none where a question ran past the solver's
safety net, which starts no further job and prints the `System.error` line that says so, or an answer does not read. -/
def runAll {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (b : Batch α) : CliM (Option α) := do
  let t ← b.start ⟨← Std.Semaphore.new jobs.1, solver⟩
  while !(← IO.hasFinished t) && !(← solver.stopped.get) do
    IO.sleep 20
  if ← solver.stopped.get then
    solver.drain
    emit (LineOf.systemError overranMessage)
    return none
  match ← IO.ofExcept (← IO.wait t) with
  | .ok a => return some a
  | .error m => stop m

end Tazuna.Cli
