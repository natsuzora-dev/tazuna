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

/-- Starts a job on the pool, `run` on `arg`. Its task holds the job's result once a permit was free and the job ran; it
holds the overrun's error where the solver overran before the job began. A job whose pure work is its point (building a
depth) takes what it builds from as its argument: a job closed over it would have that work floated out of the job by
the compiler, onto the thread that starts the jobs. -/
def Pool.start {α β : Type} (p : Pool) (arg : β) (run : β → IO α) : BaseIO (Task (Except IO.Error α)) := do
  let permit ← p.permits.acquire
  BaseIO.mapTask (prio := .dedicated) (fun _ => EIO.toBaseIO do
    try
      if ← p.solver.overran.get then throw (.userError overranMessage)
      run arg
    finally p.permits.release) permit.result!

/-- Jobs of the solver pool with what their results make together: starting the batch starts its jobs in order, and
its task holds their results, each job's by type. -/
structure Batch (α : Type) where
  start : Pool → BaseIO (Task (Except IO.Error α))

instance : Applicative Batch where
  pure a := ⟨fun _ => pure (.pure (.ok a))⟩
  seq f x := ⟨fun p => do
    let tf ← f.start p
    let tx ← (x ()).start p
    return tf.bind (sync := true) fun ef => tx.map (sync := true) fun ex => do return (← ef) (← ex)⟩

/-- One job, whose result the batch gives. -/
def Batch.one {α : Type} (j : IO α) : Batch α := ⟨(·.start () fun _ => j)⟩

/-- The jobs, whose results make an array in their order. -/
def Batch.all {α : Type} (js : Array (IO α)) : Batch (Array α) :=
  js.foldl (fun b j => Array.push <$> b <*> Batch.one j) (pure #[])

/-- One batch per item of `xs`, made with the item's place from `start`: their results make a list in the items'
order, each read as the item it was made for (`g y = k x`), so the list is the items' by type. -/
def Batch.each {α β γ ε : Type} (g : β → γ) (k : α → γ)
    (f : Nat → (x : α) → Batch (Except ε {y : β // g y = k x})) :
    (xs : List α) → (start : Nat := 0) → Batch (Except ε {ys : List β // ys.map g = xs.map k})
  | [], _ => pure (.ok ⟨[], rfl⟩)
  | x :: xs, i =>
    (fun e es => do
      let ⟨y, hy⟩ ← e
      let ⟨ys, hys⟩ ← es
      pure ⟨y :: ys, by simp [hy, hys]⟩) <$> f i x <*> Batch.each g k f xs (i + 1)

/-- Runs the batch's jobs on `jobs` workers, and gives what they came to. None where a question ran past the solver's
safety net: then no job starts after it, and the internal line that says so is printed. -/
def runAll {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (b : Batch α) : CliM (Option α) := do
  let t ← b.start ⟨← Std.Semaphore.new jobs.1, solver⟩
  while !(← IO.hasFinished t) && !(← solver.overran.get) do
    IO.sleep 20
  if ← solver.overran.get then
    solver.drain
    internal overranMessage
    return none
  return some (← IO.ofExcept (← IO.wait t))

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
