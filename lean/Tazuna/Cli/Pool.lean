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

/-- A question: its direct cache key, and its script, none where it has none, which counts as unsat. -/
abbrev Asked := String × Thunk (Option Script)

def cachedAnswer (solver : Solver) (key : String) : IO (Option Smt.Answer) := do
  let some (a, t) ← solver.cached key | return none
  solver.count t
  return some a

/-- The questions' answers the cache holds, taken in order from where `f` stands up to the first question it does not
hold and that has a script; that question and those after it are left, with their scripts made. -/
def cachedFirsts (solver : Solver) : List Asked → Firsts → IO (Firsts × List (String × Option Script))
  | [], f => pure (f, [])
  | _, .decided a => pure (.decided a, [])
  | qs@((key, q) :: rest), f => do
    match ← cachedAnswer solver key with
    | some a => cachedFirsts solver rest (f.add a)
    | none => match q.get with
      | none => cachedFirsts solver rest f
      | some _ => pure (f, qs.map fun (k, q) => (k, q.get))

/-- Asks the questions in order from where `f` stands, each from the cache where it holds the answer. -/
def askFirsts (solver : Solver) : List (String × Option Script) → Firsts → IO Smt.Answer
  | [], f => pure f.answer
  | _, .decided a => pure a
  | (key, s) :: rest, f => do
    let a? ← match ← cachedAnswer solver key with
      | some a => pure (some a)
      | none => s.mapM (solver.ask key)
    askFirsts solver rest (a?.elim f f.add)

/-- Lists of questions, each asked in order (`askFirsts`), and what their answers make together. `Asks.run` takes the
cached answers, makes the scripts and reads the answers on its own thread, so a pool thread gets only keys, scripts and
answers and reaches no IR value: Lean's runtime marks all that a task reaches as shared between threads, and every
later reference count change on a marked value takes a slow path, which explore, run after prove on the same IR,
would pay. -/
structure Asks (α : Type) where
  qs : Array (List Asked)
  read : Vector Smt.Answer qs.size → α

instance : Applicative Asks where
  pure a := ⟨#[], fun _ => a⟩
  map f x := ⟨x.qs, f ∘ x.read⟩
  seq f x :=
    let x := x ()
    ⟨f.qs ++ x.qs, fun v =>
      f.read ((v.take f.qs.size).cast (by simp only [Array.size_append]; omega))
        (x.read ((v.drop f.qs.size).cast (by simp only [Array.size_append]; omega)))⟩

def Asks.one (qs : List Asked) : Asks Smt.Answer := ⟨#[qs], fun v => v[0]⟩

/-- One `Asks` per item of `xs`, made with the item's place from `start`: their results make a list in the items'
order, each read as the item it was made for (`g y = k x`), so the list is the items' by type. -/
def Asks.each {α β γ ε : Type} (g : β → γ) (k : α → γ)
    (f : Nat → (x : α) → Asks (Except ε {y : β // g y = k x})) :
    (xs : List α) → (start : Nat := 0) → Asks (Except ε {ys : List β // ys.map g = xs.map k})
  | [], _ => pure (.ok ⟨[], rfl⟩)
  | x :: xs, i =>
    (fun e es => do
      let ⟨y, hy⟩ ← e
      let ⟨ys, hys⟩ ← es
      pure ⟨y :: ys, by simp [hy, hys]⟩) <$> f i x <*> Asks.each g k f xs (i + 1)

/-- Asks the questions on `jobs` workers, and gives what their answers came to; none where a question ran past the
solver's safety net (`awaitPool`). -/
def Asks.run {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (b : Asks α) : CliM (Option α) := do
  let pool : Pool := ⟨← Std.Semaphore.new jobs.1, solver⟩
  let ts ← (⟨b.qs, rfl⟩ : Vector _ b.qs.size).mapM fun qs => do
    match ← cachedFirsts solver qs (.open none) with
    | (f, []) => pure (Task.pure (.ok f.answer))
    | (f, rest) => pool.start (askFirsts solver rest f)
  unless ← awaitPool solver (ts.toArray.allM fun t => IO.hasFinished t) do return none
  return some (b.read (← ts.mapM fun t => do IO.ofExcept (← IO.wait t)))

/-- Jobs of the solver pool with what their results make together: starting the batch starts its jobs in order, and
its task holds their results, each job's by type. Search's jobs reach the IR (`Asks`), but search runs after explore. -/
structure Batch (α : Type) where
  start : Pool → BaseIO (Task (Except IO.Error α))

instance : Applicative Batch where
  pure a := ⟨fun _ => pure (.pure (.ok a))⟩
  seq f x := ⟨fun p => do
    let tf ← f.start p
    let tx ← (x ()).start p
    return tf.bind (sync := true) fun ef => tx.map (sync := true) fun ex => do return (← ef) (← ex)⟩

def Batch.one {α : Type} (j : IO α) : Batch α := ⟨(·.start j)⟩

/-- The jobs, whose results make an array in their order. Each result joins the list of the results after it, which no
other value holds: pushed onto the array of the results before it, which the batch's earlier task holds, it would copy
that array. -/
def Batch.all {α : Type} (js : Array (IO α)) : Batch (Array α) :=
  List.toArray <$> js.foldr (fun j b => List.cons <$> Batch.one j <*> b) (pure [])

/-- Runs the batch's jobs on `jobs` workers, and gives what they came to; none where a question ran past the solver's
safety net (`awaitPool`). -/
def runAll {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (b : Batch α) : CliM (Option α) := do
  let t ← b.start ⟨← Std.Semaphore.new jobs.1, solver⟩
  unless ← awaitPool solver (IO.hasFinished t) do return none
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

/-- Whether the questions, asked in order, are all unsat. -/
def allUnsat (solver : Solver) (inputs : List String) (qs : List (List String × Thunk (Option Script))) :
    IO (Except String Bool) := do
  let (f, rest) ← cachedFirsts solver (qs.map fun (name, q) => (directKey inputs name, q)) (.open none)
  return match ← askFirsts solver rest f with
    | .failed out => .error (solverFailed out)
    | a => .ok (a matches .unsat)

end Tazuna.Cli
