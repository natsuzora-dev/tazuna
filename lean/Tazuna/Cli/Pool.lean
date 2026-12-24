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

/-- A question: what the cache keeps of it with the answer, or what to build to send it. -/
inductive Asked where
  | known (e : Entry) (a : Smt.Answer)
  | send (r : Request)

/-- What a job's questions came to, and what the cache is to keep of each it took the answer of, in their order. -/
structure Came where
  answer : Smt.Answer
  entries : List (Option Entry)

/-- Asks the questions in order from where `f` stands. -/
def askFirsts (solver : Solver) : List Asked → Firsts → IO Came
  | [], f => pure ⟨f.answer, []⟩
  | _, .decided a => pure ⟨a, []⟩
  | q :: rest, f => do
    let (a, e) ← match q with
      | .known e a => do solver.count e.scripts; pure (a, some e)
      | .send r => solver.send r.prefixed
    let c ← askFirsts solver rest (f.add a)
    return { c with entries := e :: c.entries }

/-- Whether the known answers do not decide the questions. -/
def sends : List Asked → Firsts → Bool
  | [], _ | _, .decided _ => false
  | .known _ a :: rest, f => sends rest (f.add a)
  | .send _ :: _, _ => true

/-- The shape of a tree of jobs. -/
inductive Jobs where
  | none
  | one
  | both (l r : Jobs)

/-- One value per job of a tree of jobs, in that job's place. -/
inductive Jobs.Each (β : Type) : Jobs → Type where
  | none : Jobs.Each β .none
  | one (b : β) : Jobs.Each β .one
  | both {l r : Jobs} (x : Jobs.Each β l) (y : Jobs.Each β r) : Jobs.Each β (.both l r)

/-- Takes `f` of each value in the jobs' order, left to right. -/
def Jobs.Each.mapM {β γ : Type} (f : β → IO γ) : {t : Jobs} → Jobs.Each β t → IO (Jobs.Each γ t)
  | _, .none => pure .none
  | _, .one b => .one <$> f b
  | _, .both x y => return .both (← x.mapM f) (← y.mapM f)

def Jobs.Each.allM {β : Type} (p : β → IO Bool) : {t : Jobs} → Jobs.Each β t → IO Bool
  | _, .none => pure true
  | _, .one b => p b
  | _, .both x y => do if ← x.allM p then y.allM p else pure false

/-- Lists of questions, each list a job asked in order (`askFirsts`), and what their answers make together: `read`
takes a tree of answers of the shape of the tree of questions, so each answer is read in its own job's place.
`Asks.run` takes the known answers and reads the answers on its own thread, so a pool thread gets only requests
and answers, builds the scripts from the requests, and reaches no IR value: Lean's runtime marks all that a
task reaches as shared between threads, and every later reference count change on a marked value takes a slow path,
which explore, run after prove on the same IR, would pay. -/
structure Asks (α : Type) where
  jobs : Jobs
  qs : jobs.Each (List Asked)
  read : jobs.Each Came → α

instance : Applicative Asks where
  pure a := ⟨.none, .none, fun _ => a⟩
  map f x := ⟨x.jobs, x.qs, f ∘ x.read⟩
  seq f x :=
    let x := x ()
    ⟨.both f.jobs x.jobs, .both f.qs x.qs, fun | .both a b => f.read a (x.read b)⟩

def Asks.one (q : Asked) : Asks (Smt.Answer × Option Entry) := ⟨.one, .one [q], fun | .one a => (a.answer, a.entries.head?.join)⟩

/-- Questions asked in order, each with what it is about, up to one that decides: the answer, and what the cache is to keep of each
that was taken. -/
def Asks.first {κ : Type} (qs : List (κ × Asked)) : Asks (Smt.Answer × List (κ × Option Entry)) :=
  ⟨.one, .one (qs.map (·.2)), fun | .one a => (a.answer, (qs.map (·.1)).zip a.entries)⟩

/-- One `Asks` per item of the list, whose results make a list in the items' order. -/
def Asks.all {α β ε : Type} (f : α → Asks (Except ε β)) : List α → Asks (Except ε (List β))
  | [] => pure (.ok [])
  | x :: xs => (fun y ys => return (← y) :: (← ys)) <$> f x <*> Asks.all f xs

/-- One `Asks` per item of the list, each read as the item it was made for. -/
def Asks.each {α ε : Type} {β : α → Type} : (xs : List α) → (f : (x : α) → x ∈ xs → Asks (Except ε (β x))) → Asks (Except ε (PerItem β xs))
  | [], _ => pure (.ok .nil)
  | x :: xs, f => (fun y ys => return .cons (← y) (← ys)) <$> f x List.mem_cons_self <*>
      Asks.each xs fun x hx => f x (List.mem_cons_of_mem _ hx)

/-- Asks the questions on `jobs` workers, and gives what their answers came to; none where a question ran past the
solver's safety net (`awaitPool`). The error of the first failed job in the jobs' order is thrown once every job finished. -/
def Asks.run {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (b : Asks α) : CliM (Option α) := do
  let pool : Pool := ⟨← Std.Semaphore.new jobs.1, solver⟩
  let ts ← b.qs.mapM fun qs => do
    let ask := askFirsts solver qs (.open none)
    if sends qs (.open none) then pool.start ask else return Task.pure (← ask.toBaseIO)
  unless ← awaitPool solver (ts.allM fun t => IO.hasFinished t) do return none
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

end Tazuna.Cli
