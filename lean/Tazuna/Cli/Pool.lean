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

/-- Jobs of the solver pool with what their results make together: each job keeps its result in its own cell, which
`read` reads, so a result is read through the structure that made its job and no reader looks one up. `read` gives
none where a job never ran. -/
structure Batch (α : Type) where
  jobs : Array (Job Unit)
  read : IO (Option α)

instance : Applicative Batch where
  pure a := ⟨#[], pure (some a)⟩
  seq f x := let x := x (); ⟨f.jobs ++ x.jobs, do return (← f.read) <*> (← x.read)⟩

/-- The jobs, whose results make an array in their order. -/
def Batch.all {α : Type} (js : Array (Job α)) : IO (Batch (Array α)) := do
  let cells ← js.mapM fun _ => IO.mkRef (none : Option α)
  return ⟨(js.zip cells).map fun ((a, f), cell) => (a, fun a => do cell.set (some (← f a))),
    return (← cells.mapM (·.get)).mapM id⟩

/-- One job, whose result the batch reads. -/
def Batch.one {α : Type} (j : Job α) : IO (Batch α) := do
  let cell ← IO.mkRef (none : Option α)
  return ⟨#[(j.1, fun a => do cell.set (some (← j.2 a)))], cell.get⟩

/-- One batch per item of `xs`, made with the item's place from `start`: their results make a list in the items'
order, each read as the item it was made for (`g y = k x`), so the list is the items' by type. -/
def Batch.each {α β γ ε : Type} (g : β → γ) (k : α → γ)
    (f : Nat → (x : α) → IO (Batch (Except ε {y : β // g y = k x}))) :
    (xs : List α) → (start : Nat := 0) → IO (Batch (Except ε {ys : List β // ys.map g = xs.map k}))
  | [], _ => pure (pure (.ok ⟨[], rfl⟩))
  | x :: xs, i => do
    let b ← f i x
    let bs ← Batch.each g k f xs (i + 1)
    return (fun e es => do
      let ⟨y, hy⟩ ← e
      let ⟨ys, hys⟩ ← es
      pure ⟨y :: ys, by simp [hy, hys]⟩) <$> b <*> bs

/-- Runs the jobs `first`, then the batch's jobs, on `jobs` workers, and gives what the batch's jobs came to. None where
a question ran past the solver's safety net: then every job stopped, and the internal line that says so is printed. -/
def runAll {α : Type} (solver : Solver) (jobs : { n : Nat // 0 < n }) (first : Array (Job Unit)) (b : Batch α) :
    CliM (Option α) := do
  let all : Array (Job Unit) := first ++ b.jobs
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
  match ← b.read with
  | some r => return some r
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
