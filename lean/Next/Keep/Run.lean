import Next.Keep.Key
import Next.Keep.Store
import Next.Prove.Plan
import Next.Prove.Run
import Next.Z3
import Next.Version

/-! Runs a plan on several z3 at once. Each takes the next question that nobody has taken. A question that has the
formulas of another waits for that one's answer. Which z3 is given a question, and which is done first, changes
nothing: each question starts with `(reset)`, and the answers of a round are put in the order of its questions. -/

namespace Tazuna.Keep

open Tazuna.Prove
open Tazuna.Questions (Question)

/-- Where an answer came from. -/
inductive Source where
  /-- a glance was enough -/
  | glance
  | asked
  /-- another question had the same formulas, in this run or before it -/
  | kept
  deriving BEq

/-- How it was answered, for whoever measures. -/
structure Note where
  source : Source
  cost : Cost := {}
  nanoseconds : Nat := 0
  /-- how many of them went by in waiting for z3 -/
  waited : Nat := 0

structure Settled extends Answered where
  note : Note

/-- One z3, and since when it works on what it was sent last. -/
structure Worker where
  solver : Solver
  since : IO.Ref (Option Nat)
  /-- the nanoseconds in which it was waited for -/
  waited : IO.Ref Nat
  stop : IO Unit

/-- Wall time depends on the machine, so no answer may: a z3 that works for this long on one of its answers, far
past its own limit, ends the run. -/
def longest : Nat := 600000

def Worker.of (z : Z3.Running) : IO Worker := do
  let since ← IO.mkRef none
  let waited ← IO.mkRef 0
  return { since, waited, stop := z.stop
           solver := { send := fun s => do since.set (some (← IO.monoMsNow)); z.send s
                       line := do
                         let start ← IO.monoNanosNow
                         let l ← z.line
                         let took := (← IO.monoNanosNow) - start
                         waited.modify (· + took)
                         return l } }

structure Crew where
  workers : Array Worker
  limits : Limits := {}
  store : Store
  /-- all that an answer depends on, but for the question -/
  under : String

private def askThese (c : Crew) (w : Worker) (us : Ask.Unknowns) {ps : List (Core.Term us.tys .bool)}
    (test : Test us ps) (g : Core.Term us.tys .bool) (said : Smt.Said (Smt.All (us.question ps g))) :
    IO (Outcome us ps g × Cost × Kept) := do
  let ((how, cost), script) ← try w.solver.run c.limits (prove c.limits us test g said) finally w.since.set none
  return (how, cost, keep how cost.picks script)

def ask (c : Crew) (w : Worker) (q : Question) (no : q.Denies) (said : Smt.Said (Smt.All (q.us.question q.given q.goal))) :
    IO (Settled × Kept) := do
  let (how, cost, kept) ← no.isGoal ▸ askThese c w q.us (testOf q) no.goal (no.isGoal ▸ said)
  return ({ q, how, note := { source := .asked, cost } }, kept)

/-- The answer that is kept, or a new one. -/
private def answer (c : Crew) (w : Worker) (q : Question) (no : q.Denies) (said : Smt.Said (Smt.All (q.us.question q.given q.goal)))
    (kept : Option Kept) : IO (Settled × Kept × Bool) := do
  if let some k := kept then
    if let some how := k.recall q said then return ({ q, how, note := { source := .kept } }, k, false)
  let (a, k) ← ask c w q no said
  return (a, k, true)

/-- The answer that others with the same formulas wait for. -/
private def fresh (c : Crew) (w : Worker) (q : Question) (no : q.Denies) (said : Smt.Said (Smt.All (q.us.question q.given q.goal)))
    (key : String) (promise : IO.Promise (Option Kept)) : IO (Settled × Kept) := do
  let (a, k, new) ← try answer c w q no said (← c.store.left key) catch e =>
    promise.resolve none
    throw e
  promise.resolve (some k)
  if new then c.store.leave key k
  return (a, k)

/-- The answer where less than all that is given is enough for one. Whoever has the same formulas waits here: the one
who answers waits for nobody. -/
private def fromLess (c : Crew) (w : Worker) (q : Question) (no : q.Denies) (said : Smt.Said (Smt.All (q.us.question q.given q.goal))) :
    IO (Option Settled) := do
  if said.clash then return some { q, how := .proved, note := { source := .glance } }
  let key := key c.under said
  let (a, _) ← match ← c.store.turn key with
    | .another t => answer c w q no said (← IO.wait t) >>= fun (a, k, _) => pure (a, k)
    | .mine promise => fresh c w q no said key promise
  return if a.how matches .noProof (.gaveUp _) then none else some a

/-- Answers it, or says who does. -/
private def settle (c : Crew) (w : Worker) (q : Question) : IO (Settled ⊕ Task (Option Kept)) := do
  let start ← IO.monoNanosNow
  let waited ← w.waited.get
  let no := q.denied
  if (q.glance no).clash then return .inl { q, how := .proved, note := { source := .glance } }
  if let some said := q.askedLess no then
    if let some a ← fromLess c w q no said then
      return .inl { a with note.nanoseconds := (← IO.monoNanosNow) - start, note.waited := (← w.waited.get) - waited }
  let said := q.asked no
  if said.clash then return .inl { q, how := .proved, note := { source := .glance } }
  let key := key c.under said
  match ← c.store.turn key with
  | .another t => return .inr t
  | .mine promise =>
    let (a, _) ← fresh c w q no said key promise
    return .inl { a with note.nanoseconds := (← IO.monoNanosNow) - start, note.waited := (← w.waited.get) - waited }

/-- Takes questions until none is left, and then those that others answered. -/
private def work (c : Crew) (w : Worker) (qs : Array Question) (next : IO.Ref Nat) : IO (Array (Nat × Settled)) := do
  let mut done := #[]
  let mut later := #[]
  for _ in qs do
    let i ← next.modifyGet fun i => (i, i + 1)
    let some q := qs[i]? | break
    match ← settle c w q with
    | .inl a => done := done.push (i, a)
    | .inr t => later := later.push (i, q, t)
  for (i, q, t) in later do
    let no := q.denied
    let (a, _) ← answer c w q no (q.asked no) (← IO.wait t)
    done := done.push (i, a)
  return done

/-- Ends each z3 that works for too long, until told that all is done. Nobody waits for it: from then on it ends
nothing. -/
private def watch (c : Crew) (over : IO.Ref Bool) : IO Unit := do
  repeat
    if ← over.get then return
    let now ← IO.monoMsNow
    for w in c.workers do
      if (← w.since.get).any (· + longest < now) then w.stop
    IO.sleep 100

/-- All of these, answered, in their order. -/
def answers (c : Crew) (qs : List Question) : IO (List Settled) := do
  let qs := qs.toArray
  let next ← IO.mkRef 0
  let tasks ← c.workers.mapM fun w => IO.asTask (prio := .dedicated) do
    try work c w qs next catch e =>
      -- so the others take no more
      next.set qs.size
      throw e
  let mut all : Array (Option Settled) := .replicate qs.size none
  let ended ← tasks.mapM fun t => IO.wait t
  for e in ended do
    for (i, a) in ← IO.ofExcept e do all := all.setIfInBounds i (some a)
  all.toList.mapM fun
    | some a => return a
    | none => throw (.userError "a question was not answered")

/-- Runs a plan, and gives what it ends with and the notes of each round. -/
def runPlan {α : Type} (c : Crew) : Plan α → IO (α × List (List Settled))
  | .done a => return (a, [])
  | .ask qs k => do
      let as ← answers c qs
      let (a, rest) ← runPlan c (k (as.map (·.toAnswered)))
      return (a, as :: rest)

/-- With so many z3 started, and ended after. Answers are left in files where `files`. -/
def withCrew {α : Type} (jobs : Nat) (files : Bool) (limits : Limits) (f : Crew → IO α) : IO α := do
  let z3 ← Z3.beside
  let store ← Store.new (if files then some z3.digest else none)
  z3.run (max jobs 1) fun zs => do
    let c : Crew :=
      { workers := ← zs.mapM Worker.of, limits, store
        under := s!"{version} {z3.digest} {repr limits} {Solver.header limits}" }
    let over ← IO.mkRef false
    let _ ← IO.asTask (prio := .dedicated) (watch c over)
    try f c finally over.set true

end Tazuna.Keep
