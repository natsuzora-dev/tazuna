import Tazuna.Keep.Key
import Tazuna.Keep.Store
import Tazuna.Prove.Plan
import Tazuna.Prove.Run
import Tazuna.Z3
import Tazuna.Version

/-! Runs a plan on several z3 at once. Each takes the next question that nobody has taken. A question that has the
formulas of another waits for that one's answer. Which z3 is given a question, and which is done first, changes
nothing: each question starts with `(reset)`, and the answers of a round are put in the order of its questions. -/

namespace Tazuna.Keep

open Tazuna.Prove
open Tazuna.Questions (Question)
open Tazuna.Meaning (RuleOf)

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
                         return l
                       lineEnd := Z3.Running.lineEnd } }

structure Crew where
  workers : Array Worker
  limits : Limits := {}
  store : Store
  /-- all that an answer depends on, but for the question -/
  under : String

private def askThese (c : Crew) (w : Worker) (us : Ask.Unknowns) (breaks : Core.Env Core.Run us.tys → Bool)
    (said : Smt.Said (us.question breaks)) (led : Bool) :
    IO (Outcome us breaks × Cost × Kept) := do
  let ((how, cost), script) ← try w.solver.run c.limits (prove c.limits us breaks said led) finally w.since.set none
  return (how, cost, keep how cost.picks script)

def ask (c : Crew) (w : Worker) (q : Question) (said : Smt.Said (q.us.question q.breaks)) :
    IO (Settled × Kept) := do
  let (how, cost, kept) ← askThese c w q.us q.breaks said q.lead.isSome
  return ({ q, how, note := { source := .asked, cost } }, kept)

/-- The answer that is kept, or a new one. -/
private def answer (c : Crew) (w : Worker) (q : Question) (said : Smt.Said (q.us.question q.breaks))
    (kept : Option Kept) : IO (Settled × Kept × Bool) := do
  if let some k := kept then
    if let some how := k.recall q said then return ({ q, how, note := { source := .kept } }, k, false)
  let (a, k) ← ask c w q said
  return (a, k, true)

/-- The answer that others with the same formulas wait for. -/
private def fresh (c : Crew) (w : Worker) (q : Question) (said : Smt.Said (q.us.question q.breaks))
    (key : String) (promise : IO.Promise (Option Kept)) : IO (Settled × Kept) := do
  let (a, k, new) ← try answer c w q said (← c.store.left key) catch e =>
    promise.resolve none
    throw e
  promise.resolve (some k)
  if new then c.store.leave key k
  return (a, k)

/-- With what was picked for it, also before. -/
private def leading (q : Question) (less : Bool) (a : Settled) (k : Kept) : Settled :=
  let before := (q.lead.filter (·.less == less)).elim [] (·.picks)
  { a with lead := { less, picks := before ++ match k with | .proof picks _ => picks | _ => [] } }

/-- The answer where less than all that is given is enough for one. Whoever has the same formulas waits here: the one
who answers waits for nobody. -/
private def fromLess (c : Crew) (w : Worker) (q : Question) (said : Smt.Said (q.us.question q.breaks)) :
    IO (Option Settled) := do
  if said.clash then return some (leading q true { q, how := .proved, note := { source := .glance } } (.proof [] ""))
  let key := key c.under said
  let (a, k) ← match ← c.store.turn key with
    | .another t => answer c w q said (← IO.wait t) >>= fun (a, k, _) => pure (a, k)
    | .mine promise => fresh c w q said key promise
  return if a.how matches .noProof (.gaveUp _) then none else some (leading q true a k)

/-- Answers it, or says who does. -/
private def settle (c : Crew) (w : Worker) (q : Question) : IO (Settled ⊕ Task (Option Kept)) := do
  let start ← IO.monoNanosNow
  let waited ← w.waited.get
  let no := q.claim.denied ()
  if let some said := q.askedLess no then
    if let some a ← fromLess c w q said then
      return .inl { a with note.nanoseconds := (← IO.monoNanosNow) - start, note.waited := (← w.waited.get) - waited }
  let said := q.asked no
  if said.clash then return .inl (leading q false { q, how := .proved, note := { source := .glance } } (.proof [] ""))
  let key := key c.under said
  match ← c.store.turn key with
  | .another t => return .inr t
  | .mine promise =>
    let (a, k) ← fresh c w q said key promise
    return .inl { leading q false a k with note.nanoseconds := (← IO.monoNanosNow) - start, note.waited := (← w.waited.get) - waited }

/-- The order in which they are taken: the first about each move, then the second about each. Those about one move
share what is made for them, and who came next would wait while it is made. -/
private def turns (qs : Array Question) : Array (Nat × Question) := Id.run do
  let mut turns := #[]
  let mut before : Option (RuleOf × String) := none
  let mut nth := 0
  for h : i in [0:qs.size] do
    let q := qs[i]
    let move := (q.rule, q.cause.text)
    nth := if before.any (fun b => b.1.who == move.1.who && b.2 == move.2) then nth + 1 else 0
    before := some move
    turns := turns.push (nth, i, q)
  return (turns.toList.mergeSort (·.1 ≤ ·.1)).toArray.map (·.2)

/-- Takes questions until none is left, and then those that others answered. -/
private def work (c : Crew) (w : Worker) (qs : Array (Nat × Question)) (next : IO.Ref Nat) : IO (Array (Nat × Settled)) := do
  let mut done := #[]
  let mut later := #[]
  for _ in qs do
    let some (i, q) := qs[← next.modifyGet fun n => (n, n + 1)]? | break
    match ← settle c w q with
    | .inl a => done := done.push (i, a)
    | .inr t => later := later.push (i, q, t)
  for (i, q, t) in later do
    let no := q.claim.denied ()
    let (a, k, _) ← answer c w q (q.asked no) (← IO.wait t)
    done := done.push (i, leading q false a k)
  return done

/-- With each z3 ended that works for longer than this on one of its answers, in milliseconds: then the run ends too.
Wall time depends on the machine, so no answer may, and this has to be far past z3's own limit. -/
def watched {α : Type} (longest : Nat) (workers : Array Worker) (f : IO α) : IO α := do
  let over ← IO.mkRef false
  -- nobody waits for it: once all is done it ends nothing
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      if ← over.get then return
      let now ← IO.monoMsNow
      for w in workers do
        if (← w.since.get).any (· + longest < now) then w.stop
      IO.sleep 100
  try f finally over.set true

/-- All of these, answered, in their order. -/
def answers (c : Crew) (qs : List Question) : IO (List Settled) := do
  let qs := turns qs.toArray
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
    watched 600000 c.workers (f c)

end Tazuna.Keep
