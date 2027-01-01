import Tazuna.Keep.Key
import Tazuna.Keep.Store
import Tazuna.Prove.Plan
import Tazuna.Prove.Run
import Tazuna.Z3
import Tazuna.Version

/-! Runs a plan on several z3 at once. Each takes the next question that nobody has taken. A question that has the
formulas of another waits for that one's answer. Which z3 is given a question, and which is done first, changes
nothing: each question starts with `(reset)`, and the answers of a round are put in the order of its questions.

What is answered with `proved` has a proof, as `Answered.Given` asks of whoever runs a plan, for it comes from one of
three places: `glance?` (`proof_of_glance`), a file that is read again (`Kept.recall_proof`), or `prove` with a z3 that
runs (`proof_of_proved`). -/

namespace Tazuna.Keep

open Tazuna.Prove
open Tazuna.Questions (Question)
open Tazuna.Questions.Question (Way)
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

structure Settled extends Answered where
  note : Note

/-- One z3, and since when it works on what it was sent last. -/
structure Worker where
  solver : Solver
  since : IO.Ref (Option Nat)
  stop : IO Unit

def Worker.of (z : Z3.Running) : IO Worker := do
  let since ← IO.mkRef none
  return { since, stop := z.stop
           solver := { send := fun s => do since.set (some (← IO.monoMsNow)); z.send s
                       line := z.line
                       lineEnd := Z3.Running.lineEnd } }

structure Crew where
  workers : Array Worker
  limits : Limits := {}
  store : Store
  /-- all that an answer depends on, but for the question -/
  under : String

def ask (c : Crew) (w : Worker) (q : Question) (said : Smt.Said (q.us.question q.breaks)) (led : Bool := false) :
    IO (Outcome q.us q.breaks × Note × Kept) := do
  let ((how, cost), script) ← try w.solver.run c.limits (prove c.limits q.us q.breaks said led) finally w.since.set none
  return (how, { source := .asked, cost }, keep how script)

/-- The answer that is kept, or a new one. -/
private def answer (c : Crew) (w : Worker) (q : Question) (way : Way q) (said : Smt.Said (q.us.question q.breaks))
    (kept : Option Kept) : IO (Outcome q.us q.breaks × Note × Kept) := do
  if let some k := kept then
    if let some how := k.recall q said then return (how, { source := .kept }, k)
  ask c w q said way.lead.isSome

/-- The answer that others with the same formulas wait for. -/
private def fresh (c : Crew) (w : Worker) (q : Question) (way : Way q) (said : Smt.Said (q.us.question q.breaks))
    (key : String) (promise : IO.Promise (Option Kept)) : IO (Outcome q.us q.breaks × Note) := do
  let (how, note, k) ← try answer c w q way said (← c.store.left key) catch e =>
    promise.resolve none
    throw e
  promise.resolve (some k)
  if note.source == .asked then c.store.leave key k
  return (how, note)

/-- One way to try a question, as far as this z3 comes with it: the answer, or whom to wait for. -/
private def try_ (c : Crew) (w : Worker) (q : Question) (way : Way q) (no : q.Denied) :
    IO ((Outcome q.us q.breaks × Note) ⊕ (Smt.Said (q.us.question q.breaks) × Task (Option Kept))) := do
  let said := way.said no
  if let some how := glance? said then return .inl (how, { source := .glance })
  let key := key c.under said
  match ← c.store.turn key with
  | .another t => return .inr (said, t)
  | .mine promise => return .inl (← fresh c w q way said key promise)

/-- With what was picked for it, also before. -/
private def settled {q : Question} (way : Way q) (how : Outcome q.us q.breaks) (note : Note) : Settled :=
  { q, note, less := way.less
    how := match how with
      | .proved picks => .proved (way.lead.elim [] id ++ picks)
      | .noProof how => .noProof how }

/-- Answers it, or says who does. Where less than all that is given is tried, whoever has the same formulas waits here:
the one who answers waits for nobody. -/
private def settle (c : Crew) (w : Worker) (q : Question) (lead : Option Questions.Lead) :
    IO (Settled ⊕ Task (Option Kept)) := do
  let no := q.claim.denied ()
  let (before, last) := q.ways lead
  for way in before do
    let (how, note) ← match ← try_ c w q way no with
      | .inl a => pure a
      | .inr (said, t) => answer c w q way said (← IO.wait t) >>= fun (how, note, _) => pure (how, note)
    unless how matches .noProof (.gaveUp _) do return .inl (settled way how note)
  match ← try_ c w q last no with
  | .inl (how, note) => return .inl (settled last how note)
  | .inr (_, t) => return .inr t

/-- The order in which they are taken: the first about each move, then the second about each. Those about one move
share what is made for them, and who came next would wait while it is made. -/
private def turns (qs : Array Ask) : Array (Nat × Ask) := Id.run do
  let mut turns := #[]
  let mut before : Option (RuleOf × String) := none
  let mut nth := 0
  for h : i in [0:qs.size] do
    let q := qs[i].q
    let move := (q.rule, q.cause.text)
    nth := if before.any (fun b => b.1.who == move.1.who && b.2 == move.2) then nth + 1 else 0
    before := some move
    turns := turns.push (nth, i, qs[i])
  return (turns.toList.mergeSort (·.1 ≤ ·.1)).toArray.map (·.2)

/-- Takes questions until none is left, and then those that others answered. -/
private def work (c : Crew) (w : Worker) (qs : Array (Nat × Ask)) (next : IO.Ref Nat) : IO (Array (Nat × Settled)) := do
  let mut done := #[]
  let mut later := #[]
  for _ in qs do
    let some (i, ask) := qs[← next.modifyGet fun n => (n, n + 1)]? | break
    match ← settle c w ask.q ask.lead with
    | .inl a => done := done.push (i, a)
    | .inr t => later := later.push (i, ask, t)
  for (i, ⟨q, lead⟩, t) in later do
    let way := (q.ways lead).2
    let (how, note, _) ← answer c w q way (way.said (q.claim.denied ())) (← IO.wait t)
    done := done.push (i, settled way how note)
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
def answers (c : Crew) (qs : List Ask) : IO (List Settled) := do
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
