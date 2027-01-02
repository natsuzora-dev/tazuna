import Tazuna.Keep.Key
import Tazuna.Keep.Store
import Tazuna.Prove.Plan
import Tazuna.Prove.Run
import Tazuna.Z3
import Tazuna.Version

/-! Runs a plan on several z3 at once. Each takes the next question that nobody has taken. A question that has the
formulas of another waits for that one's answer. Which z3 is given a question, and which is done first, changes nothing:
each question starts with `(reset)`, and the answers of a round are put in the order of its questions.

What is answered with `proved` has a proof, as `Answered.Given` asks of whoever runs a plan, for it comes from one of
three places: `glance?` (`proof_of_glance`), a file that is read again (`Kept.recall_proof`), or `prove` with a z3 that
runs (`proof_of_proved`). -/

namespace Tazuna.Keep

open Tazuna.Prove
open Tazuna.Questions (Question)
open Tazuna.Meaning (RuleOf)

inductive Source where
  | glance
  | asked
  /-- another question had the same formulas, in this run or before it -/
  | kept
  deriving BEq

structure Note where
  source : Source
  cost : Cost := {}

structure Settled (left : List RuleOf) extends Answered left where
  note : Note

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

variable (c : Crew) (w : Worker) {q : Question} {left : List RuleOf}

private def answer (said : SaidOf q) (kept : Option Kept) : IO (Outcome q left × Note × Kept) := do
  if let some k := kept then
    if let some how := k.recall left said then return (how, { source := .kept }, k)
  let ((how, cost), script) ← try w.solver.run c.limits (prove c.limits said) finally w.since.set none
  return (how, { source := .asked, cost }, keep said how script)

private def fresh (said : SaidOf q) (key : String) (promise : IO.Promise (Option Kept)) : IO (Settled left) := do
  let (how, note, k) ← try answer c w said (← c.store.left key) catch e =>
    promise.resolve none
    throw e
  promise.resolve (some k)
  if note.source == .asked then c.store.leave key k
  return { q, how, note }

/-- Answers it, or says who does. -/
private def settle (q : Question) (left : List RuleOf) : IO (Settled left ⊕ Task (Option Kept)) := do
  let said := saidWithout q left
  if let some how := glance? said then return .inl { q, how, note := { source := .glance } }
  let key := key c.under said
  match ← c.store.turn key with
  | .another t => return .inr t
  | .mine promise => return .inl (← fresh c w said key promise)

/-- The order in which they are taken: the first about each move, then the second about each. Those about one move share
what is made for them, and who came next would wait while it is made. -/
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

private def work (left : List RuleOf) (qs : Array (Nat × Question)) (next : IO.Ref Nat) :
    IO (Array (Nat × Settled left)) := do
  let mut done := #[]
  let mut later := #[]
  for _ in qs do
    let some (i, q) := qs[← next.modifyGet fun n => (n, n + 1)]? | break
    match ← settle c w q left with
    | .inl a => done := done.push (i, a)
    | .inr t => later := later.push (i, q, t)
  for (i, q, t) in later do
    let (how, note, _) ← answer c w (saidWithout q left) (← IO.wait t)
    done := done.push (i, { q, how, note })
  return done

/-- In milliseconds. Wall time depends on the machine, so no answer may depend on this, and it has to be far past z3's own
limit. -/
private def longest : Nat := 10 * 60 * 1000

/-- Ends each z3 that works for longer than `most` milliseconds on one of its answers, and then the run ends too. -/
def watched {α : Type} (most : Nat) (workers : Array Worker) (f : IO α) : IO α := do
  let over ← IO.mkRef false
  -- nobody waits for it: once all is done it ends nothing
  let _ ← IO.asTask (prio := .dedicated) do
    repeat
      if ← over.get then return
      let now ← IO.monoMsNow
      for w in workers do
        if (← w.since.get).any (· + most < now) then w.stop
      IO.sleep 100
  try f finally over.set true

def answers (c : Crew) (left : List RuleOf) (qs : List Question) : IO (List (Settled left)) := do
  let qs := turns qs.toArray
  let next ← IO.mkRef 0
  let tasks ← c.workers.mapM fun w => IO.asTask (prio := .dedicated) do
    try work c w left qs next catch e =>
      -- so the others take no more
      next.set qs.size
      throw e
  let mut all : Array (Option (Settled left)) := .replicate qs.size none
  let ended ← tasks.mapM fun t => IO.wait t
  for e in ended do
    for (i, a) in ← IO.ofExcept e do all := all.setIfInBounds i (some a)
  all.toList.mapM fun
    | some a => return a
    | none => throw (.userError "a question was not answered")

def runPlan {α : Type} (c : Crew) : Plan α → IO (α × List ((left : List RuleOf) × List (Settled left)))
  | .done a => return (a, [])
  | .ask left qs k => do
      let as ← answers c left qs
      let (a, rest) ← runPlan c (k (as.map (·.toAnswered)))
      return (a, ⟨left, as⟩ :: rest)

def withCrew {α : Type} (jobs : Nat) (files : Bool) (limits : Limits) (f : Crew → IO α) : IO α := do
  let z3 ← Z3.beside
  let store ← Store.new (if files then some z3.digest else none)
  z3.run (max jobs 1) fun zs => do
    let c : Crew :=
      { workers := ← zs.mapM Worker.of, limits, store
        under := s!"{version} {z3.digest} {repr limits} {header limits}" }
    watched longest c.workers (f c)

end Tazuna.Keep
