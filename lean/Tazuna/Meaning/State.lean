import Tazuna.Core
import Std.Data.HashSet

/-! What there is at one moment. `Shared` is what every party can see: the clock and all that was sent.
`Own` is what one service alone has. The two together are the state of a service, its `View`. -/

namespace Tazuna.Meaning

open Tazuna.Core

/-- What was said, and when, in milliseconds. -/
structure Timed where
  message : Val
  time : Int

/-- A message that was sent. `step` is the number of the step it left in, and `nth` tells apart what
left in one step. Both are for the engine: no rule can see them, so no order inside a step matters. -/
structure Entry (ts : Topics) extends Timed where
  topic : ts.One
  step : Int
  nth : Nat

/-- What names one sent message. Two of the same content are two. -/
abbrev Key (ts : Topics) : Type := ts.One × Int × Nat

def Entry.key {ts : Topics} (e : Entry ts) : Key ts := (e.topic, e.step, e.nth)

/-- What every party can see. `step` counts the acts of all parties so far, so it orders them where
the clock cannot: many steps may share one instant. The clock's own moves are not counted, so what
an implementation does in a step has one number however its recorder cuts the time between. -/
structure Shared (ts : Topics) where
  now : Int
  step : Int
  sent : List (Entry ts)

/-- What one service has for itself. `heard` names the messages that have reached it. -/
structure Own (ts : Topics) where
  data : Val
  events : List Timed
  heard : Std.HashSet (Key ts)

/-- The state of one service. -/
structure View (ts : Topics) extends Shared ts, Own ts

variable {ts : Topics}

/-- The entries that messages leave as, all in one step. -/
def Shared.leaving (sh : Shared ts) (messages : List (ts.One × Val)) : List (Entry ts) :=
  messages.zipIdx.map fun ((topic, message), nth) =>
    { message, time := sh.now, topic, step := sh.step, nth }

/-- What is there once a party has done one act and these messages have left, any number of them. -/
def Shared.say (sh : Shared ts) (messages : List (ts.One × Val)) : Shared ts :=
  { sh with step := sh.step + 1, sent := sh.leaving messages ++ sh.sent }

/-- What is there once `n` milliseconds have gone by. -/
def Shared.wait (sh : Shared ts) (n : Nat) : Shared ts := { sh with now := sh.now + n }

/-- The clock goes on and nothing else happens. -/
def View.wait (v : View ts) (n : Nat) : View ts := { v with toShared := v.toShared.wait n }

/-! ## What a rule is given

A `Past` is a record with one bag for each topic. -/

def Timed.val (e : Timed) : Val := .con 0 [e.message, .n e.time]

/-- These entries as a `Past`. -/
def asPast (entries : List (Entry ts)) : Val :=
  .con 0 ((List.finRange ts.length).map fun t =>
    .bag ((entries.filter (·.topic == t)).map (·.toTimed.val)))

/-- What a promise on this message is judged by: all that left in earlier steps, and what left with
it. The message itself is left out, so that a promise can say "no other". -/
def Entry.before (e : Entry ts) (sent : List (Entry ts)) : List (Entry ts) :=
  sent.filter fun o => o.step ≤ e.step && o.key != e.key

/-- The `OwnPast`: what `always` and a service's own deadlines are given. -/
def View.ownPast (v : View ts) : Val :=
  .con 0 [asPast v.sent, asPast (v.sent.filter fun e => v.heard.contains e.key),
    .bag (v.events.map (·.val))]

/-- The `Step` that a handler and `ensures` are given. A new id is made of the step's number and a label,
so it is the same id in both, and no other step can make it. -/
def Shared.stepVal (sh : Shared ts) : Val := .con 0 [.n sh.now, .n sh.step]

/-- What an `Option(Instant)` holds. -/
def instantOf : Val → Option Int
  | .con 0 [at_] => some at_.toInt
  | _ => none

/-- A condition of the spec holds of these arguments. -/
def holds {takes : List Ty} (rule : Term takes .bool) (args : Env Run takes) : Bool :=
  (run rule args).toBool

end Tazuna.Meaning
