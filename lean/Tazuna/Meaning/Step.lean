import Tazuna.Meaning.State

/-! What a service can do and what it does. A step is one act of one party, or one millisecond. No rule
stands here: a rule judges a step and never changes it. -/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics}

/-! ## The acts of a service -/

/-- An act of a service: a command is asked, a message reaches it, or a timer fires at a row. A query
is not here, since it changes nothing: `answer` below. -/
inductive Act (s : Service ts) where
  | command (c : Fin s.commands.length) (ask : Val)
  | arrival (h : Fin s.hears.length) (message : Key ts)
  | timer (t : Fin s.timers.length) (key : Val)

/-- An ask that the service lets in: by who asks, and by what is asked for. One that it does not is
turned away, and that is no step. -/
def letsIn {caller payload : Ty} (allows : Term [.ask caller payload] .bool)
    (rules : List (Rule [payload])) (ask : Val) : Bool :=
  let payload := run (Term.field 1 (Term.v0 (t := .ask caller payload) (ctx := []))) (ask, ())
  holds allows (ask, ()) && rules.all fun r => holds r.holds (payload, ())

/-- An answer to a query: `none` where it is turned away. -/
def answer {data : Ty} (q : Query data) (v : View ts) (ask : Val) : Option Val :=
  if letsIn q.allows q.requires ask then some (run q.result (v.data, ask, .n v.now, ())) else none

/-- A row that a timer has to fire at, and when it is due. -/
structure Due where
  key : Val
  value : Val
  time : Int

/-- The rows of a timer that have a time. -/
def dueRows {data event : Ty} (t : Timer data event) (d : Val) : List Due :=
  (run t.rows (d, ())).rows.filterMap fun (key, value) =>
    (instantOf (run t.due (value, ()))).map fun time => { key, value, time }

def dueRow {data event : Ty} (t : Timer data event) (d key : Val) : Option Due :=
  (dueRows t d).find? fun r => Val.eqvAt t.key key r.key

/-- The sent message of this name. -/
def Shared.find (sh : Shared ts) (key : Key ts) : Option (Entry ts) := sh.sent.find? (·.key == key)

/-- What happens: the command is refused, or there are events, perhaps none. -/
inductive Outcome where
  | refused (why : Val)
  | done (events : List Val)

def Outcome.events : Outcome → List Val
  | .refused _ => []
  | .done es => es

namespace Act

variable {s : Service ts}

/-- Whether the act can happen now.
- A command: any ask of its type that the service lets in. The ids in it come from outside or were made
  in an earlier step.
- A message: any that was sent on the topic, in any order, once more too.
- A timer: at a row that is due. -/
def can (v : View ts) : Act s → Bool
  | .command c ask =>
      let c := s.commands[c]
      let ty := Ty.ask c.caller c.payload
      Val.belongs ty ask && ask.old v.step ty && letsIn c.allows c.requires ask
  | .arrival h key => (v.find key).any (·.topic == s.hears[h].topic)
  | .timer t key => (dueRow s.timers[t] v.data key).any (·.time ≤ v.now)

def outcome (v : View ts) : Act s → Outcome
  | .command c ask =>
      match run (s.commands[c].events.term Answer.term) (v.data, ask, v.stepVal, ()) with
      | .con 0 [events] => .done events.elems
      | .con _ [why] => .refused why
      | _ => .done []
  | .arrival h key =>
      match v.find key with
      | some e => .done (run (s.hears[h].events.term Term.listOf) (v.data, e.message, v.stepVal, ())).elems
      | none => .done []
  | .timer t key =>
      match dueRow s.timers[t] v.data key with
      | some r => .done
          (run (s.timers[t].events.term Term.listOf) (v.data, .con 0 [r.key, r.value], v.stepVal, ())).elems
      | none => .done []

/-- The messages of these events, which leave together. -/
def told (s : Service ts) (events : List Val) : List (ts.One × Val) :=
  events.flatMap fun e => s.outputs.flatMap fun (o : Output ts s.event) => (run o.messages (e, ())).items.map (o.topic, ·)

/-- What the service has for itself after these events of the act: each applied, in the order written. -/
def left (v : View ts) (a : Act s) (events : List Val) : Own ts where
  data := events.foldl (fun d e => run s.apply (d, e, ())) v.data
  events := events.map (⟨·, v.now⟩) ++ v.events
  heard := match a with
    | .arrival _ key => v.heard.insert key
    | _ => v.heard

def says (v : View ts) (a : Act s) : List (ts.One × Val) := told s (a.outcome v).events
def own (v : View ts) (a : Act s) : Own ts := a.left v (a.outcome v).events

end Act

/-! ## The clock

Lateness is a limit on the clock and not a promise that something happens: the clock stands still in
an instant until all that must happen in it at the latest has happened. -/

/-- The last instants at which the rows of a timer fire. -/
def lastFirings {data event : Ty} (t : Timer data event) (d : Val) : List Int :=
  match t.lateBy with
  | .atMost ms => (dueRows t d).map (·.time + ms)
  | .noLimit => []

/-- The last instants at which what was sent and has not reached the service arrives. -/
def lastArrivals {data event : Ty} (h : Hear ts data event) (v : View ts) : List Int :=
  match h.lateBy with
  | .atMost ms => (v.sent.filter fun e => e.topic == h.topic && !v.heard.contains e.key).map (·.time + ms)
  | .noLimit => []

/-- **The clock rule.** `n` milliseconds may go by where that passes no last instant of the service. -/
def mayWait (s : Service ts) (v : View ts) (n : Nat) : Bool :=
  (s.hears.flatMap (lastArrivals · v) ++ s.timers.flatMap (lastFirings · v.data)).all (v.now + n ≤ ·)

/-! ## A step of the whole, as one service sees it -/

inductive Move (s : Service ts) where
  | own (a : Act s)
  /-- Another party did something, and any number of messages left. A party that sends two together may
      promise each only with the other, so one at a time would say less than is true. -/
  | other (p : Party ts) (messages : List (ts.One × Val))
  /-- One millisecond goes by. -/
  | clock

/-- What a party can say: on its own topics, values of the topic's type. Its ids are from outside or were
made by now, in this very step too. -/
def canSay (p : Party ts) (sh : Shared ts) (messages : List (ts.One × Val)) : Bool :=
  messages.all fun (t, m) => p.sends.any (·.topic == t) && (Val.belongs (ts.message t) m) &&
    m.old (sh.step + 1) (ts.message t)

/-- The state of a service at the start of a run, at any time. -/
def start (s : Service ts) (now : Int) : View ts :=
  { now, step := 0, sent := [], data := run s.start (), events := [], heard := {} }

/-- Whether this can happen now. -/
def can {s : Service ts} (v : View ts) : Move s → Bool
  | .own a => a.can v
  | .other p messages => canSay p v.toShared messages
  | .clock => mayWait s v 1

/-- What is there after it. -/
def after {s : Service ts} (v : View ts) : Move s → View ts
  | .own a => ⟨v.toShared.say (a.says v), a.own v⟩
  | .other _ messages => { v with toShared := v.toShared.say messages }
  | .clock => v.wait 1

end Tazuna.Meaning
