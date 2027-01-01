import Tazuna.Meaning.Name
import Tazuna.Say.Field
import Tazuna.Trace.Value

/-! One step as a person reads it: what there is before it, what happens, what the service does then, and what was not
done in time. `prove` shows the states that it finds so, `explore` the last step of a run. All is worked out by what the
spec means. -/

namespace Tazuna.Say

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

/-! ## The fields -/

def messageFields : List Part := [
  field "id" "what the other fields call this message" .text,
  field "at" "when it was sent" .number,
  field "value" "the message" .json,
  perhaps [field "heard" "whether it has reached the service; only for a topic that the service hears" .bool]]

def eventFields : List Part := [
  field "id" "what the other fields call this event" .text,
  field "at" "when it happened" .number,
  field "value" "the event" .json]

private def now := field "now" "the time, in milliseconds as all times are" .number
private def sent := field "sent" "every message sent so far, by topic" (.byName (.list (.object messageFields)))

/-- All that a service has. -/
def stateFields : List Part := [now, field "data" "the data of the service" .json, sent,
  field "events" "every event of the service so far" (.list (.object eventFields))]

/-- What a company outside can see. -/
def outsideFields : List Part := [now, sent]

private def ofWhat := "the `id` of the message or the event, or the key of the row, that this is about"

def lateFields : List Part := [field "of" ofWhat .json, field "by" "the last instant at which it was in time" .number]

def waitingFields : List Part := [
  field "rule" "the name of what lets it still be open" .text,
  field "of" ofWhat .json,
  perhaps [field "by" "the last instant for it; not there where there is no limit" .number]]

def inputShape : Shape InLine := .of (fun l => (Line.in_ l).write) .json
def outputShape : Shape OutLine := .of (fun l => (Line.out l).write) .json

def stepFields : List Part := [
  field "state" "all that the service has before the step" (.object stateFields),
  field "input" "the one thing that happens, as a line of a trace" inputShape,
  perhaps [
    field "outputs" "what the service does then, as lines of a trace; not there where the service does nothing" (.list outputShape),
    field "dataAfter" "the data after the step" .json],
  some? "late" "for a deadline or a timer, what was not done in time" (.object lateFields),
  perhaps [field "waitingFor" "where the clock breaks a deadline, what may still happen in time" (.list (.object waitingFields))]]

abbrev Step : Type := Row stepFields
abbrev Late : Type := Row lateFields
abbrev Waiting : Type := Row waitingFields

/-! ## What they hold -/

variable {ts : Topics}

/-- Everything sent, in the order it was sent. -/
def inOrder (sh : Shared ts) : List (Entry ts) :=
  sh.sent.mergeSort fun a b => a.step < b.step || (a.step == b.step && a.nth ≤ b.nth)

/-- What a message is called that is the `n`th to be sent, from 0 on. -/
def messageName (n : Nat) : String := s!"message{n + 1}"

private def nameIn (sh : Shared ts) (e : Entry ts) : String := messageName ((inOrder sh).findIdx (·.key == e.key))

/-- How values are written, and what a message and an event are called. -/
structure Calls (ts : Topics) where
  ident : Ident → Json
  message : Entry ts → Json
  /-- by its place in `View.events` -/
  event : Nat → Timed → Json

/-- The own events, the first one first, each with its place in the view. -/
private def eventsOf (v : View ts) : List (Timed × Nat) :=
  v.events.zipIdx.reverse.mergeSort fun a b => a.1.time ≤ b.1.time

private def eventName (v : View ts) (i : Nat) : String := s!"event{(eventsOf v).findIdx (·.2 == i) + 1}"

/-- Messages by numbers, in their order. -/
def Calls.shared (ident : Ident → Json) (sh : Shared ts) : Calls ts :=
  { ident, message := fun e => .str (nameIn sh e), event := fun _ _ => .null }

/-- Messages and events by numbers, in their order. -/
def Calls.numbered (ident : Ident → Json) (v : View ts) : Calls ts :=
  { Calls.shared ident v.toShared with event := fun i _ => .str (eventName v i) }

variable (calls : Calls ts)

/-- Of these, what a deadline names an instant for that `stillGood` takes, and is not done. -/
private def openOf {α : Type} {m past : Ty} (due : Term [m, .instant] (.opt .instant)) (done : Term [m, past] .bool)
    (pastVal : Val) (after : List α) (timed : α → Timed) (call : α → Json) (isMeant : Int → Bool) : List Late :=
  after.filterMap fun x =>
    match dueTime due (timed x) with
    | some t => if isMeant t && !holds done ((timed x).message, pastVal, ()) then some ("of" .= call x, "by" .= t, ()) else none
    | none => none

private def openOfParty (d : Deadline ts) (sh : Shared ts) (isMeant : Int → Bool) : List Late :=
  openOf d.due d.done (asPast sh.sent) ((inOrder sh).filter (·.topic == d.after)) (·.toTimed) calls.message isMeant

private def tooLateRows {data event : Ty} (t : Timer data event) (d : Val) (now : Int) : List Late := match t.lateBy with
  | .noLimit => []
  | .atMost ms => (dueRows t d).filterMap fun r =>
      if r.time + ms < now then some ("of" .= writeVal calls.ident t.key r.key, "by" .= (r.time + ms : Int), ()) else none

/-- What was not done in time, where this rule is broken as so many milliseconds go by from `v`, or by a step from `v`
to `v'`. -/
def lateIn (s : Service ts) (v v' : View ts) (n : Nat) : Target → List Late
  | .deadline name =>
    let isMeant (t : Int) : Bool := v.now ≤ t && t < v.now + n
    (s.deadlines.filter (·.name == name)).flatMap (openOfParty calls · v.toShared isMeant) ++
    (s.ownDeadlines.filter (·.name == name)).flatMap fun d => match d with
      | { after := none, due, done, .. } =>
        openOf due done v.ownPast (eventsOf v) (·.1) (fun x => calls.event x.2 x.1) isMeant
      | { after := some t, due, done, .. } =>
        openOf due done v.ownPast ((inOrder v.toShared).filter (·.topic == t)) (·.toTimed) calls.message isMeant
  | .rowTooLate name => (s.timers.filter (·.name == name)).flatMap fun t => tooLateRows calls t v'.data v'.now
  | _ => []

/-- What a party outside owes from now on by this deadline, and until when. -/
def owedFrom (d : Deadline ts) (sh : Shared ts) : List Late := openOfParty calls d sh (sh.now ≤ ·)

/-- What a service still waits for: messages on their way, and rows due by then whose timer has not fired. Each with the
last instant for it, where there is one. -/
def openIn (s : Service ts) (v : View ts) (by_ : Int) : List (Parts × Json × Option Int) :=
  let last (d : Delay) (t : Int) : Option Int := match d with
    | .atMost ms => some (t + ms)
    | .noLimit => none
  s.hears.flatMap (fun h => ((inOrder v.toShared).filter fun e => e.topic == h.topic && !v.heard.contains e.key).map fun e =>
    (lateBy s h.name, calls.message e, last h.lateBy e.time)) ++
  s.timers.flatMap fun t => ((dueRows t v.data).filter (·.time ≤ by_)).map fun r =>
    (lateBy s t.name, writeVal calls.ident t.key r.key, last t.lateBy r.time)

/-- What may still happen in time: what the service waits for, and what others owe. -/
def waitingIn (s : Service ts) (others : List (Party ts)) (v : View ts) : List Waiting :=
  let mine : List Waiting := (openIn calls s v v.now).map fun (rule, of, t) =>
    ("rule" .= rule.text, "of" .= of, t.map ("by" .= ·, ()), ())
  let owed : List Waiting := others.flatMap fun p => p.deadlines.flatMap fun d => (owedFrom calls d v.toShared).map fun (of, t, _) =>
    ("rule" .= (ruleOfParty p (.deadline d.name)).text, "of" .= of.value, some ("by" .= t.value, ()), ())
  mine ++ owed

/-! From here on all is called by its number. -/

/-- Only the topics on which something was sent. -/
private def sentRows (ident : Ident → Json) (sh : Shared ts) (heard : Entry ts → Option Bool) :
    List (String × List (Row messageFields)) :=
  (List.finRange ts.length).filterMap fun t =>
    let mine := (inOrder sh).filter (·.topic == t)
    if mine.isEmpty then none else some ((ts.get t).name, mine.map fun e =>
      ("id" .= nameIn sh e, "at" .= e.time, "value" .= writeVal ident (ts.message t) e.message,
        (heard e).map ("heard" .= ·, ()), ()))

def stateOf (ident : Ident → Json) (s : Service ts) (v : View ts) : Row stateFields :=
  ("now" .= v.now, "data" .= writeVal ident s.data v.data,
    "sent" .= sentRows ident v.toShared (fun e => if s.hears.any (·.topic == e.topic) then some (v.heard.contains e.key) else none),
    "events" .= (eventsOf v).map (fun (e, i) =>
      ("id" .= eventName v i, "at" .= e.time, "value" .= writeVal ident s.event e.message, ())), ())

/-- The state as a company outside sees it. -/
def outsideOf (ident : Ident → Json) (sh : Shared ts) : Row outsideFields := 
  ("now" .= sh.now, "sent" .= sentRows ident sh (fun _ => none), ())

/-- **The step of `move` from `v`, for someone who asks why it breaks this rule.** `input` is the move as a line. -/
def stepOf (ident : Ident → Json) (s : Service ts) (others : List (Party ts)) (v : View ts) (move : Move s) (input : InLine) (target : Target) : Step :=
  let calls := Calls.numbered ident v
  let v' := after v move
  let does := match move with
    | .own a => some (
        "outputs" .= (a.outcome v).events.map (fun x => .event (writeVal ident s.event x)) ++
          (a.says v).map (fun (t, m) => .message (ts.get t).name (writeVal ident (ts.message t) m)),
        "dataAfter" .= writeVal ident s.data v'.data, ())
    | _ => none
  let waiting := match move, target with
    | .clock, .deadline _ => some ("waitingFor" .= waitingIn calls s others v, ())
    | _, _ => none
  ("state" .= stateOf ident s v, "input" .= input, does, "late" .= lateIn calls s v v' 1 target, waiting, ())

end Tazuna.Say
