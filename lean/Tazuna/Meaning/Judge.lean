import Tazuna.Meaning.Step

/-! What must hold, and when each rule is judged. Each function gives the rules that are broken, so
nothing is broken where the list is empty.

| Rule | Judged | Of what |
| --- | --- | --- |
| a promise | when its message leaves | the message, that instant, and the past `before` it |
| `ensures` | after a command that was accepted | the data before and after, the ask, the step |
| `always` | at the start and after every step, of anyone | the data and the whole past |
| a deadline | once, when the clock leaves the instant it names | the message, and the past as it then stands |
| no row is too late | as `always` | each row of a timer with a limit |
| time goes on | after a timer with a limit fired | the rows of all timers with a limit |
-/

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics}

/-- What can be broken, by its name in the spec. The last two are not written by an author: what every
other rule says of time rests on them. -/
inductive Target where
  | promise (topic rule : String)
  | ensures (command rule : String)
  | always (rule : String)
  | deadline (rule : String)
  | rowTooLate (timer : String)
  | timeStands
  deriving DecidableEq, Repr

/-- The rules that do not hold of these arguments, by name. -/
def fail {takes : List Ty} (rules : List (Rule takes)) (args : Env Run takes) : List String :=
  (rules.filter fun r => !holds r.holds args).map (·.name)

/-! ## Promises -/

/-- The promises of a party that these messages break, `sent` being the past with them in it. -/
def brokenPromises (p : Party ts) (new sent : List (Entry ts)) : List Target :=
  new.flatMap fun e =>
    let past := asPast (e.before sent)
    (p.sends.filter (·.topic == e.topic)).flatMap fun (s : Sends ts) =>
      (fail s.promises (e.message, .n e.time, past, ())).map (.promise (ts.get s.topic).name)

/-- The promises that a party breaks as it says this. -/
def brokenBySaying (p : Party ts) (sh : Shared ts) (messages : List (ts.One × Val)) : List Target :=
  brokenPromises p (sh.leaving messages) (sh.say messages).sent

/-! ## Deadlines -/

/-- When a message must be settled: at the instant `due` gives, and not before it was sent. A deadline
whose instant is over when its message leaves is judged at the end of the instant of the sending. -/
def dueTime {m : Ty} (due : Term [m, .instant] (.opt .instant)) (e : Timed) : Option Int :=
  (instantOf (run due (e.message, .n e.time, ()))).map (max · e.time)

/-- Those that fall due in the next `n` milliseconds, this instant the first, and are not settled. -/
def unmet {m past : Ty} (due : Term [m, .instant] (.opt .instant)) (done : Term [m, past] .bool)
    (after : List Timed) (pastVal : Val) (now : Int) (n : Nat) : List Timed :=
  after.filter fun e =>
    (dueTime due e).any (fun t => now ≤ t && t < now + n) && !holds done (e.message, pastVal, ())

/-- What was sent on a topic. -/
def Shared.on (sh : Shared ts) (t : ts.One) : List Timed :=
  (sh.sent.filter (·.topic == t)).map (·.toTimed)

def unmetOf (d : Deadline ts) (sh : Shared ts) (n : Nat) : List Timed :=
  unmet d.due d.done (sh.on d.after) (asPast sh.sent) sh.now n

/-- The deadlines of a party that are missed as the clock goes on by `n` milliseconds. -/
def missed (p : Party ts) (sh : Shared ts) (n : Nat) : List Target :=
  (p.deadlines.filter fun d => !(unmetOf d sh n).isEmpty).map (.deadline ·.name)

/-- What an own deadline is about: the events of the service, or the messages on a topic. -/
def View.about (v : View ts) : Option ts.One → List Timed
  | none => v.events
  | some t => v.on t

/-- The own deadlines among these that are missed, with this past. -/
def missedAmong {event : Ty} (ds : List (OwnDeadline ts event)) (v : View ts) (past : Val) (n : Nat) : List Target :=
  (ds.filter fun d => !(unmet d.due d.done (v.about d.after) past v.now n).isEmpty).map (.deadline ·.name)

def missedOwn (s : Service ts) (v : View ts) (n : Nat) : List Target := missedAmong s.ownDeadlines v v.ownPast n

/-! ## Timers -/

/-- **No row is made too late.** A row that is due longer ago than its timer may be late says that the
timer did not do what its `late_by` says. -/
def tooLate (s : Service ts) (v : View ts) : List Target :=
  (s.timers.filter fun t => !(lastFirings t v.data).all (v.now ≤ ·)).map (.rowTooLate ·.name)

def isLimited {data event : Ty} (t : Timer data event) : Bool :=
  match t.lateBy with
  | .atMost _ => true
  | .noLimit => false

/-- **Time can go on after this firing.** Each row that is due now, of any timer that the clock waits
for, was there before with the same time and is not the one that fired, or is due later than that one
was. So each firing takes one due time away and puts only later ones, and in one instant that ends:
`time_goes_on`. A timer without a limit is not asked, since the clock does not wait for it. -/
def goesOn (s : Service ts) (before after : Val) (now : Int) (fired : Fin s.timers.length)
    (key : Val) : Bool :=
  (dueRow s.timers[fired] before key).all fun f =>
    (List.finRange s.timers.length).all fun j =>
      let t := s.timers[j]
      !isLimited t || (dueRows t after).all fun r =>
        now < r.time || f.time < r.time ||
          !(j == fired && Val.eqvAt t.key key r.key) &&
            (dueRow t before r.key).any (·.time == r.time)

/-! ## A whole step -/

/-- What must hold at every moment. -/
def brokenNow (s : Service ts) (v : View ts) : List Target :=
  (fail s.always (v.data, v.ownPast, ())).map .always ++ tooLate s v

def brokenEnsures (s : Service ts) (v v' : View ts) : Act s → List Target
  | .command c ask =>
      match (Act.command c ask).outcome v with
      | .refused _ => []
      | .done _ =>
          let c := s.commands[c]
          (fail c.ensures (.con 0 [v.data, v'.data], ask, v.stepVal, ())).map (.ensures c.name)
  | _ => []

def brokenTime (s : Service ts) (v v' : View ts) : Act s → List Target
  | .timer t key =>
      if !isLimited s.timers[t] || goesOn s v.data v'.data v.now t key then [] else [.timeStands]
  | _ => []

/-- What a service breaks as `n` milliseconds go by. The meaning is by one at a time; that doing `n` at
once is the same is `waiting_at_once`. -/
def brokenByWaiting (s : Service ts) (v : View ts) (n : Nat) : List Target :=
  brokenNow s (v.wait n) ++ (missed s.party v.toShared n ++ missedOwn s v n)

/-- **What a service breaks in one step.** A promise and `ensures` are about its own acts, a deadline is
about the clock, `always` is about every step. -/
def broken (s : Service ts) (v : View ts) : Move s → List Target
  | .own a =>
      let v' := after v (.own a)
      brokenNow s v' ++ (brokenBySaying s.party v.toShared (a.says v) ++ brokenEnsures s v v' a ++
        brokenTime s v v' a)
  | .other p messages => brokenNow s (after (s := s) v (.other p messages))
  | .clock => brokenByWaiting s v 1

end Tazuna.Meaning
