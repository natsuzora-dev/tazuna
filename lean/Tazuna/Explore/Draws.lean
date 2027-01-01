import Tazuna.Core.Model
import Tazuna.Explore.Found
import Tazuna.Explore.Make
import Tazuna.Explore.Name

/-! The kinds of turns that a service may come to in a state, and how one of a kind is drawn there. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics}

/-- The kinds of turns, which a walk mixes. -/
inductive TurnKind (s : Service ts) (others : List (Party ts)) where
  | command (c : Fin s.commands.length)
  /-- a message arrives for the first time -/
  | arrival
  /-- one arrives once more -/
  | again
  | timer (t : Fin s.timers.length)
  /-- another party says what the service hears -/
  | say (p : Fin others.length) (topic : ts.One) (ctor : Nat)
  /-- another party says what it does not: a promise about what it hears may rest on that -/
  | sayElse
  /-- The clock goes on, or another party does what it owes before that. -/
  | wait

/-- Whether an input of the service hears it. -/
def hearsOf (s : Service ts) (topic : ts.One) : Bool := s.hears.any (·.topic == topic)

/-- What stays the same all along. -/
structure Setting (s : Service ts) (others : List (Party ts)) where
  model : Model
  written : Held
  kinds : Array (TurnKind s others)
  /-- all rules of the service, but of the `always` rules those that may break: where all others are proved, one of these
  is the first -/
  rules : Verify.Rules s

def Setting.of (model : Model) (s : Service ts) (others : List (Party ts)) (mayBreak : Target → Bool := fun _ => true) :
    Setting s others where
  model
  rules := ⟨s.party, s.always.filter fun r => mayBreak (.always r.name), s.ownDeadlines⟩
  written :=
    let h := writtenBy s others
    -- the smallest are drawn anyway
    { h with ints := ((h.ints ++ model.ints).toList.eraseDups.filter (·.natAbs > 3)).toArray
             texts := (h.texts ++ model.strings).toList.eraseDups.toArray
             dates := (h.dates ++ model.dates).toList.eraseDups.toArray }
  kinds :=
    let ctors (t : ts.One) := List.range (kindsOf (ts.message t))
    let acts : List (TurnKind s others) := (List.finRange s.commands.length).map .command ++
      (List.finRange s.timers.length).map .timer
    let says : List (TurnKind s others) := (List.finRange others.length).flatMap fun p =>
      (others[p].sends.filter fun x => hearsOf s x.topic).flatMap fun (x : Sends ts) => (ctors x.topic).map (.say p x.topic)
    let isElse := others.any (·.sends.any fun x => !hearsOf s x.topic)
    (acts ++ says ++ (if s.hears.isEmpty then [] else [TurnKind.arrival, .again]) ++
      (if isElse then [TurnKind.sayElse] else []) ++ [TurnKind.wait]).toArray

/-- A state, and how a run comes to it. -/
structure Node (s : Service ts) (others : List (Party ts)) where
  view : View ts
  /-- the last turn first -/
  path : List (Turn s others) := []
  /-- what each message and event holds -/
  past : Array Held := #[]
  /-- what a new value is made from here -/
  around : Around

section

variable {s : Service ts} {others : List (Party ts)}

private def heldIn (t : Ty) (v : Val) (at_ : Int) : Held :=
  let h := ({} : Held).add t v
  { h with instants := h.instants.push at_ }

private def Setting.around (S : Setting s others) (v : View ts) (past : Array Held) : Around :=
  let all := ({} : Held).add s.data v.data
  let rows := (itemsIn {} s.data v.data).toArray.push all
  let last := (rows ++ past).foldl (fun n h => h.ids.foldl (fun n i => match i with | .outside k => max n k | _ => n) n) 0
  { written := S.written, rows, past, now := v.now, newId := last + 1, newIds := 2 + S.model.outsideIds }

def Setting.start (S : Setting s others) : Node s others :=
  let v := Meaning.start s 0
  { view := v, around := S.around v #[] }

/-- After this turn, which leads to `v'`. -/
def Setting.goOn (S : Setting s others) (n : Node s others) (t : Turn s others) (v' : View ts) : Node s others :=
  let new := (v'.sent.take (v'.sent.length - n.view.sent.length)).map (fun e => heldIn (ts.message e.topic) e.message e.time) ++
    (v'.events.take (v'.events.length - n.view.events.length)).map fun e => heldIn s.event e.message e.time
  let past := n.past ++ new
  { view := v', path := t :: n.path, past, around := S.around v' past }

/-! ## The turns of a kind -/

/-- The messages that an input hears and that did not arrive there yet, or that did, the latest first. -/
private def heardOf (v : View ts) (again : Bool) : List (Fin s.hears.length × Entry ts) :=
  v.sent.flatMap fun e => (List.finRange s.hears.length).filterMap fun h =>
    if s.hears[h].topic == e.topic && v.heard.contains e.key == again then some (h, e) else none

private def dueNow (v : View ts) (t : Fin s.timers.length) : List Due :=
  (dueRows s.timers[t] v.data).filter (·.time ≤ v.now)

/-- Whether there may be such a turn at all. -/
def TurnKind.isOpen (v : View ts) : TurnKind s others → Bool
  | .command _ | .say .. | .sayElse | .wait => true
  | .arrival => v.sent.any fun e => !v.heard.contains e.key && hearsOf s e.topic
  | .again => !v.heard.isEmpty
  | .timer t => !(dueNow v t).isEmpty

/-- What another party owes: until when, the message it is about and the deadline. -/
structure Owed (others : List (Party ts)) where
  party : Fin others.length
  until_ : Int
  of_ : Entry ts
  /-- by what was sent -/
  isDone : Val → Bool

def owed (others : List (Party ts)) (v : View ts) : List (Owed others) :=
  let past := Thunk.mk fun _ => asPast v.sent
  (List.finRange others.length).flatMap fun p => others[p].deadlines.flatMap fun (d : Deadline ts) =>
    (v.sent.filter (·.topic == d.after)).filterMap fun e =>
      let isDone (sent : Val) := holds d.done (e.message, sent, ())
      (dueTime d.due e.toTimed).bind fun t => if t < v.now || isDone past.get then none else some ⟨p, t, e, isDone⟩

/-- When the service's own deadlines fall due that are not done yet. -/
def dueOfOwn (s : Service ts) (v : View ts) : List Int :=
  let sent := Thunk.mk fun _ => asPast v.sent
  let own := Thunk.mk fun _ => v.ownPast
  s.deadlines.flatMap (fun (d : Deadline ts) => (v.on d.after).filterMap fun (e : Timed) =>
      if holds d.done (e.message, sent.get, ()) then none else dueTime d.due e) ++
    s.ownDeadlines.flatMap fun (d : OwnDeadline ts s.event) =>
      (v.about d.after).filterMap fun (e : Timed) =>
        if holds d.done (e.message, own.get, ()) then none else dueTime d.due e

/-- The instants ahead at which something may change. -/
private def ahead (S : Setting s others) (n : Node s others) (owing : List (Owed others)) : List Int :=
  let v := n.view
  let close (xs : List Int) := xs.flatMap fun x => [x, x + 1]
  let data := (({} : Held).add s.data v.data).instants.toList
  owing.map (·.until_) ++ s.hears.flatMap (lastArrivals · v) ++ s.timers.flatMap (lastFirings · v.data) ++
    s.timers.flatMap (fun t => (dueRows t v.data).map (·.time)) ++
    close (dueOfOwn s v ++ data ++ S.written.durations.toList.map (v.now + ·))

/-- Something that this party may say now. -/
private def oneSaid (n : Node s others) (p : Fin others.length) (focus : Held) (topic : ts.One) (ctor : Nat) :
    Draw (Option (List (ts.One × Val))) := do
  let m := (topic, ← n.around.oneOfCtor focus (ts.message topic) ctor)
  let ms ← if ← Draw.often 85 then pure [m] else do
    -- two at once: a party may promise each only with the other
    let some (x : Sends ts) ← Draw.oneIn others[p].sends | pure [m]
    pure [m, (x.topic, ← n.around.draw (({} : Held).add (ts.message topic) m.2) (ts.message x.topic))]
  let v := n.view
  return if canSay others[p] v.toShared ms then some ms else none

/-- Another party does what it owes. -/
private def settle (n : Node s others) (o : Owed others) : Draw (Option (Turn s others)) := do
  let focus := heldIn (ts.message o.of_.topic) o.of_.message o.of_.time
  for _ in [0:30] do
    let some (x : Sends ts) ← Draw.oneIn others[o.party].sends | return none
    let k ← Draw.below (kindsOf (ts.message x.topic))
    if let some ms ← oneSaid n o.party focus x.topic k then
      if (Verify.brokenWord others[o.party] n.view.toShared ms).isEmpty && o.isDone (asPast (n.view.toShared.say ms).sent) then return some (.other o.party ms)
  return none

private def drawWait (S : Setting s others) (n : Node s others) (late : Bool) : Draw (Option (Turn s others)) := do
  let v := n.view
  let owing := owed others v
  if let some o ← Draw.oneIn (owing.filter (·.until_ == v.now)) then
    -- what this instant ends for the service itself is no matter of what others do in it
    if !(broken s v .clock).isEmpty && mayWait s v 1 then return some (.wait 1)
    return ← settle n o
  let at_ := (ahead S n owing).filter fun t => v.now < t && owing.all fun o => t ≤ o.until_
  let at_ := (at_.filter fun t => mayWait s v (t - v.now).toNat).eraseDups
  -- where nothing hangs on the time it goes on all the same
  let at_ := if at_.isEmpty && owing.isEmpty && mayWait s v Run.minute.toNat then [v.now + Run.minute] else at_
  let first := at_.min?
  let pick ← if late then pure at_.max? else match ← Draw.below 10 with
    | 0 | 1 | 2 | 3 => pure first
    | 4 | 5 => pure at_.max?
    | _ => Draw.oneIn at_
  return pick.map fun t => .wait (t - v.now).toNat

/-- One turn of the kind, where one is found at once. -/
def TurnKind.draw (S : Setting s others) (n : Node s others) (late : Bool) : TurnKind s others → Draw (Option (Turn s others))
  | .command c => do
    return some (.own (.command c (← n.around.one (.ask s.commands[c].caller s.commands[c].payload))))
  | .arrival => do return (← Draw.oneIn (heardOf n.view false)).map fun (h, e) => .own (.arrival h e.key)
  | .again => do return (← Draw.oneIn (heardOf n.view true)).map fun (h, e) => .own (.arrival h e.key)
  | .timer t => do return (← Draw.oneIn (dueNow n.view t)).map fun r => .own (.timer t r.key)
  | .say p topic k => do
    -- mostly about what it owes
    let owing ← Draw.oneIn ((owed others n.view).filter (·.party == p))
    let focus ← match owing, ← Draw.often 60 with
      | some o, true => pure (heldIn (ts.message o.of_.topic) o.of_.message o.of_.time)
      | _, _ => pure ((← n.around.some_).elim {} id)
    return (← oneSaid n p focus topic k).map (.other p)
  | .sayElse => do
    let all := (List.finRange others.length).flatMap fun p =>
      (others[p].sends.filter fun x => !hearsOf s x.topic).map fun (x : Sends ts) => (p, x.topic)
    let some (p, topic) ← Draw.oneIn all | return none
    return (← oneSaid n p ((← n.around.some_).elim {} id) topic (← Draw.below (kindsOf (ts.message topic)))).map (.other p)
  | .wait => drawWait S n late

/-- How many are drawn of a kind before one is taken. -/
def TurnKind.draws : TurnKind s others → Nat
  | .command _ => 8
  | .arrival | .again => 3
  | .timer _ => 2
  | .say .. | .sayElse => 6
  | .wait => 1

end

end Tazuna.Explore
