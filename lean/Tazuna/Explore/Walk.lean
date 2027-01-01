import Tazuna.Core.Model
import Tazuna.Explore.Found
import Tazuna.Explore.Make
import Tazuna.Explore.Name
import Tazuna.Verify.Judge

/-! One walk through the states of a service: from a kept state, each turn of a kind that was taken least
often after the one before, and of several that are drawn the one that does something and whose outcome was
seen least. It ends where a rule breaks: what the others say holds only as long as none is broken. -/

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

/-- Some of its `always` rules. -/
abbrev Always (s : Service ts) := List (Rule [s.data, .ownPast ts s.event])

/-- What stays the same all along. -/
structure Setting (s : Service ts) (others : List (Party ts)) where
  model : Model
  written : Held
  kinds : Array (TurnKind s others)
  /-- the `always` rules that may break: where all others are proved, one of these is the first -/
  always : Always s

def Setting.of (model : Model) (s : Service ts) (others : List (Party ts)) (mayBreak : Target → Bool := fun _ => true) :
    Setting s others where
  model
  always := s.always.filter fun r => mayBreak (.always r.name)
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
  length : Nat := 0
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

def Setting.start (S : Setting s others) (now : Int) : Node s others :=
  let v := Meaning.start s now
  { view := v, around := S.around v #[] }

/-- After this turn, which leads to `v'`. -/
def Setting.goOn (S : Setting s others) (n : Node s others) (t : Turn s others) (v' : View ts) : Node s others :=
  let new := (v'.sent.take (v'.sent.length - n.view.sent.length)).map (fun e => heldIn (ts.message e.topic) e.message e.time) ++
    (v'.events.take (v'.events.length - n.view.events.length)).map fun e => heldIn s.event e.message e.time
  let past := n.past ++ new
  { view := v', path := t :: n.path, length := n.length + 1, past, around := S.around v' past }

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
private def dueOfOwn (s : Service ts) (v : View ts) : List Int :=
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

/-- What a party breaks as it says this. The past is made for a promise alone. -/
private def brokenWord (p : Party ts) (v : View ts) (ms : List (ts.One × Val)) : List Target :=
  if p.sends.all fun x => x.promises.isEmpty || ms.all (·.1 != x.topic) then [] else brokenBySaying p v.toShared ms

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
      if (brokenWord others[o.party] n.view ms).isEmpty && o.isDone (asPast (n.view.toShared.say ms).sent) then return some (.other o.party ms)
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
private def TurnKind.draws : TurnKind s others → Nat
  | .command _ => 8
  | .arrival | .again => 3
  | .timer _ => 2
  | .say .. | .sayElse => 6
  | .wait => 1

/-! ## A walk -/

/-- What was seen so far, as far as a walk asks for it. -/
structure Tally where
  /-- how often each kind was taken after each -/
  after : Array Nat
  outcomes : Std.HashMap UInt64 Nat := {}
  sights : Std.HashSet Sight := {}

/-- What a walk brings home. -/
structure Trip (s : Service ts) (others : List (Party ts)) where
  after : Array Nat := #[]
  outcomes : Array UInt64 := #[]
  /-- the states with something new, and all that is seen of them -/
  nodes : Array (Node s others × Array Sight) := #[]
  /-- what the runs show, the last turn first -/
  reached : Array (Aim s × List (Turn s others)) := #[]
  /-- the same of what was shown only by a turn that broke a rule -/
  reachedBroken : Array (Aim s × List (Turn s others)) := #[]
  steps : Nat := 0

/-- The rules that are the first to break as these milliseconds go by, and the turns up to the instant they do. -/
private def brokenOnTheWay (v : View ts) (n : Nat) : List (Target × List (Turn s others)) :=
  let times := ((dueOfOwn s v).filter fun t => v.now ≤ t && t < v.now + n).eraseDups.mergeSort
  (times.findSome? fun t =>
    let before := (t - v.now).toNat
    match broken s (v.wait before) .clock with
    | [] => none
    | rules => some (rules.map (·, .wait 1 :: if before = 0 then [] else [.wait before]))).elim [] id

/-- No number and no text grows without end. -/
def areSmall (hs : Array Held) (S : Setting s others) : Bool :=
  let most := S.written.ints.foldl (fun m n => max m n.natAbs) (2 ^ 53)
  let longest := S.written.texts.foldl (fun m s => max m s.1.length) 10000
  hs.all fun h => h.ints.all (·.natAbs ≤ most) && h.texts.all (·.1.length ≤ longest)

/-- What an act does, worked out once for all that is asked of it. -/
structure Did (ts : Topics) where
  outcome : Outcome
  says : List (ts.One × Val)
  view : View ts

def Did.of (v : View ts) (a : Act s) : Did ts :=
  let outcome := a.outcome v
  let says := Act.told s outcome.events
  { outcome, says, view := ⟨v.toShared.say says, a.left v outcome.events⟩ }

/-- It is what `Meaning` says of the act. -/
theorem Did.of_eq (v : View ts) (a : Act s) : Did.of v a = ⟨a.outcome v, a.says v, after v (.own a)⟩ := rfl

/-- What a turn leaves where the others keep their word in it, whatever the service breaks. -/
def next (v : View ts) (t : Turn s others) : Option (View ts) := (t.next v).filter fun _ => match t with
  | .other p ms => (brokenWord others[p] v ms).isEmpty
  | t => (t.theirs v).isEmpty

/-- The `always` rules that broke on the way from `v` to `v'`. The past is made for them alone. -/
private def asked (always : Always s) (data : Change.Look) (added : Verify.Added ts)
    (v v' : View ts) : List Target :=
  if always.isEmpty then [] else Verify.alwaysBroken always data added v.data v'.data v.ownPast v'.ownPast

/-- What an act breaks, asked only of what it can have changed, since nothing was broken before it. The past
of a kept state is long, and most of it stays as it is. A run that is told is played as `Meaning` says. -/
def brokenByAct (always : Always s) (v : View ts) (a : Act s) (did : Did ts) : List Target :=
  let new := v.leaving did.says
  let added : Verify.Added ts :=
    { sent := new, heard := Verify.newlyHeard new v.sent v.heard (Verify.Act.heardKey a)
      events := did.outcome.events.map (⟨·, v.now⟩) }
  let v' := did.view
  asked always (.between s.data v.data v'.data) added v v' ++ tooLate s v' ++
    brokenWord s.party v did.says ++
    (match a, did.outcome with
      | .command c ask, .done _ => let c := s.commands[c]
        (fail c.ensures (.con 0 [v.data, v'.data], ask, v.stepVal, ())).map (.ensures c.name)
      | _, _ => []) ++ brokenTime s v v' a

/-- What the service breaks in a turn that is no act of its own. -/
def brokenBesides (always : Always s) (v v' : View ts) : Turn s others → List Target
  | .own _ => []
  | .other _ ms =>
    asked always (.val v.data) (Verify.addedOther v ms) v v' ++ tooLate s v'
  | .wait n => tooLate s v' ++ missed s.party v.toShared n ++ missedOwn s v n

/-- A turn that was drawn, and what it does. -/
structure Drawn (s : Service ts) (others : List (Party ts)) where
  /-- where a message arrives as soon as it is said, the turn that says it and the state before that -/
  said : Option (Turn s others × View ts) := none
  /-- the state that the turn is taken in -/
  at_ : View ts
  turn : Turn s others
  did : Option (Did ts)
  /-- where it leads, if it can happen and the others keep their word in it -/
  view : Option (View ts)
  /-- its kind of outcome -/
  class_ : UInt64

def Drawn.of (v : View ts) (kind : Nat) : Turn s others → Drawn s others
  | .own a =>
    let did := Did.of v a
    { at_ := v, turn := .own a, did, view := if a.can v then some did.view else none, class_ := mixHash (hash kind) <| match did.outcome with
      | .refused why => mixHash 1 (hash (ctorOf why))
      | .done es => es.foldl (fun h e => mixHash h (hash (ctorOf e))) (hash did.says.length) }
  | t => { at_ := v, turn := t, did := none, view := next v t, class_ := hash kind }

/-- What the service is told, together with what it does when it hears it. -/
private def Drawn.heard (d : Drawn s others) (kind : Nat) : Drawn s others :=
  let on : Option (Drawn s others) := do
    let .other _ ((topic, _) :: _) := d.turn | none
    let v ← d.view
    let h ← (List.finRange s.hears.length).find? (s.hears[·].topic == topic)
    let e ← v.sent.find? fun e => e.topic == topic && !d.at_.sent.any (·.key == e.key)
    some { Drawn.of v kind (.own (.arrival h e.key)) with said := some (d.turn, d.at_) }
  -- a message may be too late to arrive in this instant
  (on.filter (·.view.isSome)).elim d id

/-- Where it leads, and what the service breaks in it; `none` where another party breaks its word. -/
def Drawn.play (always : Always s) (d : Drawn s others) : Option (View ts × List Target) :=
  if d.said.any fun (t, v) => !(brokenBesides always v d.at_ t).isEmpty then none else match d.turn, d.did with
  | .own a, some did => d.view.map (·, brokenByAct always d.at_ a did)
  | t, _ => d.view.map fun v' => (v', brokenBesides always d.at_ v' t)

/-- The run that it ends, after this one. -/
def Drawn.onto (d : Drawn s others) (path : List (Turn s others)) : List (Turn s others) :=
  d.turn :: (d.said.map (·.1)).toList ++ path

def Drawn.shows (d : Drawn s others) : List (Aim s) := match d.turn, d.did with
  | .own a, some did => Act.showsBy d.at_ a did.outcome did.says
  | t, _ => Turn.shows d.at_ t

/-- The act leaves all as it was. A timer that fires and does nothing is no such act: the time may stand by it. -/
private def Drawn.isIdle (d : Drawn s others) : Bool := match d.turn, d.did with
  | .own (.arrival _ key), some did => did.outcome.events.isEmpty && d.at_.heard.contains key
  | .own (.command ..), some did => did.outcome.events.isEmpty
  | _, _ => false

/-- The one whose outcome was seen least. -/
def rarest {α : Type} (ds : Array (α × Nat)) : Option α :=
  (ds.foldl (init := none) fun (least : Option (α × Nat)) d =>
    if least.all (d.2 < ·.2) then some d else least).map (·.1)

/-- Draws of this kind, each with how often its outcome was seen. A message that is said arrives at once where
`arrives` asks for it. Half of the commands are the rarest so far with one part drawn again: what is refused for the
rarest reason came furthest through the checks. -/
def drawn (S : Setting s others) (known : Tally) (trip : Trip s others) (n : Node s others) (late : Bool) (i : Nat)
    (kind : TurnKind s others) (arrives : Bool) : Draw (Array (Drawn s others × Nat)) := do
  let mut all : Array (Drawn s others × Nat) := #[]
  for _ in [0:kind.draws] do
    let t ← match rarest all with
      | some { turn := .own (.command c ask), .. } =>
        if ← Draw.often 50 then
          pure (some (.own (.command c (← n.around.redraw (.ask s.commands[c].caller s.commands[c].payload) ask))))
        else kind.draw S n late
      | _ => kind.draw S n late
    if let some t := t then
      let d := if arrives then (Drawn.of n.view i t).heard i else Drawn.of n.view i t
      if d.view.isSome then all := all.push (d, (known.outcomes[d.class_]?).elim 0 id + trip.outcomes.count d.class_)
  return all

/-- Of the open kinds the place of the one that was taken least, by chance where several are; the number of kinds
where none is open. -/
def takenLeast {κ : Type} (kinds : Array κ) (isOpen : κ → Bool) (times : Nat → Nat) : Draw Nat := do
  let mut kind := kinds.size
  let mut fewest := 0
  let mut ties := 0
  for h : i in [0:kinds.size] do
    if isOpen kinds[i] then
      let n := times i
      if kind = kinds.size || n < fewest then
        kind := i; fewest := n; ties := 1
      else if n = fewest then
        ties := ties + 1
        if (← Draw.below ties) = 0 then kind := i
  return kind

/-! ## Without what it does not need -/

private def isStep : Turn s others → Bool
  | .wait _ => false
  | _ => true

/-- The turns without `n` of them from place `i` on. What was made in one of those becomes an id from outside. -/
def without (turns : List (Turn s others)) (i n : Nat) : List (Turn s others) :=
  let before := turns.take i
  let first : Int := (before.filter isStep).length
  let count : Int := ((turns.drop i).take n |>.filter isStep).length
  let id : Ident → Ident
    | .made step l => if step < first then .made step l else if step < first + count then .outside (1000 + step) else .made (step - count) l
    | i => i
  let step (k : Int) : Int := if k < first then k else if k < first + count then -1 else k - count
  before ++ (turns.drop (i + n)).map (Turn.map id step)

/-- The state that these turns lead to, where the others keep their word in them, and the service these rules if that is
asked. -/
def follow (always : Always s) (v : View ts) (turns : List (Turn s others)) (sound : Bool) : Option (View ts) :=
  turns.foldlM (init := v) fun v t =>
    if sound then ((Drawn.of v 0 t).play always).bind fun (v', mine) => if mine.isEmpty then some v' else none else next v t

/-- A state like this one, by a run without those turns since `from_` that what is new in it does not need. What is
kept stays small by it, and so does all that goes on from there. -/
def trimmed (S : Setting s others) (from_ n : Node s others) (new : Array Sight) : Node s others := Id.run do
  let before := from_.path.reverse
  let keeps (turns : List (Turn s others)) : Bool :=
    (follow S.always from_.view (turns.drop before.length) false).any fun v =>
      let seen := sights S.written.ints s v
      new.all seen.contains && S.model.fits s.name v.data
  let mut run := n.path.reverse
  let mut i := run.length
  while before.length < i do
    i := i - 1
    let shorter := without run i 1
    if keeps shorter then run := shorter
  let since := run.drop before.length
  if run.length = n.path.length || (follow S.always from_.view since true).isNone then return n
  return since.foldl (init := from_) fun n t =>
    ((next n.view t).map (S.goOn n t)).elim n id

/-- After what was drawn, which leads to `v`. -/
def Setting.after (S : Setting s others) (n : Node s others) (d : Drawn s others) (v : View ts) : Node s others :=
  S.goOn (d.said.elim n fun (t, _) => S.goOn n t d.at_) d.turn v

/-- A walk of so many turns from this state. -/
def walk (S : Setting s others) (known : Tally) (isWanted : Aim s → Bool) (from_ : Node s others) (steps : Nat) :
    Draw (Trip s others) := do
  let count := S.kinds.size
  let mut trip : Trip s others := {}
  let mut n := from_
  let mut last := count
  let mut news : Std.HashSet Sight := {}
  -- What takes too long shows where all wait as long as they may, and nothing arrives as soon as it is said.
  let late ← Draw.often 15
  for _ in [0:steps] do
    let sofar := trip.after
    let mut kind ← takenLeast S.kinds (·.isOpen n.view) fun i =>
      let pair := last * count + i
      (known.after[pair]?).elim 0 id + sofar.count pair
    if late && (← Draw.often 60) then kind := count - 1
    let some k := S.kinds[kind]? | return trip
    trip := { trip with after := trip.after.push (last * count + kind), steps := trip.steps + 1 }
    let all ← drawn S known trip n late kind k (!late && (← Draw.often 80))
    trip := { trip with outcomes := all.foldl (fun outcomes d => outcomes.push d.1.class_) trip.outcomes }
    -- an act that leaves all as it was shows what it does, and takes the walk nowhere
    let (idle, acts) := all.partition (·.1.isIdle)
    for (d, _) in idle do for x in d.shows do
      if isWanted x && !trip.reached.any (·.1 == x) then
        trip := { trip with reached := trip.reached.push (x, d.onto n.path) }
    last := kind
    let some d := rarest acts | continue
    let some (view, mine) := d.play S.always | continue
    let path := d.onto n.path
    if !mine.isEmpty then
      let found : List (Target × List (Turn s others)) := match d.turn with
        | .wait w => (brokenOnTheWay n.view w).map fun (x, turns) => (x, turns ++ n.path)
        | _ => mine.map (·, path)
      for (x, path) in found do
        if isWanted (.breaks x) then trip := { trip with reached := trip.reached.push (.breaks x, path) }
      for x in d.shows do
        if isWanted x then trip := { trip with reachedBroken := trip.reachedBroken.push (x, path) }
      return trip
    for x in d.shows do
      if isWanted x && !trip.reached.any (·.1 == x) then trip := { trip with reached := trip.reached.push (x, path) }
    if !S.model.fits s.name view.data then continue
    let on := S.after n d view
    if !areSmall on.around.rows S then continue
    n := on
    let new := (sights S.written.ints s view).filter fun x => !news.contains x && !known.sights.contains x
    if !new.isEmpty then
      news := news.insertMany new
      let kept := trimmed S from_ n new
      trip := { trip with nodes := trip.nodes.push (kept, sights S.written.ints s kept.view) }
  return trip

end

end Tazuna.Explore
