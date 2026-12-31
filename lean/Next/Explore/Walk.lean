import Next.Core.Model
import Next.Explore.Found
import Next.Explore.Make
import Next.Verify.Judge

/-! One walk through the states of a service: from a kept state, each turn of a kind that was taken least
often after the one before, and of several that are drawn the one whose outcome was seen least. It ends
where a rule breaks: what the others say holds only as long as none is broken. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics}

/-- The kinds of turns, which a walk mixes. -/
inductive Kind (s : Service ts) (others : List (Party ts)) where
  | command (c : Fin s.commands.length)
  /-- A message of this constructor arrives, for the first time or once more. -/
  | hear (h : Fin s.hears.length) (ctor : Nat) (again : Bool)
  | fire (t : Fin s.timers.length)
  | say (p : Fin others.length) (topic : ts.One) (ctor : Nat)
  /-- The clock goes on, or another party does what it owes before that. -/
  | wait

/-- What stays the same all along. -/
structure Setting (s : Service ts) (others : List (Party ts)) where
  model : Model
  written : Held
  kinds : Array (Kind s others)

def Setting.of (model : Model) (s : Service ts) (others : List (Party ts)) : Setting s others where
  model
  written :=
    let h := writtenBy s others
    -- the smallest are drawn anyway
    { h with ints := ((h.ints ++ model.ints).toList.eraseDups.filter (·.natAbs > 3)).toArray
             texts := (h.texts ++ model.strings).toList.eraseDups.toArray
             dates := (h.dates ++ model.dates).toList.eraseDups.toArray }
  kinds :=
    let ctors (t : ts.One) := List.range (kindsOf (ts.message t))
    let acts : List (Kind s others) := (List.finRange s.commands.length).map .command ++
      (List.finRange s.hears.length).flatMap (fun h => (ctors s.hears[h].topic).flatMap fun k =>
        [.hear h k false, .hear h k true]) ++ (List.finRange s.timers.length).map .fire
    let says : List (Kind s others) := (List.finRange others.length).flatMap fun p =>
      others[p].sends.flatMap fun (x : Sends ts) => (ctors x.topic).map (.say p x.topic)
    (acts ++ says ++ [Kind.wait]).toArray

/-- A state, and how a run comes to it. -/
structure Node (s : Service ts) (others : List (Party ts)) where
  view : View ts
  /-- the last turn first -/
  path : List (Turn s others) := []
  length : Nat := 0
  /-- the messages that arrived once more -/
  again : List (Key ts) := []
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
  let rows := (itemsIn s.data v.data).map fun (t, x) => ({} : Held).add t x
  let held := past ++ rows ++ [all]
  let last := held.foldl (fun n h => h.ids.foldl (fun n i => match i with | .outside k => max n k | _ => n) n) 0
  { written := S.written, held, now := v.now, newId := last + 1, newIds := 2 + S.model.outsideIds }

def Setting.start (S : Setting s others) (now : Int) : Node s others :=
  let v := Meaning.start s now
  { view := v, around := S.around v #[] }

/-- After this turn, which leads to `v'`. -/
def Setting.goOn (S : Setting s others) (n : Node s others) (t : Turn s others) (v' : View ts) : Node s others :=
  let new := (v'.sent.take (v'.sent.length - n.view.sent.length)).map (fun e => heldIn (ts.message e.topic) e.message e.time) ++
    (v'.events.take (v'.events.length - n.view.events.length)).map fun e => heldIn s.event e.message e.time
  let past := n.past ++ new
  { view := v', path := t :: n.path, length := n.length + 1, past, around := S.around v' past
    again := match t with
      | .own (.hear _ key) => if n.view.heard.contains key then key :: n.again else n.again
      | _ => n.again }

/-! ## The turns of a kind -/

private def heardOf (v : View ts) (h : Fin s.hears.length) (ctor : Nat) (again : Bool) : List (Entry ts) :=
  v.sent.filter fun e => e.topic == s.hears[h].topic && ctorOf e.message == ctor && v.heard.contains e.key == again

private def dueNow (v : View ts) (t : Fin s.timers.length) : List Due :=
  (dueRows s.timers[t] v.data).filter (·.time ≤ v.now)

/-- Whether there may be such a turn at all. -/
def Kind.isOpen (v : View ts) : Kind s others → Bool
  | .command _ | .say .. | .wait => true
  | .hear h k again => !(heardOf v h k again).isEmpty
  | .fire t => !(dueNow v t).isEmpty

/-- What another party owes: until when, the message it is about and the deadline. -/
structure Owed (others : List (Party ts)) where
  party : Fin others.length
  until_ : Int
  of_ : Entry ts
  isDone : List (Entry ts) → Bool

def owed (others : List (Party ts)) (v : View ts) : List (Owed others) :=
  (List.finRange others.length).flatMap fun p => others[p].deadlines.flatMap fun (d : Deadline ts) =>
    (v.sent.filter (·.topic == d.after)).filterMap fun e =>
      let isDone (sent : List (Entry ts)) := holds d.done (e.message, asPast sent, ())
      (dueTime d.due e.toTimed).bind fun t => if t < v.now || isDone v.sent then none else some ⟨p, t, e, isDone⟩

/-- When the service's own deadlines fall due that are not done yet. -/
private def dueOfOwn (s : Service ts) (v : View ts) : List Int :=
  let past := v.ownPast
  s.deadlines.flatMap (fun (d : Deadline ts) => (v.on d.after).filterMap fun (e : Timed) =>
      if holds d.done (e.message, asPast v.sent, ()) then none else dueTime d.due e) ++
    s.ownDeadlines.flatMap fun (d : OwnDeadline ts s.event) =>
      (match d.after with | none => v.events | some t => v.on t).filterMap fun (e : Timed) =>
        if holds d.done (e.message, past, ()) then none else dueTime d.due e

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
  return if canSay others[p] v.toShared ms && (brokenBySaying others[p] v.toShared ms).isEmpty then some ms else none

/-- Another party does what it owes. -/
private def settle (n : Node s others) (o : Owed others) : Draw (Option (Turn s others)) := do
  let focus := heldIn (ts.message o.of_.topic) o.of_.message o.of_.time
  for _ in [0:30] do
    let some (x : Sends ts) ← Draw.oneIn others[o.party].sends | return none
    let k ← Draw.below (kindsOf (ts.message x.topic))
    if let some ms ← oneSaid n o.party focus x.topic k then
      if o.isDone (n.view.toShared.say ms).sent then return some (.other o.party ms)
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
def Kind.draw (S : Setting s others) (n : Node s others) (late : Bool) : Kind s others → Draw (Option (Turn s others))
  | .command c => do
    let a : Act s := .command c (← n.around.one (.ask s.commands[c].caller s.commands[c].payload))
    return if a.can n.view then some (.own a) else none
  | .hear h k again => do return (← Draw.oneIn (heardOf n.view h k again)).map fun e => .own (.hear h e.key)
  | .fire t => do return (← Draw.oneIn (dueNow n.view t)).map fun r => .own (.fire t r.key)
  | .say p topic k => do
    let focus ← Draw.among n.around.held {}
    return (← oneSaid n p focus topic k).map (.other p)
  | .wait => drawWait S n late

/-- How many are drawn of a kind before one is taken. -/
private def Kind.draws : Kind s others → Nat
  | .command _ => 8
  | .hear .. => 3
  | .fire _ => 2
  | .say .. => 6
  | .wait => 1

/-! ## A walk -/

/-- What was seen so far, as far as a walk asks for it. -/
structure Known where
  /-- how often each kind was taken after each -/
  after : Array Nat
  outcomes : Std.HashMap UInt64 Nat := {}
  sights : Std.HashMap Sight Nat := {}

/-- What a walk brings home. -/
structure Trip (s : Service ts) (others : List (Party ts)) where
  after : Array Nat := #[]
  outcomes : Array UInt64 := #[]
  /-- the states with something new, and what -/
  nodes : Array (Node s others × Array Sight) := #[]
  /-- what the runs show, the last turn first -/
  reached : Array (Aim × List (Turn s others)) := #[]
  /-- the same of what was shown only by a turn that broke a rule -/
  reachedBroken : Array (Aim × List (Turn s others)) := #[]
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
def isSmall (h : Held) (S : Setting s others) : Bool :=
  let most := S.written.ints.foldl (fun m n => max m n.natAbs) (2 ^ 53)
  let longest := S.written.texts.foldl (fun m s => max m s.1.length) 10000
  h.ints.all (·.natAbs ≤ most) && h.texts.all (·.1.length ≤ longest)

/-- What an act does, worked out once for all that is asked of it. -/
structure Did (ts : Topics) where
  outcome : Outcome
  says : List (ts.One × Val)
  view : View ts

def Did.of (v : View ts) (a : Act s) : Did ts :=
  let outcome := a.outcome v
  let says := outcome.events.flatMap fun e =>
    s.outputs.flatMap fun (o : Output ts s.event) => (run o.messages (e, ())).items.map (o.topic, ·)
  { outcome, says
    view := ⟨v.toShared.say says,
      { data := outcome.events.foldl (fun d e => run s.apply (d, e, ())) v.data
        events := outcome.events.map (⟨·, v.now⟩) ++ v.events
        heard := match a with
          | .hear _ key => v.heard.insert key
          | _ => v.heard }⟩ }

/-- It is what `Meaning` says of the act. -/
theorem Did.of_eq (v : View ts) (a : Act s) : Did.of v a = ⟨a.outcome v, a.says v, after v (.own a)⟩ := rfl

/-- What a turn leaves where the others keep their word in it, whatever the service breaks. -/
def next (v : View ts) (t : Turn s others) : Option (View ts) := match t with
  | .own a => if a.can v then some (after v (.own a)) else none
  | .other p ms => if canSay others[p] v.toShared ms && Turn.promised v t then some (after (s := s) v (.other others[p] ms)) else none
  | .wait n => if mayWait s v n && others.all fun p => (missed p v.toShared n).isEmpty then some (v.wait n) else none

/-- What an act breaks, asked only of what it can have changed, since nothing was broken before it. The past
of a kept state is long, and most of it stays as it is. A run that is told is played as `Meaning` says. -/
def brokenByAct (v : View ts) (a : Act s) (did : Did ts) : List Target :=
  let new := v.leaving did.says
  let added : Verify.Added ts :=
    { sent := new, heard := Verify.newlyHeard new v.sent v.heard (Verify.Act.heardKey a)
      events := did.outcome.events.map (⟨·, v.now⟩) }
  let v' := did.view
  Verify.alwaysBroken s.always (.between s.data v.data v'.data) added v.data v'.data v.ownPast v'.ownPast ++ tooLate s v' ++
    brokenBySaying s.party v.toShared did.says ++
    (match a, did.outcome with
      | .command c ask, .done _ => let c := s.commands[c]
        (fail c.ensures (.con 0 [v.data, v'.data], ask, v.stepVal, ())).map (.ensures c.name)
      | _, _ => []) ++ brokenTime s v v' a

/-- What the service breaks in a turn that is no act of its own. -/
def brokenBesides (v v' : View ts) : Turn s others → List Target
  | .own _ => []
  | .other _ ms =>
    Verify.alwaysBroken s.always (.val v.data) (Verify.addedOther v ms) v.data v'.data v.ownPast v'.ownPast ++ tooLate s v'
  | .wait n => tooLate s v' ++ missed s.party v.toShared n ++ missedOwn s v n

/-- A turn that was drawn, and what it does. -/
structure Drawn (s : Service ts) (others : List (Party ts)) where
  turn : Turn s others
  did : Option (Did ts)
  /-- its kind of outcome -/
  class_ : UInt64

private def Drawn.of (v : View ts) (kind : Nat) : Turn s others → Drawn s others
  | .own a =>
    let did := Did.of v a
    ⟨.own a, some did, mixHash (hash kind) <| match did.outcome with
      | .refused why => mixHash 1 (hash (ctorOf why))
      | .done es => es.foldl (fun h e => mixHash h (hash (ctorOf e))) (hash did.says.length)⟩
  | t => ⟨t, none, hash kind⟩

/-- Where it leads, and what the service breaks in it; `none` where another party breaks its word. -/
def Drawn.play (d : Drawn s others) (v : View ts) : Option (View ts × List Target) := match d.turn, d.did with
  | .own a, some did => some (did.view, brokenByAct v a did)
  | t, _ => (next v t).map fun v' => (v', brokenBesides v v' t)

def Drawn.shows (d : Drawn s others) (v : View ts) : List Aim := match d.turn, d.did with
  | .own a, some did => Act.showsBy v a did.outcome did.says
  | t, _ => Turn.shows v t

/-- The act leaves all as it was. -/
private def Drawn.isIdle (d : Drawn s others) (v : View ts) : Bool := match d.turn, d.did with
  | .own (.hear _ key), some did => did.outcome.events.isEmpty && v.heard.contains key
  | .own _, some did => did.outcome.events.isEmpty
  | _, _ => false

/-- A command that does something, the only kind that is drawn often enough to look which draw breaks a rule. -/
private def Drawn.isDone (d : Drawn s others) : Bool := match d.turn, d.did with
  | .own (.command ..), some did => !did.outcome.events.isEmpty
  | _, _ => false

private def Drawn.breaks (d : Drawn s others) (v : View ts) : Bool := (d.play v).any (!·.2.isEmpty)

/-- Draws of this kind, and of what can happen what was seen least, or what breaks a rule. -/
def best (S : Setting s others) (known : Known) (trip : Trip s others) (n : Node s others) (late : Bool) (i : Nat)
    (kind : Kind s others) : Draw (Option (Drawn s others)) := do
  let mut best : Option (Drawn s others × Nat) := none
  let mut asked := 0
  for _ in [0:kind.draws] do
    if let some t ← kind.draw S n late then
      let d := Drawn.of n.view i t
      let times := (known.outcomes[d.class_]?).elim 0 id + trip.outcomes.count d.class_
      if best.all (times < ·.2) then best := some (d, times)
      if times = 0 then break
      -- the rules cost more than the draws
      if asked < 3 && d.isDone then
        asked := asked + 1
        if d.breaks n.view then return some d
  return best.map (·.1)

def walk (S : Setting s others) (known : Known) (isWanted : Aim → Bool) (from_ : Node s others) (steps : Nat) :
    Draw (Trip s others) := do
  let count := S.kinds.size
  let mut trip : Trip s others := {}
  let mut n := from_
  let mut last := count
  let mut news : Std.HashSet Sight := {}
  -- What takes too long shows where all wait as long as they may.
  let late ← Draw.often 25
  for _ in [0:steps] do
    -- the kind taken least after the last one, by chance where several are
    let mut kind := count
    let mut fewest := 0
    let mut ties := 0
    for h : i in [0:count] do
      if S.kinds[i].isOpen n.view then
        let pair := last * count + i
        let times := (known.after[pair]?).elim 0 id + trip.after.count pair
        if kind = count || times < fewest then
          kind := i; fewest := times; ties := 1
        else if times = fewest then
          ties := ties + 1
          if (← Draw.below ties) = 0 then kind := i
    if late && (← Draw.often 60) then kind := count - 1
    let some k := S.kinds[kind]? | return trip
    trip := { trip with after := trip.after.push (last * count + kind), steps := trip.steps + 1 }
    let some d ← best S known trip n late kind k | continue
    trip := { trip with outcomes := trip.outcomes.push d.class_ }
    let t := d.turn
    let some (view, mine) := d.play n.view | continue
    let path := t :: n.path
    if !mine.isEmpty then
      let found : List (Target × List (Turn s others)) := match t with
        | .wait w => (brokenOnTheWay n.view w).map fun (x, turns) => (x, turns ++ n.path)
        | _ => mine.map (·, path)
      for (x, path) in found do
        if isWanted (.breaks x) then trip := { trip with reached := trip.reached.push (.breaks x, path) }
      for x in d.shows n.view do
        if isWanted x then trip := { trip with reachedBroken := trip.reachedBroken.push (x, path) }
      return trip
    for x in d.shows n.view do
      if isWanted x && !trip.reached.any (·.1 == x) then trip := { trip with reached := trip.reached.push (x, path) }
    last := kind
    if d.isIdle n.view then continue
    if !S.model.fits s.data view.data then continue
    let on := S.goOn n t view
    if !on.around.held.all (isSmall · S) then continue
    n := on
    let new := (sights s S.written n.view n.again).filter fun x =>
      !news.contains x && (known.sights[x]?).all (n.length < ·)
    if !new.isEmpty then
      news := news.insertMany new
      trip := { trip with nodes := trip.nodes.push (n, new) }
  return trip

end

end Tazuna.Explore
