import Tazuna.Explore.Draws

/-! One walk through the states of a service: from a kept state, each turn of a kind that was taken least
often after the one before, and of several that are drawn the one that does something and whose outcome was
seen least. It ends where a rule breaks: what the others say holds only as long as none is broken. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

/-- How often each of so many kinds was taken after each. Where none was taken before, their number stands for it. -/
structure Pairs where
  kinds : Nat
  times : Array Nat

def Pairs.none_ (kinds : Nat) : Pairs := ⟨kinds, .replicate ((kinds + 1) * kinds) 0⟩

def Pairs.of (p : Pairs) (last kind : Nat) : Nat := (p.times[last * p.kinds + kind]?).elim 0 id

def Pairs.add (p : Pairs) (last kind : Nat) : Pairs := { p with times := p.times.modify (last * p.kinds + kind) (· + 1) }

/-- What was seen so far, as far as a walk asks for it. -/
structure Tally where
  after : Pairs
  outcomes : Std.HashMap UInt64 Nat := {}
  /-- each with the number that it has at its place -/
  sights : Std.HashMap Sight Nat := {}

def Tally.came (t : Tally) (outcome : UInt64) : Tally :=
  { t with outcomes := t.outcomes.insert outcome ((t.outcomes[outcome]?).elim 0 id + 1) }

/-- A run that shows something in its last turn, or breaks a rule. -/
structure Reach (s : Service ts) (others : List (Party ts)) where
  aim : Aim s
  /-- the last turn first -/
  path : List (Turn s others)
  /-- nothing is broken before, and in the last turn nothing else than what it is for -/
  isClean : Bool := true

/-- What a walk brings home. -/
structure Trip (s : Service ts) (others : List (Party ts)) where
  /-- each kind that was taken, after the one before it -/
  taken : Array (Nat × Nat) := #[]
  outcomes : Array UInt64 := #[]
  /-- the states with something new, and all that is seen of them -/
  nodes : Array (Node s others × Array Sight) := #[]
  reached : Array (Reach s others) := #[]

/-- With the run for those of these that are wanted and that it has none for. -/
private def Trip.show (t : Trip s others) (isWanted : Aim s → Bool) (aims : List (Aim s)) (path : List (Turn s others))
    (isClean : Bool := true) : Trip s others :=
  { t with reached := aims.foldl (fun reached aim =>
      if isWanted aim && !reached.any (·.aim == aim) then reached.push { aim, path, isClean } else reached) t.reached }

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

/-- A turn that was drawn. -/
structure Drawn (s : Service ts) (others : List (Party ts)) where
  /-- where a message arrives as soon as it is said, the turn that says it and the state before that -/
  said : Option (Turn s others × View ts) := none
  /-- the state that the turn is taken in -/
  at_ : View ts
  turn : Taken s others
  /-- where it leads -/
  view : Option (View ts)
  /-- its kind of outcome -/
  class_ : UInt64

def Drawn.of (v : View ts) (kind : Nat) (t : Turn s others) : Drawn s others :=
  let turn := Taken.of v t
  { at_ := v, turn, view := turn.view v
    class_ := match turn with
      | .own _ did => mixHash (hash kind) <| match did.outcome with
        | .refused why => mixHash 1 (hash (ctorOf why))
        | .done es => es.foldl (fun h e => mixHash h (hash (ctorOf e))) (hash did.says.length)
      | _ => hash kind }

/-- What the service is told, together with what it does when it hears it. -/
private def Drawn.heard (d : Drawn s others) (kind : Nat) : Drawn s others :=
  let on : Option (Drawn s others) := do
    let .other _ ((topic, _) :: _) := d.turn | none
    let v ← d.view
    let h ← (List.finRange s.hears.length).find? (s.hears[·].topic == topic)
    let e ← v.sent.find? fun e => e.topic == topic && !d.at_.sent.any (·.key == e.key)
    some { Drawn.of v kind (.own (.arrival h e.key)) with said := some (d.turn.turn, d.at_) }
  -- a message may be too late to arrive in this instant
  (on.filter (·.view.isSome)).elim d id

/-- Where it leads, and what the service breaks in it; `none` where it breaks a rule already as it is told. -/
private def Drawn.play (rules : Verify.Rules s) (d : Drawn s others) : Option (View ts × List Target) :=
  if d.said.any fun (t, v) => !((Taken.of v t).broken rules v d.at_).isEmpty then none
  else d.view.map fun v' => (v', d.turn.broken rules d.at_ v')

/-- The run that it ends, after this one. -/
def Drawn.onto (d : Drawn s others) (path : List (Turn s others)) : List (Turn s others) :=
  d.turn.turn :: (d.said.map (·.1)).toList ++ path

/-- The act leaves all as it was. A timer that fires and does nothing is no such act: the time may stand by it. -/
private def Drawn.isIdle (d : Drawn s others) : Bool := match d.turn with
  | .own (.arrival _ key) did => did.outcome.events.isEmpty && d.at_.heard.contains key
  | .own (.command ..) did => did.outcome.events.isEmpty
  | _ => false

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
      | some { turn := .own (.command c ask) _, .. } =>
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
def follow (rules : Verify.Rules s) (v : View ts) (turns : List (Turn s others)) (sound : Bool) : Option (View ts) :=
  turns.foldlM (init := v) fun v t =>
    let t := Taken.of v t
    (t.view v).filter fun v' => !sound || (t.broken rules v v').isEmpty

/-- A state like this one, by a run without those turns since `from_` that what is new in it does not need. What is
kept stays small by it, and so does all that goes on from there. -/
def trimmed (S : Setting s others) (from_ n : Node s others) (new : Array Sight) : Node s others := Id.run do
  let before := from_.path.reverse
  let keeps (turns : List (Turn s others)) : Bool :=
    (follow S.rules from_.view (turns.drop before.length) false).any fun v =>
      let seen := sights S.written.ints s v
      new.all seen.contains && S.model.fits s.name v.data
  let mut run := n.path.reverse
  let mut i := run.length
  while before.length < i do
    i := i - 1
    let shorter := without run i 1
    if keeps shorter then run := shorter
  let since := run.drop before.length
  if run.length = n.path.length || (follow S.rules from_.view since true).isNone then return n
  return since.foldl (init := from_) fun n t =>
    ((next n.view t).map (S.goOn n t)).elim n id

/-- After what was drawn, which leads to `v`. -/
def Setting.after (S : Setting s others) (n : Node s others) (d : Drawn s others) (v : View ts) : Node s others :=
  S.goOn (d.said.elim n fun (t, _) => S.goOn n t d.at_) d.turn.turn v

/-- A walk of so many turns from this state. -/
def walk (S : Setting s others) (known : Tally) (isWanted : Aim s → Bool) (from_ : Node s others) (steps : Nat) :
    Draw (Trip s others) := do
  let mut trip : Trip s others := {}
  let mut n := from_
  let mut last := S.kinds.size
  let mut news : Std.HashSet Sight := {}
  -- What takes too long shows where all wait as long as they may, and nothing arrives as soon as it is said.
  let late ← Draw.often 15
  for _ in [0:steps] do
    let sofar := trip.taken
    let mut kind ← takenLeast S.kinds (·.isOpen n.view) fun i => known.after.of last i + sofar.count (last, i)
    -- the last kind is to wait
    if late && (← Draw.often 60) then kind := S.kinds.size - 1
    let some k := S.kinds[kind]? | return trip
    trip := { trip with taken := trip.taken.push (last, kind) }
    last := kind
    let all ← drawn S known trip n late kind k (!late && (← Draw.often 80))
    trip := { trip with outcomes := all.foldl (fun outcomes d => outcomes.push d.1.class_) trip.outcomes }
    -- an act that leaves all as it was shows what it does, and takes the walk nowhere
    let (idle, acts) := all.partition (·.1.isIdle)
    trip := idle.foldl (fun t (d, _) => t.show isWanted (d.turn.shows d.at_) (d.onto n.path)) trip
    let some d := rarest acts | continue
    let some (view, mine) := d.play S.rules | continue
    let path := d.onto n.path
    let shows := d.turn.shows d.at_
    if !mine.isEmpty then
      let found : List (Target × List (Turn s others)) := match d.turn with
        | .wait w => (brokenOnTheWay n.view w).map fun (x, turns) => (x, turns ++ n.path)
        | _ => mine.map (·, path)
      return (found.foldl (fun t (x, path) => t.show isWanted [.breaks x] path) trip).show isWanted shows path (isClean := false)
    trip := trip.show isWanted shows path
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

end Tazuna.Explore
