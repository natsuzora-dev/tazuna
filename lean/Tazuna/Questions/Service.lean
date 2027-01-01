import Tazuna.Questions.Branch
import Tazuna.Questions.Goal
import Tazuna.Questions.Question
import Tazuna.Questions.Reach

/-! **Every question of a service**, made from the spec: each input, each leaf of what it answers with
and each rule; each other party that says something; and the clock. What a service starts with is run. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

variable {ts : Topics} (s : Service ts) (around : Around ts)

/-! ## Acts of its own -/

/-- What is not known of a service, whatever happens. -/
abbrev base : Unknowns :=
  [("state", StateTy ts s.data s.event), ("now", .instant), ("step", .int), ("fresh", .fresh)]

/-- The clock beside a state, with nothing in front. -/
def baseClock (s : Service ts) : Clock (base s).tys := ⟨Term.v1, Term.v2, Term.v3⟩

def baseState (s : Service ts) : Term (base s).tys (StateTy ts s.data s.event) := Term.v0

/-- What most questions of a service are given. -/
abbrev baseFacts : List (Given (base s).tys) := facts s around (baseState s) (baseClock s)

/-- The same, made once for all of them, and as it is said. -/
structure Based where
  facts : Thunk (List (Given (base s).tys))
  same : facts.get = baseFacts s around
  stated : Thunk (Stated (base s) (baseFacts s around))

def based : Based s around :=
  { facts := .mk fun _ => (baseFacts s around).map Given.kept, same := map_kept _
    stated := .mk fun _ => (Stated.start (baseFacts s around)).settled }

/-- What every question about an act has, and what is singled out for one goal in front. -/
abbrev with_ (extra : Option Ty) (x : String × Ty) : Unknowns := match extra with
  | none => x :: base s
  | some m => ("message", m) :: ("before", .bag m) :: ("after", .bag m) :: x :: base s

/-- A rule to be asked about after an act, given what is asked, heard or due. -/
structure Goal (x : String × Ty) where
  target : Target
  /-- the type of the message to single out, where one is -/
  extra : Option Ty := none
  says : {ctx : List Ty} → Ren (with_ s extra x).tys ctx → Done s ctx → Term ctx .bool

/-- An input, made alike: its answer as a tree, what it is given, and what is known when it happens. -/
structure Input (leaf : List Ty → Type) where
  /-- what is asked, heard or due -/
  unknown : String × Ty
  {arg : Ty}
  tree : Tree leaf [s.data, arg, .step]
  moves : Moves leaf
  events : {ctx : List Ty} → leaf ctx → Option (List (Term ctx s.event))
  refuses {c c' : List Ty} (r : Ren c c') (l : leaf c) : (events (moves r l)).isSome = (events l).isSome
  given : Term (unknown.2 :: (base s).tys) arg
  premises : List (Given (unknown.2 :: (base s).tys))
  arrives : Option (Arrival ts (unknown.2 :: (base s).tys))
  goals : List (Goal s unknown)

section

variable (x : String × Ty)

def clock : Clock (x.2 :: (base s).tys) := ⟨Term.v2, Term.v3, Term.v4⟩
def state : Term (x.2 :: (base s).tys) (StateTy ts s.data s.event) := Term.v1

/-- Past what is singled out. -/
def past (s : Service ts) (x : String × Ty) : (extra : Option Ty) → Ren (x.2 :: (base s).tys) (with_ s extra x).tys
  | none => fun v => v
  | some _ => fun v => .there (.there (.there v))

variable {s} {x}

/-- The act that these events are, at a leaf. -/
def Input.did {leaf : List Ty → Type} (a : Input s leaf) {extra : Option Ty} {ctx : List Ty}
    (q : Ren (with_ s extra a.unknown).tys ctx) (events : List (Term ctx s.event)) : Did s ctx :=
  (Did.ren { st := state s a.unknown, clock := clock s a.unknown, arrives := a.arrives, events := [] }
    fun v => q (past s a.unknown extra v)).write events

/-- What a tree is given, as the question has it. -/
def Input.args {leaf : List Ty → Type} (a : Input s leaf) (extra : Option Ty) :
    Terms (with_ s extra a.unknown).tys [s.data, a.arg, .step] :=
  Term.args3 ((State.data (state s a.unknown)).ren (past s a.unknown extra)) (a.given.ren (past s a.unknown extra))
    ((clock s a.unknown).val.ren (past s a.unknown extra))

/-- A leaf, and what is so after the act that it is: all that the goals there read. -/
structure Outcome (s : Service ts) (us : Unknowns) where
  {ctx : List Ty}
  sees : Ren us.tys ctx
  done : Done s ctx
  place : Place us ctx

/-- Where the tree starts. -/
def Input.root {leaf : List Ty → Type} (a : Input s leaf) (extra : Option Ty) :
    Place (with_ s extra a.unknown) ([s.data, a.arg, .step] ++ (with_ s extra a.unknown).tys) :=
  (Place.start _).give (a.args extra)

/-- The leaf of this number, read once for all the goals. None for a refusal. -/
def Input.outcome {leaf : List Ty → Type} (a : Input s leaf) {extra : Option Ty}
    (p : Place (with_ s extra a.unknown) ([s.data, a.arg, .step] ++ (with_ s extra a.unknown).tys)) (n : Nat) :
    Option (Outcome s (with_ s extra a.unknown)) :=
  match h : reach a.moves a.tree Ren.front (Ren.skip [s.data, a.arg, .step]) p.values p.shapes n with
  | none => none
  | some l => (a.events l.leaf).map fun events =>
    let d := a.did l.sees events
    { sees := fun v => .there (.there (l.sees v)), done := d.done
      place := Place.give ⟨l.values, l.shapes, reach_stands a.moves a.tree p.stands h⟩ (Term.args2 d.nextData d.nextOwn) }

def Goal.claim {x : String × Ty} (g : Goal s x) (o : Thunk (Option (Outcome s (with_ s g.extra x)))) :
    Claim (with_ s g.extra x) := Place.claim fun _ => o.get.map fun o => ⟨_, o.place, g.says o.sees o.done⟩

/-- Past all that an act has besides `base`. -/
def inFront (s : Service ts) (x : String × Ty) (extra : Option Ty) : Ren (base s).tys (with_ s extra x).tys :=
  fun v => past s x extra (.there v)

/-- What is given of this act alone. -/
def Input.own {leaf : List Ty → Type} (a : Input s leaf) (labels : List Gleam.Str) (extra : Option Ty) :
    List (Given (with_ s extra a.unknown).tys) :=
  (a.premises ++ factsNew s around labels (state s a.unknown) (clock s a.unknown)).map
    fun p => p.ren (past s a.unknown extra)

/-- What is given of an act. -/
def Input.known {leaf : List Ty → Type} (a : Input s leaf) (labels : List Gleam.Str) (extra : Option Ty) :
    List (Given (with_ s extra a.unknown).tys) :=
  a.own around labels extra ++ (baseFacts s around).map fun p => p.ren (inFront s a.unknown extra)

/-- What an act has besides `base`. -/
def front (extra : Option Ty) (x : String × Ty) : Unknowns := match extra with
  | none => [x]
  | some m => [("message", m), ("before", .bag m), ("after", .bag m), x]

/-- Of what is given of this act, `own`, after what every act of the service is given. A function of its own, called
where it is asked for: what is written out in a thunk may be made before it. -/
private def Based.with_ (based : Based s around) (x : String × Ty) (extra : Option Ty)
    (own : Unit → List (Given (with_ s extra x).tys)) :
    Stated _ (own () ++ (baseFacts s around).map fun p => p.ren (inFront s x extra)) :=
  (based.stated.get.over (r := inFront s x extra) (by cases extra <;> exact fun _ => rfl) (front extra x).eachFacts
    (by cases extra <;> exact fun _ _ h => facts_append (us := base s) (front := front _ x) h) (own ())).settled

/-- What is given, said. -/
def Input.said {leaf : List Ty → Type} (a : Input s leaf) (labels : List Gleam.Str)
    (based : Based s around) (extra : Option Ty) : Written _ (a.known around labels extra) :=
  { whole := fun _ => a.known around labels extra
    stated := .mk fun _ => based.with_ around a.unknown extra fun _ => a.own around labels extra
    sub := fun _ h _ => h }

/-- What is given and is not aside. -/
private def Input.near {leaf : List Ty → Type} (a : Input s leaf) (labels : List Gleam.Str) (extra : Option Ty) (_ : Unit) :
    List (Given (with_ s extra a.unknown).tys) := (a.own around labels extra).filter (!·.aside)

/-- The same without what is aside, where something is. -/
def Input.saidLess {leaf : List Ty → Type} (a : Input s leaf) (labels : List Gleam.Str)
    (based : Based s around) (extra : Option Ty) : Option (Written _ (a.known around labels extra)) :=
  if a.premises.any (·.aside) then
    some {
      whole := fun _ => a.near around labels extra () ++ (baseFacts s around).map fun p => p.ren (inFront s a.unknown extra)
      stated := .mk fun _ => based.with_ around a.unknown extra (a.near around labels extra)
      sub := fun _ hp _ => (List.mem_append.1 hp).elim
        (fun hp => List.mem_append_left _ (List.mem_filter.1 hp).1) (List.mem_append_right _) }
  else none

/-- What the goals at a leaf read is made once where nothing is singled out, as for most. -/
def Input.outcomeOf {leaf : List Ty → Type} (a : Input s leaf) (n : Nat) (plain : Thunk (Option (Outcome s (with_ s none a.unknown)))) :
    (extra : Option Ty) → Thunk (Option (Outcome s (with_ s extra a.unknown)))
  | none => plain
  | some m => .mk fun _ => a.outcome (a.root (some m)) n

/-- One question for each goal and each leaf with events. A refusal changes nothing. -/
def Input.questions {leaf : List Ty → Type} (a : Input s leaf) (what : Happens s) (labels : List Gleam.Str)
    (based : Based s around) : List Question :=
  let given := fun (extra : Option Ty) (_ : Unit) =>
    a.own around labels extra ++ based.facts.get.map fun p => p.ren (inFront s a.unknown extra)
  have same (extra : Option Ty) : a.known around labels extra = given extra () := by simp only [given, based.same]; rfl
  let written := fun (extra : Option Ty) => (a.said around labels based extra).as (same extra)
  let less := fun (extra : Option Ty) => (a.saidLess around labels based extra).map (·.as (same extra))
  let plain := written none
  let plainLess := less none
  let root := Thunk.mk fun _ => a.root none
  let ns := (leavesWhere (fun l => (a.events l).isSome) a.tree).map fun n => (n, Thunk.mk fun _ => a.outcome root.get n)
  a.goals.flatMap fun g =>
    let setup : Setup :=
      { us := with_ s g.extra a.unknown, given := given g.extra
        written := match g.extra with | none => plain | some m => written (some m)
        less := match g.extra with | none => plainLess | some m => less (some m) }
    ns.map fun (n, plain) =>
      { cause := .step s (around.others.map (·.party)) what, branch := if leaves a.tree == 1 then none else some (n + 1)
        rule := ⟨around.me, g.target⟩
        setup
        claim := g.claim (a.outcomeOf n plain g.extra) }

/-- The rules that every act is asked about. -/
def goals (x : String × Ty) : List (Goal s x) :=
  s.always.map (fun r => { target := .always r.name, says := fun _ d => d.always r }) ++
  s.timers.flatMap (fun t => match t.lateBy with
    | .noLimit => []
    | .atMost _ => [{ target := .rowTooLate t.name
                      says := fun _ d => Term.all (rowsBy d.data d.clock.now false t) }]) ++
  s.outputs.flatMap fun (o : Output ts s.event) =>
    let few := s.outputs.all fun o' => o'.topic != o.topic || o'.messages.most.any (· ≤ 1)
    o.promises.map fun r =>
      if few then { target := .promise (ts.get o.topic).name r.name, says := fun _ d => d.promise r none }
      else { target := .promise (ts.get o.topic).name r.name, extra := some (ts.message o.topic)
             says := fun q d => d.promise r (some (.var (q .here), .var (q (.there .here)), .var (q (.there (.there .here))))) }

def movesEvents {event : Ty} : Moves (Events event) := fun r l => l.map (·.ren r)

def movesAnswer {refusal event : Ty} : Moves (Answer refusal event)
  | _, _, r, .error why => .error (why.ren r)
  | _, _, r, .ok events => .ok (events.map (·.ren r))

/-- The labels of the new ids of a tree. -/
def labelsOf {leaf : List Ty → Type} {ctx : List Ty} (tree : Tree leaf ctx)
    (events : {ctx : List Ty} → leaf ctx → List (Term ctx s.event)) : List Gleam.Str :=
  ((tree.term fun l => Term.listOf (events l)).labels).eraseDups

def refusedOr {refusal event : Ty} {ctx : List Ty} : Answer refusal event ctx → Option (List (Term ctx event))
  | .error _ => none
  | .ok es => some es

def commandLabels (c : Command s.data s.event) : List Gleam.Str :=
  labelsOf c.events fun | .error _ => [] | .ok es => es

def commandInput (c : Command s.data s.event) : Input s (Answer c.refusal s.event) where
  unknown := ("ask", .ask c.caller c.payload)
  tree := c.events
  moves := movesAnswer
  events := refusedOr
  refuses := fun _ l => by cases l <;> rfl
  given := Term.v0
  arrives := none
  premises := inEveryRun <| c.allows.app (Term.args1 Term.v0) ::
    c.requires.map (·.holds.app (Term.args1 (Term.field 1 (Term.v0 (t := .ask c.caller c.payload))))) ++
    noneNew (commandLabels c) (clock s ("ask", .ask c.caller c.payload)).fresh
      (Term.v0 (t := .ask c.caller c.payload))
  goals := goals _ ++ c.ensures.map fun r => {
    target := .ensures c.name r.name, extra := none
    says := fun q d => r.holds.app (Term.args3 (Term.rcd (Term.args2 (State.data d.st) d.data))
      (.var (q .here)) d.clock.val) }

def messageInput (around : Around ts) (h : Hear ts s.data s.event) : Input s (Events s.event) where
  unknown := ("entry", EntryTy (ts.message h.topic))
  tree := h.events
  moves := movesEvents
  events := some
  refuses := fun _ _ => rfl
  given := message Term.v0
  premises :=
    let sent := State.sent (state s ("entry", EntryTy (ts.message h.topic)))
    (if (ts.message h.topic).simple then inEveryRun else inEveryRunAside)
        [Term.anyOf (on sent h.topic) (Term.same Term.v0 Term.v1)] ++
      promisedOf (withSelf s around) sent h.topic Term.v0
  arrives := some ⟨h.topic, stepOf (m := ts.message h.topic) Term.v0, nthOf (m := ts.message h.topic) Term.v0⟩
  goals := goals _

/-- The row is there. -/
def rowThere {ctx : List Ty} (t : Timer s.data s.event) (data : Term ctx s.data) (row : Term ctx (.row t.key t.value)) :
    List (Term ctx .bool) :=
  if hk : t.key.simple = true then
    [Term.same (Term.op (.tableGet t.key t.value hk) (Term.args2 (t.rows.app (Term.args1 data)) (Term.field 0 row)))
      (Term.ok_ (Term.field 1 row))]
  else []

/-- After it fired at this row, time can go on. -/
def timeGoal (f : Fin s.timers.length) : Goal s ("row", .row s.timers[f].key s.timers[f].value) where
  target := .timeStands
  extra := none
  says := fun q d =>
    let row : Term _ (.row s.timers[f].key s.timers[f].value) := .var (q .here)
    d.goesOn f (Term.field 0 row) (Term.field 1 row)

def timerInput (f : Fin s.timers.length) : Input s (Events s.event) where
  unknown := ("row", .row s.timers[f].key s.timers[f].value)
  tree := s.timers[f].events
  moves := movesEvents
  events := some
  refuses := fun _ _ => rfl
  given := Term.v0
  arrives := none
  premises := inEveryRun <| rowThere s.timers[f] (State.data (state s ("row", .row s.timers[f].key s.timers[f].value))) Term.v0 ++
    [ifSome (s.timers[f].due.app (Term.args1 (Term.field 1
        (Term.v0 (t := .row s.timers[f].key s.timers[f].value)))))
      (notAfter Term.v0 (clock s ("row", .row s.timers[f].key s.timers[f].value)).now.wk) (.bool false)]
  goals := goals _ ++ if isLimited s.timers[f] then [timeGoal f] else []

section

variable (based : Based s around)

def command (c : Fin s.commands.length) : List Question :=
  (commandInput s.commands[c]).questions around (.command c) (commandLabels s.commands[c]) based
def arrival (h : Fin s.hears.length) : List Question :=
  (messageInput around s.hears[h]).questions around (.arrival h) (labelsOf s.hears[h].events id) based
def timer (f : Fin s.timers.length) : List Question :=
  (timerInput f).questions around (.timer f) (labelsOf s.timers[f].events id) based

end

/-! ## The others, and the clock -/

/-- The entries of each topic, from what is said of each. -/
def eachEntry {ctx : List Ty} : (ts : Topics) → ((t : ts.One) → Term ctx (.bag (EntryTy (ts.message t)))) →
    Terms ctx (entryBags ts).tys
  | [], _ => .nil
  | _ :: ts, f => .cons (f ⟨0, Nat.succ_pos _⟩) (eachEntry ts fun t => f t.succ)

/-- What is not known where another party speaks: what it says, on each of its topics. -/
abbrev saying (_ : Service ts) : String × Ty := ("said", EntriesTy ts)

/-- The state once this party has said this. -/
def afterSaid {ctx : List Ty} (p : Peer ts) (st : Term ctx (StateTy ts s.data s.event)) (said : Term ctx (EntriesTy ts)) :
    Term ctx (StateTy ts s.data s.event) :=
  Term.rcd (Term.args3 (State.data st) (Term.rcd (eachEntry ts fun t =>
    if p.speaks t then Term.op (.bagAppend _) (Term.args2 (on said t) (on (State.sent st) t)) else on (State.sent st) t))
    (Term.field 2 st))

/-- It is said in this step and now, and nobody has heard it. -/
def justSaid {ctx : List Ty} (p : Peer ts) (said : Term ctx (EntriesTy ts)) (c : Clock ctx) : List (Term ctx .bool) :=
  ((List.finRange ts.length).filter p.speaks).map fun t =>
    Term.allOf (on said t) (Term.and (Term.and (Term.same (stepOf Term.v0) c.step.wk) (Term.same (sentAt Term.v0) c.now.wk))
      (Term.not (isHeard Term.v0)))

/-- What is given where this party speaks. -/
def saidOwn (p : Peer ts) (_ : Unit) : List (Given (with_ s none (saying s)).tys) :=
  let said : Term ((saying s).2 :: (base s).tys) (EntriesTy ts) := Term.v0
  let own : List (Given ((saying s).2 :: (base s).tys)) := inEveryRun (justSaid p said (clock s (saying s))) ++
    if around.near.party p.who then promisesKept (withSelf s around) p (State.sent (afterSaid p (state s (saying s)) said)) else []
  own

/-- What another party says: any number of messages, on any of its topics. -/
def other (based : Based s around) (p : Peer ts) : List Question :=
  let us := with_ s none (saying s)
  let st := state s (saying s)
  let given := fun u => saidOwn (s := s) around p u ++ based.facts.get.map fun g => g.ren (inFront s (saying s) none)
  let written : Written us (saidOwn (s := s) around p () ++ (baseFacts s around).map fun g => g.ren (inFront s (saying s) none)) :=
    { whole := fun _ => _, stated := .mk fun _ => based.with_ around (saying s) none (saidOwn around p), sub := fun _ h _ => h }
  let setup : Setup := { us, given, written := written.as (by simp only [given, based.same]) }
  let place := Thunk.mk fun _ => (Place.start us).give (Term.args2 (State.data st) (State.ownPast (afterSaid p st Term.v0)))
  if p.party.sends.isEmpty then [] else s.always.map fun r =>
    { cause := .step s (around.others.map (·.party)) (.says p.party), rule := ⟨around.me, .always r.name⟩, setup
      claim := Place.claim fun _ => some ⟨_, place.get, r.holds.app (Term.args2 Term.v0 Term.v1)⟩ }

/-- What a service's own deadline is after. -/
def ofOwn {ctx : List Ty} (st : Term ctx (StateTy ts s.data s.event)) :
    (after : Option ts.One) → Term ctx (.bag (.timed (ts.orEvents s.event after)))
  | none => Term.field 2 st
  | some t => Term.history (State.past st) t

/-- Whatever of its own falls due now is done. -/
def ownDue {ctx : List Ty} (st : Term ctx (StateTy ts s.data s.event)) (now : Term ctx .instant)
    (d : OwnDeadline ts s.event) : Term ctx .bool :=
  Term.allOf (ofOwn st d.after) (ifSome (d.due.app (Term.args2 (Term.message Term.v0) (Term.sentAt Term.v0)))
    (Term.imp (Term.same (latest Term.v0 (Term.sentAt Term.v1)) now.wk2)
      (d.done.app (Term.args2 (Term.message Term.v1) (State.ownPast st).wk2))) (.bool true))

/-- What the clock waits for is there. -/
def waited : List (Given (base s).tys) :=
  inEveryRun (s.hears.flatMap (heardBy (State.sent (baseState s)) (baseClock s).now true) ++
    s.timers.flatMap (rowsBy (State.data (baseState s)) (baseClock s).now true))

/-- The clock is about to leave this instant: what falls due in it is met. -/
def tick (based : Based s around) : List Question :=
  let st := baseState s
  let setup : Setup := { us := base s, given := fun _ => waited ++ (baseFacts s around).map (·.ren fun v => v)
                         written := {
                           whole := fun _ => _
                           stated := .mk fun _ => (based.stated.get.over (fun _ => rfl) []
                             (fun _ _ h => ⟨h, fun _ hf => nomatch hf⟩) waited).settled
                           sub := fun _ h _ => h } }
  s.deadlines.map (fun d =>
    { cause := .step s (around.others.map (·.party)) .clock, rule := ⟨around.me, .deadline d.name⟩, setup
      claim := .of fun _ => eachDue (State.sent st) d (Term.imp (Term.same Term.v0 (baseClock s).now.wk2)
        (d.done.app (Term.args2 (message Term.v1) (State.past st).wk2))) }) ++
  s.ownDeadlines.map fun d =>
    { cause := .step s (around.others.map (·.party)) .clock, rule := ⟨around.me, .deadline d.name⟩, setup
      claim := .of fun _ => ownDue st (baseClock s).now d }

end

/-- **Every question of the service**, among these others. -/
def questions : List Question :=
  let based := based s around
  (List.finRange s.commands.length).flatMap (command around based) ++
  (List.finRange s.hears.length).flatMap (arrival around based) ++
  (List.finRange s.timers.length).flatMap (timer around based) ++
  around.others.flatMap (other (s := s) around based) ++ tick (s := s) around based

/-- What a service breaks as it starts, at whatever time. A row with a time is too late at some start. -/
def brokenStart : List Target :=
  let v := start s 0
  (fail s.always (v.data, v.ownPast, ())).map .always ++
  (s.timers.filter fun t => isLimited t && !(dueRows t v.data).isEmpty).map (.rowTooLate ·.name)

end Tazuna.Questions
