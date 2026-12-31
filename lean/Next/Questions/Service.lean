import Next.Questions.Branch
import Next.Questions.Goal
import Next.Questions.Known
import Next.Questions.Question

/-! **Every question of a service**, made from the spec: each input, each leaf of what it answers with
and each rule; each other party that says something; and the clock. What a service starts with is run. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

variable {ts : Topics} (s : Service ts) (others : List (Peer ts))

/-! ## Acts of its own -/

/-- What is not known of a service, whatever happens. -/
abbrev base : Unknowns :=
  [("state", StateTy ts s.data s.event), ("now", .instant), ("step", .int), ("fresh", .fresh)]

/-- What every question about an act has, and what is singled out for one goal in front. -/
abbrev with_ (extra : Option Ty) (x : String × Ty) : Unknowns := match extra with
  | none => x :: base s
  | some m => ("message", m) :: ("before", .bag m) :: ("after", .bag m) :: x :: base s

/-- A rule to be asked about after an act, given what is asked, heard or due. -/
structure Goal (x : String × Ty) where
  target : Target
  /-- the type of the message to single out, where one is -/
  extra : Option Ty := none
  says : {ctx : List Ty} → Ren (with_ s extra x).tys ctx → Did s ctx → Term ctx .bool

/-- An input, made alike: its answer as a tree, what it is given, and what is known when it happens. -/
structure Acts (leaf : List Ty → Type) where
  name : String
  /-- what is asked, heard or due -/
  unknown : String × Ty
  {arg : Ty}
  tree : Tree leaf [s.data, arg, .step]
  moves : Moves leaf
  events : {ctx : List Ty} → leaf ctx → Option (List (Term ctx s.event))
  given : Term (unknown.2 :: (base s).tys) arg
  premises : List (Term (unknown.2 :: (base s).tys) .bool)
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

/-- The goal at one leaf of the tree. -/
def Acts.at_ {leaf : List Ty → Type} (a : Acts s leaf) (g : Goal s a.unknown) (pick : Nat → Bool) :
    Term (with_ s g.extra a.unknown).tys .bool :=
  let r : Ren (a.unknown.2 :: (base s).tys) (with_ s g.extra a.unknown).tys := past s a.unknown g.extra
  let did : Did s (a.unknown.2 :: (base s).tys) :=
    { st := state s a.unknown, clock := clock s a.unknown, arrives := a.arrives, events := [] }
  Term.give (Term.args3 ((State.data (state s a.unknown)).ren r) (a.given.ren r) ((clock s a.unknown).val.ren r))
    (atLeaf a.moves (us := (with_ s g.extra a.unknown).tys) (fun q l => match a.events l with
        | none => .bool true
        | some events => g.says q
            ((did.ren fun v => q (r v)).write events))
      a.tree Ren.front (Ren.skip [s.data, a.arg, .step]) pick)

/-- What is given of an act. -/
def Acts.known {leaf : List Ty → Type} (a : Acts s leaf) (labels : List Gleam.Str) (extra : Option Ty) :
    List (Term (with_ s extra a.unknown).tys .bool) :=
  (a.premises ++ facts s (withSelf s others) labels (state s a.unknown) (clock s a.unknown)).map
    fun p => p.ren (past s a.unknown extra)

/-- One question for each leaf and each goal. -/
def Acts.questions {leaf : List Ty → Type} (a : Acts s leaf) (labels : List Gleam.Str) : List Question :=
  let plain : Formulas _ (a.known others labels none) := ⟨_, rfl⟩
  let formulas : (extra : Option Ty) → Formulas _ (a.known others labels extra) := fun
    | none => plain
    | some _ => ⟨_, rfl⟩
  a.goals.flatMap fun g =>
    let formulas := formulas g.extra
    (List.range (leaves a.tree)).map fun n =>
      { move := if leaves a.tree == 1 then a.name else s!"{a.name}, branch {n + 1}"
        target := g.target
        us := with_ s g.extra a.unknown
        premises := a.known others labels g.extra
        goal := a.at_ g (· == n)
        formulas }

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

def commandActs (c : Command s.data s.event) : Acts s (Answer c.refusal s.event) where
  name := c.name
  unknown := ("ask", .ask c.caller c.payload)
  tree := c.events
  moves := movesAnswer
  events := refusedOr
  given := Term.v0
  arrives := none
  premises := c.allows.app (Term.args1 Term.v0) ::
    c.requires.map (·.holds.app (Term.args1 (Term.field 1 (Term.v0 (t := .ask c.caller c.payload))))) ++
    noneNew (commandLabels c) (clock s ("ask", .ask c.caller c.payload)).fresh
      (Term.v0 (t := .ask c.caller c.payload))
  goals := goals _ ++ c.ensures.map fun r => {
    target := .ensures c.name r.name, extra := none
    says := fun q d => r.holds.app (Term.args3 (Term.rcd (Term.args2 (State.data d.st) d.data))
      (.var (q .here)) d.clock.val) }

def hearActs (h : Hear ts s.data s.event) : Acts s (Events s.event) where
  name := h.name
  unknown := ("entry", EntryTy (ts.message h.topic))
  tree := h.events
  moves := movesEvents
  events := some
  given := message Term.v0
  premises := [Term.anyOf (on (State.sent (state s ("entry", EntryTy (ts.message h.topic)))) h.topic)
    (Term.same Term.v0 Term.v1)]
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

def fireActs (f : Fin s.timers.length) : Acts s (Events s.event) where
  name := s.timers[f].name
  unknown := ("row", .row s.timers[f].key s.timers[f].value)
  tree := s.timers[f].events
  moves := movesEvents
  events := some
  given := Term.v0
  arrives := none
  premises := rowThere s.timers[f] (State.data (state s ("row", .row s.timers[f].key s.timers[f].value))) Term.v0 ++
    [ifSome (s.timers[f].due.app (Term.args1 (Term.field 1
        (Term.v0 (t := .row s.timers[f].key s.timers[f].value)))))
      (notAfter Term.v0 (clock s ("row", .row s.timers[f].key s.timers[f].value)).now.wk) (.bool false)]
  goals := goals _ ++ if isLimited s.timers[f] then [timeGoal f] else []

def command (c : Command s.data s.event) : List Question := (commandActs c).questions others (commandLabels c)
def hear (h : Hear ts s.data s.event) : List Question := (hearActs h).questions others (labelsOf h.events id)
def fire (f : Fin s.timers.length) : List Question :=
  (fireActs f).questions others (labelsOf s.timers[f].events id)

/-! ## The others, and the clock -/

/-- The entries of each topic, from what is said of each. -/
def eachEntry {ctx : List Ty} : (ts : Topics) → ((t : ts.One) → Term ctx (.bag (EntryTy (ts.message t)))) →
    Terms ctx (entryBags ts).tys
  | [], _ => .nil
  | _ :: ts, f => .cons (f ⟨0, Nat.succ_pos _⟩) (eachEntry ts fun t => f t.succ)

/-- The state before a step in which this party said something, from the one after it: without what has
the number of this step. -/
def beforeSaid {ctx : List Ty} (p : Peer ts) (st : Term ctx (StateTy ts s.data s.event)) (step : Term ctx .int) :
    Term ctx (StateTy ts s.data s.event) :=
  Term.rcd (Term.args3 (State.data st) (Term.rcd (eachEntry ts fun t =>
    if p.speaks t then Term.op1 (.bagFilter _) (Term.args1 (on (State.sent st) t)) (Term.lt (stepOf Term.v0) step.wk)
    else on (State.sent st) t)) (Term.field 2 st))

/-- On its topics all was sent before, or in this step, and then now, and nobody has heard it. -/
def justSaid {ctx : List Ty} (p : Peer ts) (sent : Term ctx (EntriesTy ts)) (c : Clock ctx) : List (Term ctx .bool) :=
  ((List.finRange ts.length).filter p.speaks).map fun t =>
    Term.allOf (on sent t) (Term.or (Term.lt (stepOf Term.v0) c.step.wk)
      (Term.and (Term.and (Term.same (stepOf Term.v0) c.step.wk) (Term.same (sentAt Term.v0) c.now.wk))
        (Term.not (isHeard Term.v0))))

/-- With what it says it keeps its promises. -/
def promisedNow {ctx : List Ty} (peers : List (Peer ts)) (p : Peer ts) (sent : Term ctx (EntriesTy ts)) :
    List (Term ctx .bool) :=
  if p.keeps then p.party.sends.flatMap fun x =>
    if onlyOne peers x.topic then x.promises.map (promiseKept sent x.topic) else []
  else []

/-- The clock beside a state, with nothing in front. -/
def baseClock (s : Service ts) : Clock (base s).tys := ⟨Term.v1, Term.v2, Term.v3⟩

def baseState (s : Service ts) : Term (base s).tys (StateTy ts s.data s.event) := Term.v0

/-- What another party says. The unknown state is the one after it: what has this step's number is new.
So any number of messages has left, on any of its topics. -/
def other (p : Peer ts) : List Question :=
  let st := baseState s
  let premises := justSaid p (State.sent st) (baseClock s) ++ promisedNow (withSelf s others) p (State.sent st) ++
    facts s (withSelf s others) [] (beforeSaid p st (baseClock s).step) (baseClock s)
  let formulas : Formulas _ premises := ⟨_, rfl⟩
  if p.party.sends.isEmpty then [] else s.always.map fun r =>
    { move := s!"{p.party.name} says", target := .always r.name, us := base s, premises, formulas
      goal := r.holds.app (Term.args2 (State.data st) (State.ownPast st)) }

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
def beforeTick : List (Term (base s).tys .bool) :=
  s.hears.flatMap (heardBy (State.sent (baseState s)) (baseClock s).now true) ++
  s.timers.flatMap (rowsBy (State.data (baseState s)) (baseClock s).now true) ++
  facts s (withSelf s others) [] (baseState s) (baseClock s)

/-- The clock is about to leave this instant: what falls due in it is met. -/
def tick : List Question :=
  let st := baseState s
  let premises := beforeTick others
  s.deadlines.map (fun d =>
    { move := "clock", target := .deadline d.name, us := base s, premises
      goal := eachDue (State.sent st) d (Term.imp (Term.same Term.v0 (baseClock s).now.wk2)
        (d.done.app (Term.args2 (message Term.v1) (State.past st).wk2))) }) ++
  s.ownDeadlines.map fun d =>
    { move := "clock", target := .deadline d.name, us := base s, premises
      goal := ownDue st (baseClock s).now d }

end

/-- **Every question of the service**, against these others. -/
def questions : List Question :=
  s.commands.flatMap (command others) ++ s.hears.flatMap (hear others) ++
  (List.finRange s.timers.length).flatMap (fire others) ++
  others.flatMap (other (s := s) others) ++ tick (s := s) others

/-- What a service breaks as it starts, at whatever time. A row with a time is too late at some start. -/
def brokenStart : List Target :=
  let v := start s 0
  (fail s.always (v.data, v.ownPast, ())).map .always ++
  (s.timers.filter fun t => isLimited t && !(dueRows t v.data).isEmpty).map (.rowTooLate ·.name)

end Tazuna.Questions
