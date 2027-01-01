import Tazuna.Questions.Near

/-! What is known of every state that a run leads to, as terms over that state. Each of these is a
premise of a question; that each is true is in `Questions.Facts`, and nothing else is ever taken. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {ctx : List Ty}

/-! ## Words -/

def ms (n : Nat) : Term ctx .duration := Term.op .durationMilliseconds (Term.args1 (.int n))
def isBefore (a b : Term ctx .instant) : Term ctx .bool := Term.op .instantIsBefore (Term.args2 a b)
def notAfter (a b : Term ctx .instant) : Term ctx .bool := Term.not (Term.op .instantIsAfter (Term.args2 a b))
def later (t : Term ctx .instant) (n : Nat) : Term ctx .instant := Term.later t (ms n)
def latest (a b : Term ctx .instant) : Term ctx .instant := .ite (notAfter a b) b a

/-- What an `Option` that is there says, and `none_` where it is not. -/
def ifSome {a t : Ty} (x : Term ctx (.opt a)) (there : Term (a :: ctx) t) (none_ : Term ctx t) : Term ctx t :=
  .case x (.cons there (.cons none_ .nil))

/-- The messages of a topic, each with what the engine knows of it. -/
def on (sent : Term ctx (EntriesTy ts)) (t : ts.One) : Term ctx (.bag (EntryTy (ts.message t))) :=
  Term.field t.1 sent (entryBags_at ts t)

section

variable {m : Ty} (x : Term ctx (EntryTy m))

def message : Term ctx m := Term.field 0 x
def sentAt : Term ctx .instant := Term.field 1 x
def stepOf : Term ctx .int := Term.field 2 x
def nthOf : Term ctx .int := Term.field 3 x
def isHeard : Term ctx .bool := Term.field 4 x

end

/-- One step is made of these: the instant, its number, and the same number as new ids are made of it. -/
structure Clock (ctx : List Ty) where
  now : Term ctx .instant
  step : Term ctx .int
  fresh : Term ctx .fresh

def Clock.ren {ctx' : List Ty} (c : Clock ctx) (r : Ren ctx ctx') : Clock ctx' :=
  ⟨c.now.ren r, c.step.ren r, c.fresh.ren r⟩

def Clock.val (c : Clock ctx) : Term ctx .step := Term.rcd (Term.args2 c.now c.fresh)

/-! ## Of what was sent -/

/-- Nothing was sent later than now, or in this step. -/
def sentBefore (sent : Term ctx (EntriesTy ts)) (c : Clock ctx) (t : ts.One) : Term ctx .bool :=
  Term.allOf (on sent t) (Term.and (notAfter (sentAt Term.v0) c.now.wk) (Term.lt (stepOf Term.v0) c.step.wk))

/-- Two entries are the same. -/
def sameKey {m : Ty} (x y : Term ctx (EntryTy m)) : Term ctx .bool :=
  Term.and (Term.same (stepOf x) (stepOf y)) (Term.same (nthOf x) (nthOf y))

/-- No two messages have the same step and place. -/
def apart (sent : Term ctx (EntriesTy ts)) (t : ts.One) : Term ctx .bool :=
  Term.allOf (on sent t) (Term.allOf (on sent.wk t)
    (Term.imp (sameKey Term.v0 Term.v1) (Term.same Term.v0 Term.v1)))

/-- Of two messages, the one of no later step was sent no later. -/
def inOrder (sent : Term ctx (EntriesTy ts)) (t u : ts.One) : Term ctx .bool :=
  Term.allOf (on sent t) (Term.allOf (on sent.wk u)
    (Term.imp (Term.le (stepOf Term.v1) (stepOf Term.v0)) (notAfter (sentAt Term.v1) (sentAt Term.v0))))

/-- What a promise on a message is judged by; see `Entry.before`. -/
def before (sent : Term ctx (EntriesTy ts)) (topic : ts.One) (step nth : Term ctx .int) : Term ctx (.past ts) :=
  Term.give (Term.args2 step nth) (State.before (sent.ren (Ren.skip [.int, .int])) topic .here (.there .here))

/-- This message kept this promise when it left. -/
def promiseAt (sent : Term ctx (EntriesTy ts)) (t : ts.One) (r : Rule [ts.message t, .instant, .past ts])
    (x : Term ctx (EntryTy (ts.message t))) : Term ctx .bool :=
  r.holds.app (Term.args3 (message x) (sentAt x) (before sent t (stepOf x) (nthOf x)))

/-- Every message of a topic did. -/
def promiseKept (sent : Term ctx (EntriesTy ts)) (t : ts.One)
    (r : Rule [ts.message t, .instant, .past ts]) : Term ctx .bool :=
  Term.allOf (on sent t) (promiseAt sent.wk t r Term.v0)

/-- What had been sent when the clock left this instant. -/
def pastUpTo (sent : Term ctx (EntriesTy ts)) (time : Term ctx .instant) : Term ctx (.past ts) :=
  State.pastWhere sent fun _ => notAfter (sentAt Term.v0) time.wk

/-- What is true of each message at the instant a deadline names for it, where it names one. -/
def eachDue (sent : Term ctx (EntriesTy ts)) (d : Deadline ts)
    (holds : Term (.instant :: EntryTy (ts.message d.after) :: ctx) .bool) : Term ctx .bool :=
  Term.allOf (on sent d.after)
    (ifSome (d.due.app (Term.args2 (message Term.v0) (sentAt Term.v0)))
      (.let_ (latest Term.v0 (sentAt Term.v1)) (holds.ren (Ren.lift fun v => .there v))) (.bool true))

/-- What fell due before now was met, judged by what there was then. -/
def deadlineMet (sent : Term ctx (EntriesTy ts)) (now : Term ctx .instant) (d : Deadline ts) : Term ctx .bool :=
  eachDue sent d (Term.imp (isBefore Term.v0 now.wk2)
    (d.done.app (Term.args2 (message Term.v1) (pastUpTo sent.wk2 Term.v0))))

/-! ## Of what was heard, and of rows -/

/-- What has to arrive by now has arrived, or before the clock goes on. -/
def heardBy {data event : Ty} (sent : Term ctx (EntriesTy ts)) (now : Term ctx .instant)
    (goesOn : Bool) (h : Hear ts data event) : List (Term ctx .bool) :=
  match h.lateBy with
  | .atMost n => [Term.allOf (on sent h.topic) (Term.or (isHeard Term.v0)
      ((if goesOn then isBefore else notAfter) now.wk (later (sentAt Term.v0) n)))]
  | .noLimit => []

/-- For each row of a timer that has a time: the body is given the time, the key and the value. No key is
of a type that keys may not have, so there nothing is said. -/
def eachRow {data event : Ty} (t : Timer data event) (d : Term ctx data)
    (body : Term (.instant :: t.key :: t.value :: ctx) .bool) : Term ctx .bool :=
  if hk : t.key.simple = true then
    Term.op1 (.tableAll t.key t.value hk) (Term.args1 (t.rows.app (Term.args1 d)))
      (ifSome (t.due.app (Term.args1 Term.v1)) body (.bool true))
  else .bool true

/-- No row is too late, or none will be once the clock has gone on. -/
def rowsBy {data event : Ty} (d : Term ctx data) (now : Term ctx .instant) (goesOn : Bool)
    (t : Timer data event) : List (Term ctx .bool) :=
  match t.lateBy with
  | .atMost n => [eachRow t d ((if goesOn then isBefore else notAfter) now.wk3 (later Term.v0 n))]
  | .noLimit => []

/-! ## Of ids -/

mutual

def _root_.Tazuna.Core.Ty.hasId : Ty → Bool
  | .atom a => a == .id
  | .data _ cs => cs.hasId
  | .list a => a.hasId
  | .table k v => k.hasId || v.hasId
  | .bag a => a.hasId

def _root_.Tazuna.Core.Ctors.hasId : Ctors → Bool
  | .nil => false
  | .cons _ fs r => fs.hasId || r.hasId

def _root_.Tazuna.Core.Fields.hasId : Fields → Bool
  | .nil => false
  | .cons _ t r => t.hasId || r.hasId

end

mutual

/-- This id is nowhere in the value. -/
def absent : {ctx : List Ty} → (t : Ty) → Term ctx t → Term ctx .id → Term ctx .bool
  | _, .atom .id, x, i => Term.ne x i
  | _, .atom _, _, _ => .bool true
  | _, .data _ cs, x, i => .case x (absentCtors cs i)
  | _, .list a, x, i => Term.op1 (.listAll a) (Term.args1 x) (absent a Term.v0 i.wk)
  | _, .table k v, x, i =>
      if hk : k.simple = true then
        Term.op1 (.tableAll k v hk) (Term.args1 x) (Term.and (absent k Term.v0 i.wk2) (absent v Term.v1 i.wk2))
      else .bool true
  | _, .bag a, x, i => Term.op1 (.bagAll a) (Term.args1 x) (absent a Term.v0 i.wk)
  termination_by structural _ t => t

def absentCtors : {ctx : List Ty} → (cs : Ctors) → Term ctx .id → Branches ctx cs .bool
  | _, .nil, _ => .nil
  | _, .cons _ fs r, i => .cons (absentFields fs Ren.front (i.ren (Ren.skip fs.tys))) (absentCtors r i)
  termination_by structural _ cs => cs

def absentFields : {ctx : List Ty} → (fs : Fields) → Ren fs.tys ctx → Term ctx .id → Term ctx .bool
  | _, .nil, _, _ => .bool true
  | _, .cons _ t r, f, i =>
      Term.and (absent t (.var (f (t := t) .here)) i) (absentFields r (fun v => f (.there v)) i)
  termination_by structural _ fs => fs

end

/-- None of the new ids of this step is in the value. -/
def noneNew (labels : List Gleam.Str) (fresh : Term ctx .fresh) {t : Ty} (x : Term ctx t) :
    List (Term ctx .bool) :=
  if t.hasId then labels.map fun l => absent t x (Term.op (.newId l) (Term.args1 fresh)) else []

/-! ## Whose rule says it -/

/-- What a question is given, and the rule that says it. What is so in every run, whatever is broken, has
no rule. So a question can be asked again without what one rule says. -/
structure Given (ctx : List Ty) where
  rule : Option RuleOf
  term : Unit → Term ctx .bool
  /-- a proof can most often do without it, and it is long to look into -/
  aside : Bool := false
  /-- whether it is so in a state -/
  runs : (e : Env Run ctx) → { b // b = (run (term ()) e).toBool } := by exact fun _ => ⟨_, rfl⟩

abbrev Given.says (g : Given ctx) : Term ctx .bool := g.term ()

/-- The values of the variables that these are renamed from. -/
def Env.along {V : Ty → Type} : {ctx ctx' : List Ty} → Ren ctx ctx' → Env V ctx' → Env V ctx
  | [], _, _, _ => PUnit.unit
  | _ :: _, _, r, e => (Env.lookup (r .here) e, Env.along (fun v => r (.there v)) e)

theorem follows_along {V : Ty → Type} : ∀ {ctx ctx' : List Ty} (r : Ren ctx ctx') (e : Env V ctx'),
    Follows r (Env.along r e) e
  | _ :: _, _, _, _, _, .here => rfl
  | _ :: _, _, r, e, _, .there v => follows_along (fun v => r (.there v)) e v

/-- It is run where it was made, so that no more than one term of it is. -/
def Given.ren {ctx' : List Ty} (g : Given ctx) (r : Ren ctx ctx') : Given ctx' :=
  { rule := g.rule, aside := g.aside, term := fun _ => g.says.ren r
    runs := fun e => ⟨(g.runs (Env.along r e)).1, by
      rw [(g.runs _).2]; exact congrArg Val.toBool (run_ren (follows_along r e) g.says).symm⟩ }

/-- Its term is made once. That is for what many questions share: such terms are large. -/
def Given.kept (g : Given ctx) : Given ctx :=
  let term := Thunk.mk g.term
  { g with term := fun _ => term.get, runs := fun e => ⟨(run term.get e).toBool, rfl⟩ }

theorem map_kept (gs : List (Given ctx)) : gs.map Given.kept = gs := by
  have (g : Given ctx) : g.kept = g := by
    have : g.kept.runs = g.runs := funext fun e => Subtype.ext (g.runs e).2.symm
    cases g; exact congrArg _ this
  rw [funext this]; exact List.map_id gs

/-- Of these rules, if of any. -/
def Given.of (g : Given ctx) (kept : RuleOf → Prop) : Prop := ∀ r, g.rule = some r → kept r

/-- What is so in every run. -/
def inEveryRun (ps : List (Term ctx .bool)) : List (Given ctx) := ps.map fun p => { rule := none, term := fun _ => p }

/-- The same of what is long to look into. -/
def inEveryRunAside (ps : List (Term ctx .bool)) : List (Given ctx) :=
  ps.map fun p => { rule := none, term := fun _ => p, aside := true }

/-- What this rule says. -/
def ruleSays (who : Who) (target : Target) (later : Unit → Term ctx .bool) : List (Given ctx) :=
  [{ rule := some ⟨who, target⟩, term := later }]

/-! ## All of them -/

/-- What a party promised of all that was sent. -/
def promisesKept (peers : List (Peer ts)) (p : Peer ts) (sent : Term ctx (EntriesTy ts)) : List (Given ctx) :=
  p.party.sends.flatMap fun s =>
    if onlyOne peers s.topic then s.promises.flatMap fun r =>
      ruleSays p.who (.promise (ts.get s.topic).name r.name) fun _ => promiseKept sent s.topic r
    else []

/-- What a party promises of the messages of this topic. -/
def _root_.Tazuna.Core.Sends.promisesOn (s : Sends ts) (t : ts.One) : List (Rule [ts.message t, .instant, .past ts]) :=
  if h : s.topic = t then h ▸ s.promises else []

/-- What was promised of this message, said of it alone. That it is one of those that were sent says the same, but only
to who finds which: where a message holds a bag, that takes long. -/
def promisedOf (peers : List (Peer ts)) (sent : Term ctx (EntriesTy ts)) (t : ts.One)
    (x : Term ctx (EntryTy (ts.message t))) : List (Given ctx) :=
  if onlyOne peers t then peers.flatMap fun p => p.party.sends.flatMap fun s => (s.promisesOn t).flatMap fun r =>
    ruleSays p.who (.promise (ts.get t).name r.name) fun _ => promiseAt sent t r x
  else []

/-- What is known of what was sent: the promises, and the deadlines that are over. -/
def factsShared (near : Near ts) (peers : List (Peer ts)) (sent : Term ctx (EntriesTy ts)) (c : Clock ctx) :
    List (Given ctx) :=
  let topics := (List.finRange ts.length).filter near.topic
  inEveryRun (topics.map (sentBefore sent c) ++ topics.map (apart sent) ++
    topics.flatMap fun t => topics.map (inOrder sent t)) ++
  (peers.filter (near.party ·.who)).flatMap fun p => promisesKept peers p sent ++
    p.party.deadlines.flatMap fun d => ruleSays p.who (.deadline d.name) fun _ => deadlineMet sent c.now d

/-- No id that this step makes is in the state yet. -/
def factsNew (s : Service ts) (around : Around ts) (labels : List Gleam.Str)
    (st : Term ctx (StateTy ts s.data s.event)) (c : Clock ctx) : List (Given ctx) :=
  inEveryRun (noneNew labels c.fresh (State.data st) ++ noneNew labels c.fresh (Term.field 2 st) ++
    ((List.finRange ts.length).filter around.near.topic).flatMap fun t => noneNew labels c.fresh (on (State.sent st) t))

/-- No event of the service came later than now. -/
def eventsBefore {data event : Ty} (st : Term ctx (StateTy ts data event)) (now : Term ctx .instant) : Term ctx .bool :=
  Term.allOf (Term.field 2 st) (notAfter (Term.field 1 (Term.v0 (t := .timed event))) now.wk)

/-- What a rule says of the state of its service. -/
def ruleKept {data event : Ty} (around : Around ts) (r : Rule [data, .ownPast ts event])
    (st : Term ctx (StateTy ts data event)) : List (Given ctx) :=
  ruleSays around.me (.always r.name) fun _ => r.holds.app (Term.args2 (State.data st) (State.ownPast st))

/-- What else is known of the state of a service. -/
def facts (s : Service ts) (around : Around ts)
    (st : Term ctx (StateTy ts s.data s.event)) (c : Clock ctx) : List (Given ctx) :=
  s.always.flatMap (ruleKept around · st) ++
  (s.timers.flatMap fun t => (rowsBy (State.data st) c.now false t).flatMap fun p => ruleSays around.me (.rowTooLate t.name) fun _ => p) ++
  inEveryRun ((if looksAtTimes s then [eventsBefore st c.now] else []) ++
    s.hears.flatMap (heardBy (State.sent st) c.now false)) ++
  factsShared around.near (withSelf s around) (State.sent st) c

end Tazuna.Questions
