import Tazuna.Questions.Arm
import Tazuna.Questions.Fact

/-! What has to hold after an act of a service, as terms over the state before it and the events that
the act writes. -/

namespace Tazuna.Core

/-- From the most items of each argument. -/
def Bi.most {ins : List Ty} {fns : List Arg} {out : Ty} : Bi ins fns out → List (Option Nat) → Option Nat
  | .listNil _, _ => some 0
  | .listCons _, [_, n] => n.map (· + 1)
  | .bagFromList _, [n] | .listMap _ _, [n] | .bagMap _ _, [n] | .bagFilter _, [n] => n
  | _, _ => none

mutual

/-- The most items that the list or bag has, whatever the variables are, where the text shows it. -/
def Term.most : {ctx : List Ty} → {t : Ty} → Term ctx t → Option Nat
  | _, _, .bi b args _ => b.most (Terms.most args)
  | _, _, .case _ bs => Branches.most bs
  | _, _, .ite _ a b => do return max (← Term.most a) (← Term.most b)
  | _, _, .let_ _ b => Term.most b
  | _, _, _ => none

def Terms.most : {ctx ts : List Ty} → Terms ctx ts → List (Option Nat)
  | _, _, .nil => []
  | _, _, .cons x xs => Term.most x :: Terms.most xs

def Branches.most : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → Option Nat
  | _, _, _, .nil => some 0
  | _, _, _, .cons b bs => do return max (← Term.most b) (← Branches.most bs)

end

end Tazuna.Core

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {ctx : List Ty}

/-- The messages that one event sends on one output. -/
structure Source (ts : Topics) (ctx : List Ty) where
  topic : ts.One
  /-- there is at most one -/
  few : Bool
  messages : Term ctx (.bag (ts.message topic))

/-- A message that arrives, by what names it. -/
structure Arrival (ts : Topics) (ctx : List Ty) where
  topic : ts.One
  step : Term ctx .int
  nth : Term ctx .int

/-- An act: the state before it, the step, what arrived, and the events. -/
structure Did (s : Service ts) (ctx : List Ty) where
  st : Term ctx (StateTy ts s.data s.event)
  clock : Clock ctx
  arrives : Option (Arrival ts ctx)
  events : List (Term ctx s.event)

def noItems {a : Ty} : Term ctx (.bag a) := Term.op (.bagFromList a) (Term.args1 (Term.op (.listNil a) .nil))

/-- One bag after the other, and these at the end. -/
def joined {a : Ty} (new : List (Term ctx (.bag a))) (old : Term ctx (.bag a)) : Term ctx (.bag a) :=
  new.foldr (fun x acc => Term.op (.bagAppend a) (Term.args2 x acc)) old

/-- The messages as they stand in the past, where they are of this topic. -/
def Source.on (now : Term ctx .instant) (t : ts.One) (x : Source ts ctx) :
    Option (Term ctx (.bag (.timed (ts.message t)))) :=
  if h : x.topic = t then some (h ▸ Term.op1 (.bagMap (ts.message x.topic) (.timed (ts.message x.topic)))
    (Term.args1 x.messages) (Term.rcd (Term.args2 Term.v0 now.wk)))
  else none

/-- The past with these messages in it, sent now. -/
def andNow (past : Term ctx (.past ts)) (now : Term ctx .instant) (new : List (Source ts ctx)) :
    Term ctx (.past ts) :=
  onto (Ty.bags ts) past (Ty.bags_at ts)
where
  /-- The type of all topics is an argument, so that it is made once. -/
  onto (fs : Fields) (past : Term ctx (.record "Past" fs))
      (at_ : ∀ t : ts.One, fs.tys[t.1]? = some (.bag (.timed (ts.message t)))) : Term ctx (.past ts) :=
    let r : Ren ctx (fs.tys ++ ctx) := Ren.skip fs.tys
    Term.fields past (Term.rcd (Terms.each ts fun t =>
      joined ((new.filterMap (·.on now t)).map (·.ren r)) (.var (Var.ofIndex fs.tys t.1 (at_ t)))))

namespace Did

variable {s : Service ts} (d : Did s ctx)

def sources : List (Source ts ctx) :=
  d.events.flatMap fun e => s.outputs.map fun (o : Output ts s.event) =>
    { topic := o.topic, few := o.messages.most.any (· ≤ 1), messages := o.messages.appAt (Term.args1 e) .here noItems }

/-- The data after the events. -/
def nextData : Term ctx s.data := d.events.foldl (fun x e => s.apply.appAt (Term.args2 x e) (.there .here) Term.v0) (State.data d.st)

/-- What had been heard, and now this. -/
def heard : Term ctx (.past ts) :=
  State.pastWhere (State.sent d.st) fun t => match d.arrives with
    | none => isHeard Term.v0
    | some a => if t = a.topic then
        Term.or (isHeard Term.v0) (Term.and (Term.same (stepOf Term.v0) a.step.wk) (Term.same (nthOf Term.v0) a.nth.wk))
      else isHeard Term.v0

/-- And the past, with what now left, was heard and happened in it. -/
def nextOwn : Term ctx (.ownPast ts s.event) :=
  Term.rcd (Term.args3 (andNow (State.past d.st) d.clock.now d.sources) d.heard
    (d.events.foldr (fun e acc => Term.op (.bagInsert (.timed s.event))
      (Term.args2 acc (Term.rcd (Term.args2 e d.clock.now)))) (Term.field 2 d.st)))

/-! ## The goals -/

/-- One message of a bag, and those before and after it. -/
abbrev Split (ctx : List Ty) (m : Ty) : Type := Term ctx m × Term ctx (.bag m) × Term ctx (.bag m)

/-- Each message that leaves on the topic keeps the promise, judged by the past with all the others that
leave with it. Where a source has at most one message, the others are the other sources. Elsewhere one
message is singled out, and those before and after it stand for the rest of its source. -/
def promise {t : ts.One} (r : Rule [ts.message t, .instant, .past ts]) (split : Option (Split ctx (ts.message t))) :
    Term ctx .bool := Term.all (go [] d.sources)
where
  go (front : List (Source ts ctx)) : List (Source ts ctx) → List (Term ctx .bool)
    | [] => []
    | x :: rest =>
        (if h : x.topic = t then
          let messages : Term ctx (.bag (ts.message t)) := h ▸ x.messages
          if x.few then
            [Term.allOf messages (r.holds.app (Term.args3 Term.v0 d.clock.now.wk
              (andNow (State.past d.st) d.clock.now (front ++ rest)).wk))]
          else match split with
            | none => [.bool false]
            | some (one, before, after) =>
                [Term.imp (Term.same messages (Term.op (.bagAppend (ts.message t)) (Term.args2 before
                    (Term.op (.bagInsert (ts.message t)) (Term.args2 after one)))))
                  (r.holds.app (Term.args3 one d.clock.now (andNow (State.past d.st) d.clock.now
                    (front ++ [⟨t, false, before⟩, ⟨t, false, after⟩] ++ rest))))]
        else []) ++ go (front ++ [x]) rest

/-- The same act with these events. -/
def write (events : List (Term ctx s.event)) : Did s ctx := { d with events }

end Did

/-- The same act where its variables have other places. -/
def Did.ren {s : Service ts} {ctx' : List Ty} (d : Did s ctx) (r : Ren ctx ctx') : Did s ctx' :=
  { st := d.st.ren r, clock := d.clock.ren r, events := d.events.map (·.ren r)
    arrives := d.arrives.map fun a => ⟨a.topic, a.step.ren r, a.nth.ren r⟩ }

/-- An act and what is so after it, which every goal reads. -/
structure Done (s : Service ts) (ctx : List Ty) extends Did s ctx where
  data : Term ctx s.data
  own : Term ctx (.ownPast ts s.event)

/-- What is so after it, by a name: it is made once. -/
abbrev After (s : Service ts) (ctx : List Ty) : List Ty := s.data :: .ownPast ts s.event :: ctx

def Did.done {s : Service ts} (d : Did s ctx) : Done s (After s ctx) :=
  { d.ren fun v => .there (.there v) with data := Term.v0, own := Term.v1 }

namespace Done

variable {s : Service ts} (d : Done s ctx)

def always (r : Rule [s.data, .ownPast ts s.event]) : Term ctx .bool := r.holds.app (Term.args2 d.data d.own)

/-- The firing of this row takes its time away and puts only later ones; see `goesOn`. -/
def goesOn (f : Fin s.timers.length) (key : Term ctx s.timers[f].key) (value : Term ctx s.timers[f].value) :
    Term ctx .bool :=
  ifSome (s.timers[f].due.app (Term.args1 value))
    (Term.all ((List.finRange s.timers.length).filterMap fun j =>
      let t := s.timers[j]
      if isLimited t then
        some (eachRow t d.data.wk
          (Term.or (isBefore d.clock.now.wk2.wk2 Term.v0) (Term.or (isBefore Term.v3 Term.v0)
            (Term.and (notFired key.wk2.wk2 Term.v1)
              (was t (State.data d.st).wk2.wk2 Term.v1 Term.v0)))))
      else none))
    (.bool true)
where
  /-- not the row that fired -/
  notFired {ctx : List Ty} {j : Fin s.timers.length} (key : Term ctx s.timers[f].key)
      (other : Term ctx s.timers[j].key) : Term ctx .bool :=
    if h : j = f then Term.ne (cast (by rw [h]) key) other else .bool true
  /-- the row was there before with this time -/
  was {ctx : List Ty} (t : Timer s.data s.event) (data : Term ctx s.data) (key : Term ctx t.key)
      (time : Term ctx .instant) : Term ctx .bool :=
    if hk : t.key.simple = true then
      .case (Term.op (.tableGet t.key t.value hk) (Term.args2 (t.rows.app (Term.args1 data)) key))
        (.cons (ifSome (t.due.app (Term.args1 Term.v0)) (Term.same Term.v0 time.wk2) (.bool false))
          (.cons (.bool false) .nil))
    else .bool false

end Done

end Tazuna.Questions
