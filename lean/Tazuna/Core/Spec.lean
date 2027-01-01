import Tazuna.Core.Write

/-! What an author writes, as data: a spec, its topics, its services and the companies outside. Each
function is a term whose context lists what it is given, in order.

`model` and `limit` are not here: they say how far `explore` looks, and nothing of what a spec means. -/

namespace Tazuna.Core

/-! ## Topics -/

/-- What passes between parties: a name, and the type of the messages. -/
structure Topic where
  name : String
  message : Ty

abbrev Topics := List Topic

/-- One of the topics of a spec. -/
abbrev Topics.One (ts : Topics) : Type := Fin ts.length

@[reducible] def Topics.message (ts : Topics) (t : ts.One) : Ty := (ts.get t).message

/-! ## What the functions of a spec are given -/

namespace Ty

/-- A record: a custom type with one constructor of the same name. -/
@[reducible] def record (name : String) (fields : Fields) : Ty := .data name (.cons name fields .nil)

/-- `Timed(message, at)`: what was said, and when. -/
@[reducible] def timed (m : Ty) : Ty :=
  record "Timed" (.cons (some "message") m (.cons (some "at") .instant .nil))

/-- `Ask(who, what)`: what comes with a command or a query. -/
@[reducible] def ask (caller payload : Ty) : Ty :=
  record "Ask" (.cons (some "who") caller (.cons (some "what") payload .nil))

/-- `Step(now, fresh)`: the moment of an input that may make new ids. -/
@[reducible] def step : Ty :=
  record "Step" (.cons (some "now") .instant (.cons (some "fresh") .fresh .nil))

/-- `Change(before, after)`: the data around a command. -/
@[reducible] def change (data : Ty) : Ty :=
  record "Change" (.cons (some "before") data (.cons (some "after") data .nil))

/-- `Row(key, value)`: one row of a table. -/
@[reducible] def row (key value : Ty) : Ty :=
  record "Row" (.cons (some "key") key (.cons (some "value") value .nil))

/-- One bag for each topic. -/
def bags : Topics → Fields
  | [] => .nil
  | t :: ts => .cons (some t.name) (.bag (timed t.message)) (bags ts)

/-- `Past`: what was sent on every topic of the spec. It has no clock and no order. -/
@[reducible] def past (ts : Topics) : Ty := record "Past" (bags ts)

/-- `OwnPast(shared, heard, events)`: the past as one service has it. What it has heard has the shape of
what was sent. -/
@[reducible] def ownPast (ts : Topics) (event : Ty) : Ty :=
  record "OwnPast" (.cons (some "shared") (past ts) (.cons (some "heard") (past ts)
    (.cons (some "events") (.bag (timed event)) .nil)))

theorem bags_at : ∀ (ts : Topics) (t : ts.One),
    (bags ts).tys[t.1]? = some (.bag (timed (ts.message t)))
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: ts, ⟨n + 1, h⟩ => bags_at ts ⟨n, Nat.lt_of_succ_lt_succ h⟩

end Ty

/-- `history(past, topic)`; and `heard(own, topic)`, of what was heard. -/
def Term.history {ctx : List Ty} {ts : Topics} (past : Term ctx (.past ts)) (t : ts.One) :
    Term ctx (.bag (.timed (ts.message t))) := Term.field t.1 past (Ty.bags_at ts t)

/-- `x.message` and `x.at` of a `Timed`. -/
@[inline] def Term.message {ctx : List Ty} {m : Ty} (x : Term ctx (.timed m)) : Term ctx m := Term.field 0 x
@[inline] def Term.sentAt {ctx : List Ty} {m : Ty} (x : Term ctx (.timed m)) : Term ctx .instant :=
  Term.field 1 x

/-! ## Rules -/

/-- A rule: its name, and what must be true of what it is given. -/
structure Rule (takes : List Ty) where
  name : String
  holds : Term takes .bool

/-- After each message on `after`, `done` must be true at the instant that `due` gives. `due` is what
the language calls `by`; it is given the message and when it was sent, and `None` owes nothing. -/
structure Deadline (ts : Topics) where
  name : String
  after : ts.One
  due : Term [ts.message after, .instant] (.opt .instant)
  done : Term [ts.message after, .past ts] .bool

/-- What a service's own deadline is after: a topic, or its own events. -/
@[reducible] def Topics.orEvents (ts : Topics) (event : Ty) : Option ts.One → Ty
  | none => event
  | some t => ts.message t

/-- A deadline that nobody else may rest on, so it may read what nobody else sees. -/
structure OwnDeadline (ts : Topics) (event : Ty) where
  name : String
  after : Option ts.One
  due : Term [ts.orEvents event after, .instant] (.opt .instant)
  done : Term [ts.orEvents event after, .ownPast ts event] .bool

/-! ## What an input answers with

The answer is a tree: inside it chooses and names, at its leaves stand a refusal or events that the
author wrote out one by one. So each leaf has a number of events that the text shows, and no fold over
a list of unknown length is needed to say what they do. -/

mutual

inductive Tree (leaf : List Ty → Type) : List Ty → Type where
  | leaf {ctx} (x : leaf ctx) : Tree leaf ctx
  | case {ctx name cs} (of : Term ctx (.data name cs)) (arms : TreeArms leaf ctx cs) : Tree leaf ctx
  | ite {ctx} (c : Term ctx .bool) (a b : Tree leaf ctx) : Tree leaf ctx
  | let_ {ctx u} (e : Term ctx u) (body : Tree leaf (u :: ctx)) : Tree leaf ctx

inductive TreeArms (leaf : List Ty → Type) : List Ty → Ctors → Type where
  | nil {ctx} : TreeArms leaf ctx .nil
  | cons {ctx n fs r} (arm : Tree leaf (fs.tys ++ ctx)) (arms : TreeArms leaf ctx r) :
      TreeArms leaf ctx (.cons n fs r)

end

mutual

/-- The tree as one term. A tree means nothing of its own: it is run as this. -/
def Tree.term {leaf : List Ty → Type} {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t) :
    {ctx : List Ty} → Tree leaf ctx → Term ctx t
  | _, .leaf x => f x
  | _, .case e arms => .case e (TreeArms.term f arms)
  | _, .ite c a b => .ite c (Tree.term f a) (Tree.term f b)
  | _, .let_ e body => .let_ e (Tree.term f body)

def TreeArms.term {leaf : List Ty → Type} {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t) :
    {ctx : List Ty} → {cs : Ctors} → TreeArms leaf ctx cs → Branches ctx cs t
  | _, _, .nil => .nil
  | _, _, .cons arm arms => .cons (Tree.term f arm) (TreeArms.term f arms)

end

/-- Events written out one by one. -/
abbrev Events (event : Ty) (ctx : List Ty) : Type := List (Term ctx event)

/-- A leaf of a command: a refusal, or events. -/
inductive Answer (refusal event : Ty) (ctx : List Ty) : Type where
  | error (why : Term ctx refusal)
  | ok (events : Events event ctx)

def Answer.term {refusal event : Ty} {ctx : List Ty} :
    Answer refusal event ctx → Term ctx (.res (.list event) refusal)
  | .error why => Term.err_ why
  | .ok events => Term.ok_ (Term.listOf events)

/-! ## Inputs -/

/-- How long after it was sent a message arrives, or after it is due a timer fires, at the latest. In
whole milliseconds, never negative: a timer that has to fire before it may would stop the clock. -/
inductive Delay where
  | atMost (ms : Nat)
  | noLimit
  deriving DecidableEq

structure Command (data event : Ty) where
  name : String
  {caller payload refusal : Ty}
  allows : Term [.ask caller payload] .bool
  requires : List (Rule [payload])
  events : Tree (Answer refusal event) [data, .ask caller payload, .step]
  ensures : List (Rule [.change data, .ask caller payload, .step])

structure Query (data : Ty) where
  name : String
  {caller payload answer : Ty}
  allows : Term [.ask caller payload] .bool
  requires : List (Rule [payload])
  result : Term [data, .ask caller payload, .instant] answer

/-- `on_message`. -/
structure Hear (ts : Topics) (data event : Ty) where
  name : String
  topic : ts.One
  lateBy : Delay
  /-- Were it heard in the instant it is sent, two services that answer each other would never let the clock go on. -/
  later : lateBy ≠ .atMost 0 := by simp
  events : Tree (Events event) [data, ts.message topic, .step]

structure Timer (data event : Ty) where
  name : String
  {key value : Ty}
  rows : Term [data] (.table key value)
  due : Term [value] (.opt .instant)
  lateBy : Delay
  events : Tree (Events event) [data, .row key value, .step]

/-! ## Parties and the whole -/

/-- What a party says on a topic, and what it promises of each such message: of the message, when it is
sent, and the past. -/
structure Sends (ts : Topics) where
  topic : ts.One
  promises : List (Rule [ts.message topic, .instant, .past ts])

/-- An output of a service also has the messages that an event sends. -/
structure Output (ts : Topics) (event : Ty) extends Sends ts where
  messages : Term [event] (.bag (ts.message topic))

/-- **What the others know of a party**: what it says with its promises, and the deadlines that they
may rest on. A company outside is no more than this. -/
structure Party (ts : Topics) where
  name : String
  sends : List (Sends ts)
  deadlines : List (Deadline ts)

/-- `receives` are the topics that it hears, so that one which nobody hears or nobody sends can be told. No step reads it. -/
structure External (ts : Topics) extends Party ts where
  receives : List ts.One

structure Service (ts : Topics) where
  name : String
  {data event : Ty}
  start : Term [] data
  apply : Term [data, event] data
  commands : List (Command data event) := []
  queries : List (Query data) := []
  hears : List (Hear ts data event) := []
  timers : List (Timer data event) := []
  outputs : List (Output ts event) := []
  always : List (Rule [data, .ownPast ts event]) := []
  deadlines : List (Deadline ts) := []
  ownDeadlines : List (OwnDeadline ts event) := []

/-- A service as the others know it. -/
def Service.party {ts : Topics} (s : Service ts) : Party ts :=
  { name := s.name, sends := s.outputs.map (·.toSends), deadlines := s.deadlines }

structure Spec where
  topics : Topics
  services : List (Service topics)
  externals : List (External topics)

def Spec.outside (spec : Spec) : List (Party spec.topics) := spec.externals.map (·.toParty)

/-- All parties of a spec but one service: whom that service rests on. -/
def Spec.others (spec : Spec) (s : Fin spec.services.length) : List (Party spec.topics) :=
  ((List.finRange spec.services.length).filter (· != s)).map (fun t => spec.services[t].party) ++
    spec.outside

def Spec.parties (spec : Spec) : List (Party spec.topics) :=
  spec.services.map (·.party) ++ spec.outside

end Tazuna.Core
