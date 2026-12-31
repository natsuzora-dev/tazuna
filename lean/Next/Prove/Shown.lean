import Next.Prove.Plan
import Next.Prove.Small
import Next.Questions.Rules
import Next.Trace.Line

/-! What a found state says to a person: what there is, the one move from there as a line of a trace, what the
service does at it, and whether that breaks the rule. The move is played by what the spec means, not by the
question. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions Tazuna.Trace Tazuna.Ask Tazuna.Plain

/-- Each sent message is called `message1` and so on, in the order they were sent. -/
structure Shown where
  /-- `now`, `data`, `sent` by topic, and the own `events` -/
  state : Json
  /-- None where the question is what a company outside can say. -/
  move : Option Json
  /-- the events and messages of the move -/
  does : List Json := []
  /-- the messages of this state that a deadline is missed for -/
  missed : List String := []
  /-- the move, played, can happen and breaks the rule -/
  breaks : Bool

private def entriesOf {ts : Topics} (us : Unknowns) (e : Env Run us.tys) : List (Entry ts × Bool) :=
  let all := ((List.finRange ts.length).zip (bagsOf us e)).flatMap fun (topic, bag) => bag.filterMap fun
    | .con _ [message, .n time, .n step, .n nth, .b heard] => some ({ message, time, topic, step, nth := nth.toNat }, heard)
    | _ => none
  all.mergeSort fun a b => a.1.step < b.1.step || (a.1.step == b.1.step && a.1.nth ≤ b.1.nth)

/-- What the company outside is asked about, in the words of `namesOf`. -/
private def named (us : Unknowns) (e : Env Run us.tys) : Env Run us.tys :=
  let names := namesOf [] (calledIn us e)
  let rec go : (us : Unknowns) → Env Run us.tys → Env Run us.tys
    | [], e => e
    | _ :: us, e => (mapIds names e.1, go us e.2)
  go us e

/-- A made id is its label and the first number that is free. -/
private def showMade (taken : List String) (label : Gleam.Str) : String :=
  let free := ((List.range (taken.length + 1)).map fun k => s!"{label.1}{k + 1}").find? (!taken.contains ·)
  free.elim label.1 id

private def ownShown {ts : Topics} (s : Service ts) (everyone : List (Peer ts)) (cause : Cause) (target : Target)
    (us : Unknowns) (e : Env Run us.tys) (ident : Ident → Json) : Option Shown := do
  let .con _ [data, _, .bag events] ← unknown "state" us e | none
  let now := (← unknown "now" us e).toInt
  let step := (← unknown "step" us e).toInt
  let all : List (Entry ts × Bool) := entriesOf us e
  let (before, new) : List (Entry ts × Bool) × List (Entry ts × Bool) := match cause with
    | .says _ => all.partition fun x => x.1.step < step
    | _ => (all, [])
  let v : View ts :=
    { now, step, data, sent := before.map (·.1), heard := .ofList ((before.filter (·.2)).map (·.1.key))
      events := events.filterMap fun | .con _ [m, .n at_] => some ⟨m, at_⟩ | _ => none }
  let id := fun (i : Nat) => s!"message{i + 1}"
  let idOf := fun (k : Key ts) => (all.findIdx? (·.1.key == k)).map id
  let show_ := writeVal ident
  let (move, line) ← (match cause with
    | .command name => do
        let c ← (List.finRange s.commands.length).find? fun c => s.commands[c].name == name
        let ask ← unknown "ask" us e
        let .con _ [who, what] := ask | none
        return (.own (.command c ask), .ask .command name "ask1" (show_ s.commands[c].caller who) (show_ s.commands[c].payload what))
    | .hear name => do
        let h ← (List.finRange s.hears.length).find? fun h => s.hears[h].name == name
        let .con _ [_, _, .n step, .n nth, _] ← unknown "entry" us e | none
        let key := (s.hears[h].topic, step, nth.toNat)
        return (.own (.hear h key), .arrival (← idOf key))
    | .fire name => do
        let t ← (List.finRange s.timers.length).find? fun t => s.timers[t].name == name
        let .con _ [key, _] ← unknown "row" us e | none
        return (.own (.fire t key), .timer name (show_ s.timers[t].key key))
    | .says name => do
        let p ← everyone.find? (·.party.name == name)
        return (.other p.party (new.map fun x => (x.1.topic, x.1.message)), .sent name (some 0) (new.map fun x =>
          ⟨(idOf x.1.key).elim "" (·), (ts.get x.1.topic).name, show_ (ts.message x.1.topic) x.1.message⟩))
    | .clock => some (.clock, .clock 1)
    | .answers _ => none : Option (Meaning.Move s × InLine))
  let does : List OutLine := match move with
    | .own a => (a.outcome v).events.map (fun x => .event (show_ s.event x)) ++
        (a.says v).map fun (t, m) => .message (ts.get t).name (show_ (ts.message t) m)
    | _ => []
  let missed := match target with
    | .deadline name => (s.deadlines.filter (·.name == name)).flatMap fun d =>
        let late := unmetOf d v.toShared 1
        before.filterMap fun (x, _) =>
          if x.topic == d.after && late.any fun l => l.time == x.time && Val.eqvAt (ts.message d.after) l.message x.message
            then idOf x.key else none
    | _ => []
  return {
    state := .obj [("now", .num now), ("data", show_ s.data data), sentJson show_ idOf s before,
      ("events", .arr (v.events.map fun x => .obj [("at", .num x.time), ("value", show_ s.event x.message)]))]
    move := some (Line.write (.in_ line)), does := does.map fun l => Line.write (.out l), missed
    breaks := can v move && (broken s v move).contains target }
where
  /-- Only the topics on which something was sent. `heard` is there where the service hears the topic. -/
  sentJson (show_ : Ty → Val → Json) (idOf : Key ts → Option String) (s : Service ts) (all : List (Entry ts × Bool)) :
      String × Json :=
    ("sent", .obj ((List.finRange ts.length).filterMap fun t =>
      let mine := all.filter (·.1.topic == t)
      if mine.isEmpty then none else some ((ts.get t).name, .arr (mine.map fun (x, heard) => .obj (
        [("id", .str ((idOf x.key).elim "" (·))), ("at", .num x.time), ("value", show_ (ts.message t) x.message)] ++
          if s.hears.any (·.topic == t) then [("heard", .bool heard)] else [])))))

/-- What was sent as the deadline of a company outside is due, and the message that it is about. -/
private def outsideShown {ts : Topics} (us : Unknowns) (e : Env Run us.tys) (ident : Ident → Json) : Option Shown := do
  let now := (← unknown "now" us e).toInt
  let .con _ [_, _, .n step, .n nth, _] ← unknown "entry" us e | none
  let all : List (Entry ts) := (entriesOf us e).map (·.1)
  let ids := all.zipIdx.map fun (x, i) => (x, s!"message{i + 1}")
  return {
    state := .obj [("now", .num now), ("sent", .obj ((List.finRange ts.length).filterMap fun t =>
      let mine := ids.filter (·.1.topic == t)
      if mine.isEmpty then none else some ((ts.get t).name, .arr (mine.map fun (x, id) =>
        .obj [("id", .str id), ("at", .num x.time), ("value", writeVal ident (ts.message t) x.message)]))))]
    move := none
    missed := (ids.filter fun (x, _) => x.step == step && x.nth == nth.toNat).map (·.2)
    breaks := true }

/-- What a state that breaks this question says. None where the question is not one of this spec. -/
def shown (spec : Spec) (q : Questions.Question) (e : Env Run q.us.tys) : Option Shown :=
  let e := named q.us e
  let taken := (calledIn q.us e).map fun (n, _) => textOf n.toNat
  let ident := showIdent fun _ label => showMade taken label
  match q.rule.who with
  | .service i => if h : i < spec.services.length then
      ownShown spec.services[i] (everyone spec) q.cause q.rule.target q.us e ident else none
  | .outside _ => outsideShown (ts := spec.topics) q.us e ident

/-- The state of an open answer, small. -/
def Answered.shown (a : Answered) (spec : Spec) : Option Shown := match a.how with
  | .open e h => Prove.shown spec a.q (small ⟨e, h⟩).1
  | _ => none

end Tazuna.Prove
