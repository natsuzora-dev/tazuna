import Tazuna.Meaning.Fit
import Tazuna.Meaning.Name
import Tazuna.Check.Answers

/-! The parts of a spec as `Core.Spec` has them, and what `Meaning.unfit` says of the whole, with its place. -/

namespace Tazuna.Check

open Core Meaning

/-- The first number that no variable of the spec has, for names made here. -/
private abbrev Free := Nat

private def castCtx {tys ctx : List Ty} {t : Ty} (x : Term tys t) : Found (Term ctx t) :=
  if h : tys = ctx then return h ▸ x else Rough.bug "a function of the spec takes something else"

def Body.term (free : Free) (b : Body) (ctx : List Ty) (t : Ty) : Found (Term ctx t) := do
  castCtx (← Rough.termAs (b.params.map (·.1)) (b.params.map (·.2)) (b.body.clean.run free).1 t)

private def Body.tree {leaf : List Ty → Type} (free : Free) (b : Body) (ctx : List Ty)
    (of : (next : Nat) → List Nat → (tys : List Ty) → Rough → Found (Tree leaf tys)) : Found (Tree leaf ctx) := do
  let (body, next) := b.body.clean.run free
  let x ← of next (b.params.map (·.1)) (b.params.map (·.2)) body
  if h : b.params.map (·.2) = ctx then return h ▸ x else Rough.bug "a function of the spec takes something else"

/-- What a value that depends on nothing is. -/
private def constant (free : Free) (b : Body) (t : Ty) : Found Core.Val := return run (← b.term free [] t) ()

private def nameText (free : Free) (b : Body) : Found String := do
  match ← constant free b .str with
  | .s n =>
    let ok := match n.1.toList with
      | c :: cs => c.isLower && cs.all fun c => c.isLower || c.isDigit || c == '_'
      | [] => false
    if ok then return n.1 else .say .nameCharacters b.at_ s!"The name `{n.1}` is not in snake case. A finding and a verdict \
      write it beside the names of functions, so give it a small letter first and then small letters, digits and `_`."
  | _ => Rough.bug "a name is no text"

/-- `Delay` as `tazuna.gleam` has it. -/
private def delayTy : Ty :=
  .data "Delay" (.cons "AtMost" (.cons none .duration .nil) (.cons "NoLimit" .nil .nil))

private def delay (free : Free) (b : Body) : Found Delay := do
  match ← constant free b delayTy with
  | .con 0 [.n ms] =>
    if 0 ≤ ms then return .atMost ms.toNat
    else .say .minimum b.at_ "`late_by` is less than nothing, so what is waited for would have to come before it is sent or due. \
      Write a duration above zero, or `NoLimit`."
  | .con 1 _ => return .noLimit
  | _ => Rough.bug "a delay is no duration"

private def rules (free : Free) (ctx : List Ty) (rs : List NamedRule) : Found (List (Rule ctx)) :=
  every (fun (n, b) => return ⟨n.name, ← b.term free ctx .bool⟩) rs

private def the {α : Type} (x : Found (Option α)) : Found α := do
  match ← x with
  | some y => return y
  | none => failure

section

variable (free : Free) (names : List Name) (ts : Topics)

private def topic (n : Name) : Found ts.One := do
  match names.idxOf? n with
  | some i => if h : i < ts.length then return ⟨i, h⟩ else Rough.bug "a topic is not on the list"
  | none => Rough.bug s!"`{n.text}` is no topic"

private def command (data event : Ty) (name : String) (refusal : Ty) (allows : Body) (needs : List NamedRule) (events : Body)
    (after : List NamedRule) : Found (Command data event) := do
  let some (_, .data _ (.cons _ (.cons _ caller (.cons _ payload .nil)) .nil)) := allows.params.head?
    | Rough.bug "a command without an ask"
  let allows ← attempt (allows.term free [.ask caller payload] .bool)
  let needs ← attempt (rules free [payload] needs)
  let events ← attempt (events.tree free [data, .ask caller payload, .step] (Answers.ofResult refusal event events.at_))
  let after ← attempt (rules free [.change data, .ask caller payload, .step] after)
  return { name, caller, payload, refusal, allows := ← the (pure allows), requires := ← the (pure needs)
           events := ← the (pure events), ensures := ← the (pure after) }

private def query (data : Ty) (name : String) (allows : Body) (needs : List NamedRule) (result : Body) (answer : Ty) :
    Found (Query data) := do
  let some (_, .data _ (.cons _ (.cons _ caller (.cons _ payload .nil)) .nil)) := allows.params.head?
    | Rough.bug "a query without an ask"
  return { name, caller, payload, answer, allows := ← allows.term free [.ask caller payload] .bool
           requires := ← rules free [payload] needs, result := ← result.term free [data, .ask caller payload, .instant] answer }

private def hear (data event : Ty) (name : String) (at_ : Option Place) (on : Name) (lateBy events : Body) : Found (Hear ts data event) := do
  let on ← topic names ts on
  let late ← attempt (delay free lateBy)
  let events ← events.tree free [data, ts.message on, .step] (Answers.ofList event events.at_)
  let late ← the (pure late)
  if later : late ≠ .atMost 0 then return { name, topic := on, lateBy := late, later, events }
  else .say .noDelay at_ s!"`{name}` hears a message in the instant it is sent. Two services that answer each other so would \
    never let time go on. Write a duration above zero for `late_by`."

private def timer (data event : Ty) (name : String) (key value : Ty) (rows due lateBy events : Body) :
    Found (Timer data event) := do
  let late ← attempt (delay free lateBy)
  let events ← attempt (events.tree free [data, .row key value, .step] (Answers.ofList event events.at_))
  return { name, key, value, rows := ← rows.term free [data] (.table key value), due := ← due.term free [value] (.opt .instant)
           lateBy := ← the (pure late), events := ← the (pure events) }

private def sends (s : Sent) : Found (Sends ts) := do
  let on ← topic names ts s.topic
  return { topic := on, promises := ← rules free [ts.message on, .instant, .past ts] s.promises }

private def output (event : Ty) (s : Sent) : Found (Output ts event) := do
  let x ← sends free names ts s
  let some m := s.messages | Rough.bug "a service sends no message"
  return { x with messages := ← m.term free [event] (.bag (ts.message x.topic)) }

private def deadline (n : Name) (d : Due) : Found (Deadline ts) := do
  let .topic after := d.after | .say .structureValue d.due.at_ "`own_events` stands in one of the `deadlines`, which others rest on, \
    and nobody else sees a service's events. Move this deadline to `own_deadlines`, or let it be after a message."
  let after ← topic names ts after
  return { name := n.name, after, due := ← d.due.term free [ts.message after, .instant] (.opt .instant)
           done := ← d.done.term free [ts.message after, .past ts] .bool }

private def ownDeadline (event : Ty) (n : Name) (d : Due) : Found (OwnDeadline ts event) := do
  let after ← match d.after with
    | .topic n => some <$> topic names ts n
    | .ownEvents _ => pure none
  return { name := n.name, after, due := ← d.due.term free [ts.orEvents event after, .instant] (.opt .instant)
           done := ← d.done.term free [ts.orEvents event after, .ownPast ts event] .bool }

private def service (s : ServicePart) : Found (Service ts) := do
  let { data, event, .. } := s
  for (n, at_) in s.heard.reverse do
    unless s.inputs.any fun i => match i.2.2 with | .message _ t _ _ => t == n | _ => false do
      let _ ← attempt (Found.say (α := Unit) .unheard at_ s!"`heard` asks for `{n.text}`, and this service has no `on_message` of it, \
        so nothing is ever heard there. Add the input, or ask what was sent with `history`.")
  let name ← attempt (nameText free s.name)
  let start ← attempt (s.start.term free [] data)
  let apply ← attempt (s.apply.term free [data, event] data)
  let commands ← attempt (every (fun (n, x) => x n) (s.inputs.filterMap fun
    | (n, _, .command _ r a b c d) => some (n.name, fun n => command free data event n r a b c d) | _ => none))
  let queries ← attempt (every (fun (n, x) => x n) (s.inputs.filterMap fun
    | (n, _, .query a b c t) => some (n.name, fun n => query free data n a b c t) | _ => none))
  let hears ← attempt (every (fun (n, x) => x n) (s.inputs.filterMap fun
    | (n, at_, .message _ t l e) => some (n.name, fun n => hear free names ts data event n at_ t l e) | _ => none))
  let timers ← attempt (every (fun (n, x) => x n) (s.inputs.filterMap fun
    | (n, _, .timer _ k v a b c d) => some (n.name, fun n => timer free data event n k v a b c d) | _ => none))
  let outputs ← attempt (every (output free names ts event) s.outputs)
  let always ← attempt (rules free [data, .ownPast ts event] s.always)
  let deadlines ← attempt (every (fun (n, _, d) => deadline free names ts n d) s.deadlines)
  let ownDeadlines ← attempt (every (fun (n, _, d) => ownDeadline free names ts event n d) s.ownDeadlines)
  return { name := ← the (pure name), data, event, start := ← the (pure start), apply := ← the (pure apply)
           commands := ← the (pure commands), queries := ← the (pure queries), hears := ← the (pure hears)
           timers := ← the (pure timers), outputs := ← the (pure outputs), always := ← the (pure always)
           deadlines := ← the (pure deadlines), ownDeadlines := ← the (pure ownDeadlines) }

private def external (x : ExternalPart) : Found (External ts) := do
  return { name := ← nameText free x.name, sends := ← every (sends free names ts) x.outputs
           deadlines := ← every (fun (n, _, d) => deadline free names ts n d) x.deadlines
           receives := ← every (topic names ts) x.hears }

end

/-! ## What `Meaning` does not take -/

private def last {α β : Type} (xs : List α) (p : α → Bool) (at_ : α → Option β) : Option β := (xs.reverse.find? p).bind at_

private def onceText (what name why : String) : String := s!"{what} are called `{name}`. {why} Rename one of them."

/-- What an `Unfit` says to an author, and where. `named` are the services by their names. -/
private def findingOf (names : List (Name × Option Place)) (services : List (String × ServicePart))
    (externals : List (String × ExternalPart)) (u : Unfit) : Finding :=
  let service (n : String) : Option ServicePart := services.lookup n
  let inputs (n : String) := (service n).elim [] (·.inputs)
  let topicAt (t : String) := last names (·.1.name == t) (·.2)
  let sents := services.flatMap (fun s => s.2.outputs.map (s.1, ·)) ++ externals.flatMap fun x => x.2.outputs.map (x.1, ·)
  let ruleAt (rs : List NamedRule) (n : String) := last rs (·.1.name == n) (·.2.at_)
  let twoRules := "A verdict names a rule by it, so nobody could tell which of them it speaks of."
  let placeOf : Within → Option Place
    | .data s | .event s => (service s).bind (·.at_)
    | .asks s i => last (inputs s) (·.1.name == i) (·.2.1)
    | .message t => topicAt t
    | _ => none
  let sentAt (t : String) := last sents (·.2.topic.name == t) (·.2.at_)
  match u with
  | .nobodyHears t => ⟨.nobodyHears, sentAt t, s!"`{t}` is sent, and nobody hears it. If a service has to act on it, give that \
      service an input with `tazuna.on_message(from: {t}(), ..)`. If it is for someone outside, add `tazuna.receives(from: {t}())` \
      to the `inputs` of that external."⟩
  | .nobodySends t =>
    let hears := services.findSome? fun s => last s.2.inputs (fun i => match i.2.2 with | .message _ n _ _ => n.name == t | _ => false) (·.2.1)
    let receives := externals.findSome? fun x => if x.2.hears.any (·.name == t) then x.2.at_ else none
    let owes := (services.flatMap (fun s => s.2.deadlines ++ s.2.ownDeadlines) ++ externals.flatMap (·.2.deadlines)).findSome?
      fun d => match d.2.2.after with | .topic n => if n.name == t then d.2.1 else none | .ownEvents _ => none
    ⟨.nobodySends, hears.or (receives.or owes), s!"This waits for `{t}`, and nobody sends it, so what is said here of such a message \
      holds for none. If a service tells it, give that service an output with `tazuna.send(to: {t}(), ..)`. If it comes from \
      someone outside, add `tazuna.sends(to: {t}(), ..)` to the `outputs` of that external."⟩
  | .twoSenders t => ⟨.duplicateSender, sentAt t, s!"`{t}` is sent by more than one output. Who \
      hears a message rests on what is promised of its topic, and would not know whose promise that is. Give each sender a topic \
      of its own."⟩
  | .heardTwice s t => ⟨.heardTwice, last (inputs s) (fun i => match i.2.2 with | .message _ n _ _ => n.name == t | _ => false) (·.2.1),
      s!"`{s}` hears `{t}` in two inputs. A message reaches a service once, so one of them would wait for ever. Do both in one input."⟩
  | .hearsItself s t => ⟨.hearsItself, last (inputs s) (fun i => match i.2.2 with | .message _ n _ _ => n.name == t | _ => false) (·.2.1),
      s!"`{s}` hears `{t}`, which it sends itself. Do in the step that sends it what it is to do, or, where that has to wait, let \
      a timer do it later."⟩
  | .keepsStep w =>
    let what := match w with
      | .data _ => "the data"
      | .event _ => "an event"
      | .asks .. => "an ask"
      | .message _ => "a message"
      | _ => "a value"
    ⟨.notPlain, placeOf w, s!"A `Step` is kept in {what} here. Ids made from it later would be those of the step it came from, and not new. \
      Keep the id itself, made with `new_id` in the step, or the instant `step.now`."⟩
  | .startBreaks s t =>
    let at_ := match t with
      | .always r => (service s).bind fun p => ruleAt p.always r
      | .rowTooLate i => last (inputs s) (·.1.name == i) (·.2.1)
      | _ => (service s).bind (·.at_)
    ⟨.startBreaks, at_, s!"What `{s}` starts with breaks a rule before anything has happened: `{(t.parts s []).text}`. Start with \
      other data, or let the rule hold of this."⟩
  | .alikeName w one other =>
    let whose := match w with
      | .event s => s!"events of `{s}`"
      | .asks _ c => s!"refusals of `{c}`"
      | .message t => s!"messages of `{t}`"
      | _ => "values"
    ⟨.duplicateName, placeOf w, s!"Two of the {whose} are `{one}` and `{other}`, which differ only in capital letters. `explore` keeps a \
      file for each, and some disks take the two names for one. Rename one of them."⟩
  | .sameName w n =>
    let (at_, what, why) := match w with
      | .topics => (topicAt n, "Two topics", "A verdict names a topic by it, so nobody could tell which of them it speaks of.")
      | .parties => ((last services (·.1 == n) (·.2.at_)).or (last externals (·.1 == n) (·.2.at_)), "Two parties",
          "A verdict names a party by it, so nobody could tell which of them it speaks of.")
      | .promises p t => (last sents (fun s => s.1 == p && s.2.topic.name == t) fun s => ruleAt s.2.promises n,
          s!"Two promises on `{t}`", twoRules)
      | .inputs s => (last (inputs s) (·.1.name == n) (·.2.1), s!"Two inputs of `{s}`",
          "A caller and a verdict name an input by it, so nobody could tell which of them is meant.")
      | .always s => ((service s).bind (ruleAt ·.always n), s!"Two rules in `always` of `{s}`", twoRules)
      | .deadlines p => (((service p).bind fun s => last (s.deadlines ++ s.ownDeadlines) (·.1.name == n) (·.2.1)).or
          ((externals.lookup p).bind fun x => last x.deadlines (·.1.name == n) (·.2.1)), s!"Two deadlines of `{p}`", twoRules)
      | .ensures s c => (last (inputs s) (·.1.name == c) (fun i => match i.2.2 with
          | .command _ _ _ _ _ rs => ruleAt rs n | _ => none), s!"Two rules in `ensures` of `{c}`", twoRules)
      | .data _ | .event _ | .asks .. | .message _ => (none, "Two things", twoRules)
    ⟨.duplicateName, at_, onceText what n why⟩

/-- The spec, with all that is wrong with it. `topics` are the functions that make them. -/
def specOf (free : Nat) (topics : List (Name × Option Place)) (ts : Topics) (services : List ServicePart)
    (externals : List ExternalPart) : Found { spec : Core.Spec // unfit spec = [] } := do
  let names := topics.map (·.1)
  let ss ← attempt (every (fun s => return (← service free names ts s, s)) services)
  let xs ← attempt (every (fun x => return (← external free names ts x, x)) externals)
  let ss ← the (pure ss)
  let xs ← the (pure xs)
  let spec : Core.Spec := { topics := ts, services := ss.map (·.1), externals := xs.map (·.1) }
  if h : unfit spec = [] then return ⟨spec, h⟩
  modify (· ++ ((unfit spec).map (findingOf topics (ss.map fun s => (s.1.name, s.2)) (xs.map fun x => (x.1.name, x.2)))).toArray)
  failure

/-! ## Models -/

/-- `Values` as `tazuna.gleam` has it. -/
private def valuesTy : Ty :=
  let of (name : String) (t : Ty) (r : Ctors) : Ctors := .cons name (.cons none t .nil) r
  .data "Values" (of "Ints" (.list .int) (of "Strings" (.list .str) (of "Dates" (.list .date) (of "OutsideIds" .int .nil))))

private def countOf (free : Free) (b : Body) (what : String) : Found Nat := do
  match ← constant free b .int with
  | .n n => if 0 ≤ n then return n.toNat else .say .minimum b.at_ s!"{what} is less than nothing. Write 0 or more."
  | _ => Rough.bug "a count is no number"

private def isCollection : Ty → Bool
  | .list _ | .table .. | .bag _ => true
  | _ => false

/-- One for each service that keeps such data. -/
private def limits (free : Free) (services : List (String × ServicePart)) (x : LimitPart) : Found (List Limit) := do
  let c := x.collection
  let read := (c.body.clean.run free).1.bare
  let ⟨t, _⟩ ← read.term (c.params.map (·.1)) (c.params.map (·.2))
  let some (_, place) := read.path | no
  unless isCollection t do no
  let services := services.filter (·.2.dataAs == x.dataAs)
  if services.isEmpty then
    Found.say (α := Unit) .limit x.at_ "This limit is on the data of no service of the spec, so it limits nothing. Give `limit` \
      a function of the data that one of the services keeps."
  let atMost ← countOf free x.atMost "`at_most`"
  return services.map fun s => { service := s.1, place, atMost }
where
  no {α : Type} : Found α := .say .limit x.at_ "A limit is on one table, bag or list that the data has in a field. Read that field and \
    do nothing else with it, such as `fn(data: Data) { data.orders }`."

/-- A model of a spec. `named` are the services as the author wrote them. -/
def modelOf (free : Nat) (spec : Core.Spec) (services : List ServicePart) (name : String) (x : ModelPart) : Found Model := do
  let atMost ← attempt (countOf free x.atMost "`at_most`")
  let except ← attempt (every (fun l => return (l, ← limits free (spec.services.map (·.name) |>.zip services) l)) x.except)
  let values ← attempt (constant free x.values (.list valuesTy))
  let except ← the (pure except)
  let values := (← the (pure values)).elems
  if values.any fun | .con 3 [.n n] => n < 0 | _ => false then
    Found.say (α := Unit) .minimum x.values.at_ "`OutsideIds` is less than nothing. Write 0 or more."
  if (values.filter fun | .con 3 _ => true | _ => false).length > 1 then
    Found.say (α := Unit) .limit x.values.at_ "`OutsideIds` stands twice in `values`. Keep one, with how many more ids from outside there are."
  let all := except.flatMap (·.2)
  for (l, y) in except.reverse do
    if y.any fun x => (all.filter fun z => z.service == x.service && z.place == x.place).length > 1 then
      Found.say (α := Unit) .limit l.at_ "Two limits are on this collection. Keep one of them."
  let mut m : Model := { name, atMost := ← the (pure atMost), except := all }
  for v in values do
    match v with
    | .con 0 [.lst xs] => m := { m with ints := m.ints ++ xs.map (·.toInt) }
    | .con 1 [.lst xs] => m := { m with strings := m.strings ++ xs.map (·.toStr) }
    | .con 2 [.lst xs] => m := { m with dates := m.dates ++ xs.map (·.toInt) }
    | .con 3 [.n n] => m := { m with outsideIds := n.toNat }
    | _ => Rough.bug "a model's values are not known"
  for (s, part) in spec.services.zip services do
    unless m.fits s.name (run s.start ()) do
      Found.say (α := Unit) .pastBounds part.at_ s!"What `{s.name}` starts with holds more than the model `{name}` lets it, so no \
        run could begin. Raise `at_most`, or give that collection a `limit` of its own."
  return m

end Tazuna.Check
