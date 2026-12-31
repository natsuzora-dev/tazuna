import Next.Prove.Plan
import Next.Prove.Small
import Next.Questions.Rules
import Next.Say.Step

/-! What a found state says to a person: the step from there that breaks the rule. The move is played by what the spec
means, not by the question. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions Tazuna.Trace Tazuna.Ask Tazuna.Plain Tazuna.Say

/-- What a company outside owes at this moment, and no message was found with which it could keep its word. -/
def noMessageFields : List Part := [
  field "state" "what the company sees: the time, and all that was sent" (.object outsideFields),
  field "due" "what is due now by this deadline" (.list (.object lateFields))]

/-- The limit that was reached. -/
def Why.text : Why → String
  | .rounds most => s!"neither a proof nor a state after {most} rounds, the most that tazuna makes for one question"
  | .things most => s!"neither a proof nor a state after {most} facts were given to z3, the most that tazuna gives for one question"
  | .items most => s!"a state here has a list or a bag of more than {most} items, the most that tazuna looks at"
  | .noAnswer work => s!"z3 gave no answer within its limit of {work}"
  | .unconfirmed => "z3 gave a state, and from it the step breaks nothing"

inductive Shown where
  /-- The step was played, can happen, and breaks the rule. -/
  | broken (step : Step)
  | noMessage (at_ : Row noMessageFields)
  /-- The state is not what the question took it for, which is a mistake of tazuna. -/
  | wrong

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

private def ownShown (spec : Spec) (i : Fin spec.services.length) (cause : Cause) (target : Target)
    (us : Unknowns) (e : Env Run us.tys) (ident : Ident → Json) : Option Shown := do
  let s := spec.services[i]
  let .con _ [data, _, .bag events] ← unknown "state" us e | none
  let now := (← unknown "now" us e).toInt
  let step := (← unknown "step" us e).toInt
  let all : List (Entry spec.topics × Bool) := entriesOf us e
  let (before, new) : List (Entry spec.topics × Bool) × List (Entry spec.topics × Bool) := match cause with
    | .says _ => all.partition fun x => x.1.step < step
    | _ => (all, [])
  let v : View spec.topics :=
    { now, step, data, sent := before.map (·.1), heard := .ofList ((before.filter (·.2)).map (·.1.key))
      events := events.filterMap fun | .con _ [m, .n at_] => some ⟨m, at_⟩ | _ => none }
  let idOf := fun (k : Key spec.topics) => ((all.findIdx? (·.1.key == k)).map messageName)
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
        let p ← (everyone spec).find? (·.party.name == name)
        return (.other p.party (new.map fun x => (x.1.topic, x.1.message)), .sent name (some 0) (new.map fun x =>
          ⟨(idOf x.1.key).elim "" (·), (spec.topics.get x.1.topic).name, show_ (spec.topics.message x.1.topic) x.1.message⟩))
    | .clock => some (.clock, .clock 1)
    | .answers _ => none : Option (Meaning.Move s × InLine))
  return if can v move && (broken s v move).contains target then
    .broken (stepOf ident s (spec.others i) v move line target) else .wrong

/-- What was sent as the deadline of a company outside is due, and what is owed by it. -/
private def outsideShown {ts : Topics} (p : Party ts) (target : Target) (us : Unknowns) (e : Env Run us.tys)
    (ident : Ident → Json) : Option Shown := do
  let sh : Shared ts :=
    { now := (← unknown "now" us e).toInt, step := (unknown "step" us e).elim 0 Val.toInt, sent := (entriesOf us e).map (·.1) }
  let .deadline name := target | none
  let d ← p.deadlines.find? (·.name == name)
  let due := (owedFrom (.shared ident sh) d sh).filter (·.2.1 == sh.now)
  return if due.isEmpty then .wrong else .noMessage (outsideOf ident sh, due, ())

/-- What a state that breaks this question says. -/
def shown (spec : Spec) (q : Questions.Question) (e : Env Run q.us.tys) : Shown :=
  let e := named q.us e
  let taken := (calledIn q.us e).map fun (n, _) => textOf n.toNat
  let ident := showIdent fun _ label => showMade taken label
  let found := match q.rule.who with
    | .service i => if h : i < spec.services.length then ownShown spec ⟨i, h⟩ q.cause q.rule.target q.us e ident else none
    | .outside x => (spec.externals[x]?).bind fun x => outsideShown x.toParty q.rule.target q.us e ident
  match found with
  | some x => x
  | none => .wrong

end Tazuna.Prove
