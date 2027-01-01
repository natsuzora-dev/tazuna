import Tazuna.Prove.Plan
import Tazuna.Prove.Small
import Tazuna.Say.Step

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
  | .unread => "z3 said something that is no answer to what it was asked. This is a fault of tazuna; please report it"
  | .unconfirmed => "z3 gave a state, and from it the step breaks nothing"

inductive ShownStep where
  /-- The step was played, can happen, and breaks the rule. -/
  | broken (step : Step)
  | noMessage (at_ : Row noMessageFields)
  /-- The state is not what the question took it for, which is a mistake of tazuna. -/
  | wrong

private def entriesOf {ts : Topics} (bags : List (List Val)) : List (Entry ts × Bool) :=
  let all := ((List.finRange ts.length).zip bags).flatMap fun (topic, bag) => bag.filterMap fun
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

/-- The step of the service, as a move and as the line of a trace. -/
private def ownShown {ts : Topics} (s : Service ts) (others : List (Party ts)) (what : Happens s) (target : Target)
    (us : Unknowns) (e : Env Run us.tys) (ident : Ident → Json) : Option ShownStep := do
  let .con _ [data, _, .bag events] ← unknown "state" us e | none
  let now := (← unknown "now" us e).toInt
  let step := (← unknown "step" us e).toInt
  let before : List (Entry ts × Bool) := entriesOf (bagsOf us e)
  let new : List (Entry ts × Bool) := match what with
    | .says p => (entriesOf (saidOf us e)).filter fun x => p.sends.any (·.topic == x.1.topic)
    | _ => []
  let v : View ts :=
    { now, step, data, sent := before.map (·.1), heard := .ofList ((before.filter (·.2)).map (·.1.key))
      events := events.filterMap fun | .con _ [m, .n at_] => some ⟨m, at_⟩ | _ => none }
  let idOf := fun (k : Key ts) => (((before ++ new).findIdx? (·.1.key == k)).map messageName)
  let show_ := writeVal ident
  let (move, line) ← (match what with
    | .command c => do
        let ask ← unknown "ask" us e
        let .con _ [who, what] := ask | none
        let c' := s.commands[c]
        return (.own (.command c ask), .ask .command c'.name "ask1" (show_ c'.caller who) (show_ c'.payload what))
    | .arrival h => do
        let .con _ [_, _, .n step, .n nth, _] ← unknown "entry" us e | none
        let key := (s.hears[h].topic, step, nth.toNat)
        return (.own (.arrival h key), .arrival (← idOf key))
    | .timer t => do
        let .con _ [key, _] ← unknown "row" us e | none
        return (.own (.timer t key), .timer s.timers[t].name (show_ s.timers[t].key key))
    | .says p => some
        (.other p (new.map fun x => (x.1.topic, x.1.message)), .sent p.name (some 0) (new.map fun x =>
          ⟨(idOf x.1.key).elim "" (·), (ts.get x.1.topic).name, show_ (ts.message x.1.topic) x.1.message⟩))
    | .clock => some (.clock, .clock 1) : Option (Meaning.Move s × InLine))
  return if can v move && (broken s v move).contains target then
    .broken (stepOf ident s others v move line target) else .wrong

/-- What was sent as the deadline of a company outside is due, and what is owed by it. -/
private def outsideShown {ts : Topics} (d : Deadline ts) (us : Unknowns) (e : Env Run us.tys)
    (ident : Ident → Json) : Option ShownStep := do
  let sh : Shared ts :=
    { now := (← unknown "now" us e).toInt, step := (unknown "step" us e).elim 0 Val.toInt, sent := (entriesOf (bagsOf us e)).map (·.1) }
  let due := (owedFrom (.shared ident sh) d sh).filter (·.2.1.value == sh.now)
  return if due.isEmpty then .wrong else .noMessage ("state" .= outsideOf ident sh, "due" .= due, ())

/-- What a state that breaks this question says. -/
def shown (q : Questions.Question) (e : Env Run q.us.tys) : ShownStep :=
  let e := named q.us e
  let taken := (calledIn q.us e).map fun (n, _) => textOf n.toNat
  let ident := showIdent fun _ label => showMade taken label
  let found := match q.cause with
    | .step s others what => ownShown s others what q.rule.target q.us e ident
    | .due _ d => outsideShown d q.us e ident
  found.elim .wrong id

end Tazuna.Prove
