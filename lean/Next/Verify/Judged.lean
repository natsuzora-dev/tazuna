import Next.Change.Still
import Next.Meaning

/-! Which rules the log of one service can judge. The log has all that reached the service and all that it
did. It lacks what others sent and never reached it, so a rule that asks about that is not judged, and
`verify` says so. No author marks a rule: **its term decides**, read by the one evaluator over `Look`, where
the topics of others are what may be otherwise. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Change Tazuna.Meaning

variable {ts : Topics} (s : Service ts) (others : List (Party ts))

/-- The log has every message on this topic: the service sends on it and nobody else does. -/
def ownOnly (t : ts.One) : Bool :=
  s.outputs.any (·.topic == t) && !others.any fun p => p.sends.any (·.topic == t)

/-- A `Past` of which only the own topics are known. -/
def pastLogged : Look :=
  .con 0 ((List.finRange ts.length).map fun t => if ownOnly s others t then .any .nobody else .any .all)

def ownPastLogged : Look := .con 0 [pastLogged s others, .any .nobody, .any .nobody]

def alwaysLogged (r : Rule [s.data, .ownPast ts s.event]) : Bool :=
  quiet r.holds (.any .nobody, ownPastLogged s others, ())

def promiseLogged {t : ts.One} (r : Rule [ts.message t, .instant, .past ts]) : Bool :=
  quiet r.holds (.any .nobody, .any .nobody, pastLogged s others, ())

/-- Of a deadline this is about `done`. Which messages it is after is asked by `ownOnly`. -/
def doneLogged {m : Ty} (r : Term [m, .past ts] .bool) : Bool :=
  quiet r (.any .nobody, pastLogged s others, ())

def ownDoneLogged {m : Ty} (r : Term [m, .ownPast ts s.event] .bool) : Bool :=
  quiet r (.any .nobody, ownPastLogged s others, ())

/-! ## The rules that are judged -/

/-- What the service says and owes, with only the promises and deadlines that are judged. -/
def judgedParty : Party ts where
  name := s.name
  sends := s.party.sends.map fun x => { x with promises := x.promises.filter (promiseLogged s others) }
  deadlines := s.deadlines.filter fun d => doneLogged s others d.done

def judgedAlways : List (Rule [s.data, .ownPast ts s.event]) := s.always.filter (alwaysLogged s others)

def judgedOwn : List (OwnDeadline ts s.event) := s.ownDeadlines.filter fun d => ownDoneLogged s others d.done

/-- **The rules that are not judged**, by name. -/
def notJudged : List Target :=
  (s.outputs.flatMap fun o =>
    (o.promises.filter (!promiseLogged s others ·)).map fun r => .promise (ts.get o.topic).name r.name) ++
  (s.always.filter (!alwaysLogged s others ·)).map (.always ·.name) ++
  (s.deadlines.filter (!doneLogged s others ·.done)).map (.deadline ·.name) ++
  (s.ownDeadlines.filter (!ownDoneLogged s others ·.done)).map (.deadline ·.name)

/-- The deadlines that are judged after each message of another that the log has. One that never came
near this service may be missed without a word of it here. -/
def judgedPartly : List Target :=
  ((s.deadlines.filter fun d => doneLogged s others d.done && !ownOnly s others d.after).map (.deadline ·.name)) ++
  (s.ownDeadlines.filter fun d => ownDoneLogged s others d.done && !d.after.all (ownOnly s others)).map
    (.deadline ·.name)

/-- All that is judged in whole: every other rule of the service. -/
def judged : List Target :=
  let all := (s.outputs.flatMap fun o => o.promises.map fun r => .promise (ts.get o.topic).name r.name) ++
    s.commands.flatMap (fun c => c.ensures.map fun r => .ensures c.name r.name) ++
    s.always.map (.always ·.name) ++ s.deadlines.map (.deadline ·.name) ++
    s.ownDeadlines.map (.deadline ·.name) ++
    (s.timers.filter isLimited).flatMap fun t => [.rowTooLate t.name]
  let all := if s.timers.any isLimited then all ++ [.timeStands] else all
  all.filter fun x => !(notJudged s others ++ judgedPartly s others).contains x

/-! ## Why that is right -/

variable {s others}

/-- Two pasts that differ at most in what others sent. -/
def SameOwn (s : Service ts) (others : List (Party ts)) (a b : List (Entry ts)) : Prop :=
  ∀ t, ownOnly s others t = true → a.filter (·.topic == t) = b.filter (·.topic == t)

theorem allAre_map {α : Type} {x : Val} {f : α → Look} {p q : α → Val} : ∀ (l : List α),
    (∀ a, a ∈ l → Is x (f a) (p a) (q a)) → AllAre x (l.map f) (l.map p) (l.map q)
  | [], _ => trivial
  | _ :: l, h => ⟨h _ (.head _), allAre_map l fun a ha => h a (.tail _ ha)⟩

theorem past_logged {x : Val} {a b : List (Entry ts)} (h : SameOwn s others a b) :
    Is x (pastLogged s others) (asPast a) (asPast b) := by
  refine ⟨_, _, rfl, rfl, allAre_map _ fun t _ => ?_⟩
  split
  · rename_i ht; intro _; rw [h t ht]
  · exact nofun

private theorem quiet_run {ctx : List Ty} {t : Ty} {r : Term ctx t} {l : Env Looks ctx} {o n : Env Run ctx}
    (hq : quiet r l = true) (h : EnvIs default l o n) : run r o = run r n :=
  (look_sound r h).same (by simpa [quiet] using hq)

/-- **What a judged promise says of a message is the same whatever else others sent**, so what the log
lacks cannot change it. -/
theorem promise_logged {t : ts.One} {r : Rule [ts.message t, .instant, .past ts]}
    (hr : promiseLogged s others r = true) {a b : List (Entry ts)} (h : SameOwn s others a b) (m at_ : Val) :
    holds r.holds (m, at_, asPast a, ()) = holds r.holds (m, at_, asPast b, ()) :=
  congrArg Val.toBool (quiet_run hr ⟨fun _ => rfl, fun _ => rfl, past_logged h, trivial⟩)

theorem always_logged {r : Rule [s.data, .ownPast ts s.event]} (hr : alwaysLogged s others r = true)
    {a b : List (Entry ts)} (h : SameOwn s others a b) (d heard events : Val) :
    holds r.holds (d, .con 0 [asPast a, heard, events], ()) =
      holds r.holds (d, .con 0 [asPast b, heard, events], ()) :=
  congrArg Val.toBool (quiet_run hr ⟨fun _ => rfl,
    ⟨_, _, rfl, rfl, past_logged h, fun _ => rfl, fun _ => rfl, trivial⟩, trivial⟩)

theorem done_logged {m : Ty} {r : Term [m, .past ts] .bool} (hr : doneLogged s others r = true)
    {a b : List (Entry ts)} (h : SameOwn s others a b) (v : Val) :
    holds r (v, asPast a, ()) = holds r (v, asPast b, ()) :=
  congrArg Val.toBool (quiet_run hr ⟨fun _ => rfl, past_logged h, trivial⟩)

theorem ownDone_logged {m : Ty} {r : Term [m, .ownPast ts s.event] .bool} (hr : ownDoneLogged s others r = true)
    {a b : List (Entry ts)} (h : SameOwn s others a b) (v heard events : Val) :
    holds r (v, .con 0 [asPast a, heard, events], ()) = holds r (v, .con 0 [asPast b, heard, events], ()) :=
  congrArg Val.toBool (quiet_run hr ⟨fun _ => rfl,
    ⟨_, _, rfl, rfl, past_logged h, fun _ => rfl, fun _ => rfl, trivial⟩, trivial⟩)

end Tazuna.Verify
