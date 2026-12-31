import Next.Explore.Search
import Next.Explore.Write
import Next.Verify

/-! `explore`: runs that break a rule, and runs that show what a service can do. A found run is made short,
written as a trace, read from its lines again and played by `Meaning` from the start, and only then is it told.
What was looked for and not found is told as that: it says nothing about whether there is such a run. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify

variable {ts : Topics}

inductive Finding (s : Service ts) (others : List (Party ts)) where
  /-- The last turn of the run breaks the rule. -/
  | broken (run : Broken s others) (lines : Written s others)
  /-- The last turn of the run shows this, with no rule broken in it. -/
  | shown (what : Aim) (run : Shown s others) (shows : reaches run.now what run.turns = true) (lines : Written s others)
  | notFound (what : Aim) (walks steps : Nat)
  /-- A run was found, and what its lines say is not that run: a mistake of tazuna. -/
  | notWritten (what : Aim)

variable {s : Service ts} {others : List (Party ts)}

private def told (what : Aim) (run : List (Turn s others)) : Finding s others :=
  match written (run.map .turn) with
  | none => .notWritten what
  | some w => match what with
    | .breaks t => match Broken.of 0 w.turns t with
      | some b => .broken b w
      | none => .notWritten what
    | what => match Shown.of 0 w.turns with
      | some r => if h : reaches r.now what r.turns = true then .shown what r h w else .notWritten what
      | none => .notWritten what

/-- Looks for these, and tells of each in their order. -/
def explore (model : Model) (s : Service ts) (others : List (Party ts)) (wanted : List Aim) (seed : Nat := 1)
    (effort : Effort := {}) : List (Finding s others) :=
  let found := search (.of model s others) effort 0 wanted seed.toUInt64
  let tasks := wanted.map fun a => Task.spawn fun _ => match found.reached.find? (·.1 == a) with
    | some (_, path) => told a (shorten 0 a path.reverse)
    | none => .notFound a found.walks found.steps
  tasks.map Task.get

/-- All that there is to look for in a service. -/
def everything (s : Service ts) (others : List (Party ts)) : List Aim := (rules s).map .breaks ++ shows s others

/-! ## As a line of JSON -/

private def Aim.json (s : Service ts) (others : List (Party ts)) (a : Aim) : String × Json :=
  let k := (kindName · ·)
  let obj (tag : String) (fields : List (String × Json)) := Json.obj (("tag", .str tag) :: fields)
  let topic (t kind : Nat) : List (String × Json) := (ts[t]?).elim [] fun t =>
    [("topic", .str t.name), ("message", (k t.message kind).elim .null .str)]
  let command (c : Nat) := ("command", Json.str ((s.commands[c]?).elim "" (·.name)))
  match a with
  | .breaks t => ("target", Verify.Target.json t)
  | .accepts c => ("shows", obj "accepts" [command c])
  | .refuses c why => ("shows", obj "refuses" [command c, ("why", (((s.commands[c]?).bind fun c => k c.refusal why).elim .null .str))])
  | .event e => ("shows", obj "event" [("event", (k s.event e).elim .null .str)])
  | .says t e => ("shows", obj "message" (topic t e))
  | .acts h e => ("shows", obj "actsOn" ((s.hears[h]?).elim [] fun h => topic h.topic e))
  | .othersMeet p d => ("shows", obj "deadlineMet" ((others[p]?).elim [] fun p =>
      [("party", .str p.name), ("rule", .str ((p.deadlines[d]?).elim "" (·.name)))]))
  | .meets d => ("shows", obj "deadlineMet" [("party", .str s.name), ("rule", .str ((s.deadlines[d]?).elim "" (·.name)))])
  | .meetsOwn d => ("shows", obj "deadlineMet" [("party", .str s.name), ("rule", .str ((s.ownDeadlines[d]?).elim "" (·.name)))])

def Finding.json (f : Finding s others) : Json :=
  let line (kind : String) (a : Aim) (fields : List (String × Json)) : Json :=
    .obj ([("kind", .str kind), ("service", .str s.name), Aim.json s others a] ++ fields)
  match f with
  -- What another party has to say for it: nobody promised that it does not.
  | .broken b w => line "Explore.broken" (.breaks b.what)
      [("needs", .arr ((speakers b.turns ++ speakers [b.last]).eraseDups.map .str)), ("run", .arr w.json)]
  | .shown a _ _ w => line "Explore.shown" a [("run", .arr w.json)]
  | .notFound a walks steps => line "Explore.notFound" a [("walks", .num walks), ("turns", .num steps)]
  | .notWritten a => line "Internal.runNotWritten" a []

end Tazuna.Explore
