import Next.Explore.Shorten
import Next.Verify.Record

/-! A run as a trace, which is how all of tazuna writes one: a person reads it line by line, a test of the
service plays its `in` lines, and `verify` judges it. An id is called by what it stands for, as `task1` or
`user1`, a made one by the label that the spec gives it.

What is said of a run is said of the lines: the turns that `written` gives back are read from them. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Trace Tazuna.Meaning Tazuna.Verify

/-- What reaches the service, with those asks that change nothing. -/
inductive Step {ts : Topics} (s : Service ts) (others : List (Party ts)) where
  | turn (t : Turn s others)
  | query (q : Fin s.queries.length) (ask : Val)
  | turnedAway (c : Fin s.commands.length) (ask : Val)

/-! ## Names for ids from outside -/

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

private def Step.called : Step s others → List (Int × String)
  | .turn t => Turn.called t
  | .turnedAway c ask => calledInAsk s.commands[c].caller s.commands[c].payload ask
  | .query q ask => calledInAsk s.queries[q].caller s.queries[q].payload ask

private def Step.map (id : Ident → Ident) : Step s others → Step s others
  | .turn t => .turn (Turn.map id (fun n => n) t)
  | .query q ask => .query q (mapIds id ask)
  | .turnedAway c ask => .turnedAway c (mapIds id ask)

private def madeLabels : List (Step s others) → List String := fun steps => (steps.flatMap fun
  | .turn (.own (.command _ ask)) | .query _ ask | .turnedAway _ ask => madeIn ask
  | .turn (.own (.fire _ key)) => madeIn key
  | .turn (.other _ ms) => ms.flatMap fun (_, m) => madeIn m
  | _ => []).map (·.2.1)

/-- Each id from outside gets a text, so that none reads as one that the service made. -/
private def nameIds (steps : List (Step s others)) : List (Step s others) :=
  let made := madeLabels steps
  let (names, _) := (steps.flatMap Step.called).foldl (fun (names, count) (n, word) =>
    if names.contains n then (names, count) else
      let word := if made.contains word then s!"other_{word}" else word
      let k := (count[word]?).elim 1 (· + 1)
      (names.insert n (numberOf s!"{word}{k}" : Int), count.insert word k))
    (({}, {}) : Std.HashMap Int Int × Std.HashMap String Nat)
  steps.map (Step.map fun | .outside n => .outside ((names[n]?).elim n id) | i => i)

/-! ## The lines -/

/-- A run in lines, and the turns that these lines are. -/
structure Written (s : Service ts) (others : List (Party ts)) where
  lines : List Line
  turns : List (Turn s others)

private structure Writer (ts : Topics) where
  base : Recorder ts
  asks : Nat := 0
  messages : Nat := 0

private def Writer.line (w : Writer ts) (st : Step s others) : Option (InLine × Writer ts) :=
  let show_ (t : Ty) (v : Val) : Json := writeVal (w.base.names.show (Reader.of w.base.names [])) t v
  let ask (kind : AskKind) (name : String) (caller payload : Ty) : Val → Option (InLine × Writer ts)
    | .con _ [who, what] => some (.ask kind name s!"ask{w.asks + 1}" (show_ caller who) (show_ payload what), { w with asks := w.asks + 1 })
    | _ => none
  match st with
  | .turn (.own (.command c a)) | .turnedAway c a => ask .command s.commands[c].name s.commands[c].caller s.commands[c].payload a
  | .query q a => ask .query s.queries[q].name s.queries[q].caller s.queries[q].payload a
  | .turn (.own (.hear _ key)) => (w.base.seen.toList.find? (·.2 == key)).map fun x => (.arrival x.1, w)
  | .turn (.own (.fire t key)) => some (.timer s.timers[t].name (show_ s.timers[t].key key), w)
  | .turn (.other p ms) => some (.sent others[p].name (some 0) (ms.zipIdx.map fun ((t, m), i) =>
      ⟨s!"message{w.messages + i + 1}", (ts.get t).name, show_ (ts.message t) m⟩), { w with messages := w.messages + ms.length })
  | .turn (.wait n) => some (.clock n, w)

/-- The run in lines, from time 0 on, where a trace starts; `none` where a line cannot say what a step is. -/
def written (steps : List (Step s others)) : Option (Written s others) := do
  let mut w : Writer ts := { base := { view := start s 0, byLabel := true } }
  let mut lines : List Line := []
  let mut turns := []
  for st in nameIds steps do
    let (i, w') ← w.line st
    let (t, _) ← (meansOf w.base.names.made s others w.base.seen w.base.view i).toOption
    let (outs, r) ← (w.base.play s others i).toOption
    w := { w' with base := r }
    lines := (outs.map Line.out).reverse ++ .in_ i :: lines
    turns := t.toList ++ turns
  return { lines := lines.reverse, turns := turns.reverse }

/-- The lines of a file, the header first. -/
def Written.json (w : Written s others) : List Json := header s.name :: w.lines.map Line.write

/-- The parties that say something in it. -/
def speakers (turns : List (Turn s others)) : List String :=
  (turns.filterMap fun | .other p _ => some others[p].name | _ => none).eraseDups

end Tazuna.Explore
