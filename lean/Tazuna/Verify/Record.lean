import Tazuna.Verify.Run

/-! The trace that a service of the spec itself would leave: each `in` line is played, and the lines of what
the spec does are written after it. New ids are named in the order they appear, by the label that the spec made
each under: `task1`, `task2` and `user1`. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

structure Recorder (ts : Topics) where
  names : Names := .none_
  seen : Seen ts := {}
  view : View ts
  /-- the number that the last id of a label got -/
  last : Std.HashMap String Nat := {}

/-- The next free number of this label. `a1` under `a` may be taken by an id under `a1`, and one of so many is free. -/
def Recorder.next (r : Recorder ts) (label : String) : Nat :=
  let first := (r.last[label]?).elim 1 (· + 1)
  ((List.range (r.names.ids.size + 1)).find? fun k => !r.names.ids.contains s!"{label}{first + k}").elim first (first + ·)

/-- The next names go to these ids, where they have none. -/
def Recorder.name (r : Recorder ts) (ids : List MadeId) : Recorder ts :=
  ids.foldl (fun r i =>
    if r.names.names.contains i then r
    else
      let label := i.2.1
      let n := r.next label
      match (Names.More.refl r.names).give s!"{label}{n}" i with
      | some m => { r with names := m.1, last := r.last.insert label n }
      | none => r) r

/-- The turn that this line is, where it is one, and what comes out after it. -/
def Recorder.play (s : Service ts) (others : List (Party ts)) (r : Recorder ts) (i : InLine) :
    Except (Option Bad) (Option (Turn s others) × List OutLine × Recorder ts) :=
  match meansOf r.names.made s others r.seen r.view i with
  | .error b => .error (some b)
  | .ok (turn, e) =>
    let ids := e.events.flatMap madeIn ++ (match e.reply with
      | some (_, .rejected _ v) => madeIn v
      | _ => [])
    let r' := r.name ids
    let outs := e.lines (r'.names.show (Reader.of r'.names []))
    match turn with
    | none => .ok (none, outs, r')
    | some t => match Turn.next r.view t with
      | some v => .ok (some t, outs, { r' with seen := seeing r.seen r.view i t, view := v })
      | none => .error none

/-- The lines of a trace whose `in` lines are these; the number of the `in` line where one cannot happen. -/
def record (s : Service ts) (others : List (Party ts)) (ins : List InLine) : Except (Nat × Option Bad) (List Line) :=
  let rec go (r : Recorder ts) (n : Nat) (acc : List Line) : List InLine → Except (Nat × Option Bad) (List Line)
    | [] => .ok acc.reverse
    | i :: is => match r.play s others i with
      | .error b => .error (n, b)
      | .ok (_, outs, r) => go r (n + 1) ((outs.map Line.out).reverse ++ .in_ i :: acc) is
  go { view := start s 0 } 1 [] ins

/-- As the text of a file. -/
def traceText (service : String) (lines : List Line) : String :=
  (header service).text ++ "\n" ++ String.join (lines.map fun l => l.write.text ++ "\n")

end Tazuna.Verify
