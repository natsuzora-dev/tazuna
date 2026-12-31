import Next.Verify.Run

/-! The trace that a service of the spec itself would leave: each `in` line is played, and the lines of what
the spec does are written after it. New ids are named in the order they appear: `id1`, `id2` and so on, or
`task1`, `task2` and `user1` by the label that the spec made each under. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Trace Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)}

structure Recorder (ts : Topics) where
  names : Names := .none_
  seen : Seen ts := {}
  view : View ts
  count : Nat := 0
  byLabel : Bool := false

/-- What the next id is called. -/
def Recorder.called (r : Recorder ts) (i : MadeId) : String :=
  if r.byLabel then
    -- one of so many names is free
    ((List.range (r.count + 1)).findSome? fun k =>
      let name := s!"{i.2.1}{k + 1}"
      if r.names.ids.contains name then none else some name).elim s!"id{r.count + 1}" id
  else s!"id{r.count + 1}"

/-- The next names go to these ids, where they have none. -/
def Recorder.name (r : Recorder ts) (ids : List MadeId) : Recorder ts :=
  ids.foldl (fun r i =>
    if r.names.names.contains i then r
    else match (Names.More.refl r.names).give (r.called i) i with
      | some m => { r with names := m.1, count := r.count + 1 }
      | none => r) r

/-- What there is after a turn, where it can happen. -/
def Turn.next (v : View ts) : Turn s others → Option (View ts)
  | .own a => if can v (.own a) then some (after v (.own a)) else none
  | .other p ms => let m : Move s := .other others[p] ms; if can v m then some (after v m) else none
  | .wait n => if mayWait s v n then some (v.wait n) else none

/-- What comes out after this line. -/
def Recorder.play (s : Service ts) (others : List (Party ts)) (r : Recorder ts) (i : InLine) :
    Except (Option Bad) (List OutLine × Recorder ts) :=
  match meansOf r.names.made s others r.seen r.view i with
  | .error b => .error (some b)
  | .ok (turn, e) =>
    let ids := e.events.flatMap madeIn ++ (match e.reply with
      | some (_, .rejected _ v) => madeIn v
      | _ => [])
    let r' := r.name ids
    let outs := e.lines (r'.names.show (Reader.of r'.names []))
    match turn with
    | none => .ok (outs, r')
    | some t => match Turn.next r.view t with
      | some v => .ok (outs, { r' with seen := seeing r.seen r.view i t, view := v })
      | none => .error none

/-- The lines of a trace whose `in` lines are these; the number of the `in` line where one cannot happen. -/
def record (s : Service ts) (others : List (Party ts)) (ins : List InLine) : Except (Nat × Option Bad) (List Line) :=
  let rec go (r : Recorder ts) (n : Nat) (acc : List Line) : List InLine → Except (Nat × Option Bad) (List Line)
    | [] => .ok acc.reverse
    | i :: is => match r.play s others i with
      | .error b => .error (n, b)
      | .ok (outs, r) => go r (n + 1) ((outs.map Line.out).reverse ++ .in_ i :: acc) is
  go { view := start s 0 } 1 [] ins

/-- As the text of a file. -/
def traceText (service : String) (lines : List Line) : String :=
  (header service).text ++ "\n" ++ String.join (lines.map fun l => l.write.text ++ "\n")

end Tazuna.Verify
