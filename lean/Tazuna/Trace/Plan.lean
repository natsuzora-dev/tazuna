import Tazuna.Trace.Line
import Std.Data.HashSet

/-! From the lines of a trace to what happens one after the other. Each `in` line has the `out` lines up
to the next one. A `sent` line whose `ago` is above 0 is put back to when it was sent: the clock line
that went over that time is cut in two there. It stands at the end of its millisecond, since what it
names may have been made in the same one. -/

namespace Tazuna.Trace

/-- An `in` line, with its number in the file, and what came out before the next. -/
structure Item where
  line : Nat
  what : InLine
  outs : List (Nat × OutLine) := []

/-- What the lines alone show to be wrong. -/
inductive BadOrder where
  | nothingIn
  | outFirst
  /-- Two asks, or two messages, have one id. -/
  | idTwice (id : String)
  | arrivalNotSent (id : String)

/-- The `out` lines before the first `in` line, and the rest. -/
def groups : List (Nat × Line) → List (Nat × OutLine) × List Item
  | [] => ([], [])
  | (n, .out o) :: ls => let (outs, items) := groups ls; ((n, o) :: outs, items)
  | (n, .in_ i) :: ls => let (outs, items) := groups ls; ([], ⟨n, i, outs⟩ :: items)

/-- The first line that uses an id wrongly. -/
def badId (asks messages : Std.HashSet String) : List Item → Option (Nat × BadOrder)
  | [] => none
  | i :: is => match i.what with
    | .ask _ _ id _ _ =>
        if asks.contains id then some (i.line, .idTwice id) else badId (asks.insert id) messages is
    | .sent _ _ ms =>
        let rec add (messages : Std.HashSet String) : List Sent → Except String (Std.HashSet String)
          | [] => .ok messages
          | m :: ms => if messages.contains m.id then .error m.id else add (messages.insert m.id) ms
        match add messages ms with
        | .error id => some (i.line, .idTwice id)
        | .ok messages => badId asks messages is
    | .arrival id => if messages.contains id then badId asks messages is else some (i.line, .arrivalNotSent id)
    | _ => badId asks messages is

/-- What was sent before its line, with when, by the time that the clock lines give. -/
def early (now : Int) : List Item → List (Int × Item)
  | [] => []
  | i :: is => match i.what with
    | .clock n => early (now + n) is
    | .sent _ (some (n + 1)) _ => (now - (n + 1 : Nat), i) :: early now is
    | _ => early now is

/-- A clock line over `n` milliseconds, with what was sent in them, and what was sent later. -/
def cross (i : Item) (now : Int) (n : Nat) : List (Int × Item) → List Item × List (Int × Item)
  | [] => ([{ i with what := .clock n }], [])
  | (t, e) :: es =>
      if t < now + n then
        let past := (t - now).toNat
        let (items, later) := cross i t (n - past) es
        (if past = 0 then e :: items else ⟨i.line, .clock past, []⟩ :: e :: items, later)
      else ([{ i with what := .clock n }], (t, e) :: es)

def place (now : Int) (es : List (Int × Item)) : List Item → List Item
  | [] => []
  | i :: is => match i.what with
    | .clock n => let (items, later) := cross i now n es; items ++ place (now + n) later is
    | .sent _ (some (_ + 1)) _ => place now es is
    | _ => i :: place now es is

/-- When the run starts, and what happens in it. The trace's own time starts at 0; what was sent before
that has the run start earlier. -/
def plan (lines : List (Nat × Line)) : Except (Nat × BadOrder) (Int × List Item) :=
  match groups lines with
  | ((n, _) :: _, _) => .error (n, .outFirst)
  | ([], []) => .error (1, .nothingIn)
  | ([], i :: is) => match badId {} {} (i :: is) with
    | some bad => .error bad
    | none =>
        let es := (early 0 (i :: is)).mergeSort fun a b => a.1 ≤ b.1
        match es with
        | (t, e) :: _ =>
            if t < 0 then .ok (t, place t es (⟨e.line, .clock t.natAbs, []⟩ :: i :: is))
            else .ok (0, place 0 es (i :: is))
        | [] => .ok (0, i :: is)

end Tazuna.Trace
