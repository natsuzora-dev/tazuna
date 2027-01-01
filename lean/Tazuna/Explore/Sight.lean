import Tazuna.Meaning.Judge

/-! What is new about a state. A state is seen at places: a field of the data, a field of the rows of a table, a
part of that. At each stands what is there: a value, or how many items there are of one form. `explore` keeps
a state in which it sees something for the first time, and goes on from there. States are not told apart as a
whole: things that have nothing to do with each other would multiply. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

/-- What is there, and where. Both are hashes: two of one hash count as one, which can only lose a run. -/
structure Sight where
  place : UInt64
  is : UInt64
  deriving BEq, Hashable

private def tag (a : UInt64) (n : Nat) : UInt64 := mixHash a (hash n)

/-- Small numbers as they are, and others by where they lie among those that the spec writes: on which side of one a
number is tells whether it passes a check. -/
private def size (written : Array Int) (n : Int) : Nat :=
  if n < 0 then 0 else if n < 8 then n.toNat + 1 else 9 + (written.filter (· ≤ n)).size

/-- By how far it is from now, in doublings: the clock alone would make each state new. -/
private def distance (d : Int) : Nat := if d = 0 then 0 else (Nat.log2 d.natAbs + 1) * 2 + if d < 0 then 1 else 0

private def atom (written : Array Int) (now : Int) : Atom → Val → UInt64
  | .instant, .n t => hash (distance (t - now))
  | .int, .n n => hash (size written n)
  | _, .b x => if x then 1 else 0
  | _, .n n => hash n
  | _, .s s => hash s.1
  -- which one it is says nothing: each new row would be a new sight
  | _, .id (.made _ l) => hash l + 1
  | _, .id _ => 0
  | _, _ => 0

mutual

/-- The form of a value: its constructors, and its numbers by their size. -/
private def form (written : Array Int) (h : UInt64) : Ty → Val → UInt64
  | .atom .bool, .b x => tag h (if x then 1 else 0)
  | .data _ cs, .con k xs => formCtor written (tag h k) cs k xs
  | .list _, .lst xs | .bag _, .bag xs => tag h (size written xs.length)
  | .table .., .tbl rows => tag h (size written rows.length)
  | _, _ => h
  termination_by t _ => sizeOf t

private def formCtor (written : Array Int) (h : UInt64) : Ctors → Nat → List Val → UInt64
  | .nil, _, _ => h
  | .cons _ fs _, 0, xs => formFields written h fs xs
  | .cons _ _ r, k + 1, xs => formCtor written h r k xs
  termination_by cs _ _ => sizeOf cs

private def formFields (written : Array Int) (h : UInt64) : Fields → List Val → UInt64
  | .cons _ t r, x :: xs => formFields written (tag (form written h t x) 99) r xs
  | _, _ => h
  termination_by fs _ => sizeOf fs

end

/-- Each of these with how often it is there. -/
private def counted (place : UInt64) (forms : List UInt64) (acc : Array Sight) : Array Sight :=
  forms.eraseDups.foldl (fun acc f => acc.push ⟨place, tag f (forms.count f)⟩) acc

mutual

/-- All that is seen of a value that stands at this place. The items of a collection share one. -/
private def seen (written : Array Int) (now : Int) (place : UInt64) (acc : Array Sight) : Ty → Val → Array Sight
  | .atom a, v => acc.push ⟨place, atom written now a v⟩
  | .data _ cs, .con k xs => seenCtor written now (tag place k) acc cs k xs
  | .list a, .lst xs | .bag a, .bag xs =>
    xs.foldl (fun acc x => seen written now (tag place 77) acc a x) (counted place (xs.map (form written 0 a)) acc)
  | .table k v, .tbl rows =>
    rows.foldl (fun acc r => seen written now (tag place 79) (seen written now (tag place 78) acc k r.1) v r.2)
      (counted place (rows.map fun r => form written (form written 0 k r.1) v r.2) acc)
  | _, _ => acc
  termination_by t _ => sizeOf t

private def seenCtor (written : Array Int) (now : Int) (place : UInt64) (acc : Array Sight) : Ctors → Nat → List Val → Array Sight
  | .nil, _, _ => acc
  | .cons _ fs _, 0, xs => seenFields written now place 0 acc fs xs
  | .cons _ _ r, k + 1, xs => seenCtor written now place acc r k xs
  termination_by cs _ _ => sizeOf cs

private def seenFields (written : Array Int) (now : Int) (place : UInt64) (i : Nat) (acc : Array Sight) : Fields → List Val → Array Sight
  | .cons _ t r, x :: xs => seenFields written now place (i + 1) (seen written now (tag place i) acc t x) r xs
  | _, _ => acc
  termination_by fs _ => sizeOf fs

end

variable {ts : Topics}

/-- The constructor, where there is one. -/
def ctorOf : Val → Nat
  | .con k _ => k
  | _ => 0

/-- How near each deadline is that did not pass yet, in eighths of its time, and whether it is done: without it no walk
would start further along a long wait. -/
private def nearing (s : Service ts) (v : View ts) : List Sight :=
  let sent := Thunk.mk fun _ => asPast v.sent
  let own := Thunk.mk fun _ => v.ownPast
  let near (place : Nat) (e : Timed) (due : Option Int) (isDone : Unit → Bool) : Option Sight :=
    (due.filter (v.now ≤ ·)).map fun t => Sight.mk (tag 13 place) (tag (hash ((t - v.now) * 8 / (t - e.time))) (if isDone () then 1 else 0))
  s.deadlines.zipIdx.flatMap (fun ((d : Deadline ts), i) => (v.on d.after).filterMap fun (e : Timed) =>
      near (2 * i) e (dueTime d.due e) fun _ => holds d.done (e.message, sent.get, ())) ++
    s.ownDeadlines.zipIdx.flatMap fun ((d : OwnDeadline ts s.event), i) => (v.about d.after).filterMap fun (e : Timed) =>
      near (2 * i + 1) e (dueTime d.due e) fun _ => holds d.done (e.message, own.get, ())

/-- All that is seen of a state. -/
def sights (written : Array Int) (s : Service ts) (v : View ts) : Array Sight :=
  seen written v.now 11 ((nearing s v).toArray.push ⟨12, form written 0 s.data v.data⟩) s.data v.data

end Tazuna.Explore
