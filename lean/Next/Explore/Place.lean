import Next.Explore.Held
import Next.Meaning.Judge

/-! What is new about a state. A state is seen at places: a field of the data, the size of a table, a row of
it, two rows that share an id, how often a kind of message was sent and heard, all that is known of one id.
At each place stands a number for what is there, in which values that no rule tells apart are mostly one: an
instant by where it lies between the spans that the text writes, a number by its size. `explore` keeps a
state for each that it sees for the first time, and goes on from there. -/

namespace Tazuna.Explore

open Tazuna.Core Tazuna.Meaning

/-- What is there, and where. -/
structure Sight where
  place : UInt64
  is : UInt64
  deriving BEq, Hashable

private def tag (a : UInt64) (n : Nat) : UInt64 := mixHash a (hash n)

private def few (n : Nat) : Nat := if n ≤ 8 then n else 8 + Nat.log2 n

/-- What tells values apart. -/
structure Marks where
  written : Held
  now : Int
  /-- whether more is told apart than constructors and sizes -/
  fine : Bool := true

namespace Marks

/-- How many of these are below it, and whether it is one of them. -/
private def among (xs : Array Int) (n : Int) : Nat := (xs.filter (· < n)).size * 2 + if xs.contains n then 1 else 0

/-- Small numbers as they are, others by their first digits, both by where the numbers of the text lie. -/
private def int (m : Marks) (n : Int) : Nat :=
  let a := n.natAbs
  let size := if a ≤ 16 then a else let l := Nat.log2 a; l * 8 + a >>> (l - 3) + 16
  (size * 2 + if n < 0 then 1 else 0) * 64 + among m.written.ints n

private def atom (m : Marks) : Atom → Val → Nat
  | .bool, .b x => if x then 1 else 0
  | a, v => if m.fine then number a v else 0
where number : Atom → Val → Nat
  | .int, .n n => m.int n
  | .instant, .n n => let d := n - m.now; (among m.written.durations d.natAbs) * 2 + if d < 0 then 1 else 0
  | .duration, .n n => among m.written.durations n
  | .date, .n n => among m.written.dates n
  | .str, .s s => match m.written.texts.toList.idxOf? s with
    | some i => 4 + i
    | none => min 3 s.1.length
  | _, _ => 0

mutual

/-- A number for a value. Ids are left out, and of a collection only its size is seen. -/
def shape (m : Marks) (h : UInt64) : Ty → Val → UInt64
  | .atom a, v => tag h (m.atom a v)
  | .data _ cs, .con k xs => m.shapeCtor (tag h k) cs k xs
  | .list _, .lst xs | .bag _, .bag xs => tag h (few xs.length)
  | .table .., .tbl rows => tag h (few rows.length)
  | _, _ => h
  termination_by t _ => sizeOf t

def shapeCtor (m : Marks) (h : UInt64) : Ctors → Nat → List Val → UInt64
  | .nil, _, _ => h
  | .cons _ fs _, 0, xs => m.shapeFields h fs xs
  | .cons _ _ r, k + 1, xs => m.shapeCtor h r k xs
  termination_by cs _ _ => sizeOf cs

def shapeFields (m : Marks) (h : UInt64) : Fields → List Val → UInt64
  | .cons _ t r, x :: xs => m.shapeFields (m.shape h t x) r xs
  | _, _ => h
  termination_by fs _ => sizeOf fs

end

mutual

/-- What is seen of a value at each place in it, and the items of its collections with their places. -/
def seen (m : Marks) (place : UInt64) (acc : Array Sight × Array (UInt64 × Ty × Val)) :
    Ty → Val → Array Sight × Array (UInt64 × Ty × Val)
  | .atom a, v => (acc.1.push ⟨place, m.shape 0 (.atom a) v⟩, acc.2)
  | .data _ cs, .con k xs => m.seenCtor (tag place k) (acc.1.push ⟨place, tag 1 k⟩, acc.2) cs k xs
  | .list a, .lst xs | .bag a, .bag xs => m.items place acc a xs
  | .table k v, .tbl rows => m.items place acc (.row k v) (rows.map fun r => .con 0 [r.1, r.2])
  | _, _ => acc
  termination_by t _ => sizeOf t

def items (m : Marks) (place : UInt64) (acc : Array Sight × Array (UInt64 × Ty × Val)) (t : Ty) (xs : List Val) :
    Array Sight × Array (UInt64 × Ty × Val) :=
  let inside := tag place 77
  (xs.foldl (fun sights x => sights.push ⟨inside, m.shape 2 t x⟩) (acc.1.push ⟨place, tag 3 (few xs.length)⟩),
    xs.foldl (fun items x => items.push (inside, t, x)) acc.2)

def seenCtor (m : Marks) (place : UInt64) (acc : Array Sight × Array (UInt64 × Ty × Val)) :
    Ctors → Nat → List Val → Array Sight × Array (UInt64 × Ty × Val)
  | .nil, _, _ => acc
  | .cons _ fs _, 0, xs => m.seenFields place 0 acc fs xs
  | .cons _ _ r, k + 1, xs => m.seenCtor place acc r k xs
  termination_by cs _ _ => sizeOf cs

def seenFields (m : Marks) (place : UInt64) (i : Nat) (acc : Array Sight × Array (UInt64 × Ty × Val)) :
    Fields → List Val → Array Sight × Array (UInt64 × Ty × Val)
  | .cons _ t r, x :: xs => m.seenFields place (i + 1) (m.seen (tag place i) acc t x) r xs
  | _, _ => acc
  termination_by fs _ => sizeOf fs

end

end Marks

variable {ts : Topics}

/-- The constructor, where there is one. -/
def ctorOf : Val → Nat
  | .con k _ => k
  | _ => 0

private def held (t : Ty) (v : Val) : Held := ({} : Held).add t v

/-- How the numbers and the instants of the one lie to those of the other. -/
private def related (a b : Held) : UInt64 :=
  let of (h : UInt64) (xs ys : Array Int) := xs.foldl (fun h x => ys.foldl (fun h y => tag h (if x < y then 0 else if x = y then 1 else 2)) h) h
  of (of 5 a.ints b.ints) a.instants b.instants

/-- Each of these with how often it is there. -/
private def counted (codes : Array UInt64) : Array (UInt64 × Nat) :=
  (codes.qsort (· < ·)).foldl (init := #[]) fun acc c => match acc.back? with
    | some (d, n) => if c == d then acc.pop.push (d, n + 1) else acc.push (c, 1)
    | none => acc.push (c, 1)

/-- All that is seen of a state. `again` are the messages that arrived once more. -/
def sights (s : Service ts) (written : Held) (v : View ts) (again : List (Key ts)) : Array Sight := Id.run do
  let m : Marks := { written, now := v.now }
  let coarse : Marks := { m with fine := false }
  let (found, items) := m.seen 11 (#[], #[]) s.data v.data
  let mut out := found.push ⟨12, m.shape 0 s.data v.data⟩
  -- what is known of each id: the rows, the messages and the events that have it
  let mut known : Array (UInt64 × UInt64) := #[]
  let mut kinds : Array UInt64 := #[]
  let mut rows : Array (UInt64 × Held) := #[]
  for (place, t, x) in items do
    let h := held t x
    let form := coarse.shape place t x
    rows := rows.push (form, h)
    for i in h.ids do known := known.push (hash i, form)
  for e in v.sent do
    let h := held (ts.message e.topic) e.message
    let kind := tag (tag 13 e.topic) (ctorOf e.message)
    let isHeard := v.heard.contains e.key
    kinds := kinds.push kind |>.push (tag kind (if isHeard then 1 else 2))
    if again.contains e.key then kinds := kinds.push (tag kind 3)
    for i in h.ids do known := known.push (hash i, tag kind (if isHeard then 1 else 2))
  for e in v.events do
    let kind := tag 14 (ctorOf e.message)
    kinds := kinds.push kind
    for i in (held s.event e.message).ids do known := known.push (hash i, kind)
  for (kind, n) in counted kinds do out := out.push ⟨kind, tag 0 (few n)⟩
  for i in (known.map (·.1)).toList.eraseDups do
    let of_ := counted ((known.filter (·.1 == i)).map (·.2))
    out := out.push ⟨15, of_.foldl (fun h (kind, n) => mixHash h (tag kind (min 3 n))) 6⟩
  for i in [0:rows.size] do
    for j in [i + 1:rows.size] do
      if h : i < rows.size ∧ j < rows.size then
        let ((a, x), (b, y)) := (rows[i], rows[j])
        if x.ids.any y.ids.contains then out := out.push ⟨16, mixHash (mixHash a b) (related x y)⟩
  return out

end Tazuna.Explore
