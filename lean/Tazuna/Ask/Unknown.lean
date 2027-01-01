import Tazuna.Ask.Shape

/-! The shape of a value nobody wrote down: a state, a message, an event of the past.

Where its type is one a solver compares with its own equality, it is one symbol. Inside a table, a
list or a bag it is a function symbol of the keys and indexes that lead to it, so a list inside a
table's value is a symbol of the key and the index. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-- Where an unknown value stands: the name its symbols start with, and the keys and indexes that
lead to it, each with its sort. -/
structure Site where
  name : String
  srts : List Srt := []
  args : List Exp := []

namespace Site

/-- The symbol that holds the value here. -/
def value (s : Site) (srt : Srt) : Exp := .at (.fn s.name s.srts srt) s.args

def part (s : Site) (p : String) : Site := { s with name := s.name ++ "." ++ p }

/-- One container further in. -/
def inside (s : Site) (p : String) (srt : Srt) (x : Exp) : Site :=
  ⟨s.name ++ "." ++ p, s.srts ++ [srt], s.args ++ [x]⟩

/-- Whether the table here holds this key. -/
def hasKey (s : Site) (srt : Srt) (x : Exp) : Exp :=
  .at (.keys (s.part "has").name s.srts srt) (s.args ++ [x])

end Site

mutual

/-- **A value of a type, of which nothing is known.** The number of a list's or a bag's items is a
whole number here; that it is not negative is a fact a question adds. -/
def unknown (s : Site) : (t : Ty) → Shape t
  | .atom a => .opaque (simple_atom a) (s.value (srtOf (.atom a)))
  | .data dn cs =>
      if h : (Ty.data dn cs).simple then .opaque h (s.value (srtOf (.data dn cs)))
      else .data (unknownEntries s cs 0)
  | .list a => .seq ((s.part "len").value .int) (fun _ i => unknown (s.inside "item" .int i) a)
  | .table k v =>
      .table (fun _ x => s.hasKey (srtOf k) x)
        (fun _ x => unknown (s.inside "at" (srtOf k) x) v)
  | .bag a =>
      .bag (.cons (.over .int (poolOf (.bag a)) (fun _ i => inRange ((s.part "size").value .int) i)
        (fun _ i => unknown (s.inside "item" .int i) a)) .nil)

/-- An entry for each of these constructors, `k` the place of the first in the type. One number tells
which it is, and every number tells one: below the first is the first, beyond the last the last. -/
def unknownEntries (s : Site) : (cs : Ctors) → (k : Nat) → Entries cs
  | .nil, _ => .nil
  | .cons _ fs r, k =>
      let tag := (s.part "ctor").value .int
      let cond := match k, r with
        | 0, .nil => .bool true
        | 0, _ => Exp.le tag (.int 0)
        | k, .nil => Exp.le (.int k) tag
        | k, _ => Exp.eq tag (.int k)
      .present cond (unknownFields (s.part (toString k)) fs 0) (unknownEntries s r (k + 1))

def unknownFields (s : Site) : (fs : Fields) → Nat → FieldShapes fs
  | .nil, _ => .nil
  | .cons _ t r, j => .cons (unknown (s.part (toString j)) t) (unknownFields s r (j + 1))

end

end Tazuna.Ask
