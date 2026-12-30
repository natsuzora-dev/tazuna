import Next.Ask.Shape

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
def value (s : Site) (srt : Srt) : Exp := .at ⟨s.name, s.srts, srt⟩ s.args

def part (s : Site) (p : String) : Site := { s with name := s.name ++ "." ++ p }

/-- One container further in. -/
def inside (s : Site) (p : String) (srt : Srt) (x : Exp) : Site :=
  ⟨s.name ++ "." ++ p, s.srts ++ [srt], s.args ++ [x]⟩

end Site

mutual

/-- **A value of a type, of which nothing is known.** The number of a list's or a bag's items is a
whole number here; that it is not negative is a fact a question adds. -/
def unknown (s : Site) : (t : Ty) → Shape t
  | .atom a => .opaque (simple_atom a) (s.value (srtOf (.atom a)))
  | .data dn cs =>
      if h : (Ty.data dn cs).simple then .opaque h (s.value (srtOf (.data dn cs)))
      else unknownCtor s cs 0 (fun k _ h args => .con k h args)
  | .list a => .seq ((s.part "len").value .int) (fun _ i => unknown (s.inside "item" .int i) a)
  | .table k v =>
      .table (fun _ x => (s.inside "has" (srtOf k) x).value .bool)
        (fun _ x => unknown (s.inside "at" (srtOf k) x) v)
  | .bag a =>
      .bag (.cons (.over .int (poolOf (.bag a)) (fun _ i => inRange ((s.part "size").value .int) i)
        (fun _ i => unknown (s.inside "item" .int i) a)) .nil)

/-- One of these constructors, `k` the place of the first in the type. A number tells which; the
last is the one left over. -/
def unknownCtor {t : Ty} (s : Site) : (cs : Ctors) → (k : Nat) →
    ((j : Nat) → (fs : Fields) → cs.at? j = some fs → FieldShapes fs → Shape t) → Shape t
  | .nil, _, _ => junkOf t
  | .cons _ fs .nil, k, make => make 0 fs rfl (unknownFields (s.part (toString k)) fs 0)
  | .cons _ fs (.cons n₂ fs₂ r₂), k, make =>
      .either (Exp.eq ((s.part "ctor").value .int) (.int k))
        (make 0 fs rfl (unknownFields (s.part (toString k)) fs 0))
        (unknownCtor s (.cons n₂ fs₂ r₂) (k + 1) (fun j fs h args => make (j + 1) fs h args))

def unknownFields (s : Site) : (fs : Fields) → Nat → FieldShapes fs
  | .nil, _ => .nil
  | .cons _ t r, j => .cons (unknown (s.part (toString j)) t) (unknownFields s r (j + 1))

end

end Tazuna.Ask
