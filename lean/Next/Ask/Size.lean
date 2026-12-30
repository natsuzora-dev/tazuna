import Next.Ask.Shape

/-! How large a shape is. A measure, not a meaning: a table's answer and a bag's items are read at
one key and one item, since there is no other way to count what a function holds. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

def partsNodes {a : Ty} (d : Nat) (f : Nat → Shape a → Nat) : Parts a → Nat
  | .nil => 0
  | .cons (.one c x) ps => 1 + c.nodes + f d x + partsNodes d f ps
  | .cons (.over s _ c x) ps =>
      1 + (c (d + 1) (.bnd d s)).nodes + f (d + 1) (x (d + 1) (.bnd d s)) + partsNodes d f ps

mutual

/-- How many nodes a shape is built of. -/
def Shape.nodes : {t : Ty} → Nat → Shape t → Nat
  | _, _, .opaque _ e => e.nodes
  | _, d, .con _ _ args => 1 + FieldShapes.nodes d args
  | _, d, .list items => 1 + Items.nodes d items
  | _, d, .seq m a => 1 + m.nodes + Shape.nodes (d + 1) (a (d + 1) (.bnd d .int))
  | _, d, .table (k := k) h a =>
      1 + (h (d + 1) (.bnd d (srtOf k))).nodes + Shape.nodes (d + 1) (a (d + 1) (.bnd d (srtOf k)))
  | _, d, .bag ps => 1 + partsNodes d (fun n x => Shape.nodes n x) ps
  | _, d, .either c a b => 1 + c.nodes + Shape.nodes d a + Shape.nodes d b
  termination_by t _ s => (sizeOf t, sizeOf s)
  decreasing_by all_goals first | decreasing_tactic | (have := Ctors.sizeOf_at? ‹_›; simp; omega)

def FieldShapes.nodes : {fs : Fields} → Nat → FieldShapes fs → Nat
  | _, _, .nil => 0
  | _, d, .cons x xs => Shape.nodes d x + FieldShapes.nodes d xs
  termination_by fs _ s => (sizeOf fs, sizeOf s)

def Items.nodes : {a : Ty} → Nat → Items a → Nat
  | _, _, .nil => 0
  | _, d, .cons x xs => Shape.nodes d x + Items.nodes d xs
  termination_by a _ s => (sizeOf a, sizeOf s)

end

end Tazuna.Ask
