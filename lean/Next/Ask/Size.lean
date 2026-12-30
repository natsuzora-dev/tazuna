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

def itemsNodes {a : Ty} (f : Shape a → Nat) : Items a → Nat
  | .nil => 0
  | .cons x xs => f x + itemsNodes f xs

mutual

/-- How many nodes a shape is built of. A settled constructor's condition is not counted. -/
def Shape.nodes : {t : Ty} → Nat → Shape t → Nat
  | .atom _, _, x => x.toExp.nodes
  | .data _ _, _, .opaque _ e => e.nodes
  | .data _ _, d, .data es => Entries.nodes d es
  | .list _, d, x =>
      onList (fun c m n => 1 + c.nodes + m + n) (fun xs => 1 + itemsNodes (Shape.nodes d) xs)
        (fun m a => 1 + m.nodes + Shape.nodes (d + 1) (a (d + 1) (.bnd d .int))) x
  | .table k _, d, x =>
      onTable (fun h a => 1 + (h (d + 1) (.bnd d (srtOf k))).nodes
        + Shape.nodes (d + 1) (a (d + 1) (.bnd d (srtOf k)))) x
  | .bag _, d, x => onBag (fun ps => 1 + partsNodes d (fun n y => Shape.nodes n y) ps) x

def Entries.nodes : {cs : Ctors} → Nat → Entries cs → Nat
  | .nil, _, _ => 0
  | .cons _ _ _, d, .absent es => Entries.nodes d es
  | .cons _ _ _, d, .present c args es =>
      1 + (if Exp.isLit true c then 0 else c.nodes) + FieldShapes.nodes d args + Entries.nodes d es

def FieldShapes.nodes : {fs : Fields} → Nat → FieldShapes fs → Nat
  | .nil, _, _ => 0
  | .cons _ _ _, d, .cons x xs => Shape.nodes d x + FieldShapes.nodes d xs

end

end Tazuna.Ask
