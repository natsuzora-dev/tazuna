import Next.Core
import Next.Smt

/-! **What is known about a value when the state is not known.**

A question is asked about a state nobody has written down, so a value in it is not one expression: a
table is what it answers for each key, a bag is the parts it is made of, and a value whose
constructor is not settled is two shapes with the condition that tells them apart. Only an atom, and
a custom type built only from atoms, is one expression.

The shape is what keeps a question small. Where a spec reads a `case` on something unsettled, both
arms are followed once and their answers are laid over each other, field by field; nothing is
written twice.

A quantifier names its variable by how many binders stand outside it, so a piece of a shape that is
given a key or an item later is written as a function of that number as well. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-! ## From a type to a sort -/

/-- The datatype a custom type becomes. One text for one type. -/
def dtName (t : Ty) : String := "D" ++ t.key

/-- The datatype an `Id` becomes: made by this service in a step under a label, or from outside. -/
def idName : String := dtName (.atom .id)

/-- Where the search draws instances of this type from. -/
def poolOf (t : Ty) : String := t.key

/-- The sort of a value of this type. A list, a table and a bag have a sort with no constructor: no
value of one is a single expression, and no shape of one is `opaque`. -/
def srtOf : Ty → Srt
  | .atom .bool => .bool
  | .atom .int => .int
  | .atom .instant => .int
  | .atom .duration => .int
  | .atom .date => .int
  | .atom .str => .str
  | t => .dt (dtName t)

/-- The sorts of one constructor's fields. -/
def fieldSrts : Fields → List Srt
  | .nil => []
  | .cons _ t r => srtOf t :: fieldSrts r

/-- The constructors of the datatype a custom type becomes. -/
def ctorSrts : Ctors → List (List Srt)
  | .nil => []
  | .cons _ fs r => fieldSrts fs :: ctorSrts r

theorem simple_atom (a : Atom) : (Ty.atom a).simple = true := by simp [Ty.simple]

theorem simple_list (a : Ty) : ¬ ((Ty.list a).simple = true) := by simp [Ty.simple]

theorem simple_table (k v : Ty) : ¬ ((Ty.table k v).simple = true) := by simp [Ty.simple]

theorem simple_bag (a : Ty) : ¬ ((Ty.bag a).simple = true) := by simp [Ty.simple]

/-! ## The shape -/

mutual

/-- What is known about a value of a type. -/
inductive Shape : Ty → Type where
  /-- the value is this expression. Only a type a solver compares with its own equality can be one.
  -/
  | opaque {t} (h : t.simple = true) (e : Exp) : Shape t
  /-- the constructor is settled, and each of its fields has a shape -/
  | con {dname cs fs} (k : Nat) (h : cs.at? k = some fs) (args : FieldShapes fs) :
      Shape (.data dname cs)
  /-- a list whose length is settled -/
  | list {a} (items : Items a) : Shape (.list a)
  /-- a list of `len` items, with the item at each index `i` where `0 ≤ i < len`; at any other
      index it means nothing. The number is how many binders the answer sits under. -/
  | seq {a} (len : Exp) (at_ : Nat → Exp → Shape a) : Shape (.list a)
  /-- `has` says whether a key is there and `at_` what it holds, both written of the key and of how
      many binders the answer sits under -/
  | table {k v} (has : Nat → Exp → Exp) (at_ : Nat → Exp → Shape v) : Shape (.table k v)
  /-- the parts the bag is made of -/
  | bag {a} (parts : Parts a) : Shape (.bag a)
  /-- the first where the condition holds, the second where it does not -/
  | either {t} (c : Exp) (a b : Shape t) : Shape t

inductive FieldShapes : Fields → Type where
  | nil : FieldShapes .nil
  | cons {l t r} (x : Shape t) (xs : FieldShapes r) : FieldShapes (.cons l t r)

inductive Items : Ty → Type where
  | nil {a} : Items a
  | cons {a} (x : Shape a) (xs : Items a) : Items a

inductive Parts : Ty → Type where
  | nil {a} : Parts a
  | cons {a} (p : Part a) (ps : Parts a) : Parts a

/-- One part of a bag. -/
inductive Part : Ty → Type where
  /-- one item, there where the condition holds -/
  | one {a} (cond : Exp) (item : Shape a) : Part a
  /-- for each value of the sort the condition holds for, one item. Both are written of how many
      binders stand outside the answer and of the value itself, so the part can be read under any
      number of binders. -/
  | over {a} (srt : Srt) (pool : String) (cond : Nat → Exp → Exp) (item : Nat → Exp → Shape a) :
      Part a

end

/-! ## Walking the pieces -/

namespace Items

def len {a : Ty} : Items a → Nat
  | .nil => 0
  | .cons _ xs => xs.len + 1

def map {a b : Ty} (f : Shape a → Shape b) : Items a → Items b
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

/-- Each item as one part of a bag. -/
def parts {a : Ty} : Items a → Parts a
  | .nil => .nil
  | .cons x xs => .cons (.one (.bool true) x) (parts xs)

end Items

namespace Parts

def app {a : Ty} : Parts a → Parts a → Parts a
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (app xs ys)

/-- Every part only where this holds as well. -/
def under {a : Ty} (c : Exp) : Parts a → Parts a
  | .nil => .nil
  | .cons (.one d x) ps => .cons (.one (Exp.andS c d) x) (under c ps)
  | .cons (.over s pool d x) ps =>
      .cons (.over s pool (fun n y => Exp.andS c (d n y)) x) (under c ps)

end Parts

/-- The fields of one constructor, whichever proof says that they are. -/
def FieldShapes.cast {cs : Ctors} {k j : Nat} {fs gs : Fields} (e : k = j)
    (h : cs.at? k = some fs) (h' : cs.at? j = some gs) (args : FieldShapes gs) : FieldShapes fs :=
  Option.some.inj (h'.symm.trans (e ▸ h)) ▸ args

theorem FieldShapes.cast_self {cs : Ctors} {k : Nat} {fs : Fields} (h : cs.at? k = some fs)
    (args : FieldShapes fs) : FieldShapes.cast rfl h h args = args := rfl

/-! ## The expression of a value that is one expression -/

mutual

/-- The expression a shape is, where its type is one a solver compares with its own equality. Junk
at a list, a table and a bag, which no such type holds. -/
def Shape.toExp : {t : Ty} → Shape t → Exp
  | _, .opaque _ e => e
  | _, .con (dname := dn) (cs := cs) k _ args =>
      .app (.mk (dtName (.data dn cs)) k) (FieldShapes.toExps args)
  | _, .list _ => .int 0
  | _, .seq _ _ => .int 0
  | _, .table _ _ => .int 0
  | _, .bag _ => .int 0
  | _, .either c a b => Exp.iteS c a.toExp b.toExp

def FieldShapes.toExps : {fs : Fields} → FieldShapes fs → List Exp
  | _, .nil => []
  | _, .cons x xs => x.toExp :: xs.toExps

end

/-! ## The shape of a value that is not there

`table.new` answers for every key; where the key is not there the answer is this. No reading of a
question depends on it, since the key's `has` says false. -/

/-- A fixed expression of a sort, for a value that is not there. -/
def junkExp : Ty → Exp
  | .atom .bool => .bool false
  | .atom .str => .txt ""
  | .atom .id => .app (.mk idName 1) [.int 0]
  | _ => .int 0

mutual

def junkOf : (t : Ty) → Shape t
  | .atom a => .opaque (simple_atom a) (junkExp (.atom a))
  | .data dn cs => junkData dn cs
  | .list _ => .list .nil
  | .table _ v => .table (fun _ _ => .bool false) (fun _ _ => junkOf v)
  | .bag _ => .bag .nil

def junkData (dn : String) : (cs : Ctors) → Shape (.data dn cs)
  | .nil => .opaque (by simp [Ty.simple, Ctors.simple]) (.int 0)
  | .cons _ fs _ => .con 0 rfl (junkFields fs)

def junkFields : (fs : Fields) → FieldShapes fs
  | .nil => .nil
  | .cons _ t r => .cons (junkOf t) (junkFields r)

end

/-! ## Laying two shapes over each other -/

mutual

/-- The value is the first where `c` holds and the second where it does not. Where the two are built
the same way the answer is too, with the difference pushed inside; where they are not, the answer
says so. -/
def Shape.merge : {t : Ty} → Exp → Shape t → Shape t → Shape t
  | _, c, .opaque h e₁, .opaque _ e₂ => .opaque h (Exp.iteS c e₁ e₂)
  | _, c, .con k h as, .con j h' bs =>
      if e : k = j then .con k h (FieldShapes.merge c as (FieldShapes.cast e h h' bs))
      else .either c (.con k h as) (.con j h' bs)
  | _, c, .list xs, .list ys =>
      if xs.len == ys.len then .list (Items.merge c xs ys)
      else .either c (.list xs) (.list ys)
  | _, c, .seq m₁ a₁, .seq m₂ a₂ =>
      .seq (Exp.iteS c m₁ m₂) (fun n i => Shape.merge c (a₁ n i) (a₂ n i))
  | _, c, .table h₁ a₁, .table h₂ a₂ =>
      .table (fun n k => Exp.iteS c (h₁ n k) (h₂ n k)) (fun n k => Shape.merge c (a₁ n k) (a₂ n k))
  | _, c, .bag p₁, .bag p₂ => .bag ((Parts.under c p₁).app (Parts.under (Exp.negS c) p₂))
  | _, c, a, b => .either c a b

def FieldShapes.merge : {fs : Fields} → Exp → FieldShapes fs → FieldShapes fs → FieldShapes fs
  | _, _, .nil, .nil => .nil
  | _, c, .cons x xs, .cons y ys => .cons (Shape.merge c x y) (FieldShapes.merge c xs ys)

def Items.merge : {a : Ty} → Exp → Items a → Items a → Items a
  | _, _, .nil, _ => .nil
  | _, _, _, .nil => .nil
  | _, c, .cons x xs, .cons y ys => .cons (Shape.merge c x y) (Items.merge c xs ys)

end

/-! ## Over the items of a bag

Each reading of a bag is one expression for each part: a part of one item is a condition, and a part
over a source is a quantifier or an aggregate. `d` is how many binders stand outside the answer. -/

namespace Parts

/-- The sum of an amount over the items the bag holds. -/
def sumBy {a : Ty} (d : Nat) (amount : Nat → Shape a → Exp) : Parts a → Exp
  | .nil => .int 0
  | .cons (.one c x) ps => Exp.add (Exp.iteS c (amount d x) (.int 0)) (sumBy d amount ps)
  | .cons (.over s pool c x) ps =>
      Exp.add (.agg d s pool (c (d + 1) (.bnd d s)) (amount (d + 1) (x (d + 1) (.bnd d s))))
        (sumBy d amount ps)

/-- How many items a condition holds for. -/
def countBy {a : Ty} (d : Nat) (p : Nat → Shape a → Exp) (ps : Parts a) : Exp :=
  sumBy d (fun n x => Exp.iteS (p n x) (.int 1) (.int 0)) ps

/-- How many items the bag holds. -/
def size {a : Ty} (d : Nat) (ps : Parts a) : Exp := countBy d (fun _ _ => .bool true) ps

def anyBy {a : Ty} (d : Nat) (p : Nat → Shape a → Exp) : Parts a → Exp
  | .nil => .bool false
  | .cons (.one c x) ps => Exp.orS (Exp.andS c (p d x)) (anyBy d p ps)
  | .cons (.over s pool c x) ps =>
      Exp.orS (.ex d s pool (Exp.andS (c (d + 1) (.bnd d s)) (p (d + 1) (x (d + 1) (.bnd d s)))))
        (anyBy d p ps)

def allBy {a : Ty} (d : Nat) (p : Nat → Shape a → Exp) : Parts a → Exp
  | .nil => .bool true
  | .cons (.one c x) ps => Exp.andS (Exp.impS c (p d x)) (allBy d p ps)
  | .cons (.over s pool c x) ps =>
      Exp.andS (.all d s pool (Exp.impS (c (d + 1) (.bnd d s)) (p (d + 1) (x (d + 1) (.bnd d s)))))
        (allBy d p ps)

def filterBy {a : Ty} (d : Nat) (p : Nat → Shape a → Exp) : Parts a → Parts a
  | .nil => .nil
  | .cons (.one c x) ps => .cons (.one (Exp.andS c (p d x)) x) (filterBy d p ps)
  | .cons (.over s pool c x) ps =>
      .cons (.over s pool (fun n y => Exp.andS (c n y) (p n (x n y))) x) (filterBy d p ps)

def mapBy {a b : Ty} (d : Nat) (f : Nat → Shape a → Shape b) : Parts a → Parts b
  | .nil => .nil
  | .cons (.one c x) ps => .cons (.one c (f d x)) (mapBy d f ps)
  | .cons (.over s pool c x) ps =>
      .cons (.over s pool c (fun n y => f n (x n y))) (mapBy d f ps)

end Parts

/-- Each item of the third bag is in the first two as often. With equal sizes this says the two
bags are equal, since nothing of the second can then be outside the first. -/
def bagAgree {a : Ty} (d : Nat) (same : Nat → Shape a → Shape a → Exp) (p₁ p₂ : Parts a) :
    Parts a → Exp
  | .nil => .bool true
  | .cons (.one c x) ps =>
      Exp.andS
        (Exp.impS c (Exp.eq (p₁.countBy d (fun n z => same n z x))
          (p₂.countBy d (fun n z => same n z x))))
        (bagAgree d same p₁ p₂ ps)
  | .cons (.over s pool c x) ps =>
      Exp.andS
        (.all d s pool (Exp.impS (c (d + 1) (.bnd d s))
          (Exp.eq (p₁.countBy (d + 1) (fun n z => same n z (x (d + 1) (.bnd d s))))
            (p₂.countBy (d + 1) (fun n z => same n z (x (d + 1) (.bnd d s)))))))
        (bagAgree d same p₁ p₂ ps)

/-! ## Lists read by index -/

/-- `i` is an index of a list of `len` items. -/
def inRange (len i : Exp) : Exp := Exp.andS (Exp.le (.int 0) i) (Exp.lt i len)

/-- A condition holds for each item at its index, counted from `i`. -/
def Items.allAt {a : Ty} (p : Shape a → Exp → Exp) : Nat → Items a → Exp
  | _, .nil => .bool true
  | i, .cons x xs => Exp.andS (p x (.int i)) (allAt p (i + 1) xs)

/-! ## Equality -/

mutual

/-- **`==` as a formula.** At a type a solver compares with its own equality this is that equality.
Two lists are equal where they are as long and the items at each index agree; two tables where the
same keys are in both and the values at each agree; two bags where each item is in both as often and
there are as many. -/
def sameExp : {t : Ty} → Nat → Shape t → Shape t → Exp
  | _, d, .either c x y, z => Exp.iteS c (sameExp d x z) (sameExp d y z)
  | _, d, z, .either c x y => Exp.iteS c (sameExp d z x) (sameExp d z y)
  | _, d, .con k h as, .con j h' bs =>
      if e : k = j then sameFields d as (FieldShapes.cast e h h' bs) else .bool false
  | _, d, .list xs, .list ys => if xs.len == ys.len then sameItems d xs ys else .bool false
  | _, d, .list xs, .seq m at_ =>
      Exp.andS (Exp.eq (.int xs.len) m) (xs.allAt (fun x i => sameExp d x (at_ d i)) 0)
  | _, d, .seq m at_, .list xs =>
      Exp.andS (Exp.eq m (.int xs.len)) (xs.allAt (fun x i => sameExp d (at_ d i) x) 0)
  | _, d, .seq (a := a) m₁ a₁, .seq m₂ a₂ =>
      Exp.andS (Exp.eq m₁ m₂)
        (.all d .int (poolOf (.list a)) (Exp.impS (inRange m₁ (.bnd d .int))
          (sameExp (d + 1) (a₁ (d + 1) (.bnd d .int)) (a₂ (d + 1) (.bnd d .int)))))
  | _, d, .table (k := k) h₁ a₁, .table h₂ a₂ =>
      .all d (srtOf k) (poolOf k)
        (Exp.andS (Exp.eq (h₁ (d + 1) (.bnd d (srtOf k))) (h₂ (d + 1) (.bnd d (srtOf k))))
          (Exp.impS (h₁ (d + 1) (.bnd d (srtOf k)))
            (sameExp (d + 1) (a₁ (d + 1) (.bnd d (srtOf k))) (a₂ (d + 1) (.bnd d (srtOf k))))))
  | _, d, .bag p₁, .bag p₂ =>
      Exp.andS (Exp.eq (p₁.size d) (p₂.size d)) (bagAgree d sameExp p₁ p₂ p₁)
  | _, _, a, b => Exp.eq a.toExp b.toExp
  termination_by t _ a b => (sizeOf t, sizeOf a + sizeOf b)
  decreasing_by all_goals first | decreasing_tactic | (have := Ctors.sizeOf_at? h; simp; omega)

def sameFields : {fs : Fields} → Nat → FieldShapes fs → FieldShapes fs → Exp
  | _, _, .nil, .nil => .bool true
  | _, d, .cons x xs, .cons y ys => Exp.andS (sameExp d x y) (sameFields d xs ys)
  termination_by fs _ a b => (sizeOf fs, sizeOf a + sizeOf b)

def sameItems : {a : Ty} → Nat → Items a → Items a → Exp
  | _, _, .nil, .nil => .bool true
  | _, d, .cons x xs, .cons y ys => Exp.andS (sameExp d x y) (sameItems d xs ys)
  | _, _, _, _ => .bool false
  termination_by a _ x y => (sizeOf a, sizeOf x + sizeOf y)

end

end Tazuna.Ask
