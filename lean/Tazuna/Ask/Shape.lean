import Tazuna.Core
import Tazuna.Smt.Apart

/-! **What is known about a value when the state is not known.**

A question is asked about a state nobody has written down, so a value in it is not one expression: a
table is what it answers for each key, a bag is the parts it is made of, and a value of a custom type
is, for each constructor it may be, when it is that one and what the fields then are. Only an atom,
and a custom type built only from atoms, can be one expression.

The shape is what keeps a question small. Where a spec reads a `case` on something unsettled, each
arm is followed once and the answers are laid over each other, field by field; so however many
`case`s follow one another, a value never has more entries than its type has constructors.

A quantifier names its variable by how many binders stand outside it, so a piece of a shape that is
given a key or an item later is written as a function of that number as well. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

/-! ## From a type to a sort -/

/-- An `Id`: made by this service in a step under a label, or from outside. -/
def idAlts : Alts := .more (.cons .int (.cons .str .nil)) (.one (.cons .int .nil))

/-- Where the search draws instances of this type from. -/
def poolOf (t : Ty) : String := t.key

mutual

/-- The sort of a value of this type. For a list, a table and a bag, and for a custom type that holds
one, it says nothing: no shape of one is `opaque`. -/
def srtOf : Ty → Srt
  | .atom .bool => .bool
  | .atom .int => .int
  | .atom .instant => .int
  | .atom .duration => .int
  | .atom .date => .int
  | .atom .fresh => .int
  | .atom .str => .str
  | .atom .id => .dt idAlts
  | .data _ cs => .dt (altsOf cs)
  | .list _ | .table _ _ | .bag _ => .int

/-- The sorts of one constructor's fields. -/
def fieldSrts : Fields → Srts
  | .nil => .nil
  | .cons _ t r => .cons (srtOf t) (fieldSrts r)

/-- The constructors of a custom type. A type without one has no value; its sort has one that stands
for nothing, since every sort has a value. -/
def altsOf : Ctors → Alts
  | .nil => .one .nil
  | .cons _ fs .nil => .one (fieldSrts fs)
  | .cons _ fs r => .more (fieldSrts fs) (altsOf r)

end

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
  /-- for each constructor, when the value is that one and what its fields then are -/
  | data {dname cs} (entries : Entries cs) : Shape (.data dname cs)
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
  /-- a list that is the first where the condition holds and the second where it does not, for two
      whose lengths are not settled alike -/
  | either {a} (c : Exp) (x y : Shape (.list a)) : Shape (.list a)

/-- One entry for each constructor. In every reading exactly one condition holds. The fields of an
entry mean nothing where its condition does not. -/
inductive Entries : Ctors → Type where
  | nil : Entries .nil
  /-- the value is never this constructor -/
  | absent {name fs rest} (es : Entries rest) : Entries (.cons name fs rest)
  | present {name fs rest} (cond : Exp) (args : FieldShapes fs) (es : Entries rest) :
      Entries (.cons name fs rest)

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

namespace Entries

def none : (cs : Ctors) → Entries cs
  | .nil => .nil
  | .cons _ _ r => .absent (none r)

/-- The value is constructor `k`. -/
def only : (cs : Ctors) → (k : Nat) → {fs : Fields} → cs.at? k = some fs → FieldShapes fs →
    Entries cs
  | .cons _ _ r, 0, _, rfl, args => .present (.bool true) args (none r)
  | .cons _ _ r, k + 1, _, h, args => .absent (only r k h args)

/-- An entry, left out where its condition is settled to be false. -/
def entry {name : String} {fs : Fields} {r : Ctors} (c : Exp) (args : FieldShapes fs)
    (es : Entries r) : Entries (.cons name fs r) :=
  if Exp.isLit false c then .absent es else .present c args es

end Entries

/-- A value whose constructor is settled. -/
def Shape.con {dn : String} {cs : Ctors} {fs : Fields} (k : Nat) (h : cs.at? k = some fs)
    (args : FieldShapes fs) : Shape (.data dn cs) := .data (.only cs k h args)

/-- The answer that goes with the one condition that holds. The last needs no test. -/
def choose {β : Type} (join : Exp → β → β → β) (junk : β) : List (Exp × β) → β
  | [] => junk
  | [e] => e.2
  | e :: es => join e.1 e.2 (choose join junk es)

/-! A table is a table and a bag is a bag; a list may be an `either` as well. -/

def onTable {k v : Ty} {β : Type} (f : (Nat → Exp → Exp) → (Nat → Exp → Shape v) → β) :
    Shape (.table k v) → β
  | .table h a => f h a
  | .opaque h _ => absurd h (simple_table k v)

def onBag {a : Ty} {β : Type} (f : Parts a → β) : Shape (.bag a) → β
  | .bag ps => f ps
  | .opaque h _ => absurd h (simple_bag a)

def onList {a : Ty} {β : Type} (join : Exp → β → β → β) (settled : Items a → β)
    (byIndex : Exp → (Nat → Exp → Shape a) → β) : Shape (.list a) → β
  | .list xs => settled xs
  | .seq len at_ => byIndex len at_
  | .either c x y => join c (onList join settled byIndex x) (onList join settled byIndex y)
  | .opaque h _ => absurd h (simple_list a)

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

/-! ## The expression of a value that is one expression -/

mutual

/-- The expression a shape is, where its type is one a solver compares with its own equality. Junk
at a list, a table and a bag, which no such type holds. -/
def Shape.toExp : {t : Ty} → Shape t → Exp
  | _, .opaque _ e => e
  | _, .data (cs := cs) es =>
      choose Exp.iteV (.int 0) (Entries.toExps (altsOf cs) 0 es)
  | _, .list _ => .int 0
  | _, .seq _ _ => .int 0
  | _, .table _ _ => .int 0
  | _, .bag _ => .int 0
  | _, .either _ _ _ => .int 0

/-- Each constructor the value may be, applied to its fields. `k` is the place of the first. -/
def Entries.toExps (d : Alts) (k : Nat) : {cs : Ctors} → Entries cs → List (Exp × Exp)
  | _, .nil => []
  | _, .absent es => es.toExps d (k + 1)
  | _, .present c args es => (c, .app (.mk d k) args.toExps) :: es.toExps d (k + 1)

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
  | .atom .str => .txt default
  | .atom .id => .app (.mk idAlts 1) [.int 0]
  | _ => .int 0

mutual

def junkOf : (t : Ty) → Shape t
  | .atom a => .opaque (simple_atom a) (junkExp (.atom a))
  | .data _ cs => .data (junkEntries cs)
  | .list _ => .list .nil
  | .table _ v => .table (fun _ _ => .bool false) (fun _ _ => junkOf v)
  | .bag _ => .bag .nil

def junkEntries : (cs : Ctors) → Entries cs
  | .nil => .nil
  | .cons _ fs r => .present (.bool true) (junkFields fs) (.none r)

def junkFields : (fs : Fields) → FieldShapes fs
  | .nil => .nil
  | .cons _ t r => .cons (junkOf t) (junkFields r)

end

/-! ## An expression, taken apart -/

theorem dataSimple {dn : String} {cs : Ctors} (h : (Ty.data dn cs).simple = true) :
    cs.simple = true := by simpa [Ty.simple] using h

theorem headSimple {n : String} {fs : Fields} {r : Ctors} (h : (Ctors.cons n fs r).simple = true) :
    fs.simple = true := (by simpa [Ctors.simple, Bool.and_eq_true] using h : _ ∧ _).1

theorem tailSimple {n : String} {fs : Fields} {r : Ctors} (h : (Ctors.cons n fs r).simple = true) :
    r.simple = true := (by simpa [Ctors.simple, Bool.and_eq_true] using h : _ ∧ _).2

theorem fieldSimple {l : Option String} {t : Ty} {r : Fields}
    (h : (Fields.cons l t r).simple = true) : t.simple = true :=
  (by simpa [Fields.simple, Bool.and_eq_true] using h : _ ∧ _).1

theorem restSimple {l : Option String} {t : Ty} {r : Fields}
    (h : (Fields.cons l t r).simple = true) : r.simple = true :=
  (by simpa [Fields.simple, Bool.and_eq_true] using h : _ ∧ _).2

/-- The fields of constructor `k` of a datatype, read off an expression, from field `j` on. -/
def fieldsOfExp (d : Alts) (e : Exp) (k : Nat) :
    (fs : Fields) → fs.simple = true → (j : Nat) → FieldShapes fs
  | .nil, _, _ => .nil
  | .cons _ _ r, h, j =>
      .cons (.opaque (fieldSimple h) (.app (.fld d k j) [e]))
        (fieldsOfExp d e k r (restSimple h) (j + 1))

/-- One entry for each of these constructors, `k` the place of the first in the type. -/
def entriesFrom (d : Alts) (e : Exp) (test : Nat → Exp) :
    (cs : Ctors) → cs.simple = true → (k : Nat) → Entries cs
  | .nil, _, _ => .nil
  | .cons _ fs r, h, k =>
      .present (test k) (fieldsOfExp d e k fs (headSimple h) 0)
        (entriesFrom d e test r (tailSimple h) (k + 1))

/-- What a value of a custom type is, constructor by constructor. -/
def entriesOf {dn : String} {cs : Ctors} : Shape (.data dn cs) → Entries cs
  | .data es => es
  | .opaque h e =>
      let d := altsOf cs
      entriesFrom d e (fun k => if cs.count == 1 then .bool true else .app (.tst d k) [e])
        cs (dataSimple h) 0

/-! ## Laying two shapes over each other -/

/-- `ite` between two values of an atom: a `Bool` is a condition as well. -/
def iteAt : Atom → Exp → Exp → Exp → Exp
  | .bool => Exp.iteS
  | .int | .str | .id | .instant | .duration | .date | .fresh => Exp.iteV

/-- Item by item, for two lists of one length. -/
def Items.zip {a : Ty} (f : Shape a → Shape a → Shape a) : Items a → Items a → Items a
  | .cons x xs, .cons y ys => .cons (f x y) (zip f xs ys)
  | _, _ => .nil

/-- Two lists are laid over each other item by item where their lengths are settled alike or neither
is settled, and stand side by side elsewhere. -/
def mergeLists {a : Ty} (c : Exp) (f : Shape a → Shape a → Shape a) :
    Shape (.list a) → Shape (.list a) → Shape (.list a)
  | .list xs, .list ys =>
      if xs.len == ys.len then .list (Items.zip f xs ys) else .either c (.list xs) (.list ys)
  | .seq m₁ a₁, .seq m₂ a₂ => .seq (Exp.iteV c m₁ m₂) (fun n i => f (a₁ n i) (a₂ n i))
  | x, y => .either c x y

mutual

/-- The value is the first where `c` holds and the second where it does not. The difference is
pushed inside: two values of a custom type share the entry of each constructor, and an expression is
taken apart where the other is not one as well. -/
def Shape.merge (c : Exp) : {t : Ty} → Shape t → Shape t → Shape t
  | .atom a, x, y => .opaque (simple_atom a) (iteAt a c x.toExp y.toExp)
  | .data _ _, .opaque h e₁, .opaque _ e₂ => .opaque h (Exp.iteV c e₁ e₂)
  | .data _ _, x, y => .data (Entries.merge c (entriesOf x) (entriesOf y))
  | .list _, x, y => mergeLists c (Shape.merge c) x y
  | .table _ _, x, y =>
      onTable (fun h₁ a₁ => onTable (fun h₂ a₂ =>
        .table (fun n k => Exp.iteS c (h₁ n k) (h₂ n k))
          (fun n k => Shape.merge c (a₁ n k) (a₂ n k))) y) x
  | .bag _, x, y =>
      onBag (fun p₁ => onBag (fun p₂ =>
        .bag ((Parts.under c p₁).app (Parts.under (Exp.negS c) p₂))) y) x

def Entries.merge (c : Exp) : {cs : Ctors} → Entries cs → Entries cs → Entries cs
  | .nil, _, _ => .nil
  | .cons _ _ _, .absent es, .absent gs => .absent (Entries.merge c es gs)
  | .cons _ _ _, .present a x es, .absent gs => .entry (Exp.andS c a) x (Entries.merge c es gs)
  | .cons _ _ _, .absent es, .present b y gs =>
      .entry (Exp.andS (Exp.negS c) b) y (Entries.merge c es gs)
  | .cons _ _ _, .present a x es, .present b y gs =>
      .entry (Exp.iteS c a b) (FieldShapes.merge c x y) (Entries.merge c es gs)

def FieldShapes.merge (c : Exp) : {fs : Fields} → FieldShapes fs → FieldShapes fs → FieldShapes fs
  | .nil, _, _ => .nil
  | .cons _ _ _, .cons x xs, .cons y ys => .cons (Shape.merge c x y) (FieldShapes.merge c xs ys)

end

/-! ## Over the items of a bag

Each reading of a bag is one expression for each part: a part of one item is a condition, and a part
over a source is a quantifier or an aggregate. `d` is how many binders stand outside the answer. -/

namespace Parts

/-- The sum of an amount over the items the bag holds. -/
def sumBy {a : Ty} (d : Nat) (amount : Nat → Shape a → Exp) : Parts a → Exp
  | .nil => .int 0
  | .cons (.one c x) ps => Exp.add (Exp.iteV c (amount d x) (.int 0)) (sumBy d amount ps)
  | .cons (.over s pool c x) ps =>
      Exp.add (.aggS d s pool (c (d + 1) (.bnd d s)) (amount (d + 1) (x (d + 1) (.bnd d s))))
        (sumBy d amount ps)

/-- How many items a condition holds for. -/
def countBy {a : Ty} (d : Nat) (p : Nat → Shape a → Exp) (ps : Parts a) : Exp :=
  sumBy d (fun n x => Exp.iteV (p n x) (.int 1) (.int 0)) ps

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
        (Exp.impS c (Exp.eq (p₁.countBy d (fun n z => same n x z))
          (p₂.countBy d (fun n z => same n x z))))
        (bagAgree d same p₁ p₂ ps)
  | .cons (.over s pool c x) ps =>
      Exp.andS
        (.all d s pool (Exp.impS (c (d + 1) (.bnd d s))
          (Exp.eq (p₁.countBy (d + 1) (fun n z => same n (x (d + 1) (.bnd d s)) z))
            (p₂.countBy (d + 1) (fun n z => same n (x (d + 1) (.bnd d s)) z)))))
        (bagAgree d same p₁ p₂ ps)

/-! ## Lists read by index -/

/-- `i` is an index of a list of `len` items. -/
def inRange (len i : Exp) : Exp := Exp.andS (Exp.le (.int 0) i) (Exp.lt i len)

/-- A condition holds for each item at its index, counted from `i`. -/
def Items.allAt {a : Ty} (p : Shape a → Exp → Exp) : Nat → Items a → Exp
  | _, .nil => .bool true
  | i, .cons x xs => Exp.andS (p x (.int i)) (allAt p (i + 1) xs)

/-! ## Equality -/

def sameItems {a : Ty} (same : Shape a → Shape a → Exp) : Items a → Items a → Exp
  | .nil, .nil => .bool true
  | .cons x xs, .cons y ys => Exp.andS (same x y) (sameItems same xs ys)
  | _, _ => .bool false

/-- Two lists are equal where they are as long and the items at each index agree. -/
def sameLists {a : Ty} (same : Nat → Shape a → Shape a → Exp) (d : Nat) (x y : Shape (.list a)) :
    Exp :=
  onList Exp.iteS
    (fun xs => onList Exp.iteS
      (fun ys => if xs.len == ys.len then sameItems (same d) xs ys else .bool false)
      (fun m at_ =>
        Exp.andS (Exp.eq (.int xs.len) m) (xs.allAt (fun x i => same d x (at_ d i)) 0)) y)
    (fun m₁ a₁ => onList Exp.iteS
      (fun ys => Exp.andS (Exp.eq m₁ (.int ys.len)) (ys.allAt (fun y i => same d (a₁ d i) y) 0))
      (fun m₂ a₂ =>
        let i := .bnd d .int
        Exp.andS (Exp.eq m₁ m₂) (.all d .int (poolOf (.list a))
          (Exp.impS (inRange m₁ i) (same (d + 1) (a₁ (d + 1) i) (a₂ (d + 1) i))))) y) x

/-- Entry by entry, or as one expression where one of the two is one. -/
def sameData {dn : String} {cs : Ctors} (f : Entries cs → Entries cs → Exp) :
    Shape (.data dn cs) → Shape (.data dn cs) → Exp
  | .data es, .data gs => f es gs
  | x, y => Exp.eq x.toExp y.toExp

mutual

/-- **`==` as a formula.** Where one side is one expression this is the solver's own equality. Two
values of a custom type are equal where both are the same constructor and its fields agree; two
tables where the same keys are in both and the values at each agree; two bags where each item is in
both as often and there are as many. -/
def sameExp : {t : Ty} → Nat → Shape t → Shape t → Exp
  | .atom _, _, x, y => Exp.eq x.toExp y.toExp
  | .data _ _, d, x, y => sameData (sameEntries d) x y
  | .list _, d, x, y => sameLists (fun n => sameExp n) d x y
  | .table k _, d, x, y =>
      onTable (fun h₁ a₁ => onTable (fun h₂ a₂ =>
        let key := .bnd d (srtOf k)
        .all d (srtOf k) (poolOf k) (Exp.andS (Exp.eq (h₁ (d + 1) key) (h₂ (d + 1) key))
          (Exp.impS (h₁ (d + 1) key) (sameExp (d + 1) (a₁ (d + 1) key) (a₂ (d + 1) key))))) y) x
  | .bag _, d, x, y =>
      onBag (fun p₁ => onBag (fun p₂ =>
        Exp.andS (Exp.eq (p₁.size d) (p₂.size d)) (bagAgree d (fun n => sameExp n) p₁ p₂ p₁)) y) x

def sameEntries : {cs : Ctors} → Nat → Entries cs → Entries cs → Exp
  | .cons _ _ _, d, .present a x es, .present b y gs =>
      Exp.orS (Exp.andS a (Exp.andS b (sameFields d x y))) (sameEntries d es gs)
  | .cons _ _ _, d, .absent es, .absent gs | .cons _ _ _, d, .absent es, .present _ _ gs
  | .cons _ _ _, d, .present _ _ es, .absent gs => sameEntries d es gs
  | .nil, _, _, _ => .bool false

def sameFields : {fs : Fields} → Nat → FieldShapes fs → FieldShapes fs → Exp
  | .nil, _, _, _ => .bool true
  | .cons _ _ _, d, .cons x xs, .cons y ys => Exp.andS (sameExp d x y) (sameFields d xs ys)

end

end Tazuna.Ask
