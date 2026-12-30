import Next.Ask.Shape

/-! **The language, read as a question.** The same `eval` that runs a spec over values reads it over
shapes; this file gives the one entry each form and each built-in needs for that.

A term is read at a place, the number of binders outside, and a quantifier a built-in writes names
its variable by it. A shape made at one place holds at every deeper one, since nothing written later
binds a variable it reads. -/

namespace Tazuna.Ask

open Tazuna.Core Tazuna.Smt

@[inline] def atomS {a : Atom} (e : Exp) : Shape (.atom a) := .opaque (simple_atom a) e

/-- `Ok(x)` and `Error(e)` of `Result`. -/
@[inline] def okS {ok err : Ty} (x : Shape ok) : Shape (.res ok err) := .con 0 rfl (.cons x .nil)
@[inline] def errS {ok err : Ty} (e : Shape err) : Shape (.res ok err) :=
  .con 1 rfl (.cons e .nil)
/-- `Nil`, and `Empty` and `Tie` of `PickError`. -/
@[inline] def nilS : Shape .nil := .con 0 rfl .nil
@[inline] def emptyS : Shape .pickError := .con 0 rfl .nil
@[inline] def tieS : Shape .pickError := .con 1 rfl .nil

/-! ## Reading a shape whose head may not be settled

A container is a container or an `either` of two; nothing else has its type. -/

def onList {a t : Ty} (settled : Items a → Shape t)
    (byIndex : Exp → (Nat → Exp → Shape a) → Shape t) : Shape (.list a) → Shape t
  | .list xs => settled xs
  | .seq len at_ => byIndex len at_
  | .either c x y => Shape.merge c (onList settled byIndex x) (onList settled byIndex y)
  | .opaque h _ => absurd h (simple_list a)

def onTable {k v t : Ty} (f : (Nat → Exp → Exp) → (Nat → Exp → Shape v) → Shape t) :
    Shape (.table k v) → Shape t
  | .table h a => f h a
  | .either c x y => Shape.merge c (onTable f x) (onTable f y)
  | .opaque h _ => absurd h (simple_table k v)

def onBag {a t : Ty} (f : Parts a → Shape t) : Shape (.bag a) → Shape t
  | .bag ps => f ps
  | .either c x y => Shape.merge c (onBag f x) (onBag f y)
  | .opaque h _ => absurd h (simple_bag a)

/-! ## The forms -/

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

/-- The fields of a constructor, as its arm wants them. -/
def envOfFields : {fs : Fields} → FieldShapes fs → Env Shape fs.tys
  | .nil, _ => PUnit.unit
  | .cons _ _ _, .cons x xs => (x, envOfFields xs)

/-- The fields of a constructor, from the terms written for them. -/
def fieldsOfEnv : (fs : Fields) → Env Shape fs.tys → FieldShapes fs
  | .nil, _ => .nil
  | .cons _ _ r, e => .cons e.1 (fieldsOfEnv r e.2)

/-- The fields of constructor `k` of datatype `d`, read off an expression. -/
def envOfProj (d : String) (e : Exp) (k : Nat) :
    (fs : Fields) → fs.simple = true → Nat → Env Shape fs.tys
  | .nil, _, _ => PUnit.unit
  | .cons _ _ r, h, j =>
      (.opaque (fieldSimple h) (.app (.fld d k j) [e]), envOfProj d e k r (restSimple h) (j + 1))

/-- **Where the constructor is not settled, every arm is followed once** and the answers are laid
over each other, field by field. `k` is the place of the first of these constructors in the type. -/
def laidOver {t : Ty} (d : String) (e : Exp) :
    (cs : Ctors) → cs.simple = true → (k : Nat) → Arms Shape cs t → Shape t
  | .nil, _, _, _ => junkOf t
  | .cons _ fs .nil, h, k, arms => arms 0 rfl (envOfProj d e k fs (headSimple h) 0)
  | .cons _ fs (.cons n₂ fs₂ r₂), h, k, arms =>
      Shape.merge (.app (.tst d k) [e]) (arms 0 rfl (envOfProj d e k fs (headSimple h) 0))
        (laidOver d e (.cons n₂ fs₂ r₂) (tailSimple h) (k + 1) (fun j _ h xs => arms (j + 1) h xs))

/-- **`case` over a shape.** -/
def shapeCase {t : Ty} {dn : String} {cs : Ctors} :
    Shape (.data dn cs) → Arms Shape cs t → Shape t
  | .opaque h e, arms => laidOver (dtName (.data dn cs)) e cs (dataSimple h) 0 arms
  | .con k h args, arms => arms k h (envOfFields args)
  | .either c a b, arms => Shape.merge c (shapeCase a arms) (shapeCase b arms)

/-- A tuple of two, read apart. -/
def withPair {k v t : Ty} (f : Shape k → Shape v → Shape t) (p : Shape (.pair k v)) : Shape t :=
  shapeCase p arm
where
  arm : Arms Shape (.cons "#2" (.cons none k (.cons none v .nil)) .nil) t
    | 0, _, rfl, xs => f xs.1 xs.2.1

/-! ## Lists

What a list says about its items is what the bag of them says, so `any`, `all`, `sum` and `contains`
read a list as the parts of `bag.from_list`: one part for each item where the length is settled, and
one part over the indexes where it is not. -/

/-- The items at the indexes of a list, as one part of a bag. -/
def indexed {a : Ty} (len : Exp) (at_ : Nat → Exp → Shape a) : Part a :=
  .over .int (poolOf (.list a)) (fun _ i => inRange len i) at_

def onParts {a t : Ty} (f : Parts a → Shape t) : Shape (.list a) → Shape t :=
  onList (fun xs => f xs.parts) (fun len at_ => f (.cons (indexed len at_) .nil))

/-- `[x, ..rest]`. -/
def consS {a : Ty} (x : Shape a) : Shape (.list a) → Shape (.list a) :=
  onList (fun xs => .list (.cons x xs)) fun len at_ =>
    .seq (Exp.add (.int 1) len)
      (fun n i => Shape.merge (Exp.eq i (.int 0)) x (at_ n (.app .sub [i, .int 1])))

def lengthS {a : Ty} : Shape (.list a) → Shape .int :=
  onList (fun xs => atomS (.int xs.len)) (fun len _ => atomS len)

def mapS {a b : Ty} (d : Nat) (f : Nat → Shape a → Shape b) : Shape (.list a) → Shape (.list b) :=
  onList (fun xs => .list (xs.map (f d))) (fun len at_ => .seq len (fun n i => f n (at_ n i)))

/-! ## Tables -/

def emptyTable {k v : Ty} : Shape (.table k v) :=
  .table (fun _ _ => .bool false) (fun _ _ => junkOf v)

/-- A key put into a table: the key is there, and holds this. -/
def insertS {k v : Ty} (key : Exp) (val : Shape v) : Shape (.table k v) → Shape (.table k v) :=
  onTable fun h a =>
    .table (fun n x => Exp.orS (Exp.eq x key) (h n x))
      (fun n x => Shape.merge (Exp.eq x key) val (a n x))

/-- `table.from_list` of pairs written out: one insert after the other. -/
def insertAll {k v : Ty} : Items (.pair k v) → Shape (.table k v) → Shape (.table k v)
  | .nil, acc => acc
  | .cons p ps, acc => insertAll ps (withPair (fun key val => insertS key.toExp val acc) p)

/-- `table.from_list` of pairs read by index. A key is there where some index holds it, and its
value is the one at the last such index, which is the one whose negation is the least. -/
def lastPairs {k v : Ty} (len : Exp) (at_ : Nat → Exp → Shape (.pair k v)) : Shape (.table k v) :=
  let pool := poolOf (.list (.pair k v))
  let holds := fun (n : Nat) (x : Exp) =>
    Exp.andS (inRange len (.bnd n .int))
      (Exp.eq x (withPair (fun key _ => key) (at_ (n + 1) (.bnd n .int))).toExp)
  let neg := fun (i : Exp) => Exp.app .sub [.int 0, i]
  .table (fun n x => .ex n .int pool (holds n x))
    (fun n x => withPair (fun _ val => val)
      (at_ n (neg (.least n .int pool (holds n x) (neg (.bnd n .int))))))

def fromListS {k v : Ty} : Shape (.list (.pair k v)) → Shape (.table k v) :=
  onList (fun ps => insertAll ps emptyTable) lastPairs

/-! ## Picking one item of a bag -/

/-- The least key one part holds, and whether the part holds any item at all. -/
def partLeast {a : Ty} (d : Nat) (key : Nat → Shape a → Exp) : Part a → Exp × Exp
  | .one c x => (key d x, c)
  | .over s pool c x =>
      (.least d s pool (c (d + 1) (.bnd d s)) (key (d + 1) (x (d + 1) (.bnd d s))),
        .ex d s pool (c (d + 1) (.bnd d s)))

def partsLeast {a : Ty} (d : Nat) (key : Nat → Shape a → Exp) : Parts a → Exp × Exp
  | .nil => (.int 0, .bool false)
  | .cons p ps =>
      let l₁ := partLeast d key p
      let l₂ := partsLeast d key ps
      (Exp.iteS (Exp.andS l₁.2 (Exp.impS l₂.2 (Exp.le l₁.1 l₂.1))) l₁.1 l₂.1,
        Exp.orS l₁.2 l₂.2)

/-- The item whose key is the least, where exactly one is. -/
def pickItem {a : Ty} (d : Nat) (key : Nat → Shape a → Exp) (m : Exp) : Parts a → Shape a
  | .nil => junkOf a
  | .cons (.one c x) ps =>
      Shape.merge (Exp.andS c (Exp.eq (key d x) m)) x (pickItem d key m ps)
  | .cons (.over s pool c x) ps =>
      let hit : Exp :=
        Exp.andS (c (d + 1) (.bnd d s)) (Exp.eq (key (d + 1) (x (d + 1) (.bnd d s))) m)
      Shape.merge (.ex d s pool hit) (x d (.theOne d s pool hit)) (pickItem d key m ps)

/-- `min_by` and `max_by`: the one item that holds the winning key, `Empty` where the bag holds
none and `Tie` where more than one holds it. -/
def pickS {a : Ty} (d : Nat) (key : Nat → Shape a → Exp) (ps : Parts a) :
    Shape (.res a .pickError) :=
  let m := (partsLeast d key ps).1
  let hits := ps.countBy d (fun n x => Exp.eq (key n x) m)
  .either (Exp.eq hits (.int 1)) (okS (pickItem d key m ps))
    (.either (Exp.eq (ps.size d) (.int 0)) (errS emptyS) (errS tieS))

/-! ## The built-ins -/

/-- **One entry for each built-in, over shapes.** -/
def biS : {ins : List Ty} → {fns : List Arg} → {out : Ty} →
    Bi ins fns out → Nat → Env Shape ins → Funs Nat Shape fns → Shape out
  | _, _, _, .add, _, a, _ => atomS (.app .add [a.1.toExp, a.2.1.toExp])
  | _, _, _, .sub, _, a, _ => atomS (.app .sub [a.1.toExp, a.2.1.toExp])
  | _, _, _, .mul, _, a, _ => atomS (.app .mul [a.1.toExp, a.2.1.toExp])
  | _, _, _, .div, _, a, _ => atomS (.app .tdiv [a.1.toExp, a.2.1.toExp])
  | _, _, _, .mod, _, a, _ => atomS (.app .tmod [a.1.toExp, a.2.1.toExp])
  | _, _, _, .lt, _, a, _ => atomS (.app .lt [a.1.toExp, a.2.1.toExp])
  | _, _, _, .le, _, a, _ => atomS (.app .le [a.1.toExp, a.2.1.toExp])
  | _, _, _, .not, _, a, _ => atomS (Exp.negS a.1.toExp)
  | _, _, _, .eq _, d, a, _ => atomS (sameExp d a.1 a.2.1)
  | _, _, _, .strLength, _, a, _ => atomS (.app .strLen [a.1.toExp])
  | _, _, _, .strAppend, _, a, _ => atomS (.app .strApp [a.1.toExp, a.2.1.toExp])
  | _, _, _, .newId l, _, a, _ => atomS (.app (.mk idName 0) [a.1.toExp, .txt l])
  | _, _, _, .instantAdd, _, a, _ => atomS (.app .add [a.1.toExp, a.2.1.toExp])
  | _, _, _, .instantDiff, _, a, _ => atomS (.app .sub [a.2.1.toExp, a.1.toExp])
  | _, _, _, .instantIsBefore, _, a, _ => atomS (.app .lt [a.1.toExp, a.2.1.toExp])
  | _, _, _, .instantIsAfter, _, a, _ => atomS (.app .lt [a.2.1.toExp, a.1.toExp])
  | _, _, _, .durationMilliseconds, _, a, _ => atomS a.1.toExp
  | _, _, _, .durationSeconds, _, a, _ => atomS (.app .mul [a.1.toExp, .int 1000])
  | _, _, _, .durationMinutes, _, a, _ => atomS (.app .mul [a.1.toExp, .int 60000])
  | _, _, _, .durationHours, _, a, _ => atomS (.app .mul [a.1.toExp, .int 3600000])
  | _, _, _, .durationDays, _, a, _ => atomS (.app .mul [a.1.toExp, .int 86400000])
  | _, _, _, .durationAdd, _, a, _ => atomS (.app .add [a.1.toExp, a.2.1.toExp])
  | _, _, _, .dateFromEpochDay, _, a, _ => atomS a.1.toExp
  | _, _, _, .dateAddDays, _, a, _ => atomS (.app .add [a.1.toExp, a.2.1.toExp])
  | _, _, _, .dateDaysBetween, _, a, _ => atomS (.app .sub [a.2.1.toExp, a.1.toExp])
  | _, _, _, .listNil _, _, _, _ => .list .nil
  | _, _, _, .listCons _, _, a, _ => consS a.1 a.2.1
  | _, _, _, .listLength _, _, a, _ => lengthS a.1
  | _, _, _, .listContains _, d, a, _ =>
      onParts (fun ps => atomS (ps.anyBy d (fun n z => sameExp n a.2.1 z))) a.1
  | _, _, _, .listAny _, d, a, f =>
      onParts (fun ps => atomS (ps.anyBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .listAll _, d, a, f =>
      onParts (fun ps => atomS (ps.allBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .listMap _ _, d, a, f => mapS d (fun n z => f.1 n (z, PUnit.unit)) a.1
  | _, _, _, .listSum _, d, a, f =>
      onParts (fun ps => atomS (ps.sumBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .tableNew _ _ _, _, _, _ => emptyTable
  | _, _, _, .tableFromList _ _ _, _, a, _ => fromListS a.1
  | _, _, _, .tableInsert _ _ _, _, a, _ => insertS a.2.1.toExp a.2.2.1 a.1
  | _, _, _, .tableDelete _ _ _, _, a, _ =>
      let key := a.2.1.toExp
      onTable (fun h at_ =>
        .table (fun n x => Exp.andS (Exp.negS (Exp.eq x key)) (h n x)) at_) a.1
  | _, _, _, .tableGet _ _ _, d, a, _ =>
      let key := a.2.1.toExp
      onTable (fun h at_ => .either (h d key) (okS (at_ d key)) (errS nilS)) a.1
  | _, _, _, .tableMerge _ _ _, _, a, _ =>
      onTable (fun h₁ a₁ => onTable (fun h₂ a₂ =>
        .table (fun n x => Exp.orS (h₁ n x) (h₂ n x))
          (fun n x => Shape.merge (h₂ n x) (a₂ n x) (a₁ n x))) a.2.1) a.1
  | _, _, _, .tableSize k _ _, d, a, _ =>
      onTable (fun h _ => atomS
        (.agg d (srtOf k) (poolOf k) (h (d + 1) (.bnd d (srtOf k))) (.int 1))) a.1
  | _, _, _, .tableKeys k _ hk, _, a, _ =>
      onTable (fun h _ => .bag (.cons (.over (srtOf k) (poolOf k) h
        (fun _ y => .opaque hk y)) .nil)) a.1
  | _, _, _, .tableValues k _ _, _, a, _ =>
      onTable (fun h at_ => .bag (.cons (.over (srtOf k) (poolOf k) h at_) .nil)) a.1
  | _, _, _, .tableFilter k _ hk, _, a, f =>
      onTable (fun h at_ => .table
        (fun n x => Exp.andS (h n x)
          (f.1 n (.opaque hk x, at_ n x, PUnit.unit)).toExp) at_) a.1
  | _, _, _, .tableMapValues k _ _ hk, _, a, f =>
      onTable (fun h at_ =>
        .table h (fun n x => f.1 n (.opaque hk x, at_ n x, PUnit.unit))) a.1
  | _, _, _, .tableCount k _ hk, d, a, f =>
      onTable (fun h at_ =>
        let x := .bnd d (srtOf k)
        atomS (.agg d (srtOf k) (poolOf k) (Exp.andS (h (d + 1) x)
          (f.1 (d + 1) (.opaque hk x, at_ (d + 1) x, PUnit.unit)).toExp) (.int 1))) a.1
  | _, _, _, .tableAny k _ hk, d, a, f =>
      onTable (fun h at_ =>
        let x := .bnd d (srtOf k)
        atomS (.ex d (srtOf k) (poolOf k) (Exp.andS (h (d + 1) x)
          (f.1 (d + 1) (.opaque hk x, at_ (d + 1) x, PUnit.unit)).toExp))) a.1
  | _, _, _, .tableAll k _ hk, d, a, f =>
      onTable (fun h at_ =>
        let x := .bnd d (srtOf k)
        atomS (.all d (srtOf k) (poolOf k) (Exp.impS (h (d + 1) x)
          (f.1 (d + 1) (.opaque hk x, at_ (d + 1) x, PUnit.unit)).toExp))) a.1
  | _, _, _, .bagFromList _, _, a, _ => onParts .bag a.1
  | _, _, _, .bagInsert _, _, a, _ =>
      onBag (fun ps => .bag (Parts.cons (.one (.bool true) a.2.1) ps)) a.1
  | _, _, _, .bagSize _, d, a, _ => onBag (fun ps => atomS (ps.size d)) a.1
  | _, _, _, .bagContains _, d, a, _ =>
      onBag (fun ps => atomS (ps.anyBy d (fun n z => sameExp n a.2.1 z))) a.1
  | _, _, _, .bagFilter _, d, a, f =>
      onBag (fun ps => .bag (ps.filterBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .bagMap _ _, d, a, f =>
      onBag (fun ps => .bag (ps.mapBy d (fun n z => f.1 n (z, PUnit.unit)))) a.1
  | _, _, _, .bagCount _, d, a, f =>
      onBag (fun ps => atomS (ps.countBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .bagSum _, d, a, f =>
      onBag (fun ps => atomS (ps.sumBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .bagAny _, d, a, f =>
      onBag (fun ps => atomS (ps.anyBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .bagAll _, d, a, f =>
      onBag (fun ps => atomS (ps.allBy d (fun n z => (f.1 n (z, PUnit.unit)).toExp))) a.1
  | _, _, _, .bagMinBy _, d, a, f =>
      onBag (fun ps => pickS d (fun n z => (f.1 n (z, PUnit.unit)).toExp) ps) a.1
  | _, _, _, .bagMaxBy _, d, a, f =>
      onBag (fun ps =>
        pickS d (fun n z => .app .sub [.int 0, (f.1 n (z, PUnit.unit)).toExp]) ps) a.1

/-- **Asking about a spec.** The same `eval` reads it; only these entries differ from running it. -/
instance : Domain Shape where
  Place := Nat
  int n := atomS (.int n)
  bool x := atomS (.bool x)
  str s := atomS (.txt s)
  bi := biS
  con k h args := .con k h (fieldsOfEnv _ args)
  case := shapeCase
  ite c x y :=
    let ce := c.toExp
    if Exp.isLit true ce then x ()
    else if Exp.isLit false ce then y ()
    else Shape.merge ce (x ()) (y ())

/-- **What a spec says about a state nobody wrote down**, under this many binders. -/
def ask {ctx : List Ty} {t : Ty} (e : Term ctx t) (d : Nat) (env : Env Shape ctx) : Shape t :=
  eval e d env

end Tazuna.Ask
