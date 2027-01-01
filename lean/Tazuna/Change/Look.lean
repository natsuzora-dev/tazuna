import Tazuna.Core

/-! What a step can change of a rule's answer. A rule on the past reads all of it, so judging it again
after every step of a long log costs the square of its length, or worse. But a step adds a little and
changes a little, and most of what a rule says is not about that.

So a term is read once more by the one evaluator, over `Look`: what is known of a value **before and
after** a change, where one part of it, `x`, is any value at all. The answer tells for which `x` the value
may have changed. `bag.all(events, fn(x) { .. })` is then asked again only of those `x`.

Whatever is not known is said to be able to change, so a term is never misread, only read again. -/

namespace Tazuna.Change

open Tazuna.Core

/-- A way into a value, the last step first: which constructor, and which of its fields. -/
abbrev Path := List (Nat × Nat)

/-- Item `i`; junk where the list is too short, which no value of a type has. -/
def nth {α : Type} (junk : α) : List α → Nat → α
  | [], _ => junk
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nth junk xs i

/-- What stands there; junk where the value is of another constructor. -/
def part : Path → Val → Val
  | [], x => x
  | (k, i) :: p, x => match part p x with
    | .con j xs => if j == k then nth default xs i else default
    | _ => default

/-- What may be so of `x`. -/
inductive Need where
  /-- The part of `x` at this place is this value. `flip` is the side it stands on. -/
  | is (path : Path) (ty : Ty) (value : Val) (flip : Bool)
  /-- There is no first constructor there. A value of a type with one constructor always has it. -/
  | odd (path : Path)

def Need.meets : Need → Val → Bool
  | .is p t v flip, x => if flip then Val.eqvAt t v (part p x) else Val.eqvAt t (part p x) v
  | .odd p, x => match part p x with
    | .con 0 _ => false
    | _ => true

/-- Some of all `x`: those that meet one of the needs, or every one. -/
inductive Which where
  | all
  | oneOf (needs : List Need)

namespace Which

def nobody : Which := .oneOf []

def has (x : Val) : Which → Bool
  | .all => true
  | .oneOf needs => needs.any (·.meets x)

def or : Which → Which → Which
  | .oneOf a, .oneOf b => .oneOf (a ++ b)
  | _, _ => .all

/-- At least those that are in both. -/
def and : Which → Which → Which
  | .all, b => b
  | a, .all => a
  | .oneOf a, .oneOf b => if a.length ≤ b.length then .oneOf a else .oneOf b

def ors (l : List Which) : Which := l.foldr or nobody

end Which

/-- What is known of a value before and after. `changed` are the `x` for which nothing is known. -/
inductive Look where
  /-- This value, before and after. -/
  | val (v : Val)
  /-- This part of `x`, before and after. -/
  | part (path : Path)
  | con (k : Nat) (fields : List Look)
  /-- A `Bool` that is as before; it is true only for `yes` and false only for `no`. -/
  | truth (changed yes no : Which)
  /-- A bag that got these items. -/
  | bag (changed : Which) (added : List Val)
  /-- A table in which no other rows came, went or changed. -/
  | table (changed : Which) (rows : List (Val × Val))
  /-- As before. -/
  | any (changed : Which)

namespace Look

mutual

/-- The `x` for which the value may not be what it was. -/
def changes : Look → Which
  | .val _ | .part _ => .nobody
  | .con _ fields => changesAll fields
  | .truth c _ _ | .any c => c
  | .bag .. | .table .. => .all

def changesAll : List Look → Which
  | [] => .nobody
  | l :: ls => l.changes.or (changesAll ls)

end

/-- The `x` for which it may be `True`, where it is as before. -/
def yes : Look → Which
  | .val v => if v.toBool then .all else .nobody
  | .truth _ y _ => y
  | _ => .all

/-- The `x` for which it may be `False`. -/
def no : Look → Which
  | .val v => if v.toBool then .nobody else .all
  | .truth _ _ n => n
  | _ => .all

/-- Field `i` of a value of constructor `k`. -/
def field (l : Look) (k i : Nat) : Look := match l with
  | .con _ fields => nth (.val default) fields i
  | .val (.con _ xs) => .val (nth default xs i)
  | .part p => .part ((k, i) :: p)
  | l => .any l.changes

/-- Its constructor, where that is known. -/
def ctor : Look → Option Nat
  | .con k _ | .val (.con k _) => some k
  | _ => none

mutual

/-- The `x` for which the two may be equal. -/
def meet : Ty → Look → Look → Which
  | t, .val v, .val w => if Val.eqvAt t v w then .all else .nobody
  | t, .part p, .val v => .oneOf [.is p t v false]
  | t, .val v, .part p => .oneOf [.is p t v true]
  | .data _ cs, a, b => match a.ctor, b.ctor with
    | some k, some j => if k == j then meetCtor cs k k a b else .nobody
    | some k, none | none, some k => meetCtor cs k k a b
    | none, none => .all
  | _, _, _ => .all
termination_by t _ _ => sizeOf t

/-- `k` is the constructor and `m` counts down to it. -/
def meetCtor : Ctors → (k m : Nat) → Look → Look → Which
  | .nil, _, _, _, _ => .all
  | .cons _ fs _, k, 0, a, b => meetFields fs k 0 a b
  | .cons _ _ r, k, m + 1, a, b => meetCtor r k m a b
termination_by cs _ _ _ _ => sizeOf cs

def meetFields : Fields → (k i : Nat) → Look → Look → Which
  | .nil, _, _, _, _ => .all
  | .cons _ t r, k, i, a, b => (meet t (a.field k i) (b.field k i)).and (meetFields r k (i + 1) a b)
termination_by fs _ _ _ _ => sizeOf fs

end

/-- `q` leads through a field of the first constructor of what `p` leads to. -/
def within (p : Path) : Path → Bool
  | [] => false
  | (k, _) :: q => (k == 0 && q == p) || within p q

/-- What the one arm of a `case` gives, where what stands at `p` has the first constructor. -/
def guard (p : Path) (l : Look) : Look :=
  let odd : Which := .oneOf [.odd p]
  match l with
  | .part q => if within p q then .part q else .any odd
  | .truth c y n => .truth (c.or odd) y n
  | l => .any (l.changes.or odd)

/-- One of the two, and which is not known. -/
def join (a b : Look) : Look := .truth (a.changes.or b.changes) (a.yes.or b.yes) .all

end Look

/-- The carrier of what is known. As with `Run`, a value says itself what it is. -/
@[reducible] def Looks : Ty → Type := fun _ => Look

/-- As before, but for the `x` for which one of these, asked of what is new, may give the answer that counts. -/
def touched (c g : Which) (side : Look → Which) (rs : List Look) : Look :=
  .any (c.or (g.or (.ors (rs.map fun r => r.changes.or (side r)))))

def Looks.list : (fs : Fields) → Env Looks fs.tys → List Look
  | .nil, _ => []
  | .cons _ _ r, e => e.1 :: Looks.list r e.2

/-- The fields of a value of constructor `k`, from field `i` on. -/
def Looks.fill (l : Look) (k : Nat) : (fs : Fields) → (i : Nat) → Env Looks fs.tys
  | .nil, _ => PUnit.unit
  | .cons _ _ r, i => (l.field k i, Looks.fill l k r (i + 1))

/-- Any values at all, the same before and after. -/
def unknown : (ts : List Ty) → Env Looks ts
  | [] => PUnit.unit
  | _ :: ts => (.any .nobody, unknown ts)

def changesEnv : {ts : List Ty} → Env Looks ts → Which
  | [], _ => .nobody
  | _ :: _, e => e.1.changes.or (changesEnv e.2)

/-- The `x` for which one of these functions may give something else than before. -/
def changesFns : {as : List Arg} → Funs Unit Looks as → Which
  | [], _ => .nobody
  | a :: _, f => (f.1 () (unknown a.under)).changes.or (changesFns f.2)

def known : {ts : List Ty} → Env Looks ts → Option (Env Run ts)
  | [], _ => some PUnit.unit
  | _ :: _, (.val v, e) => (known e).map (v, ·)
  | _, _ => none

/-- What is said of any built-in: with the same arguments it gives the same. -/
def general {ins : List Ty} {out : Ty} : {fns : List Arg} → Bi ins fns out → Env Looks ins → Funs Unit Looks fns → Look
  | [], b, a, _ => match known a with
    | some vs => .val (Run.bi b vs PUnit.unit)
    | none => .any (changesEnv a)
  | _ :: _, _, a, f => .any ((changesEnv a).or (changesFns f))

/-- `==`. -/
def Look.same (t : Ty) (a b : Look) : Look := match a, b with
  | .val v, .val w => .val (.b (Val.eqvAt t v w))
  | a, b => .truth (a.changes.or b.changes) (Look.meet t a b) .all

/-- `!`. -/
def Look.not : Look → Look
  | .val v => .val (.b (!v.toBool))
  | a => .truth a.changes a.no a.yes

/-- More is known where a collection is asked for one item, or for those that something is true of: only
what was added or changed can make a difference. -/
def Looks.bi : {ins : List Ty} → {fns : List Arg} → {out : Ty} → Bi ins fns out → Env Looks ins →
    Funs Unit Looks fns → Look
  | _, _, _, .eq t, a, _ => Look.same t a.1 a.2.1
  | _, _, _, .not, a, _ => Look.not a.1
  | _, _, _, .bagAny t, a, f => match a.1 with
    | .bag c added => touched c (f.1 () (.any .nobody, PUnit.unit)).changes Look.yes
        (added.map fun e => f.1 () (.val e, PUnit.unit))
    | _ => general (.bagAny t) a f
  | _, _, _, .bagAll t, a, f => match a.1 with
    | .bag c added => touched c (f.1 () (.any .nobody, PUnit.unit)).changes Look.no
        (added.map fun e => f.1 () (.val e, PUnit.unit))
    | _ => general (.bagAll t) a f
  | _, _, _, .bagCount t, a, f => match a.1 with
    | .bag c added => touched c (f.1 () (.any .nobody, PUnit.unit)).changes Look.yes
        (added.map fun e => f.1 () (.val e, PUnit.unit))
    | _ => general (.bagCount t) a f
  | _, _, _, .bagContains t, a, f => match a.1 with
    | .bag c added => .any (c.or (a.2.1.changes.or (.ors (added.map fun e => Look.meet t a.2.1 (.val e)))))
    | _ => general (.bagContains t) a f
  | _, _, _, .tableGet k v hk, a, f => match a.1 with
    | .table c rows => .any (c.or (a.2.1.changes.or (.ors (rows.map fun r => Look.meet k a.2.1 (.val r.1)))))
    | _ => general (.tableGet k v hk) a f
  | _, _, _, .tableAny k v hk, a, f => match a.1 with
    | .table c rows => touched c (f.1 () (.any .nobody, .any .nobody, PUnit.unit)).changes Look.yes
        (rows.map fun r => f.1 () (.val r.1, .val r.2, PUnit.unit))
    | _ => general (.tableAny k v hk) a f
  | _, _, _, .tableAll k v hk, a, f => match a.1 with
    | .table c rows => touched c (f.1 () (.any .nobody, .any .nobody, PUnit.unit)).changes Look.no
        (rows.map fun r => f.1 () (.val r.1, .val r.2, PUnit.unit))
    | _ => general (.tableAll k v hk) a f
  | _, _, _, .tableCount k v hk, a, f => match a.1 with
    | .table c rows => touched c (f.1 () (.any .nobody, .any .nobody, PUnit.unit)).changes Look.yes
        (rows.map fun r => f.1 () (.val r.1, .val r.2, PUnit.unit))
    | _ => general (.tableCount k v hk) a f
  | _, _, _, .tableFilter k v hk, a, f => match a.1 with
    | .table c rows => .table (c.or (f.1 () (.any .nobody, .any .nobody, PUnit.unit)).changes) rows
    | _ => general (.tableFilter k v hk) a f
  | _, _, _, b, a, f => general b a f

/-- The arm of constructor `k`. -/
def Looks.arm {cs : Ctors} {t : Ty} (l : Look) (bs : Arms Looks cs t) (k : Nat) : Look :=
  match h : cs.at? k with
  | some fs => bs k h (Looks.fill l k fs 0)
  | none => .val default

/-- One of the first `m` arms. -/
def Looks.arms {cs : Ctors} {t : Ty} (l : Look) (bs : Arms Looks cs t) : (m : Nat) → Look
  | 0 => .val default
  | m + 1 => (Looks.arm l bs m).join (Looks.arms l bs m)

instance : Domain Looks where
  Place := Unit
  int n := .val (.n n)
  bool x := .val (.b x)
  str s := .val (.s s)
  bi b _ a f := Looks.bi b a f
  con k _ a := .con k (Looks.list _ a)
  case {_ cs _} l bs := match l.ctor with
    | some k => Looks.arm l bs k
    | none => match l, cs.count with
      | .part p, 1 => (Looks.arm l bs 0).guard p
      | _, _ =>
        let r := Looks.arms l bs cs.count
        .truth (l.changes.or r.changes) r.yes .all
  ite c a b := match c with
    | .val v => if v.toBool then a () else b ()
    | c =>
      let (a, b) := (a (), b ())
      .truth (c.changes.or ((c.yes.and a.changes).or (c.no.and b.changes)))
        ((c.yes.and a.yes).or (c.no.and b.yes)) ((c.yes.and a.no).or (c.no.and b.no))

end Tazuna.Change
