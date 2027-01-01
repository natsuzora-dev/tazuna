import Tazuna.Core.Write
import Tazuna.Check.Finding

/-! A term before it is checked: its variables have numbers of their own, and it may hold what `Core` has
no form for, as long as that goes away before the end. `Rough.term` makes a `Term` of it or says why
there is none, so nothing here has to be believed. -/

namespace Tazuna.Check

open Core

structure SomeBi where
  {ins : List Ty}
  {fns : List Arg}
  {out : Ty}
  bi : Bi ins fns out

/-- The forms that write a list out. -/
inductive OfList where
  | nil (a : Ty)
  | cons (a : Ty)
  | map (a b : Ty)

def SomeBi.ofList (b : SomeBi) : Option OfList := match b with
  | ⟨.listNil a⟩ => some (.nil a)
  | ⟨.listCons a⟩ => some (.cons a)
  | ⟨.listMap a b⟩ => some (.map a b)
  | _ => none

/-- One number names one variable. It may be bound in two places beside one another, never within itself, or what
stands in for a name would be taken for another: so a copy is made with `renamed`, and `term` refuses what is not so. -/
inductive Rough where
  | var (n : Nat)
  | int (n : Int)
  | bool (b : Bool)
  | str (s : Gleam.Str)
  | bi (b : SomeBi) (args : List Rough) (fs : List (List Nat × Rough))
  | con (name : String) (cs : Ctors) (k : Nat) (args : List Rough)
  | case (name : String) (cs : Ctors) (of : Rough) (arms : List (List Nat × Rough))
  | ite (c a b : Rough)
  | let_ (n : Nat) (t : Ty) (e body : Rough)
  -- What must go away
  /-- `new_id`, before its label is seen to be a text. `fresh` is what the step makes ids from. -/
  | newId (at_ : Option Place) (fresh label : Rough)
  /-- A field that not every constructor has: `by_` says for which it is the how manieth. The value must be
  known to be of one of these where this stands. -/
  | field (at_ : Option Place) (label : String) (by_ : List (Nat × Nat)) (of : Rough)
  /-- In the body the variable is of constructor `k`, and these are its fields, as far as they have a name there. -/
  | known (n k : Nat) (fields : List (Option Nat)) (body : Rough)
  /-- Where the author wrote this list. -/
  | here (at_ : Option Place) (list : Rough)
  -- Lists that are only good for what looks at each item once
  | append (at_ : Option Place) (a : Ty) (x y : Rough)
  | filter (at_ : Option Place) (a : Ty) (x : Rough) (n : Nat) (p : Rough)
  | flat (at_ : Option Place) (a b : Ty) (x : Rough) (n : Nat) (f : Rough)
  | reverse (at_ : Option Place) (a : Ty) (x : Rough)

/-- What was found, and the term where there is one. -/
abbrev Found := OptionT (StateM (Array Finding))

def Found.say {α : Type} (kind : FindingKind) (at_ : Option Place) (message : String) : Found α := do
  modify (·.push ⟨kind, at_, message⟩)
  failure

namespace Rough

/-- No term, as the numbers of variables start at 1: where one is left, `term` says so. -/
instance : Inhabited Rough := ⟨.var 0⟩

def not (x : Rough) : Rough := .bi ⟨.not⟩ [x] []
def eq (t : Ty) (x y : Rough) : Rough := .bi ⟨.eq t⟩ [x, y] []
def and (x y : Rough) : Rough := .ite x y (.bool false)
def or (x y : Rough) : Rough := .ite x (.bool true) y
def listNil (a : Ty) : Rough := .bi ⟨.listNil a⟩ [] []
def listCons (a : Ty) (x r : Rough) : Rough := .bi ⟨.listCons a⟩ [x, r] []

/-- Field `k` of a record, whose fields are given fresh numbers from `n`. -/
def ofRecord (name : String) (cs : Ctors) (count k n : Nat) (x : Rough) : Rough :=
  .case name cs x [((List.range count).map (n + ·), .var (n + k))]

/-- What stands for one value wherever it is written: a variable, or fields of one after one another. -/
def path : Rough → Option (Nat × List Nat)
  | .var n => some (n, [])
  | .case _ (.cons _ _ .nil) of [(ns, .var n)] => match ns.idxOf? n with
    | some k => (path of).map fun p => (p.1, k :: p.2)
    | none => none
  | _ => none

/-- So little that it may be written twice. -/
def small (r : Rough) : Bool := match r with
  | .int _ | .bool _ | .str _ | .con _ _ _ [] | .bi ⟨.listNil _⟩ _ _ => true
  | _ => r.path.isSome

/-- What a term gives, past the names in front of it. -/
def gives : Rough → Rough
  | .let_ _ _ _ x | .here _ x | .known _ _ _ x => gives x
  | x => x

def bare : Rough → Rough
  | .here _ r => bare r
  | r => r

mutual

/-- A list that `Core` has no form for. -/
def loose : Rough → Bool
  | .append .. | .filter .. | .flat .. | .reverse .. => true
  | .bi ⟨.listMap _ _⟩ [x] _ | .bi ⟨.listCons _⟩ [_, x] _ | .here _ x | .let_ _ _ _ x => loose x
  | .ite _ a b => loose a || loose b
  | .case _ _ _ arms => looseArm arms
  | _ => false

def looseArm : List (List Nat × Rough) → Bool
  | [] => false
  | (_, x) :: xs => loose x || looseArm xs

end

/-! ### New numbers -/

/-- The next free number. -/
abbrev Fresh := StateM Nat

abbrev Names := Std.HashMap Nat Nat

def Names.of (s : Names) (n : Nat) : Nat := (s[n]?).elim n id

def freshNat : Fresh Nat := modifyGet fun n => (n, n + 1)

/-- With a new number for each of these. -/
def Names.bind (s : Names) (ns : List Nat) : Fresh (Names × List Nat) := do
  let news ← ns.mapM fun _ => freshNat
  return (s.insertMany (ns.zip news), news)

mutual

/-- The same with a new number for each name that is bound in it; the others are called as `s` says. -/
def renamed (s : Names) : Rough → Fresh Rough
  | .var n => return .var (s.of n)
  | .int n => return .int n
  | .bool b => return .bool b
  | .str x => return .str x
  | .bi b args fs => return .bi b (← renamedAll s args) (← renamedArms s fs)
  | .con name cs k args => return .con name cs k (← renamedAll s args)
  | .case name cs of arms => return .case name cs (← renamed s of) (← renamedArms s arms)
  | .ite c a b => return .ite (← renamed s c) (← renamed s a) (← renamed s b)
  | .let_ n t e body => do
    let m ← freshNat
    return .let_ m t (← renamed s e) (← renamed (s.insert n m) body)
  | .newId p x l => return .newId p (← renamed s x) (← renamed s l)
  | .field p l by_ of => return .field p l by_ (← renamed s of)
  | .known n k fields body => return .known (s.of n) k (fields.map (·.map s.of)) (← renamed s body)
  | .here p x => return .here p (← renamed s x)
  | .append p a x y => return .append p a (← renamed s x) (← renamed s y)
  | .filter p a x n q => do
    let m ← freshNat
    return .filter p a (← renamed s x) m (← renamed (s.insert n m) q)
  | .flat p a b x n f => do
    let m ← freshNat
    return .flat p a b (← renamed s x) m (← renamed (s.insert n m) f)
  | .reverse p a x => return .reverse p a (← renamed s x)

def renamedAll (s : Names) : List Rough → Fresh (List Rough)
  | [] => return []
  | x :: xs => return (← renamed s x) :: (← renamedAll s xs)

def renamedArms (s : Names) : List (List Nat × Rough) → Fresh (List (List Nat × Rough))
  | [] => return []
  | (ns, x) :: xs => do
    let (inside, ns) ← s.bind ns
    return (ns, ← renamed inside x) :: (← renamedArms s xs)

end

/-! ### What looks at each item of a list -/

inductive Look where
  | any | all | sum

namespace Look

def bi (a : Ty) : Look → SomeBi
  | .any => ⟨.listAny a⟩
  | .all => ⟨.listAll a⟩
  | .sum => ⟨.listSum a⟩

def none_ : Look → Rough
  | .any => .bool false
  | .all => .bool true
  | .sum => .int 0

def both (l : Look) (x y : Rough) : Rough := match l with
  | .any => or x y
  | .all => and x y
  | .sum => .bi ⟨.add⟩ [x, y] []

end Look

mutual

/-- Whether `q` is true of any item, or of all, or what it sums to. `n` is the item in `q`. -/
def look (l : Look) (a : Ty) (n : Nat) (q : Rough) : Rough → Rough
  | .append _ _ x y => l.both (look l a n q x) (look l a n q y)
  | .filter _ _ x m p => look l a m (.ite p (.let_ n a (.var m) q) l.none_) x
  | .flat _ b _ x m f => look l b m (look l a n q f) x
  | .reverse _ _ x => look l a n q x
  | r@(.bi b args fs) => match b, args, fs with
    | ⟨.listMap b _⟩, [x], [([m], f)] => look l b m (.let_ n a f q) x
    | ⟨.listCons _⟩, [x, y], _ => l.both (.let_ n a x q) (look l a n q y)
    | ⟨.listNil _⟩, _, _ => l.none_
    | _, _, _ => .bi (l.bi a) [r] [([n], q)]
  | .here _ x => look l a n q x
  | .let_ m t e x => .let_ m t e (look l a n q x)
  | .ite c x y => .ite c (look l a n q x) (look l a n q y)
  | .case name cs of arms => .case name cs of (lookArm l a n q arms)
  | r => .bi (l.bi a) [r] [([n], q)]

def lookArm (l : Look) (a : Ty) (n : Nat) (q : Rough) : List (List Nat × Rough) → List (List Nat × Rough)
  | [] => []
  | (ns, x) :: xs => (ns, look l a n q x) :: lookArm l a n q xs

end

mutual

/-- The bag of a list's items, where there is one. -/
def toBag (a : Ty) : Rough → Option Rough
  | .append _ _ x y => return .bi ⟨.bagAppend a⟩ [← toBag a x, ← toBag a y] []
  | .filter _ _ x n p => return .bi ⟨.bagFilter a⟩ [← toBag a x] [([n], p)]
  | .flat .. => none
  | .reverse _ _ x => toBag a x
  | r@(.bi b args fs) => match b, args, fs with
    | ⟨.listMap b _⟩, [x], [([m], f)] => return .bi ⟨.bagMap b a⟩ [← toBag b x] [([m], f)]
    | ⟨.listCons _⟩, [x, y], _ => return .bi ⟨.bagInsert a⟩ [← toBag a y, x] []
    | _, _, _ => some (.bi ⟨.bagFromList a⟩ [r] [])
  | .here _ x => toBag a x
  | .let_ m t e x => (toBag a x).map (.let_ m t e)
  | .ite c x y => return .ite c (← toBag a x) (← toBag a y)
  | .case name cs of arms => (toBagArm a arms).map (.case name cs of)
  | r => some (.bi ⟨.bagFromList a⟩ [r] [])

def toBagArm (a : Ty) : List (List Nat × Rough) → Option (List (List Nat × Rough))
  | [] => some []
  | (ns, x) :: xs => return (ns, ← toBag a x) :: (← toBagArm a xs)

end

/-! ## Tidying: what is known is put to use, and what is small is written where it is used -/

structure Seen where
  /-- variables that go away -/
  is : Std.HashMap Nat Rough := {}
  /-- the constructor of a value, by its path, with those of its fields that have a name -/
  known : Std.HashMap (Nat × List Nat) (Nat × List (Option Rough)) := {}

/-- To be written in one more place. -/
private def again (r : Rough) : Fresh Rough := if r.loose then r.renamed {} else return r

mutual

/-- With `n` for `e`, which is tidy. -/
private def Seen.bind (s : Seen) (n : Nat) (t : Ty) (e : Rough) (go : Seen → Fresh Rough) : Fresh Rough := do
  if e.bare.small then go { s with is := s.is.insert n e }
  else if e.loose then go { s with is := s.is.insert n e }
  else
    match e with
    | .let_ m u x e => s.bind m u x fun s => s.bind n t e go
    | .con name cs k args =>
      s.bindFields ((cs.at? k).elim [] (·.tys)) args fun s args => do
        return .let_ n t (.con name cs k args) (← go { s with known := s.known.insert (n, []) (k, args.map some) })
    | _ => return .let_ n t e (← go s)
termination_by sizeOf e

/-- Each field with a name, so that what reads the field of this variant finds it. -/
private def Seen.bindFields (s : Seen) (tys : List Ty) (args : List Rough) (go : Seen → List Rough → Fresh Rough) :
    Fresh Rough := do
  match tys, args with
  | t :: ts, x :: xs =>
    if x.small || x.loose then s.bindFields ts xs fun s xs => go s (x :: xs)
    else
      let m ← freshNat
      s.bind m t x fun s => s.bindFields ts xs fun s xs => go s ((s.is[m]?).elim (.var m) id :: xs)
  | _, args => go s args
termination_by sizeOf args

end

private def Seen.binds (s : Seen) : List (Nat × Ty × Rough) → (Seen → Fresh Rough) → Fresh Rough
  | [], go => go s
  | (n, t, e) :: rest, go => s.bind n t e fun s => s.binds rest go

/-- The names in front of a term, and the rest. -/
private def peel : Rough → (Rough → Rough) × Rough
  | .let_ n t e x => let (f, y) := peel x; (fun r => .let_ n t e (f r), y)
  | .here _ x => peel x
  | x => (fun r => r, x)

private def ofBi (b : SomeBi) (args : List Rough) (fs : List (List Nat × Rough)) : Fresh Rough := do
  match b, args, fs with
  -- the rest of a list keeps its place, which a finding may need
  | ⟨.listCons a⟩, [x, r], _ => return listCons a x.bare r
  | _, _, _ =>
    let args := args.map bare
    let plain := .bi b args fs
    let isNil : Rough → Bool := fun | .bi ⟨.listNil _⟩ _ _ => true | _ => false
    if !(args.any loose) then return plain
    match b, args, fs with
    | ⟨.listAny a⟩, [x], [([n], q)] => return look .any a n q x
    | ⟨.listAll a⟩, [x], [([n], q)] => return look .all a n q x
    | ⟨.listSum a⟩, [x], [([n], q)] => return look .sum a n q x
    | ⟨.listLength a⟩, [x], _ => return look .sum a (← freshNat) (.int 1) x
    | ⟨.listContains a⟩, [x, y], _ =>
      let n ← freshNat
      let m ← freshNat
      return .let_ m a y (look .any a n (eq a (.var n) (.var m)) x)
    | ⟨.bagFromList a⟩, [x], _ => return (toBag a x).elim plain id
    | ⟨.eq (.list a)⟩, [x, y], _ =>
      let isEmpty := fun x => return not (look .any a (← freshNat) (.bool true) x)
      if isNil y then isEmpty x else if isNil x then isEmpty y else return plain
    | _, _, _ => return plain

mutual

def tidy (s : Seen) : Rough → Fresh Rough
  | .var n => (s.is[n]?).elim (return .var n) again
  | .int n => return .int n
  | .bool b => return .bool b
  | .str x => return .str x
  | .bi b args fs => do ofBi b (← tidyAll s args) (← tidyArms s fs)
  | .con name cs k args => return .con name cs k (← tidyAll s args)
  | .case name cs of arms => do
    let (front, x) := peel (← tidy s of)
    let known : Option (Nat × List Rough) := match x with
      | .con _ _ k args => some (k, args)
      | x => (x.path.bind (s.known[·]?)).bind fun (k, args) => (args.mapM id).map (k, ·)
    match known with
    | some (k, args) => front <$> tidyArm s ((cs.at? k).elim [] (·.tys)) args k arms
    | none => return front (.case name cs x (← tidyKnown s x.path 0 arms))
  | .ite c a b => do
    match ← tidy s c with
    | .bool true => tidy s a
    | .bool false => tidy s b
    | c => return .ite c (← tidy s a) (← tidy s b)
  | .let_ n t e body => do s.bind n t (← tidy s e) fun s => tidy s body
  | .newId p x l => return .newId p (← tidy s x) (← tidy s l)
  | .field p l by_ of => do
    let (front, x) := peel (← tidy s of)
    let known : Option (Nat × List (Option Rough)) := match x with
      | .con _ _ k args => some (k, args.map some)
      | x => x.path.bind (s.known[·]?)
    match known with
    | some (k, args) => front <$> (((by_.lookup k).bind (args[·]?)).bind id).elim (return .field p l by_ x) again
    | none => return front (.field p l by_ x)
  | .known n k fields body => do
    let named (n : Nat) : Rough := (s.is[n]?).elim (.var n) id
    match (named n).path with
    | some at_ =>
      -- What stands around this may have a name for more of them. Where it says another constructor, this is never run.
      if (s.known[at_]?).any fun x => x.1 == k && x.2.all (·.isSome) then tidy s body
      else tidy { s with known := s.known.insert at_ (k, fields.map (·.map named)) } body
    | none => tidy s body
  | .here p x => do
    match ← tidy s x with
    | r@(.var _) => return .here p r
    | r@(.bi b _ _) => match b with
      | ⟨.listNil _⟩ | ⟨.listCons _⟩ => return r
      | _ => return .here p r
    | r@(.case ..) => return if r.path.isSome then .here p r else r
    | r@(.field ..) => return .here p r
    | r => return r
  | .append p a x y => return .append p a (← tidy s x) (← tidy s y)
  | .filter p a x n q => return .filter p a (← tidy s x) n (← tidy s q)
  | .flat p a b x n f => return .flat p a b (← tidy s x) n (← tidy s f)
  | .reverse p a x => return .reverse p a (← tidy s x)
termination_by r => (sizeOf r, 0)

def tidyAll (s : Seen) : List Rough → Fresh (List Rough)
  | [] => return []
  | x :: xs => return (← tidy s x) :: (← tidyAll s xs)
termination_by rs => (sizeOf rs, 0)

def tidyArms (s : Seen) : List (List Nat × Rough) → Fresh (List (List Nat × Rough))
  | [] => return []
  | (ns, x) :: xs => return (ns, ← tidy s x) :: (← tidyArms s xs)
termination_by rs => (sizeOf rs, 0)

/-- Each arm, where the value at this path is of its constructor. -/
def tidyKnown (s : Seen) (at_ : Option (Nat × List Nat)) (k : Nat) :
    List (List Nat × Rough) → Fresh (List (List Nat × Rough))
  | [] => return []
  | (ns, x) :: xs => do
    let inside := at_.elim s fun at_ => { s with known := s.known.insert at_ (k, ns.map (some <| .var ·)) }
    return (ns, ← tidy inside x) :: (← tidyKnown s at_ (k + 1) xs)
termination_by rs => (sizeOf rs, 0)

/-- Arm `k` alone, with these for its fields. -/
def tidyArm (s : Seen) (tys : List Ty) (args : List Rough) : Nat → List (List Nat × Rough) → Fresh Rough
  | _, [] => return default
  | 0, (ns, x) :: _ => s.binds (ns.zip (tys.zip args)) fun s => tidy s x
  | k + 1, _ :: xs => tidyArm s tys args k xs
termination_by _ rs => (sizeOf rs, 0)

end

/-! ### Names that nothing uses -/

/-- The variables used so far. -/
abbrev Used := StateM (Std.HashSet Nat)

mutual

/-- From the end to the front, so that a name is known to be used before it is looked at. -/
def prune : Rough → Used Rough
  | .var n => do modify (·.insert n); return .var n
  | .int n => return .int n
  | .bool b => return .bool b
  | .str x => return .str x
  | .bi b args fs => return .bi b (← pruneAll args) (← pruneArms fs)
  | .con name cs k args => return .con name cs k (← pruneAll args)
  | .case name cs of arms => do let arms ← pruneArms arms; return .case name cs (← prune of) arms
  | .ite c a b => return .ite (← prune c) (← prune a) (← prune b)
  | .let_ n t e body => do
    let body ← prune body
    if (← get).contains n then return .let_ n t (← prune e) body else return body
  | .newId p x l => return .newId p (← prune x) (← prune l)
  | .field p l by_ of => return .field p l by_ (← prune of)
  | .known n k fields body => return .known n k fields (← prune body)
  | .here p x => return .here p (← prune x)
  | .append p a x y => return .append p a (← prune x) (← prune y)
  | .filter p a x n q => return .filter p a (← prune x) n (← prune q)
  | .flat p a b x n f => return .flat p a b (← prune x) n (← prune f)
  | .reverse p a x => return .reverse p a (← prune x)

def pruneAll : List Rough → Used (List Rough)
  | [] => return []
  | x :: xs => return (← prune x) :: (← pruneAll xs)

def pruneArms : List (List Nat × Rough) → Used (List (List Nat × Rough))
  | [] => return []
  | (ns, x) :: xs => return (ns, ← prune x) :: (← pruneArms xs)

end

/-- The variables of a term, bound ones among them. -/
def vars (r : Rough) : Std.HashSet Nat := ((prune r).run {}).2

/-! ## Checking -/

def bug {α : Type} (what : String) : Found α :=
  .say .bug none s!"tazuna could not write this spec down: {what}. This is a fault of tazuna; please report it."

def looseText (toBag : Bool) : String :=
  let (orBag, instead) := if toBag then
      (", or be put in a bag", "Keep a `Bag` instead: `bag.filter` and `bag.map` give bags that can be kept.")
    else ("", "For a bag, leave out what is not wanted with `bag.filter` first, and then \
      change each with `bag.map`.")
  s!"A list made this way can only be looked at in the same function, with `list.any`, `list.all`, `list.length` or a \
    sum{orBag}. It cannot be kept or compared: how long it is and in which order shows only when it runs. {instead}"

/-- The variable with this number. -/
private def varOf (n : Nat) : List Nat → (tys : List Ty) → Option ((t : Ty) × Var tys t)
  | m :: ns, t :: tys => if m == n then some ⟨t, .here⟩ else (varOf n ns tys).map fun v => ⟨v.1, .there v.2⟩
  | _, _ => none

/-- With these bound too. -/
def under (ns ids : List Nat) : Found (List Nat) :=
  match ns.find? ids.contains with
  | some n => bug s!"variable {n} is bound within itself"
  | none => return ns ++ ids

private def as (tys : List Ty) (t : Ty) : (u : Ty) × Term tys u → Found (Term tys t)
  | ⟨u, x⟩ => if h : u = t then return h ▸ x else bug s!"a {u.key} stands where a {t.key} is wanted"

mutual

/-- The term with its type. `ids` are the numbers of the variables whose types are `tys`. -/
def term (ids : List Nat) (tys : List Ty) : Rough → Found ((t : Ty) × Term tys t)
  | .var n => match varOf n ids tys with
    | some v => return ⟨v.1, .var v.2⟩
    | none => bug s!"variable {n} is not known here"
  | .int n => return ⟨.int, .int n⟩
  | .bool b => return ⟨.bool, .bool b⟩
  | .str s => return ⟨.str, .str s⟩
  | .bi b args fs => do return ⟨b.out, .bi b.bi (← terms ids tys args b.ins) (← lams ids tys fs b.fns)⟩
  | .con name cs k args => do
    match h : cs.at? k with
    | some fs => return ⟨.data name cs, .con k h (← terms ids tys args fs.tys)⟩
    | none => bug s!"{name} has no constructor {k}"
  | .case name cs of arms => do
    let of ← term ids tys of
    let of ← as tys (.data name cs) of
    match arms with
    | [] => bug s!"a case of {name} has no arm"
    | (ns, x) :: xs => match cs, of with
      | .cons _ fs rest, of =>
        let ⟨t, x⟩ ← term (← under ns ids) (fs.tys ++ tys) x
        return ⟨t, .case of (.cons x (← branches ids tys t xs rest))⟩
      | .nil, _ => bug s!"a case of {name} has no arm"
  | .ite c a b => do
    let c ← term ids tys c
    let ⟨t, a⟩ ← term ids tys a
    let b ← term ids tys b
    return ⟨t, .ite (← as tys .bool c) a (← as tys t b)⟩
  | .let_ n t e body => do
    let e ← term ids tys e
    let ⟨u, body⟩ ← term (← under [n] ids) (t :: tys) body
    return ⟨u, .let_ (← as tys t e) body⟩
  | .newId p fresh label => do
    match label with
    | .str s => return ⟨.id, .bi (.newId s) (.cons (← as tys .fresh (← term ids tys fresh)) .nil) .nil⟩
    | _ => .say .nameNotLiteral p "The label of `new_id` is computed. Write it as a text between quotes, one for each new \
        thing that the step makes, such as `new_id(step, \"order\")`: the same label gives the same id."
  | .field p label _ _ => .say .bug p s!"tazuna does not see which variant `.{label}` is read of, though Gleam does. This is a \
      fault of tazuna; please report it. Until then, take the field in the pattern of a `case`."
  | .known _ _ _ body => term ids tys body
  | .here _ x => term ids tys x
  | .append p .. | .filter p .. | .reverse p .. => .say .foreignFunction p (looseText true)
  | .flat p .. => .say .foreignFunction p (looseText false)

def terms (ids : List Nat) (tys : List Ty) : List Rough → (ts : List Ty) → Found (Terms tys ts)
  | [], [] => return .nil
  | x :: xs, t :: ts => do
    let x ← term ids tys x
    return .cons (← as tys t x) (← terms ids tys xs ts)
  | _, _ => bug "a form has another number of parts"

def branches (ids : List Nat) (tys : List Ty) (t : Ty) : List (List Nat × Rough) → (cs : Ctors) → Found (Branches tys cs t)
  | [], .nil => return .nil
  | (ns, x) :: xs, .cons _ fs rest => do
    let x ← term (← under ns ids) (fs.tys ++ tys) x
    return .cons (← as _ t x) (← branches ids tys t xs rest)
  | _, _ => bug "a case has another number of arms"

def lams (ids : List Nat) (tys : List Ty) : List (List Nat × Rough) → (as : List Arg) → Found (Lams tys as)
  | [], [] => return .nil
  | (ns, x) :: xs, a :: rest => do
    let x ← term (← under ns ids) (a.under ++ tys) x
    return .cons (← as _ a.ty x) (← lams ids tys xs rest)
  | _, _ => bug "a form has another number of functions"

end

/-- Tidied, with the numbers from `next` on still free. -/
def clean (r : Rough) : Fresh Rough := return ((prune (← tidy {} (← r.renamed {}))).run {}).1

def termAs (ids : List Nat) (tys : List Ty) (r : Rough) (t : Ty) : Found (Term tys t) := do
  as tys t (← term ids tys r)

end Rough

end Tazuna.Check
