import Tazuna.Semantics.Eval
import Tazuna.Smt.Slots
import Tazuna.Semantics.OwnKey
import Tazuna.Semantics.Sites
import Tazuna.Semantics.Bounded
import Tazuna.Smt.TyPredicates
import Std.Data.HashMap
import Tazuna.Smt.Errors

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

inductive Unencodable where
  | function (t : Ty)
  | equality (t : Ty)
  | builtin (name : String)
  | requestClosure
  | unsortable (t : Ty)
  | slots (t : Ty)

inductive LayoutGap where
  | type (t : Ty)
  | externalKind (name : String)
  | instanceSlots (t : Ty)

inductive EncodeGap where
  /-- `place` is the construct's where the gap comes from one (`EncodeGap.at`). -/
  | unencodable (l : Unencodable) (place : Option SpecPlace := none)
  | layout (g : LayoutGap)

/-- The gap with the place of the construct whose encoding meets it, unless a construct inside already gave one. -/
def EncodeGap.at (pl : SpecPlace) : EncodeGap → EncodeGap
  | .unencodable l none => .unencodable l (some pl)
  | g => g

/-- The gaps an encoding meets, at least one: the first, then those of the encodings beside it (`both`). -/
structure EncodeGaps where
  first : EncodeGap
  rest : List EncodeGap := []

instance : Coe EncodeGap EncodeGaps := ⟨fun r => ⟨r, []⟩⟩

def EncodeGaps.toList (g : EncodeGaps) : List EncodeGap := g.first :: g.rest

def EncodeGaps.at (pl : SpecPlace) (g : EncodeGaps) : EncodeGaps :=
  ⟨EncodeGap.at pl g.first, g.rest.map (EncodeGap.at pl)⟩

/-- Both encodings, or every gap of the two: a gap of `x` does not hide one of `y`, which does not read `x`. -/
def bothE {α β : Type} : Except EncodeGaps α → Except EncodeGaps β → Except EncodeGaps (α × β)
  | .ok a, .ok b => .ok (a, b)
  | .error e, .ok _ => .error e
  | .ok _, .error e => .error e
  | .error e1, .error e2 => .error ⟨e1.first, e1.rest ++ e2.toList⟩

theorem bothE_ok {α β : Type} {x : Except EncodeGaps α} {y : Except EncodeGaps β} {a : α} {b : β} :
    bothE x y = .ok (a, b) ↔ x = .ok a ∧ y = .ok b := by
  cases x <;> cases y <;> simp [bothE]

/-- The encoding of the construct at `pl`: a gap it meets names that place, or one of a construct inside it. -/
abbrev placed {α : Type} (pl : SpecPlace) (x : Except EncodeGaps α) : Except EncodeGaps α := x.mapError (EncodeGaps.at pl)

structure Encoded (α : Type) where
  out : α
  cond : Tm .bool

instance {i o : Ty} {j : Option Ty} : DecidableEq (Ensures (fun _ => SiteKey) i o j)
  | .command, .command => isTrue rfl
  | .query a, .query b => if h : a = b then isTrue (h ▸ rfl) else isFalse fun e => by cases e; exact h rfl

structure ExternalKey where
  event : Ty
  name : HandleName
  payload : Ty
  result : Ty
  rejection : Option Ty
  ensures : Ensures (fun _ => SiteKey) payload result rejection
  response : SiteKey
deriving DecidableEq

def _root_.Tazuna.Ir.Ensures.keyΓ {i o : Ty} : {j : Option Ty} → Ensures (fun _ => SiteKey) i o j → List Ty
  | _, .command => []
  | _, .query s => s.Γ

def ExternalKey.fields (k : ExternalKey) : List Ty :=
  [k.payload, .tuple k.ensures.keyΓ, .tuple k.response.Γ]

def _root_.Tazuna.Ir.OwnKey.stepTys : OwnKey → List Ty
  | .command _ _ _ j a => [Ty.nil, Ty.result Ty.nil j, .tuple a.Γ]
  | .query _ _ _ _ a => [.tuple a.Γ]

mutual
/-- A hash of a type for `Layout.index`: an adt by its index and arguments alone, so equal types hash alike and the
lookup's one compare settles the rest. -/
def tyHash : Ty → UInt64
  | .int => 1
  | .str => 2
  | .bool => 3
  | .list t => mixHash 4 (tyHash t)
  | .tuple ts => mixHash 5 (tysHash ts)
  | .fn ps r => mixHash 6 (mixHash (tysHash ps) (tyHash r))
  | .adt i a => mixHash 7 (mixHash (hash i) (tysHash a))
  | .param k => mixHash 8 (hash k)
  | .bag t => mixHash 9 (tyHash t)
  | .table k w => mixHash 10 (mixHash (tyHash k) (tyHash w))
  | .point u => mixHash 11 (hash u.ctorIdx)
  | .span => 12
  | .id => 13
  | .dsl k a => mixHash 14 (mixHash (hash k.ctorIdx) (tysHash a))
def tysHash : List Ty → UInt64
  | [] => 15
  | t :: ts => mixHash (tyHash t) (tysHash ts)
end

instance : Hashable Ty := ⟨tyHash⟩

/-- `List.foldl` whose step also gets the item's membership, so a function recursing on a type's size folds over the
type's parts. -/
def foldlMem {α β : Type} : (xs : List α) → β → ((x : α) → x ∈ xs → β → β) → β
  | [], b, _ => b
  | x :: xs, b, f => foldlMem xs (f x List.mem_cons_self b) fun y h => f y (List.mem_cons_of_mem _ h)

/-- A property that every step keeps holds of the fold. -/
theorem foldlMem_inv {α β : Type} {P : β → Prop} : (xs : List α) → (b : β) → (f : (x : α) → x ∈ xs → β → β) →
    (∀ x (h : x ∈ xs) b, P b → P (f x h b)) → P b → P (foldlMem xs b f)
  | [], _, _, _, h => h
  | _ :: xs, _, _, hf, h => foldlMem_inv xs _ _ (fun y _ b => hf y _ b) (hf _ _ _ h)

/-- `f` of the list's first item, `d` for an empty list. -/
def onFirst {α β : Type} (d : β) : (xs : List α) → ((x : α) → x ∈ xs → β) → β
  | [], _ => d
  | x :: _, f => f x List.mem_cons_self

/-- `List.mapM` whose function also gets the item's membership. -/
def mapMemM {m : Type → Type} [Monad m] {α β : Type} : (xs : List α) → ((x : α) → x ∈ xs → m β) → m (List β)
  | [], _ => pure []
  | x :: xs, f => do
    let b ← f x List.mem_cons_self
    let bs ← mapMemM xs fun y h => f y (List.mem_cons_of_mem _ h)
    pure (b :: bs)

def Layout.findFrom (t : Ty) : List (Ty × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (u, n) :: ts, d => if (Ty.same u t).isSome then some (d, n) else findFrom t ts (d + 1)

structure Layout where
  types : List (Ty × Nat) := []
  externals : List ExternalKey := []
  owns : List OwnKey := []
  written : Written := {}
  index : Std.HashMap Ty (Nat × Nat) := {}
  index_eq : ∀ t, index[t]? = Layout.findFrom t types 0 := by intro t; simp [Layout.findFrom]

def Layout.externalsOf (L : Layout) (e : Ty) : List ExternalKey := L.externals.filter fun k => (Ty.same k.event e).isSome

def Layout.ownsOf (L : Layout) (e : Ty) : List OwnKey := L.owns.filter fun k => (Ty.same k.event e).isSome

def Layout.requestFields (L : Layout) (e : Ty) : List (List Ty) :=
  (L.externalsOf e).map (·.fields) ++ (L.ownsOf e).map (·.fields)

@[irreducible] def Layout.find? (L : Layout) (t : Ty) : Option (Nat × Nat) := L.index[t]?

theorem Layout.find?_eq_findFrom (L : Layout) (t : Ty) : L.find? t = Layout.findFrom t L.types 0 := by
  rw [Layout.find?]; exact L.index_eq t

theorem Layout.findFrom_append (t : Ty) : (xs ys : List (Ty × Nat)) → (d : Nat) →
    Layout.findFrom t (xs ++ ys) d = (Layout.findFrom t xs d).or (Layout.findFrom t ys (d + xs.length))
  | [], ys, d => by simp [Layout.findFrom]
  | (u, n) :: xs, ys, d => by
    simp only [List.cons_append, Layout.findFrom, List.length_cons]
    split
    · rfl
    · rw [Layout.findFrom_append t xs ys (d + 1)]; congr 2; omega

def Layout.coll? (L : Layout) (c : Ty) (item : List Ty) : Option (Nat × Nat × Nat) :=
  match L.find? c, L.find? (.tuple (Ty.bool :: item)) with
  | some (d, n), some (dt, _) => some (d, n, dt)
  | _, _ => none

theorem Layout.coll?_eq {L : Layout} {c : Ty} {item : List Ty} {d n dt : Nat} :
    L.coll? c item = some (d, n, dt) ↔ L.find? c = some (d, n) ∧ ∃ m, L.find? (.tuple (Ty.bool :: item)) = some (dt, m) := by
  unfold Layout.coll?
  split
  · rename_i d' n' dt' m' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq, h1, h2]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, m', c, rfl⟩, fun ⟨⟨a, b⟩, _, c, _⟩ => ⟨a, b, c⟩⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and, not_exists]
    intro h1 m h2
    exact h _ _ _ _ h1 h2

theorem Layout.coll?_of {L : Layout} {c : Ty} {item : List Ty} {d n dt m : Nat} (h : L.find? c = some (d, n))
    (h' : L.find? (.tuple (Ty.bool :: item)) = some (dt, m)) : L.coll? c item = some (d, n, dt) :=
  Layout.coll?_eq.2 ⟨h, m, h'⟩

theorem Layout.coll?_det {L : Layout} {c : Ty} {item : List Ty} {d n dt d' n' dt' : Nat}
    (h : L.coll? c item = some (d, n, dt)) (h' : L.coll? c item = some (d', n', dt')) : d = d' ∧ n = n' ∧ dt = dt' := by
  rw [h] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩

theorem Layout.coll?_isSome {L : Layout} {c : Ty} {item : List Ty} :
    (L.coll? c item).isSome ↔ (L.find? c).isSome ∧ (L.find? (.tuple (Ty.bool :: item))).isSome := by
  unfold Layout.coll?
  split
  · simp_all
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, Option.isSome_iff_exists]
    rintro ⟨⟨d, n⟩, h1⟩ ⟨⟨dt, m⟩, h2⟩
    exact h _ _ _ _ h1 h2

theorem Layout.findFrom_eq (t : Ty) (ts : List (Ty × Nat)) (d : Nat) :
    Layout.findFrom t ts d =
      ((ts.zipIdx d).find? fun ((u, _), _) => (Ty.same u t).isSome).map fun ((_, n), d) => (d, n) := by
  induction ts generalizing d with
  | nil => rfl
  | cons x ts ih =>
    obtain ⟨u, n⟩ := x
    simp only [Layout.findFrom, List.zipIdx_cons, List.find?_cons]
    split <;> simp_all

theorem Layout.find?_eq (L : Layout) (t : Ty) :
    L.find? t = (L.types.zipIdx.find? fun ((u, _), _) => (Ty.same u t).isSome).map fun ((_, n), d) => (d, n) :=
  (L.find?_eq_findFrom t).trans (Layout.findFrom_eq t L.types 0)

def Layout.count (L : Layout) (t : Ty) : Nat :=
  match L.find? t with
  | some (_, n) => n
  | none => 0

def Layout.dtOf (L : Layout) (t : Ty) : Nat :=
  match L.find? t with
  | some (d, _) => d
  | none => L.types.length

/-- The request type of the event `e` in a layout: its datatype and its external and own kinds, read once per service
so that a step does not filter the layout's keys by `e`. -/
structure RequestKeys (L : Layout) (e : Ty) where
  d : Nat
  hd : d = L.dtOf (.dsl .request [e])
  externals : List ExternalKey
  hexternals : externals = L.externalsOf e
  owns : List OwnKey
  howns : owns = L.ownsOf e

def RequestKeys.of (L : Layout) (e : Ty) : RequestKeys L e := ⟨_, rfl, _, rfl, _, rfl⟩

theorem RequestKeys.mem_owns {L : Layout} {e : Ty} (K : RequestKeys L e) (k : Fin K.owns.length) :
    K.owns[k] ∈ L.ownsOf e := by
  rw [← K.howns]; exact List.getElem_mem k.2

/-- The fields of `e`'s first request kind, `(L.requestFields e).head?`, found without filtering every key. -/
def Layout.firstRequestFields (L : Layout) (e : Ty) : Option (List Ty) :=
  match L.externals.find? fun k => (Ty.same k.event e).isSome with
  | some k => some k.fields
  | none => (L.owns.find? fun k => (Ty.same k.event e).isSome).map (·.fields)

theorem Layout.firstRequestFields_eq (L : Layout) (e : Ty) : L.firstRequestFields e = (L.requestFields e).head? := by
  unfold Layout.firstRequestFields Layout.requestFields Layout.externalsOf Layout.ownsOf
  rw [← List.head?_filter, ← List.head?_filter]
  cases L.externals.filter (fun k => (Ty.same k.event e).isSome) <;> simp [List.head?_map]

@[reducible] def _root_.Tazuna.Ir.Ty.primSort? : Ty → Option SmtSort
  | .int | .point _ | .span | .dsl .fresh _ => some .int
  | .str => some .str
  | .bool | .dsl .rule _ => some .bool
  | .list _ | .tuple _ | .fn .. | .adt .. | .param _ | .bag _ | .table .. | .id | .dsl .. => none

theorem _root_.Tazuna.Ir.Ty.primSort?_none {t : Ty} (hi : t ≠ .int) (hdt : ∀ u, t ≠ .point u) (hs : t ≠ .str)
    (hp : ∀ u, t ≠ .dsl .fresh u) (hb : t ≠ .bool) (hsp : t ≠ .span) (hr : ∀ u, t ≠ .dsl .rule u := by simp) :
    t.primSort? = none := by
  match t with
  | .int => exact absurd rfl hi
  | .point u => exact absurd rfl (hdt u)
  | .str => exact absurd rfl hs
  | .bool => exact absurd rfl hb
  | .span => exact absurd rfl hsp
  | .list _ | .tuple _ | .fn .. | .adt .. | .param _ | .bag _ | .table .. | .id => rfl
  | .dsl k a => cases k <;> first | rfl | exact absurd rfl (hp a) | exact absurd rfl (hr a)

@[reducible] def Layout.sort (L : Layout) (t : Ty) : SmtSort :=
  match t.primSort? with
  | some s => s
  | none => .dt (L.dtOf t)

theorem Layout.dtOf_eq {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : L.dtOf t = d := by
  simp [Layout.dtOf, h]
@[simp] def Tm.ofFound {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) (x : Tm (.dt d))
    (hs : L.sort t = .dt (L.dtOf t) := by rfl) : Tm (L.sort t) :=
  x.cast (by rw [hs, Layout.dtOf_eq h])

structure ClosureCode where
  key : SiteKey
  env : List (Σ s, Tm s)

inductive DslCoding where
  | closure | name | nameEnsures | term

@[reducible] def DslCoding.Code (s : SmtSort) : DslCoding → Type
  | .closure => ClosureCode
  | .name => HandleName
  | .nameEnsures => HandleName × ClosureCode
  | .term => Tm s

def _root_.Tazuna.Ir.Dsl.coding : Dsl → DslCoding
  | .closure => .closure
  | .externalCommand | .command | .query | .ownCommand | .ownQuery | .callers => .name
  | .externalQuery => .nameEnsures
  | .spec | .service | .machine | .reaction | .external | .topic | .declared | .request | .subscription | .lateness
  | .anyService | .timers | .model | .scope | .values | .valuesFor | .budgets | .bounds | .bound | .deadline
  | .fresh | .requestClosure | .inputKind | .explore | .search | .rule => .term

abbrev DslCode (L : Layout) (k : Dsl) (a : List Ty) : Type := k.coding.Code (L.sort (.dsl k a))

/-- The encoder's monad: it builds into the table, and fails with the gaps it meets. -/
abbrev EncM := ExceptT EncodeGaps B

/-- What `x` builds, held without its run: a definition built once in the service's table. What it means comes from
`x`'s theorem, read through the environment's claim about that table. -/
abbrev DefOf {α : Type} (_ : EncM α) : Type := α

/-- `x` built, its gaps as a one-element list. -/
def singleB {α : Type} (x : EncM α) : B (Except (List EncodeGaps) α) := do pure (single (← x.run))

/-- Both built, or every gap of the two: each is built whether or not the other fails. -/
def bothAll {ε α β : Type} (x : B (Except (List ε) α)) (y : B (Except (List ε) β)) : B (Except (List ε) (α × β)) := do
  let a ← x
  pure (both a (← y))

/-- `f` built at each element given its membership, or every element's gaps. -/
def PerItem.ofMemAllB {ε α : Type} {β : α → Type} : {xs : List α} → ((x : α) → x ∈ xs → B (Except (List ε) (β x))) →
    B (Except (List ε) (PerItem β xs))
  | [], _ => pure (.ok .nil)
  | _ :: _, f => do
    let r ← bothAll (f _ List.mem_cons_self) (PerItem.ofMemAllB fun y hy => f y (List.mem_cons_of_mem _ hy))
    pure ((fun p => .cons p.1 p.2) <$> r)

mutual
@[reducible] def Code (L : Layout) : Ty → Type
  | .fn ps r => Codes L ps → EncM (Code L r × Tm .bool)
  | .dsl k a => DslCode L k a
  | .bool => Tm .bool
  | .int | .point _ | .span => Tm .int
  | .str => Tm .str
  | t => Tm (L.sort t)
def Codes (L : Layout) : List Ty → Type
  | [] => Unit
  | t :: ts => Code L t × Codes L ts
end

section
variable {L : Layout}

scoped notation:max "Enc " α:max => EncM (α × Tm SmtSort.bool)

/-- Each global's encoding, built once in the service's table. -/
def GlobalEncodings (L : Layout) : List Ty → Type
  | [] => Unit
  | t :: ts => Except EncodeGaps (Code L t × Tm .bool) × GlobalEncodings L ts

def tt : B (Tm .bool) := B.lit true

/-- Both computations, each run whether or not the other fails, so every independent gap is reported. -/
def bothB {α β : Type} (x : EncM α) (y : EncM β) : EncM (α × β) := ExceptT.mk do
  let a ← x.run
  let b ← y.run
  pure (bothE a b)

def placedB {α : Type} (pl : SpecPlace) (x : EncM α) : EncM α := ExceptT.mk do
  pure ((← x.run).mapError (EncodeGaps.at pl))

def gap {α : Type} (r : EncodeGap) : EncM α := throw (r : EncodeGaps)

def needB {α : Type} (r : EncodeGap) : Option α → EncM α
  | some a => pure a
  | none => gap r

def _root_.Tazuna.Ir.Ty.termCoded : Ty → Bool
  | .fn .. => false
  | .dsl k _ => match k.coding with
    | .term => true
    | .closure | .name | .nameEnsures => false
  | .list _ | .int | .str | .tuple _ | .adt .. | .param _ | .bag _ | .table .. | .point _ | .id | .span | .bool => true

theorem _root_.Tazuna.Ir.Ty.termCoded_of_isStructureFree : {t : Ty} → t.isStructureFree T = true → t.holdsFn T = false → t.termCoded = true
  | .fn .., _, h => by simp at h
  | .dsl k _, hd, _ => by simp at hd; subst hd; rfl
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl

theorem _root_.Tazuna.Ir.Ty.termCoded_of_comparable : {t : Ty} → t.comparable T = true → t.termCoded = true
  | .fn .., h => by simp at h
  | .dsl k _, h => by simp at h; subst h; rfl
  | .list _, _ | .int, _ | .str, _ | .tuple _, _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl

/-- A built-in's code at the place the spec names it: a gap its function meets when called names that place. -/
def Code.placed (pl : SpecPlace) : (t : Ty) → Code L t → Code L t
  | .fn .., f => fun xs => placedB pl (f xs)
  | _, c => c

def DslCoding.ofSorted? {s : SmtSort} : (c : DslCoding) → Tm s → Option (c.Code s)
  | .term, x => some x
  | .closure, _ | .name, _ | .nameEnsures, _ => none

def Code.ofSorted? : (t : Ty) → Tm (L.sort t) → Option (Code L t)
  | .fn .., _ => none
  | .dsl k _, x => k.coding.ofSorted? x
  | .list _, x | .tuple _, x | .adt .., x | .param _, x | .bag _, x | .table .., x | .id, x => some x
  | .bool, x => some x
  | .int, x | .point _, x | .span, x => some x
  | .str, x => some x

theorem Code.ofSorted?_isSome : (t : Ty) → t.termCoded = true → (x : Tm (L.sort t)) → (Code.ofSorted? t x).isSome
  | .fn .., h, _ => by simp [Ty.termCoded] at h
  | .dsl k _, h, _ => by cases k <;> simp_all [Ty.termCoded, Dsl.coding, Code.ofSorted?, DslCoding.ofSorted?] <;> rfl
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl

def Code.ofSorted (t : Ty) (x : Tm (L.sort t)) (h : t.termCoded = true := by rfl) : Code L t :=
  (Code.ofSorted? t x).get (Code.ofSorted?_isSome t h x)

theorem Code.ofSorted?_some {t : Ty} {x : Tm (L.sort t)} {h : t.termCoded = true} :
    Code.ofSorted? (L := L) t x = some (Code.ofSorted t x h) := by
  simp [Code.ofSorted]

def Codes.ofItems? : (ts : List Ty) → SlotItems (ts.map L.sort) → Option (Codes L ts)
  | [], () => some ()
  | t :: ts, (x, xs) => do pure ((← Code.ofSorted? t x), (← Codes.ofItems? ts xs))

def selItems (d k : Nat) (x : Tm (.dt d)) : (ts : List Ty) → Nat → B (SlotItems (ts.map L.sort))
  | [], _ => pure ()
  | _ :: ts, j => do pure ((← B.sel d k j x), (← selItems d k x ts (j + 1)))

def DslCoding.sorted? {s : SmtSort} : (c : DslCoding) → c.Code s → Option (Tm s)
  | .term, x => some x
  | .closure, _ | .name, _ | .nameEnsures, _ => none

def Code.sorted? : (t : Ty) → Code L t → Option (Tm (L.sort t))
  | .fn .., _ => none
  | .dsl k _, x => k.coding.sorted? x
  | .list _, x | .tuple _, x | .adt .., x | .param _, x | .bag _, x | .table .., x | .id, x => some x
  | .bool, x => some x
  | .int, x | .point _, x | .span, x => some x
  | .str, x => some x

def Codes.sorted? : (ts : List Ty) → Codes L ts → Option (List (Σ s, Tm s))
  | [], () => some []
  | t :: ts, (s, ss) => do pure (⟨L.sort t, ← Code.sorted? t s⟩ :: (← Codes.sorted? ts ss))

theorem Code.sorted?_isSome : (t : Ty) → t.termCoded = true → (c : Code L t) → (Code.sorted? t c).isSome
  | .fn .., h, _ => by simp [Ty.termCoded] at h
  | .dsl k _, h, _ => by cases k <;> first | rfl | simp_all [Ty.termCoded, Dsl.coding]
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .id, _, _ | .bool, _, _ | .point _, _, _ | .span, _, _ => rfl

def Code.sorted (t : Ty) (c : Code L t) (h : t.termCoded = true := by rfl) : Tm (L.sort t) :=
  (Code.sorted? t c).get (Code.sorted?_isSome t h c)

/-- The choice between two codes on a condition, for a type whose codes are terms; none for one whose are not. -/
def Code.ite? (t : Ty) (a b : Code L t) : Option (Tm .bool → B (Code L t)) :=
  if h : t.termCoded = true then
    some fun c => do pure (Code.ofSorted t (← B.ite c (Code.sorted t a h) (Code.sorted t b h)) h)
  else none

def Codes.append : {a b : List Ty} → Codes L a → Codes L b → Codes L (a ++ b)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, Codes.append xs ys)

def _root_.Tazuna.Ir.Var.code : {Γ : List Ty} → {t : Ty} → Var Γ t → Codes L Γ → Code L t
  | _ :: _, _, .here, (s, _) => s
  | _ :: _, _, .there v, (_, ss) => v.code ss

def _root_.Tazuna.Ir.Var.enc : {Γ : List Ty} → {t : Ty} → Var Γ t → GlobalEncodings L Γ → Enc (Code L t)
  | _ :: _, _, .here, (s, _) => ExceptT.mk (pure s)
  | _ :: _, _, .there v, (_, ss) => v.enc ss

def scaleT (t : Tm .int) (k : Int) : B (Tm .int) := fun st =>
  match st.get? t.id with
  | some ⟨.int n, _, _⟩ => B.int (n * k) st
  | _ => (do B.mul t (← B.int k)) st

def absT (a : Tm .int) : B (Tm .int) := do
  let z ← B.int 0
  B.ite (← B.lt a z) (← B.sub z a) a

/-- Gleam's `/`: truncating, and zero for a zero divisor. SMT-LIB's `div` is Euclidean, so it divides magnitudes. -/
def tdivT (x y : Tm .int) : B (Tm .int) := do
  let z ← B.int 0
  let q ← B.div (← absT x) (← absT y)
  B.ite (← B.eq y z) z (← B.ite (← B.eq (← B.lt x z) (← B.lt y z)) q (← B.sub z q))

/-- Gleam's `%`: the remainder takes the dividend's sign, and is zero for a zero divisor. -/
def tmodT (x y : Tm .int) : B (Tm .int) := do
  let z ← B.int 0
  let r ← B.mod (← absT x) (← absT y)
  B.ite (← B.eq y z) z (← B.ite (← B.lt x z) (← B.sub z r) r)

end

end Tazuna.Smt

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def lacks (T : TypeTable) (t : Ty) : EncodeGap := if t.sorted T then .layout (.type t) else .unencodable (.unsortable t)

def lacksKind (T : TypeTable) (name : String) (fields : List Ty) : EncodeGap :=
  if !(Ty.tuple fields).isStructureFree T then .unencodable (.function (.tuple fields))
  else if Ty.sorteds T fields then .layout (.externalKind name) else .unencodable (.unsortable (.tuple fields))

section
variable (L : Layout)

structure SortedLayout (T : TypeTable) : Prop where
  types : ∀ p ∈ L.types, p.1.sorted T = true
  externals : ∀ k ∈ L.externals, Ty.sorteds T k.fields = true ∧ (Ty.tuple k.fields).isStructureFree T = true
  owns : ∀ k ∈ L.owns, Ty.sorteds T k.fields = true ∧ (Ty.tuple k.fields).isStructureFree T = true


/-- Restriction: a layout sorted under a pushed table is sorted under the table before. -/
theorem SortedLayout.pull {T : TypeTable} {d : CheckedDecl T.size} (h : SortedLayout L (T.push d)) : SortedLayout L T where
  types p hp := Ty.sorted_pull d _ (h.types p hp)
  externals k hk := ⟨Ty.sorted_pull d (.tuple _) (h.externals k hk).1, Ty.isStructureFree_pull d _ (h.externals k hk).2⟩
  owns k hk := ⟨Ty.sorted_pull d (.tuple _) (h.owns k hk).1, Ty.isStructureFree_pull d _ (h.owns k hk).2⟩
end

def fieldT {s : SmtSort} (d j : Nat) (x : Tm (.dt d)) : Nat → Nat → B (Tm s)
  | k, 0 => B.sel d k j x
  | k, n + 1 => do B.ite (← B.is d k x) (← B.sel d k j x) (← fieldT d j x (k + 1) n)

section
variable (L : Layout)

def adtCtor (T : TypeTable) (i : Nat) (args : List Ty) (k : Nat) (fs : List (Σ s, Tm s)) :
    EncM (Tm (L.sort (.adt i args))) :=
  match h : L.find? (.adt i args) with
  | some (d, _) => do pure (Tm.ofFound h (← B.ctor d k fs))
  | none => gap (lacks T (.adt i args))

def ctorOf (T : TypeTable) : (t : Ty) → Nat → List (Σ s, Tm s) → EncM (Tm (L.sort t))
  | .adt i args, k, fs => adtCtor L T i args k fs
  | t, _, _ => gap (lacks T t)

def tupleD (T : TypeTable) (ts : List Ty) : Except EncodeGaps Nat :=
  match L.find? (.tuple ts) with
  | some (d, _) => .ok d
  | none => .error (lacks T (.tuple ts))

def need {α : Type} (r : EncodeGap) : Option α → Except EncodeGaps α
  | some a => .ok a
  | none => .error r

/-- `need` whose gap is built only when the value is missing. -/
def needLazy {α : Type} (r : Unit → EncodeGap) : Option α → Except EncodeGaps α
  | some a => .ok a
  | none => .error (r ())

theorem needLazy_eq {α : Type} (r : Unit → EncodeGap) (o : Option α) : needLazy r o = need (r ()) o := by
  cases o <;> rfl

abbrev Layout.findE (L : Layout) (T : TypeTable) (t : Ty) : Except EncodeGaps (Nat × Nat) := need (lacks T t) (L.find? t)

structure Found (L : Layout) (t : Ty) where
  d : Nat
  n : Nat
  h : L.find? t = some (d, n)

def Found.of (L : Layout) (T : TypeTable) (t : Ty) : Except EncodeGaps (Found L t) :=
  match h : L.find? t with
  | some (d, n) => .ok ⟨d, n, h⟩
  | none => .error (lacks T t)

abbrev Found.term {L : Layout} {t : Ty} (F : Found L t) (x : Tm (.dt F.d)) (hs : L.sort t = .dt (L.dtOf t) := by rfl) :
    Tm (L.sort t) :=
  Tm.ofFound F.h x hs

abbrev Found.view {L : Layout} {t : Ty} (F : Found L t) (x : Tm (L.sort t)) (hs : L.sort t = .dt (L.dtOf t) := by rfl) :
    Tm (.dt F.d) :=
  x.cast (by rw [hs, Layout.dtOf_eq F.h])

theorem Found.of_eq {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : Found.of L T t = .ok ⟨d, n, h⟩ := by
  unfold Found.of
  split
  · rename_i h'
    cases h.symm.trans h'
    rfl
  · simp_all

variable {L} in
abbrev Code.sortedE (t : Ty) (c : Code L t) : Except EncodeGaps (Tm (L.sort t)) :=
  need (.unencodable (.function t)) (Code.sorted? t c)

variable {L} in
theorem Code.sorted?_ofSorted {t : Ty} (ht : t.termCoded = true) (x : Tm (L.sort t)) :
    Code.sorted? t (Code.ofSorted t x ht) = some x := by
  have hd : ∀ {s : SmtSort} (cd : DslCoding) {y : Tm s} {c : cd.Code s}, cd.ofSorted? y = some c → cd.sorted? c = some y
    | _, .term, _, _, h => by cases h; rfl
    | _, .closure, _, _, h | _, .name, _, _, h | _, .nameEnsures, _, _, h => nomatch h
  have h := Code.ofSorted?_some (L := L) (t := t) (x := x) (h := ht)
  generalize Code.ofSorted t x ht = c at h ⊢
  cases t with
  | fn => simp [Code.ofSorted?] at h
  | dsl k _ => exact hd k.coding h
  | _ => cases h; rfl

variable {L} in
theorem Code.sorted?_eq {t : Ty} {c : Code L t} {h : t.termCoded = true} :
    Code.sorted? t c = some (Code.sorted t c h) :=
  (Option.some_get _).symm

mutual
def encodePat {t : Ty} {Δ : List Ty} : Pat T t Δ → Code L t → EncM (Tm .bool × Codes L Δ)
  | .wild, _ => do pure (← tt, ())
  | .bind, s => do pure (← tt, (s, ()))
  | .int n, s => do pure (← B.eq s (← B.int n), ())
  | .str lit, s => do pure (← B.eq s (← B.str lit), ())
  | .bool b, s => do pure (← if b then pure s else B.not s, ())
  | @Pat.tuple _ ts _ ps, s => do
    let F ← Found.of L T (.tuple ts)
    let xs ← selItems F.d 0 (F.view s) ts 0
    let fs ← need (.unencodable (.function (.tuple ts))) (Codes.ofItems? ts xs)
    encodePats ps fs
  | @Pat.ctor _ i args _ v ps, s => do
    let F ← Found.of L T (.adt i args)
    let a := (TypeDecl.altsAt T i args).get v
    let xs ← selItems F.d v (F.view s) a.tys 0
    let fs ← need (.unencodable (.function (.tuple a.tys))) (Codes.ofItems? a.tys xs)
    let (m', δ) ← encodePats ps fs
    pure (← B.andT (← B.is F.d v (F.view s)) m', δ)
  | .as p, s => do
    let (m, δ) ← encodePat p s
    pure (m, Codes.append δ (s, ()))
def encodePats {ts : List Ty} {Δ : List Ty} : Pats T ts Δ → Codes L ts → EncM (Tm .bool × Codes L Δ)
  | .nil, () => do pure (← tt, ())
  | .cons p ps, (s, ss) => do
    let (m1, δ1) ← encodePat p s
    let (m2, δ2) ← encodePats ps ss
    pure (← B.andT m1 m2, Codes.append δ1 δ2)
end

/-- The builders `f` gives for each of `xs`, run left to right; none where `f` gives none for one. -/
def mapMemP {α β : Type} : (xs : List α) → ((x : α) → x ∈ xs → Option (B β)) → Option (B (List β))
  | [], _ => some (pure [])
  | x :: xs, f => do
    let b ← f x List.mem_cons_self
    let bs ← mapMemP xs fun y h => f y (List.mem_cons_of_mem _ h)
    pure do
      let y ← b
      let ys ← bs
      pure (y :: ys)

/-- A collection whose `n` slots are all free and hold `xs`. -/
def freeSlotsTerm {ss : List SmtSort} (d dt : Nat) (n : Nat) (xs : SlotItems ss) : B (Tm (.dt d)) := do
  let ff ← B.lit false
  slotsTerm d dt (List.replicate n (ff, xs))

section
variable (dsl : (k : Dsl) → (a : List Ty) → Option (B (Tm (L.sort (.dsl k a)))))

/-- A default value's term of each type, a declared type's by its first variant; none for a type the layout gives no
default, which is decided before anything is built. -/
def defaultWith (T : TypeTable) : (t : Ty) → Option (B (Tm (L.sort t)))
  | .int | .point _ | .span => some (B.int 0)
  | .bool => some (B.lit false)
  | .str => some (B.str (str! ""))
  | .adt i a => do
    let _ ← L.find? (.adt i a)
    let fs ← onFirst (some (pure [])) (TypeDecl.altsAt T i a) fun a0 _ =>
      mapMemP a0.tys fun u _ => (defaultWith T u).map fun b => do pure ⟨L.sort u, ← b⟩
    pure do B.ctor (L.dtOf (.adt i a)) 0 (← fs)
  | .tuple ts => do
    let _ ← L.find? (.tuple ts)
    let fs ← mapMemP ts fun u _ => (defaultWith T u).map fun b => do pure ⟨L.sort u, ← b⟩
    pure do B.ctor (L.dtOf (.tuple ts)) 0 (← fs)
  | .id => (L.find? .id).map fun _ => do
    B.ctor (L.dtOf .id) 0 [⟨.int, ← B.int 0⟩, ⟨.str, ← B.str (str! "")⟩]
  | .bag t => do
    let (_, n, dt) ← L.coll? (.bag t) [t]
    let e ← defaultWith T t
    pure do freeSlotsTerm (ss := [L.sort t]) (L.dtOf (.bag t)) dt n (← e, ())
  | .table k v => do
    let (_, n, dt) ← L.coll? (.table k v) [k, v]
    let ek ← defaultWith T k
    let ev ← defaultWith T v
    pure do freeSlotsTerm (ss := [L.sort k, L.sort v]) (L.dtOf (.table k v)) dt n (← ek, ← ev, ())
  | .list t => do
    let (_, n, dt) ← L.coll? (.list t) [t]
    let e ← defaultWith T t
    pure do freeSlotsTerm (ss := [L.sort t]) (L.dtOf (.list t)) dt n (← e, ())
  | .dsl k a => dsl k a
  | .fn .. | .param _ => none
termination_by t => t.size T

def defaultsWith (T : TypeTable) (ts : List Ty) : Option (B (List (Σ s, Tm s))) :=
  mapMemP ts fun u _ => (defaultWith L dsl T u).map fun b => do pure ⟨L.sort u, ← b⟩

end

def freshDefault : (k : Dsl) → (a : List Ty) → Option (B (Tm (L.sort (.dsl k a))))
  | .fresh, _ => some (B.int 0)
  | .rule, _ => some (B.lit false)
  | _, _ => none

def requestDefault (T : TypeTable) (e : Ty) : Option (B (Tm (L.sort (.dsl .request [e])))) := do
  let _ ← L.find? (.dsl .request [e])
  match L.firstRequestFields e with
  | none => some (B.ctor (L.dtOf (.dsl .request [e])) 0 [])
  | some fs => (defaultsWith L (freshDefault L) T fs).map fun b => do B.ctor (L.dtOf (.dsl .request [e])) 0 (← b)

def defaultT (T : TypeTable) : (t : Ty) → Option (B (Tm (L.sort t))) :=
  defaultWith L (fun
    | .request, [e] => requestDefault L T e
    | .fresh, _ => some (B.int 0)
    | .rule, _ => some (B.lit false)
    | _, _ => none) T

def collD (T : TypeTable) (c : Ty) (item : List Ty) : Except EncodeGaps (Nat × Nat × Nat) := need (lacks T c) (L.coll? c item)

def defaultsS (T : TypeTable) : (item : List Ty) → Option (B (SlotItems (item.map L.sort)))
  | [] => some (pure ())
  | t :: ts => do
    let b ← defaultT L T t
    let bs ← defaultsS T ts
    pure do
      let x ← b
      let xs ← bs
      pure (x, xs)

/-- A builder decided before anything is built, read as a gap where there is none. -/
def needO {α : Type} (r : EncodeGap) : Option (B α) → EncM α
  | some b => do pure (← b)
  | none => gap r

def defaultItems (T : TypeTable) (item : List Ty) : EncM (SlotItems (item.map L.sort)) :=
  needO (lacks T (.tuple item)) (defaultsS L T item)

def emptySlots (T : TypeTable) (item : List Ty) (n : Nat) : EncM (List (Slot (item.map L.sort))) := do
  let xs ← defaultItems L T item
  pure (List.replicate n (← B.lit false, xs))

def collOf (T : TypeTable) (c : Ty) (item : List Ty) (S : List (Slot (item.map L.sort)))
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) :
    EncM (Tm (L.sort c) × Tm .bool) := do
  let (d, n, dt) ← collD L T c item
  let dflt ← defaultItems L T item
  let rs ← resizeSlots d dt dflt n S
  pure ((← slotsTerm (L.dtOf c) dt rs.1).cast hs.symm, rs.2)

variable {L} in
def slotApply {ps : List Ty} {r : Ty} (f : Codes L ps → EncM (Code L r × Tm .bool)) (xs : SlotItems (ps.map L.sort)) :
    EncM (Code L r × Tm .bool) := do
  f (← need (.unencodable (.function (.tuple ps))) (Codes.ofItems? ps xs))

variable {L} in
def slotTerms {ps : List Ty} {r : Ty} {ss : List SmtSort} (f : Codes L ps → EncM (Code L r × Tm .bool))
    (S : List (Slot ss)) (hss : ps.map L.sort = ss := by rfl) : EncM (List (Tm (L.sort r) × Tm .bool)) :=
  S.mapM fun sl => do
    let (v, c) ← slotApply f (sl.2.cast hss.symm)
    pure (← Code.sortedE r v, c)

abbrev EqT (s : SmtSort) := Tm s → Tm s → B (Tm .bool)

def EqFns (L : Layout) : List Ty → Type
  | [] => Unit
  | t :: ts => EqT (L.sort t) × EqFns L ts

def EqFnss (L : Layout) : List (Alt Ty) → Type
  | [] => Unit
  | a :: vs => EqFns L a.tys × EqFnss L vs

/-- The equalities of a tuple's items, each built by `f` (which may use the item's membership). -/
def EqFns.build {L : Layout} : (ts : List Ty) → ((t : Ty) → t ∈ ts → EncM (EqT (L.sort t))) → EncM (EqFns L ts)
  | [], _ => pure ()
  | t :: ts, f => do pure ((← f t List.mem_cons_self), (← EqFns.build ts fun u h => f u (List.mem_cons_of_mem _ h)))

/-- The equalities of each variant's fields, each variant's built by `f`. -/
def EqFnss.build {L : Layout} : (vs : List (Alt Ty)) → ((a : Alt Ty) → a ∈ vs → EncM (EqFns L a.tys)) →
    EncM (EqFnss L vs)
  | [], _ => pure ()
  | a :: vs, f => do pure ((← f a List.mem_cons_self), (← EqFnss.build vs fun b h => f b (List.mem_cons_of_mem _ h)))

def keepQs {sk sv : SmtSort} (eq : EqT sk) (key : Tm sk) (S : List (Slot [sk, sv])) : B (List (Tm .bool)) :=
  B.mapL (fun (_, xs) => do B.not (← B.or (← eq key xs.1) (← eq xs.1 key))) S

def putSlots {sk sv : SmtSort} (eq : EqT sk) (S : List (Slot [sk, sv])) (k : Tm sk) (v : Tm sv) :
    B (List (Slot [sk, sv]) × Tm .bool) := do
  let (S', p) ← insertSlots (k, v, ()) (← B.lit true) (← filterSlots S (← keepQs eq k S))
  pure (S', ← B.not p)

/-- `f`'s value at every element of `xs`, with its proof, or the gap `g` names at the first element without one. -/
def needAll {α : Type} {β : α → Type} (g : α → EncodeGap) (f : (x : α) → Option (β x)) (xs : List α) :
    Except EncodeGaps (∀ x ∈ xs, {b : β x // f x = some b}) :=
  match h : xs.find? fun x => (f x).isNone with
  | some x => .error (g x)
  | none => .ok fun x hx =>
    ⟨(f x).get (Option.isSome_iff_ne_none.2 (by simpa using List.find?_eq_none.1 h x hx)), (Option.some_get _).symm⟩

theorem needAll_of {α : Type} {β : α → Type} {g : α → EncodeGap} {f : (x : α) → Option (β x)} {xs : List α}
    (h : ∀ x ∈ xs, (f x).isSome = true) : ∃ r, needAll g f xs = .ok r := by
  unfold needAll
  split
  · rename_i x hx
    have hs := h x (List.mem_of_find?_eq_some hx)
    have := List.find?_some hx
    simp_all
  · exact ⟨_, rfl⟩

def iteSlots {ss : List SmtSort} (f : Tm .bool) (T S : List (Slot ss)) : B (List (Slot ss)) :=
  B.mapL (fun (a, b) => do pure (← B.ite f a.1 b.1, ← SlotItems.ite f a.2 b.2)) (List.zip T S)

def putFrom {sk sv : SmtSort} (eq : EqT sk) (d dt dp : Nat) :
    List (Slot [sk, sv]) → List (Slot [.dt dp]) → B (List (Slot [sk, sv]) × Tm .bool)
  | S, [] => do pure (S, ← tt)
  | S, (f, xs) :: P => do
    let (S', c) ← putSlots eq S (← B.sel dp 0 0 xs.1) (← B.sel dp 0 1 xs.1)
    let T ← iteSlots f S' S
    let (S'', c') ← putFrom eq d dt dp (← slotsOf d dt T.length [sk, sv] (← slotsTerm d dt T)) P
    pure (S'', ← B.andT (← B.ite f c (← tt)) c')

def listOf (T : TypeTable) (t : Ty) (items : List (Tm (L.sort t))) : EncM (Tm (L.sort (.list t)) × Tm .bool) := do
  let (_, n, dt) ← collD L T (.list t) [t]
  let dflt ← needO (lacks T t) (defaultT L T t)
  if items.length ≤ n then
    let tr ← B.lit true
    let ff ← B.lit false
    pure (← slotsTerm (ss := [L.sort t]) (L.dtOf (.list t)) dt (items.map ((tr, ·, ())) ++
      List.replicate (n - items.length) (ff, dflt, ())), ← tt)
  else pure (← slotsTerm (ss := [L.sort t]) (L.dtOf (.list t)) dt [], ← B.lit false)

def hitQs {s : SmtSort} {ss : List SmtSort} (eq : EqT s) (key : Tm s) (S : List (Slot (s :: ss))) :
    B (List (Tm .bool)) :=
  B.mapL (fun sl => eq key sl.2.1) S

def lookupT {sk sv : SmtSort} (eq : EqT sk) (key : Tm sk) (dv : Tm sv) (S : List (Slot [sk, sv])) :
    B (Tm .bool × Tm sv) := do
  let qs ← hitQs eq key S
  pure (← anySlotT S qs, ← pickT dv (List.zipWith (fun sl q => (sl.1, q, sl.2.2.1)) S qs))

def countEqT {s : SmtSort} (eq : EqT s) (x : Tm s) (S : List (Slot [s])) : B (Tm .int) := do
  countT S (← hitQs eq x S)

def bagEqT {s : SmtSort} (eq : EqT s) (A B' : List (Slot [s])) : B (Tm .bool) := do
  B.and (← B.eq (← sizeT A) (← sizeT B'))
    (← allSlotT A (← B.mapL (fun sl => do B.eq (← countEqT eq sl.2.1 A) (← countEqT eq sl.2.1 B')) A))

def tableEqT {sk sv : SmtSort} (keq : EqT sk) (eq : EqT sv) (dv : Tm sv) (A B' : List (Slot [sk, sv])) : B (Tm .bool) := do
  B.and (← B.eq (← sizeT A) (← sizeT B'))
    (← allSlotT A (← B.mapL (fun sl => do
      let (hit, v) ← lookupT keq sl.2.1 dv B'
      B.and hit (← eq sl.2.2.1 v)) A))

def nthT {s : SmtSort} (dv : Tm s) (k : Nat) : Tm .int → List (Slot [s]) → B (Tm s)
  | _, [] => pure dv
  | r, (f, xs) :: S => do
    let here ← B.and f (← B.eq r (← B.int k))
    let r' ← B.add r (← oneIf f)
    B.ite here xs.1 (← nthT dv k r' S)

def listEqT {s : SmtSort} (eq : EqT s) (dv : Tm s) (A B' : List (Slot [s])) : B (Tm .bool) := do
  let n ← sizeT A
  let z ← B.int 0
  B.and (← B.eq n (← sizeT B')) (← B.allT (← B.mapL (fun k => do
    B.or (← B.not (← B.lt (← B.int (k : Nat)) n)) (← eq (← nthT dv k z A) (← nthT dv k z B'))) (List.range A.length)))

def fieldsEqT (d k : Nat) : Nat → (ts : List Ty) → EqFns L ts → Tm (.dt d) → Tm (.dt d) → B (Tm .bool)
  | _, [], _, _, _ => B.lit true
  | j, _ :: ts, (f, fs), x, y => do
    B.and (← f (← B.sel d k j x) (← B.sel d k j y)) (← fieldsEqT d k (j + 1) ts fs x y)

def altsEqT (d : Nat) : Nat → (vs : List (Alt Ty)) → EqFnss L vs → Tm (.dt d) → Tm (.dt d) → B (Tm .bool)
  | _, [], _, _, _ => B.lit false
  | k, a :: vs, (fs, fss), x, y => do
    B.or (← B.and (← B.is d k x) (← B.and (← B.is d k y) (← fieldsEqT L d k 0 a.tys fs x y)))
      (← altsEqT d (k + 1) vs fss x y)

def eqFn (T : TypeTable) : (t : Ty) → EncM (EqT (L.sort t))
  | .int | .str | .point _ | .id | .span | .bool => pure B.eq
  | .dsl k a => if k == .fresh then pure B.eq else gap (EncodeGap.unencodable (.equality (.dsl k a)))
  | .tuple ts => if Ty.eqables T ts then pure B.eq else do
    let F ← Found.of L T (.tuple ts)
    let fs ← EqFns.build ts fun u _ => eqFn T u
    pure fun x y => fieldsEqT L F.d 0 0 ts fs (F.view x) (F.view y)
  | .adt i a => if (Ty.adt i a).eqable T then pure B.eq else do
    let F ← Found.of L T (.adt i a)
    let fss ← EqFnss.build (TypeDecl.altsAt T i a) fun a0 _ => EqFns.build a0.tys fun u _ => eqFn T u
    pure fun x y => altsEqT L F.d 0 _ fss (F.view x) (F.view y)
  | .bag a => do
    let (_, n, dt) ← collD L T (.bag a) [a]
    let f ← eqFn T a
    pure fun x y => do
      bagEqT f (← slotsOf (L.dtOf (.bag a)) dt n [L.sort a] x) (← slotsOf (L.dtOf (.bag a)) dt n [L.sort a] y)
  | .table k v => do
    let (_, n, dt) ← collD L T (.table k v) [k, v]
    let dv ← needO (lacks T v) (defaultT L T v)
    let kf ← eqFn T k
    let f ← eqFn T v
    pure fun x y => do
      tableEqT kf f dv (← slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] x)
        (← slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] y)
  | .list a => do
    let (_, n, dt) ← collD L T (.list a) [a]
    let dv ← needO (lacks T a) (defaultT L T a)
    let f ← eqFn T a
    pure fun x y => do
      listEqT f dv (← slotsOf (L.dtOf (.list a)) dt n [L.sort a] x) (← slotsOf (L.dtOf (.list a)) dt n [L.sort a] y)
  | t@(.fn ..) | t@(.param _) => gap (EncodeGap.unencodable (.equality t))
termination_by t => t.size T

def eqCode (T : TypeTable) (t : Ty) (x y : Code L t) : EncM (Tm .bool) := do
  let f ← eqFn L T t
  f (← Code.sortedE t x) (← Code.sortedE t y)

def lookupCode (T : TypeTable) (k v : Ty) (t : Tm (L.sort (.table k v))) (key : Tm (L.sort k)) :
    EncM (Tm .bool × Tm (L.sort v)) := do
  let (_, n, dt) ← collD L T (.table k v) [k, v]
  let eq ← eqFn L T k
  let dv ← needO (lacks T v) (defaultT L T v)
  lookupT eq key dv (← slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] t)

def encodeBin {a b c : Ty} : BinOp T a b c → Code L a → Code L b → EncM (Code L c)
  | .add, x, y => B.add x y
  | .sub, x, y => B.sub x y
  | .mul, x, y => B.mul x y
  | .div, x, y => tdivT x y
  | .mod, x, y => tmodT x y
  | .lt, x, y => B.lt x y
  | .le, x, y => B.le x y
  | .gt, x, y => B.lt y x
  | .ge, x, y => B.le y x
  | .and, x, y => B.and x y
  | .or, x, y => B.or x y
  | .concat, x, y => B.cat x y
  | @BinOp.eq _ t _, x, y => eqCode L T t x y
  | @BinOp.ne _ t _, x, y => do B.not (← eqCode L T t x y)

def pickCode (T : TypeTable) (lt : Tm .int → Tm .int → B (Tm .bool)) (a : Ty) (b : Tm (L.sort (.bag a)))
    (f : Codes L [a] → EncM (Code L .int × Tm .bool)) :
    EncM (Tm (L.sort (Ty.result a Ty.pickError)) × Tm .bool) := do
  let (_, n, dt) ← collD L T (.bag a) [a]
  let S ← slotsOf (L.dtOf (.bag a)) dt n [L.sort a] b
  let R ← slotTerms f S
  let ks := R.map fun r => (r.1 : Tm .int)
  let ws ← B.mapL (fun k => do
    B.eq (← countT S (← B.mapL (fun k' => do B.not (← lt k k')) ks)) (← B.int 1)) ks
  let dv ← needO (lacks T a) (defaultT L T a)
  let found ← ctorOf L T (Ty.result a Ty.pickError) 0
    [⟨_, ← pickT dv (List.zipWith (fun sl w => (sl.1, w, sl.2.1)) S ws)⟩]
  let tie ← ctorOf L T (Ty.result a Ty.pickError) 1 [⟨_, ← ctorOf L T Ty.pickError 1 []⟩]
  let empty ← ctorOf L T (Ty.result a Ty.pickError) 1 [⟨_, ← ctorOf L T Ty.pickError 0 []⟩]
  let tr ← B.lit true
  pure (← B.ite (← anySlotT S ws) found (← B.ite (← anySlotT S (S.map fun _ => tr)) tie empty),
    ← allSlotT S (R.map (·.2)))

def externalT (T : TypeTable) (key : ExternalKey) (payload : Tm (L.sort key.payload)) (ens response : List (Σ s, Tm s)) :
    EncM (Tm (L.sort (.dsl .request [key.event]))) := do
  let F ← Found.of L T (.dsl .request [key.event])
  let k ← needLazy (fun _ => lacksKind T key.name.name key.fields) ((L.externalsOf key.event).findIdx? (· == key))
  let de ← tupleD L T key.ensures.keyΓ
  let da ← tupleD L T key.response.Γ
  pure (F.term (← B.ctor F.d k [⟨_, payload⟩, ⟨_, ← B.ctor de 0 ens⟩, ⟨_, ← B.ctor da 0 response⟩]))

def ownT (T : TypeTable) (key : OwnKey) (payload : Tm (L.sort key.payload)) (response : List (Σ s, Tm s)) :
    EncM (Tm (L.sort (.dsl .request [key.event]))) := do
  let F ← Found.of L T (.dsl .request [key.event])
  let k ← needLazy (fun _ => lacksKind T key.name.name key.fields) ((L.ownsOf key.event).findIdx? (· == key))
  let da ← tupleD L T key.response.Γ
  pure (F.term (← B.ctor F.d ((L.externalsOf key.event).length + k) [⟨_, payload⟩, ⟨_, ← B.ctor da 0 response⟩]))

/-- The slots of the bag `b` of the `i`-th type argument. -/
def bagSlots (T : TypeTable) (args : List Ty) (b : Tm (L.sort (.bag ((Ty.param 0).inst args)))) :
    EncM (List (Slot [L.sort ((Ty.param 0).inst args)])) := do
  let (_, n, dt) ← collD L T (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
  slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b

def tableSlots (T : TypeTable) (k v : Ty) (t : Tm (L.sort (.table k v))) : EncM (List (Slot [L.sort k, L.sort v])) := do
  let (_, n, dt) ← collD L T (.table k v) [k, v]
  slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] t

def primCode (p : Prim) (lit : p.Lit) (args : List Ty) (h : p.ok T args = true) : Except EncodeGaps (Code L (p.ty.inst args)) :=
  match p, lit, args, h with
  | .length, _, _, _ => .ok fun (s, ()) => do pure (← B.len s, ← tt)
  | .dateFromEpochDay, _, _, _ => .ok fun (n, ()) => do pure (n, ← tt)
  | .dateAddDays, _, _, _ => .ok fun (d, n, ()) => do pure (← B.add d n, ← tt)
  | .dateDaysBetween, _, _, _ => .ok fun (a, b, ()) => do pure (← B.sub b a, ← tt)
  | .durationMilliseconds, _, _, _ => .ok fun (n, ()) => do pure (n, ← tt)
  | .durationSeconds, _, _, _ => .ok fun (n, ()) => do pure (← scaleT n 1000, ← tt)
  | .durationMinutes, _, _, _ => .ok fun (n, ()) => do pure (← scaleT n 60000, ← tt)
  | .durationHours, _, _, _ => .ok fun (n, ()) => do pure (← scaleT n 3600000, ← tt)
  | .durationAdd, _, _, _ => .ok fun (a, b, ()) => do pure (← B.add a b, ← tt)
  | .instantAdd, _, _, _ => .ok fun (d, n, ()) => do pure (← B.add d n, ← tt)
  | .instantDiff, _, _, _ => .ok fun (a, b, ()) => do pure (← B.sub b a, ← tt)
  | .instantIsBefore, _, _, _ => .ok fun (a, b, ()) => do pure (← B.lt a b, ← tt)
  | .instantIsAfter, _, _, _ => .ok fun (a, b, ()) => do pure (← B.lt b a, ← tt)
  | .require, _, args, _ => .ok fun (holds, rej, next, ()) => do
    let (v, c) ← next ()
    let r ← Code.sortedE _ rej
    let a := (Ty.param 0).inst args
    let e := (Ty.param 1).inst args
    let err ← ctorOf L T (Ty.result a e) 1 [⟨_, r⟩]
    pure (← B.ite holds v err, ← B.ite holds c (← tt))
  | .bagSize, _, args, _ => .ok fun (b, ()) => do
    pure (← sizeT (← bagSlots L T args b), ← tt)
  | .bagFilter, _, args, _ => .ok fun (b, f, ()) => do
    let S ← bagSlots L T args b
    let R ← slotTerms f S
    let (_, _, dt) ← collD L T (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    pure (← slotsTerm (L.dtOf (.bag ((Ty.param 0).inst args))) dt (← filterSlots S (R.map (·.1))),
      ← allSlotT S (R.map (·.2)))
  | .bagCount, _, args, _ => .ok fun (b, f, ()) => do
    let S ← bagSlots L T args b
    let R ← slotTerms f S
    pure (← countT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .bagSum, _, args, _ => .ok fun (b, f, ()) => do
    let S ← bagSlots L T args b
    let R ← slotTerms f S
    pure (← sumSlotT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .bagMap, _, args, _ => .ok fun (b, f, ()) => do
    let S ← bagSlots L T args b
    let R ← slotTerms f S
    let (r, c) ← collOf L T (.bag ((Ty.param 1).inst args)) [(Ty.param 1).inst args]
      (mapSlots (ss' := [L.sort ((Ty.param 1).inst args)]) (fun _ q => (q, ())) S (R.map (·.1)))
    pure (r, ← B.andT (← allSlotT S (R.map (·.2))) c)
  | .bagAny, _, args, _ => .ok fun (b, f, ()) => do
    let S ← bagSlots L T args b
    let R ← slotTerms f S
    pure (← anySlotT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .bagAll, _, args, _ => .ok fun (b, f, ()) => do
    let S ← bagSlots L T args b
    let R ← slotTerms f S
    pure (← allSlotT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .bagInsert, _, args, _ => .ok fun (b, x, ()) => do
    let xt ← Code.sortedE _ x
    let (S', p) ← insertSlots (xt, ()) (← B.lit true) (← bagSlots L T args b)
    let (_, _, dt) ← collD L T (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    pure (← slotsTerm (L.dtOf (.bag ((Ty.param 0).inst args))) dt S', ← B.not p)
  | .bagContains, _, args, _ => .ok fun (b, x, ()) => do
    let a := (Ty.param 0).inst args
    let eq ← eqFn L T a
    let xt ← Code.sortedE _ x
    let S ← bagSlots L T args b
    pure (← anySlotT S (← hitQs eq xt S), ← tt)
  | .bagMinBy, _, args, _ => .ok fun (b, f, ()) => pickCode L T (fun k k' => B.lt k k') ((Ty.param 0).inst args) b f
  | .bagMaxBy, _, args, _ => .ok fun (b, f, ()) => pickCode L T (fun k k' => B.lt k' k) ((Ty.param 0).inst args) b f
  | .tableNew, _, args, _ => .ok fun () => do
    let k := (Ty.param 0).inst args
    let v := (Ty.param 1).inst args
    let (_, n, dt) ← collD L T (.table k v) [k, v]
    pure (← slotsTerm (L.dtOf (.table k v)) dt (← emptySlots L T [k, v] n), ← tt)
  | .tableSize, _, args, _ => .ok fun (t, ()) => do
    pure (← sizeT (← tableSlots L T ((Ty.param 0).inst args) ((Ty.param 1).inst args) t), ← tt)
  | .tableFilter, _, args, _ => .ok fun (t, f, ()) => do
    let S ← tableSlots L T ((Ty.param 0).inst args) ((Ty.param 1).inst args) t
    let R ← slotTerms f S
    let (_, _, dt) ← collD L T (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      [(Ty.param 0).inst args, (Ty.param 1).inst args]
    pure (← slotsTerm (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt
      (← filterSlots S (R.map (·.1))), ← allSlotT S (R.map (·.2)))
  | .tableMap, _, args, _ => .ok fun (t, f, ()) => do
    let k := (Ty.param 0).inst args
    let S ← tableSlots L T k ((Ty.param 1).inst args) t
    let R ← slotTerms f S
    let (r, c) ← collOf L T (.table k ((Ty.param 2).inst args)) [k, (Ty.param 2).inst args]
      (mapSlots (ss := [L.sort k, L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort k, L.sort ((Ty.param 2).inst args)])
        (fun (x, _) q => (x, q, ())) S (R.map (·.1)))
    pure (r, ← B.andT (← allSlotT S (R.map (·.2))) c)
  | .tableKeys, _, args, _ => .ok fun (t, ()) => do
    let k := (Ty.param 0).inst args
    let S ← tableSlots L T k ((Ty.param 1).inst args) t
    let tr ← B.lit true
    collOf L T (.bag k) [k] (mapSlots (ss := [L.sort k, L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort k])
      (fun (x, _) _ => (x, ())) S (S.map fun _ => tr))
  | .tableValues, _, args, _ => .ok fun (t, ()) => do
    let v := (Ty.param 1).inst args
    let S ← tableSlots L T ((Ty.param 0).inst args) v t
    let tr ← B.lit true
    collOf L T (.bag v) [v] (mapSlots (ss := [L.sort ((Ty.param 0).inst args), L.sort v]) (ss' := [L.sort v])
      (fun (_, y, _) _ => (y, ())) S (S.map fun _ => tr))
  | .tableCount, _, args, _ => .ok fun (t, f, ()) => do
    let S ← tableSlots L T ((Ty.param 0).inst args) ((Ty.param 1).inst args) t
    let R ← slotTerms f S
    pure (← countT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .tableAny, _, args, _ => .ok fun (t, f, ()) => do
    let S ← tableSlots L T ((Ty.param 0).inst args) ((Ty.param 1).inst args) t
    let R ← slotTerms f S
    pure (← anySlotT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .tableAll, _, args, _ => .ok fun (t, f, ()) => do
    let S ← tableSlots L T ((Ty.param 0).inst args) ((Ty.param 1).inst args) t
    let R ← slotTerms f S
    pure (← allSlotT S (R.map (·.1)), ← allSlotT S (R.map (·.2)))
  | .tableRemove, _, args, _ => .ok fun (t, key, ()) => do
    let k := (Ty.param 0).inst args
    let (_, _, dt) ← collD L T (.table k ((Ty.param 1).inst args)) [k, (Ty.param 1).inst args]
    let eq ← eqFn L T k
    let kt ← Code.sortedE _ key
    let S ← tableSlots L T k ((Ty.param 1).inst args) t
    pure (← slotsTerm (L.dtOf (.table k ((Ty.param 1).inst args))) dt (← filterSlots S (← keepQs eq kt S)), ← tt)
  | .tableInsert, _, args, _ => .ok fun (t, key, val, ()) => do
    let k := (Ty.param 0).inst args
    let v := (Ty.param 1).inst args
    let (_, _, dt) ← collD L T (.table k v) [k, v]
    let eq ← eqFn L T k
    let kt ← Code.sortedE _ key
    let vt ← Code.sortedE _ val
    let (S', c) ← putSlots eq (← tableSlots L T k v t) kt vt
    pure (← slotsTerm (L.dtOf (.table k v)) dt S', c)
  | .bagFromList, _, args, _ => .ok fun (items, ()) => do
    let a := (Ty.param 0).inst args
    let (_, nl, dt) ← collD L T (.list a) [a]
    collOf L T (.bag a) [a] (← slotsOf (L.dtOf (.list a)) dt nl [L.sort a] items)
  | .tableFromList, _, args, _ => .ok fun (pairs, ()) => do
    let k := (Ty.param 0).inst args
    let v := (Ty.param 1).inst args
    let (d, n, dt) ← collD L T (.table k v) [k, v]
    let (_, nl, dtl) ← collD L T (.list (.tuple [k, v])) [.tuple [k, v]]
    let eq ← eqFn L T k
    let dp ← tupleD L T [k, v]
    let (S, c) ← putFrom eq d dt dp (← emptySlots L T [k, v] n)
      (← slotsOf (L.dtOf (.list (.tuple [k, v]))) dtl nl [.dt dp] pairs)
    pure (← slotsTerm (L.dtOf (.table k v)) dt S, c)
  | .tableGet, _, args, _ => .ok fun (t, key, ()) => do
    let v := (Ty.param 1).inst args
    let kt ← Code.sortedE _ key
    let (hit, found) ← lookupCode L T ((Ty.param 0).inst args) v t kt
    let ok ← ctorOf L T (Ty.result v Ty.nil) 0 [⟨_, found⟩]
    let nil ← ctorOf L T Ty.nil 0 []
    pure (← B.ite hit ok (← ctorOf L T (Ty.result v Ty.nil) 1 [⟨_, nil⟩]), ← tt)
  | .tableLookup, _, args, _ => .ok fun (t, key, rej, next, ()) => do
    let kt ← Code.sortedE _ key
    let (hit, found) ← lookupCode L T ((Ty.param 0).inst args) ((Ty.param 1).inst args) t kt
    let fc ← need (.unencodable (.function ((Ty.param 1).inst args))) (Code.ofSorted? ((Ty.param 1).inst args) found)
    let (r, c) ← next (fc, ())
    let rt ← Code.sortedE _ rej
    let a := (Ty.param 2).inst args
    let e := (Ty.param 3).inst args
    pure (← B.ite hit r (← ctorOf L T (Ty.result a e) 1 [⟨_, rt⟩]), ← B.ite hit c (← tt))
  | .fresh, _, _, _ => .ok fun (step, label, ()) => do
    let F ← Found.of L T .id
    pure (F.term (← B.ctor F.d 0 [⟨_, step⟩, ⟨_, label⟩]), ← tt)
  | .outsideId, _, _, _ => .ok fun (name, ()) => do
    let F ← Found.of L T .id
    pure (F.term (← B.ctor F.d 1 [⟨_, name⟩]), ← tt)
  | .externalCommand, n, _, _ => .ok fun () => do pure (n, ← tt)
  | .externalQuery, n, _, _ => .ok fun (ens, ()) => do pure ((n, ens), ← tt)
  | .requestExternalCommand, _, args, _ => .ok fun (name, payload, oa, ()) => do
    let it ← Code.sortedE _ payload
    let key : ExternalKey := ⟨(Ty.param 0).inst args, name, (Ty.param 1).inst args, (Ty.param 2).inst args,
      some ((Ty.param 3).inst args), .command, oa.key⟩
    pure (← externalT L T key it [] oa.env, ← tt)
  | .requestExternalQuery, _, args, _ => .ok fun ((name, ens), payload, oa, ()) => do
    let it ← Code.sortedE _ payload
    let key : ExternalKey := ⟨(Ty.param 0).inst args, name, (Ty.param 1).inst args, (Ty.param 2).inst args, none,
      .query ens.key, oa.key⟩
    pure (← externalT L T key it ens.env oa.env, ← tt)
  | .command, n, _, _ => .ok fun (_, _, _, _, ()) => do pure (n, ← tt)
  | .ownCommand, n, _, _ => .ok fun (_, _, _, ()) => do pure (n, ← tt)
  | .outside, _, _, _ => .ok fun _ => do pure ((⟨"", ""⟩ : HandleName), ← tt)
  | .rule, _, _, _ => .ok fun _ => do pure (← tt, ← tt)
  | .query, n, _, _ => .ok fun (_, _, _, ()) => do pure (n, ← tt)
  | .ownQuery, n, _, _ => .ok fun (_, _, ()) => do pure (n, ← tt)
  | .requestCommand, _, args, _ => .ok fun (name, payload, oa, ()) => do
    let it ← Code.sortedE _ payload
    let key : OwnKey := .command ((Ty.param 1).inst args) name ((Ty.param 2).inst args) ((Ty.param 3).inst args) oa.key
    pure (← ownT L T key it oa.env, ← tt)
  | .requestQuery, _, args, _ => .ok fun (name, payload, oa, ()) => do
    let it ← Code.sortedE _ payload
    let key : OwnKey := .query ((Ty.param 1).inst args) name ((Ty.param 2).inst args) ((Ty.param 3).inst args) oa.key
    pure (← ownT L T key it oa.env, ← tt)
  | p@.spec, _, _, _ | p@.service, _, _, _ | p@.anyService, _, _, _ | p@.machine, _, _, _ | p@.timers, _, _, _
  | p@.noTimers, _, _, _ | p@.lateByAtMost, _, _, _ | p@.unbounded, _, _, _ | p@.reaction, _, _, _ | p@.external, _, _, _
  | p@.topic, _, _, _ | p@.declareCommand, _, _, _ | p@.declareQuery, _, _, _ | p@.declareOwnCommand, _, _, _
  | p@.declareOwnQuery, _, _, _ | p@.declareTopic, _, _, _
  | p@.declareExternalCommand, _, _, _ | p@.declareExternalQuery, _, _, _ | p@.subscribe, _, _, _ | p@.model, _, _, _
  | p@.scope, _, _, _ | p@.explore, _, _, _ | p@.search, _, _, _ | p@.values, _, _, _ | p@.valuesFor, _, _, _ | p@.commandInput, _, _, _ | p@.queryInput, _, _, _ | p@.topicInput, _, _, _
  | p@.externalCommandInput, _, _, _ | p@.externalQueryInput, _, _, _ | p@.budgets, _, _, _
  | p@.bounds, _, _, _ | p@.bound, _, _, _ | p@.instancesBound, _, _, _ | p@.deadline, _, _, _
    => .error (EncodeGap.unencodable (.builtin p.sig.name))

variable {G : List Ty} (gs : GlobalEncodings L G)

mutual
def encode {Γ : List Ty} {t : Ty} : Expr T G Γ t → Codes L Γ → Enc (Code L t)
  | .int n, _ => do pure (← B.int n, ← tt)
  | .str s, _ => do pure (← B.str s, ← tt)
  | .bool b, _ => do pure (← B.lit b, ← tt)
  | .var v, σ => do pure (v.code σ, ← tt)
  | .global v, _ => v.enc gs
  | @ExprAt.ctor _ _ _ _ i args v es pl, σ => placedB pl do
    let (ss, c) ← encodes es σ
    let fs ← need (.unencodable (.function (.tuple ((TypeDecl.altsAt T i args).get v).tys))) (Codes.sorted? _ ss)
    pure (← adtCtor L T i args v.val fs, c)
  | @ExprAt.field _ _ _ _ i args ft _ k _ e pl, σ => placedB pl do
    let (x, c) ← encode e σ
    match h : L.find? (.adt i args) with
    | some (d, n) =>
      let F : Found L (.adt i args) := ⟨d, n, h⟩
      let r ← fieldT d k (F.view x) 0 ((TypeDecl.altsAt T i args).length - 1)
      pure (← need (.unencodable (.function ft)) (Code.ofSorted? ft r), c)
    | none => gap (lacks T (.adt i args))
  | @ExprAt.index _ _ _ _ ts e k pl, σ => placedB pl do
    let (x, c) ← encode e σ
    let F ← Found.of L T (.tuple ts)
    let r ← B.sel F.d 0 k.val (F.view x)
    pure (← need (.unencodable (.function (ts.get k))) (Code.ofSorted? (ts.get k) r), c)
  | @ExprAt.update _ _ _ _ i args fs _ e p pl, σ => placedB pl do
    let (x, c) ← encode e σ
    match h : L.find? (.adt i args) with
    | some (d, n) =>
      let (ys, c') ← encodePatch p σ d (Found.view ⟨d, n, h⟩ x) 0
      pure (Tm.ofFound h (← B.ctor d 0 ys), ← B.andT c c')
    | none => gap (lacks T (.adt i args))
  | .call f args, σ => do
    let ((sf, c1), (ss, c2)) ← bothB (encode f σ) (encodes args σ)
    let (r, c3) ← sf ss
    pure (r, ← B.andT c1 (← B.andT c2 c3))
  | .lam body, σ => do pure (fun xs => encode body (Codes.append xs σ), ← tt)
  | .let_ e body, σ => do
    let (s, c1) ← encode e σ
    let (r, c2) ← encode body (s, σ)
    pure (r, ← B.andT c1 c2)
  | .case e cs _ pl, σ => placedB pl do
    let (s, c1) ← encode e σ
    let (r, c2) ← encodeCase cs rfl σ s
    pure (r, ← B.andT c1 c2)
  | @ExprAt.list _ _ _ _ t items pl, σ => placedB pl do
    let (ss, c1) ← encodeItems items σ
    let ts ← ss.mapM fun s => (Code.sortedE t s : EncM _)
    let (r, c2) ← listOf L T t ts
    pure (r, ← B.andT c1 c2)
  | @ExprAt.tuple _ _ _ _ ts es pl, σ => placedB pl do
    let (ss, c) ← encodes es σ
    let fs ← need (.unencodable (.function (.tuple ts))) (Codes.sorted? _ ss)
    let F ← Found.of L T (.tuple ts)
    pure (F.term (← B.ctor F.d 0 fs), c)
  | .bin op l r pl, σ => placedB pl do
    let ((x, c1), (y, c2)) ← bothB (encode l σ) (encode r σ)
    pure (← encodeBin L op x y, ← B.andT c1 c2)
  | .not e, σ => do
    let (x, c) ← encode e σ
    pure (← B.not x, c)
  | .neg e, σ => do
    let (x, c) ← encode e σ
    pure (← B.sub (← B.int 0) x, c)
  | .prim p args h pl, _ => placedB pl.place do pure (Code.placed pl.place _ (← primCode L p pl.lit args h), ← tt)
  | @ExprAt.close _ _ _ _ Γ' _ site env _ _ _ _, σ => placedB site.place do
    let (ss, c) ← encodes env σ
    let ts ← need (.unencodable (.function (.tuple Γ'))) (Codes.sorted? _ ss)
    pure (⟨⟨site, Γ'⟩, ts⟩, c)
  | .closeRequest site .., _ => gap (EncodeGap.unencodable .requestClosure (some site.place))
def encodes {Γ : List Ty} {ts : List Ty} : Exprs T G Γ ts → Codes L Γ → Enc (Codes L ts)
  | .nil, _ => do pure ((), ← tt)
  | .cons e es, σ => do
    let ((s, c1), (ss, c2)) ← bothB (encode e σ) (encodes es σ)
    pure ((s, ss), ← B.andT c1 c2)
def encodeItems {Γ : List Ty} {t : Ty} : Items T G Γ t → Codes L Γ → Enc (List (Code L t))
  | .nil, _ => do pure ([], ← tt)
  | .cons e es, σ => do
    let ((s, c1), (ss, c2)) ← bothB (encode e σ) (encodeItems es σ)
    pure (s :: ss, ← B.andT c1 c2)
def encodePatch {Γ : List Ty} {ts : List Ty} : Patch T G Γ ts → Codes L Γ → (d : Nat) → Tm (.dt d) → Nat →
    Enc (List (Σ s, Tm s))
  | .nil, _, _, _, _ => do pure ([], ← tt)
  | @PatchAt.keep _ _ _ _ t _ rest, σ, d, x, j => do
    let (ys, c) ← encodePatch rest σ d x (j + 1)
    pure (⟨L.sort t, ← B.sel d 0 j x⟩ :: ys, c)
  | @PatchAt.set _ _ _ _ t _ e rest, σ, d, x, j => do
    let ((y, c1), (ys, c2)) ← bothB (do let (s, c1) ← encode e σ; pure (← Code.sortedE t s, c1))
      (encodePatch rest σ d x (j + 1))
    pure (⟨L.sort t, y⟩ :: ys, ← B.andT c1 c2)
def encodeClauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → Codes L Γ → Code L t →
    EncM (Option (Code L r × Tm .bool))
  | .nil, _, _ => pure none
  | .cons p body rest, σ, s => do
    let ((m, vb, cb), o) ← bothB (do
      let (m, δ) ← encodePat L p s
      let (vb, cb) ← encode body (Codes.append δ σ)
      pure (m, vb, cb)) (encodeClauses rest σ s)
    match o with
    | none => pure (some (vb, cb))
    | some (vr, cr) => pure (some (← (← needB (.unencodable (.function r)) (Code.ite? r vb vr)) m, ← B.ite m cb cr))
  | .guarded p g body rest, σ, s => do
    let ((m, (vg, cg), (vb, cb)), o) ← bothB (do
      let (m, δ) ← encodePat L p s
      let ((vg, cg), (vb, cb)) ← bothB (encode g (Codes.append δ σ)) (encode body (Codes.append δ σ))
      pure (m, (vg, cg), (vb, cb))) (encodeClauses rest σ s)
    match o with
    | none => pure (some (vb, ← B.andT cg cb))
    | some (vr, cr) =>
      pure (some (← (← needB (.unencodable (.function r)) (Code.ite? r vb vr)) (← B.and m vg),
        ← B.ite m (← B.andT cg (← B.ite vg cb cr)) cr))
def encodeCase {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → ne = true → Codes L Γ →
    Code L t → Enc (Code L r)
  | .nil, h, _, _ => nomatch h
  | .cons p body rest, _, σ, s => do
    let ((m, vb, cb), o) ← bothB (do
      let (m, δ) ← encodePat L p s
      let (vb, cb) ← encode body (Codes.append δ σ)
      pure (m, vb, cb)) (encodeClauses rest σ s)
    match o with
    | none => pure (vb, cb)
    | some (vr, cr) => pure (← (← needB (.unencodable (.function r)) (Code.ite? r vb vr)) m, ← B.ite m cb cr)
  | .guarded p g body rest, _, σ, s => do
    let ((m, (vg, cg), (vb, cb)), o) ← bothB (do
      let (m, δ) ← encodePat L p s
      let ((vg, cg), (vb, cb)) ← bothB (encode g (Codes.append δ σ)) (encode body (Codes.append δ σ))
      pure (m, (vg, cg), (vb, cb))) (encodeClauses rest σ s)
    match o with
    | none => pure (vb, ← B.andT cg cb)
    | some (vr, cr) =>
      pure (← (← needB (.unencodable (.function r)) (Code.ite? r vb vr)) (← B.and m vg),
        ← B.ite m (← B.andT cg (← B.ite vg cb cr)) cr)
end

theorem encodeClauses_case {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (cs : Clauses T G Γ t r sh ne)
    (h : ne = true) (σ : Codes L Γ) (s : Code L t) : encodeClauses L gs cs σ s = some <$> encodeCase L gs cs h σ s := by
  cases cs with
  | nil => cases h
  | cons p body rest =>
    simp only [encodeClauses, encodeCase, map_bind]
    congr; funext ⟨_, o⟩
    cases o <;> simp
  | guarded p g body rest =>
    simp only [encodeClauses, encodeCase, map_bind]
    congr; funext ⟨_, o⟩
    cases o <;> simp

end

/-- Each global's encoding, built in order into the table. -/
def _root_.Tazuna.Ir.Defs.encode (L : Layout) : {G : List Ty} → Defs T G → B (GlobalEncodings L G)
  | [], .nil => pure ()
  | _ :: _, .snoc defs _ body => do
    let gs ← defs.encode L
    pure ((← (Smt.encode L gs body ()).run), gs)


namespace Layout

theorem index_push (L : Layout) (t : Ty) (n : Nat) (h : ¬(L.find? t).isSome) (u : Ty) :
    (L.index.insert t (L.types.length, n))[u]? = Layout.findFrom u (L.types ++ [(t, n)]) 0 := by
  rw [Std.HashMap.getElem?_insert, Layout.findFrom_append, ← L.index_eq u]
  have h0 : Layout.findFrom t L.types 0 = none := Option.not_isSome_iff_eq_none.1 (L.find?_eq_findFrom t ▸ h)
  by_cases e : t = u
  · subst e
    simp [Layout.findFrom, Ty_same_rfl, L.index_eq t, h0]
  · have hs : (Ty.same t u).isSome = false := by
      cases hc : Ty.same t u with
      | none => rfl
      | some p => exact absurd p.down e
    simp [Layout.findFrom, hs, e]

def push (L : Layout) (t : Ty) (n : Nat := 0) : Layout :=
  if h : (L.find? t).isSome then L
  else { L with types := L.types ++ [(t, n)], index := L.index.insert t (L.types.length, n),
                index_eq := index_push L t n h }

section
variable (slots : Ty → Nat) (dsl : Layout → Dsl → List Ty → Layout)

/-- The layout with every type a value of `t` holds, `t` last; a declared type after its variants' field types. -/
def addTyWith (T : TypeTable) (L : Layout) : Ty → Layout
  | .tuple ts => (foldlMem ts L fun u _ L => addTyWith T L u).push (.tuple ts)
  | .adt i a =>
    (foldlMem (TypeDecl.altsAt T i a) L fun a0 _ L => foldlMem a0.tys L fun u _ L => addTyWith T L u).push (.adt i a)
  | .id => L.push .id
  | .list t => ((addTyWith T L t).push (.tuple [Ty.bool, t])).push (.list t) (slots (.list t))
  | .fn ps r => addTyWith T (foldlMem ps L fun u _ L => addTyWith T L u) r
  | .bag t => ((addTyWith T L t).push (.tuple [Ty.bool, t])).push (.bag t) (slots (.bag t))
  | .table k v =>
    (((addTyWith T (addTyWith T L k) v)).push (.tuple [Ty.bool, k, v])).push (.table k v) (slots (.table k v))
  | .dsl k a => dsl L k a
  | .int | .str | .point _ | .param _ | .span | .bool => L
termination_by t => t.size T

def addTysWith (T : TypeTable) (L : Layout) (ts : List Ty) : Layout := foldlMem ts L fun u _ L => addTyWith slots dsl T L u

def addTyssWith (T : TypeTable) (L : Layout) (vs : List (Alt Ty)) : Layout :=
  foldlMem vs L fun a _ L => addTysWith slots dsl T L a.tys

@[simp] theorem addTysWith_nil {T : TypeTable} {L : Layout} : addTysWith slots dsl T L [] = L := rfl
@[simp] theorem addTysWith_cons {T : TypeTable} {L : Layout} {t : Ty} {ts : List Ty} :
    addTysWith slots dsl T L (t :: ts) = addTysWith slots dsl T (addTyWith slots dsl T L t) ts := rfl
@[simp] theorem addTyssWith_nil {T : TypeTable} {L : Layout} : addTyssWith slots dsl T L [] = L := rfl
@[simp] theorem addTyssWith_cons {T : TypeTable} {L : Layout} {a : Alt Ty} {vs : List (Alt Ty)} :
    addTyssWith slots dsl T L (a :: vs) = addTyssWith slots dsl T (addTysWith slots dsl T L a.tys) vs := rfl

theorem addTyWith_tuple {T : TypeTable} {L : Layout} {ts : List Ty} :
    addTyWith slots dsl T L (.tuple ts) = (addTysWith slots dsl T L ts).push (.tuple ts) := by
  rw [addTyWith]; rfl
theorem addTyWith_adt {T : TypeTable} {L : Layout} {i : Nat} {a : List Ty} :
    addTyWith slots dsl T L (.adt i a) = (addTyssWith slots dsl T L (TypeDecl.altsAt T i a)).push (.adt i a) := by
  rw [addTyWith]; rfl
theorem addTyWith_fn {T : TypeTable} {L : Layout} {ps : List Ty} {r : Ty} :
    addTyWith slots dsl T L (.fn ps r) = addTyWith slots dsl T (addTysWith slots dsl T L ps) r := by
  rw [addTyWith]; rfl

def addRequest (T : TypeTable) (L : Layout) (e : Ty) : Layout :=
  ((L.requestFields e).foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L).push (.dsl .request [e])

def requestSlots (L : Layout) : Ty → Nat
  | .list (.dsl .request [e]) => if (L.requestFields e).isEmpty then 0 else slots (.list (.dsl .request [e]))
  | t => slots t

def addTys (T : TypeTable) (L : Layout) (ts : List Ty) : Layout :=
  addTysWith (requestSlots slots L) (fun L k a => match k, a with
    | .request, [e] => addRequest (requestSlots slots L) T L e | _, _ => L) T L ts

end

def sort? (L : Layout) (t : Ty) : Option SmtSort :=
  match t.primSort? with
  | some s => some s
  | none => (L.find? t).map fun (d, _) => .dt d

def datatype? (T : TypeTable) (L : Layout) : Ty × Nat → Option Datatype
  | (.tuple ts, _) => do pure ⟨[← ts.mapM L.sort?]⟩
  -- A datatype needs a constructor (SMT-LIB declares none without one), so a type without variants gets one that codes
  -- no value; so does the request datatype with no kind.
  | (.adt i a, _) => match TypeDecl.altsAt T i a with
    | [] => some ⟨[[]]⟩
    | vs => do pure ⟨← vs.mapM (·.tys.mapM L.sort?)⟩
  | (.id, _) => some ⟨[[.int, .str], [.str]]⟩
  | (.bag t, n) | (.list t, n) => do pure ⟨[List.replicate n (← L.sort? (.tuple [Ty.bool, t]))]⟩
  | (.table k v, n) => do pure ⟨[List.replicate n (← L.sort? (.tuple [Ty.bool, k, v]))]⟩
  | (.dsl .request [e], _) => match L.requestFields e with
    | [] => some ⟨[[]]⟩
    | fss => do pure ⟨← fss.mapM (·.mapM L.sort?)⟩
  | _ => none

def datatypes? (T : TypeTable) (L : Layout) : Option (List Datatype) := L.types.mapM (L.datatype? T)

end Layout


section
variable {G : List Ty}

mutual
def ExprAt.lits {Γ : List Ty} {t : Ty} : Expr T G Γ t → List (Ty × Nat)
  | .list items _ => (t, ItemsAt.len items) :: ItemsAt.lits items
  | .ctor _ es _ | .tuple es _ => ExprsAt.lits es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.lits e
  | .update _ e p _ => ExprAt.lits e ++ PatchAt.lits p
  | .call f args => ExprAt.lits f ++ ExprsAt.lits args
  | .let_ e body | .bin _ e body _ => ExprAt.lits e ++ ExprAt.lits body
  | .case e cs _ _ => ExprAt.lits e ++ ClausesAt.lits cs
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.lits env ++ ExprAt.lits body
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
def ExprsAt.lits {Γ : List Ty} {ts : List Ty} : Exprs T G Γ ts → List (Ty × Nat)
  | .nil => []
  | .cons e es => ExprAt.lits e ++ ExprsAt.lits es
def ItemsAt.lits {Γ : List Ty} {t : Ty} : Items T G Γ t → List (Ty × Nat)
  | .nil => []
  | .cons e es => ExprAt.lits e ++ ItemsAt.lits es
def ItemsAt.len {Γ : List Ty} {t : Ty} : Items T G Γ t → Nat
  | .nil => 0
  | .cons _ es => ItemsAt.len es + 1
def PatchAt.lits {Γ : List Ty} {ts : List Ty} : Patch T G Γ ts → List (Ty × Nat)
  | .nil => []
  | .keep rest => PatchAt.lits rest
  | .set e rest => ExprAt.lits e ++ PatchAt.lits rest
def ClausesAt.lits {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → List (Ty × Nat)
  | .nil => []
  | .cons _ body rest => ExprAt.lits body ++ ClausesAt.lits rest
  | .guarded _ g body rest => ExprAt.lits g ++ ExprAt.lits body ++ ClausesAt.lits rest
end

end

def litsC : Collect T (Ty × Nat) := fun _ e => ExprAt.lits e

def Ty.itemList : Ty → Option Ty
  | .list a => some (.list a)
  | .bag a => some (.list a)
  | .table k v => some (.list (.tuple [k, v]))
  | _ => none

def longestLit (lits : List (Ty × Nat)) (t : Ty) : Nat := match Ty.itemList t with
  | some l => lits.foldl (fun m (u, k) => if (Ty.same u l).isSome then max m k else m) 0
  | none => 0

/-- The length of each collection a value holds, with its type. -/
def Ty.sizes : (t : Ty) → t.den T → List (Ty × Nat)
  | .list t, xs => (.list t, (show List (t.den T) from xs).length) :: (show List (t.den T) from xs).flatMap (Ty.sizes t)
  | .bag t, xs => (.bag t, (show List (t.den T) from xs).length) :: (show List (t.den T) from xs).flatMap (Ty.sizes t)
  | .table k w, x => (.table k w, x.1.length) :: x.1.flatMap fun e => Ty.sizes k e.1 ++ Ty.sizes w e.2
  | .tuple ts, x => (Dens.mapMem ts x fun t _ y => Ty.sizes t y).flatten
  | .adt _ _, x =>
    let y := Alts.view (Adt.toAlts x)
    (Dens.mapMem _ y.2 fun t _ z => Ty.sizes t z).flatten
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => []
termination_by t => t.size T

def longestCap (caps : List (Ty × Nat)) (t : Ty) : Nat := match Ty.itemList t with
  | some _ => (caps.filter fun p => (Ty.same p.1 t).isSome).foldl (fun m p => max m p.2) 0
  | none => 0

theorem longestCap_ge_aux : (xs : List (Ty × Nat)) → (m : Nat) →
    m ≤ xs.foldl (fun m p => max m p.2) m ∧ ∀ p ∈ xs, p.2 ≤ xs.foldl (fun m p => max m p.2) m
  | [], m => ⟨Nat.le_refl m, by simp⟩
  | p :: xs, m => by
    obtain ⟨h1, h2⟩ := longestCap_ge_aux xs (max m p.2)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 q hq

theorem longestCap_ge {caps : List (Ty × Nat)} {t : Ty} {n : Nat} (ht : (Ty.itemList t).isSome = true) (h : (t, n) ∈ caps) :
    n ≤ longestCap caps t := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ht
  simp only [longestCap, hl]
  exact (longestCap_ge_aux _ 0).2 (t, n) (List.mem_filter.2 ⟨h, Ty_same_self t⟩)

def listSlots (base : Ty → Nat) (lits : List (Ty × Nat)) (t : Ty) : Nat := max (base t) (longestLit lits t)

end Tazuna.Smt
