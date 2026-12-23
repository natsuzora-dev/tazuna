import Tazuna.Semantics.Eval
import Tazuna.Smt.Slots
import Tazuna.Semantics.Sites
import Tazuna.Semantics.Bounded
import Tazuna.Smt.TyPredicates
import Std.Data.HashMap
import Tazuna.Smt.Errors

namespace Tazuna.Smt

variable {T : Ir.Signatures}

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
  | unencodable (l : Unencodable) (ref : Option NodeRef := none)
  | layout (g : LayoutGap)

/-- The gap with the construct whose encoding meets it, unless a construct inside already gave one. -/
def EncodeGap.at (pl : NodeRef) : EncodeGap → EncodeGap
  | .unencodable l none => .unencodable l (some pl)
  | g => g

/-- The gaps an encoding meets, at least one: the first, then those of the encodings beside it (`both`). -/
structure EncodeGaps where
  first : EncodeGap
  rest : List EncodeGap := []

instance : Coe EncodeGap EncodeGaps := ⟨fun r => ⟨r, []⟩⟩

def EncodeGaps.toList (g : EncodeGaps) : List EncodeGap := g.first :: g.rest

def EncodeGaps.at (pl : NodeRef) (g : EncodeGaps) : EncodeGaps :=
  ⟨EncodeGap.at pl g.first, g.rest.map (EncodeGap.at pl)⟩

structure Encoded (α : Type) where
  out : α
  cond : Tm .bool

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

def LayoutTypes.findFrom (t : Ty) : List (Ty × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (u, n) :: ts, d => if (Ty.same u t).isSome then some (d, n) else findFrom t ts (d + 1)

/-- The types that have a datatype, each after those its fields use, with the slots of its collections. -/
structure LayoutTypes where
  types : List (Ty × Nat) := []
  index : Std.HashMap Ty (Nat × Nat) := {}
  index_eq : ∀ t, index[t]? = LayoutTypes.findFrom t types 0 := by intro t; simp [LayoutTypes.findFrom]

/-- A service's layout: its datatypes, and the kinds of requests it makes, each with its event type. -/
structure Layout (T : Ir.Signatures) extends LayoutTypes where
  requests : List ((e : Ty) × RequestKind T e) := []
  written : Written := {}

instance : CoeOut (Layout T) LayoutTypes := ⟨Layout.toLayoutTypes⟩

/-- The datatypes as the layout of a service that makes no request: values of types that hold none are related to codes the
same way by every layout with these datatypes. -/
@[reducible] def LayoutTypes.bare (L : LayoutTypes) : Layout T := { toLayoutTypes := L }

/-- The kinds of the event type `e`, in the order of their constructors. -/
def Layout.requestsOf (L : Layout T) (e : Ty) : List (RequestKind T e) :=
  L.requests.filterMap fun ⟨u, k⟩ => (Ty.same u e).map fun ⟨h⟩ => h ▸ k

theorem Layout.mem_requestsOf {L : Layout T} {e : Ty} {k : RequestKind T e} : k ∈ L.requestsOf e ↔ ⟨e, k⟩ ∈ L.requests := by
  simp only [requestsOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, k'⟩, hm, hs⟩
    obtain ⟨⟨h⟩, -, hk⟩ := Option.map_eq_some_iff.1 hs
    cases h; cases hk; exact hm
  · exact fun h => ⟨_, h, by simp [Ty_same_rfl]⟩

def Layout.requestFields (L : Layout T) (e : Ty) : List (List Ty) := (L.requestsOf e).map (·.fields)

/-- The external kinds of the event type `e`. -/
def Layout.externalsOf (L : Layout T) (e : Ty) : List (ExternalKind T e) :=
  (L.requestsOf e).filterMap fun
    | .external k => some k
    | .own _ => none

theorem Layout.mem_externalsOf {L : Layout T} {e : Ty} {k : ExternalKind T e} :
    k ∈ L.externalsOf e ↔ .external k ∈ L.requestsOf e := by
  simp only [externalsOf, List.mem_filterMap]
  exact ⟨fun ⟨x, hx, he⟩ => by cases x <;> cases he; exact hx, fun h => ⟨_, h, rfl⟩⟩

/-- The own kinds of the event type `e`, each with its place, which is its constructor. -/
def Layout.ownsOf (L : Layout T) (e : Ty) : List (Nat × OwnKind T e) :=
  (L.requestsOf e).zipIdx.filterMap fun
    | (.own k, i) => some (i, k)
    | (.external _, _) => none

theorem Layout.mem_ownsOf {L : Layout T} {e : Ty} {i : Nat} {k : OwnKind T e} :
    (i, k) ∈ L.ownsOf e ↔ (L.requestsOf e)[i]? = some (.own k) := by
  simp only [ownsOf, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨x, j, hm, hs⟩
    have := List.mem_zipIdx_iff_getElem?.1 hm
    split at hs
    · rename_i he; cases he; cases hs; simpa using this
    · cases hs
  · exact fun h => ⟨.own k, i, List.mem_zipIdx_iff_getElem?.2 (by simpa using h), rfl⟩

theorem Layout.ownsOf_places (L : Layout T) (e : Ty) : (L.ownsOf e).Pairwise fun a b => a.1 ≠ b.1 := by
  refine List.Pairwise.filterMap _ (R := fun a b => a.2 ≠ b.2) (fun a b hab x hx y hy => ?_)
    (List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 (List.zipIdx_map_snd 0 _ ▸ List.nodup_range')))
  obtain ⟨a | a, i⟩ := a <;> obtain ⟨b | b, j⟩ := b <;> cases hx <;> cases hy
  exact hab

@[irreducible] def LayoutTypes.find? (L : LayoutTypes) (t : Ty) : Option (Nat × Nat) := L.index[t]?

theorem LayoutTypes.find?_eq_findFrom (L : LayoutTypes) (t : Ty) : L.find? t = LayoutTypes.findFrom t L.types 0 := by
  rw [LayoutTypes.find?]; exact L.index_eq t

theorem LayoutTypes.findFrom_append (t : Ty) : (xs ys : List (Ty × Nat)) → (d : Nat) →
    LayoutTypes.findFrom t (xs ++ ys) d = (LayoutTypes.findFrom t xs d).or (LayoutTypes.findFrom t ys (d + xs.length))
  | [], ys, d => by simp [LayoutTypes.findFrom]
  | (u, n) :: xs, ys, d => by
    simp only [List.cons_append, LayoutTypes.findFrom, List.length_cons]
    split
    · rfl
    · rw [LayoutTypes.findFrom_append t xs ys (d + 1)]; congr 2; omega

def LayoutTypes.coll? (L : LayoutTypes) (c : Ty) (item : List Ty) : Option (Nat × Nat × Nat) :=
  match L.find? c, L.find? (.tuple (Ty.bool :: item)) with
  | some (d, n), some (dt, _) => some (d, n, dt)
  | _, _ => none

theorem LayoutTypes.coll?_eq {L : LayoutTypes} {c : Ty} {item : List Ty} {d n dt : Nat} :
    L.coll? c item = some (d, n, dt) ↔ L.find? c = some (d, n) ∧ ∃ m, L.find? (.tuple (Ty.bool :: item)) = some (dt, m) := by
  unfold LayoutTypes.coll?
  split
  · rename_i d' n' dt' m' h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq, h1, h2]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, m', c, rfl⟩, fun ⟨⟨a, b⟩, _, c, _⟩ => ⟨a, b, c⟩⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff, not_and, not_exists]
    intro h1 m h2
    exact h _ _ _ _ h1 h2

theorem LayoutTypes.coll?_of {L : LayoutTypes} {c : Ty} {item : List Ty} {d n dt m : Nat} (h : L.find? c = some (d, n))
    (h' : L.find? (.tuple (Ty.bool :: item)) = some (dt, m)) : L.coll? c item = some (d, n, dt) :=
  LayoutTypes.coll?_eq.2 ⟨h, m, h'⟩

theorem LayoutTypes.coll?_det {L : LayoutTypes} {c : Ty} {item : List Ty} {d n dt d' n' dt' : Nat}
    (h : L.coll? c item = some (d, n, dt)) (h' : L.coll? c item = some (d', n', dt')) : d = d' ∧ n = n' ∧ dt = dt' := by
  rw [h] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩

theorem LayoutTypes.coll?_isSome {L : LayoutTypes} {c : Ty} {item : List Ty} :
    (L.coll? c item).isSome ↔ (L.find? c).isSome ∧ (L.find? (.tuple (Ty.bool :: item))).isSome := by
  unfold LayoutTypes.coll?
  split
  · simp_all
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, Option.isSome_iff_exists]
    rintro ⟨⟨d, n⟩, h1⟩ ⟨⟨dt, m⟩, h2⟩
    exact h _ _ _ _ h1 h2

theorem LayoutTypes.findFrom_eq (t : Ty) (ts : List (Ty × Nat)) (d : Nat) :
    LayoutTypes.findFrom t ts d =
      ((ts.zipIdx d).find? fun ((u, _), _) => (Ty.same u t).isSome).map fun ((_, n), d) => (d, n) := by
  induction ts generalizing d with
  | nil => rfl
  | cons x ts ih =>
    obtain ⟨u, n⟩ := x
    simp only [LayoutTypes.findFrom, List.zipIdx_cons, List.find?_cons]
    split <;> simp_all

theorem LayoutTypes.find?_eq (L : LayoutTypes) (t : Ty) :
    L.find? t = (L.types.zipIdx.find? fun ((u, _), _) => (Ty.same u t).isSome).map fun ((_, n), d) => (d, n) :=
  (L.find?_eq_findFrom t).trans (LayoutTypes.findFrom_eq t L.types 0)

def LayoutTypes.count (L : LayoutTypes) (t : Ty) : Nat :=
  match L.find? t with
  | some (_, n) => n
  | none => 0

def LayoutTypes.dtOf (L : LayoutTypes) (t : Ty) : Nat :=
  match L.find? t with
  | some (d, _) => d
  | none => L.types.length

/-- The request type of the event `e` in a layout: its datatype and its kinds, read once per service so that a step does
not filter the layout's kinds by `e`. -/
structure RequestKeys (L : Layout T) (e : Ty) where
  d : Nat
  hd : d = L.dtOf (.dsl .request [e])
  kinds : List (RequestKind T e)
  hkinds : kinds = L.requestsOf e
  owns : List (Nat × OwnKind T e)
  howns : owns = L.ownsOf e

def RequestKeys.of (L : Layout T) (e : Ty) : RequestKeys L e := ⟨_, rfl, _, rfl, _, rfl⟩

/-- The fields of `e`'s first request kind, found without reading the others. -/
def Layout.firstRequestFields (L : Layout T) (e : Ty) : Option (List Ty) :=
  L.requests.findSome? fun ⟨u, k⟩ => (Ty.same u e).map fun _ => k.fields

theorem Layout.firstRequestFields_eq (L : Layout T) (e : Ty) : L.firstRequestFields e = (L.requestFields e).head? := by
  unfold Layout.firstRequestFields Layout.requestFields Layout.requestsOf
  induction L.requests with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨u, k⟩ := x
    cases hs : Ty.same u e with
    | none => simpa [hs] using ih
    | some h => obtain ⟨rfl⟩ := h; simp [hs]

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

@[reducible] def LayoutTypes.sort (L : LayoutTypes) (t : Ty) : SmtSort :=
  match t.primSort? with
  | some s => s
  | none => .dt (L.dtOf t)

theorem LayoutTypes.dtOf_eq {L : LayoutTypes} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : L.dtOf t = d := by
  simp [LayoutTypes.dtOf, h]

/-- A kept function's code: its site, and the codes of what it captured. -/
structure ClosureCode (T : Ir.Signatures) (t : Ty) where
  site : SiteOf T t
  env : List (Σ s, Tm s)

inductive DslCoding where
  | closure | name | nameEnsures | term

/-- The code of the kept function a `Closure(t)` holds; the type has one argument, so no other list has a code. -/
@[reducible] def ClosureArg (T : Ir.Signatures) : List Ty → Type
  | [t] => ClosureCode T t
  | _ => Empty

/-- The code of the `ensures` an external query's handle holds. -/
@[reducible] def EnsuresArg (T : Ir.Signatures) : List Ty → Type
  | [i, o] => ClosureCode T (.fn [i, o] .bool)
  | _ => Empty

@[reducible] def DslCoding.Code (T : Ir.Signatures) (a : List Ty) (s : SmtSort) : DslCoding → Type
  | .closure => ClosureArg T a
  | .name => HandleName
  | .nameEnsures => HandleName × EnsuresArg T a
  | .term => Tm s

def _root_.Tazuna.Ir.Dsl.coding : Dsl → DslCoding
  | .closure => .closure
  | .externalCommand | .command | .query | .ownCommand | .ownQuery | .callers => .name
  | .externalQuery => .nameEnsures
  | .spec | .service | .machine | .reaction | .external | .topic | .declared | .request | .subscription | .lateness
  | .anyService | .timers | .model | .scope | .values | .valuesFor | .budgets | .bounds | .bound | .deadline
  | .fresh | .requestClosure | .inputKind | .explore | .search | .rule => .term

abbrev DslCode (L : Layout T) (k : Dsl) (a : List Ty) : Type := k.coding.Code T a (L.sort (.dsl k a))

section
variable {L : LayoutTypes}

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

end

def lacks (T : TypeTable) (t : Ty) : EncodeGap := if t.sorted T then .layout (.type t) else .unencodable (.unsortable t)

def lacksKind (T : TypeTable) (name : String) (fields : List Ty) : EncodeGap :=
  if Ty.sorteds T fields then .layout (.externalKind name) else .unencodable (.unsortable (.tuple fields))

/-- Every type of the layout has a sort under the table `T'`, and so have the fields of its requests, which are
structure-free under it. -/
structure SortedLayout (L : Layout T) (T' : TypeTable) : Prop where
  types : ∀ p ∈ L.types, p.1.sorted T' = true
  requests : ∀ k ∈ L.requests, Ty.sorteds T' k.2.fields = true ∧ (Ty.tuple k.2.fields).isStructureFree T' = true

/-- Restriction: a layout sorted under a pushed table is sorted under the table before. -/
theorem SortedLayout.pull {L : Layout T} {T' : TypeTable} {d : CheckedDecl T'.has} (h : SortedLayout L (T'.push d)) :
    SortedLayout L T' where
  types p hp := Ty.sorted_pull d _ (h.types p hp)
  requests k hk := ⟨Ty.sorted_pull d (.tuple _) (h.requests k hk).1, Ty.isStructureFree_pull d _ (h.requests k hk).2⟩

section
variable (L : LayoutTypes)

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

structure Found (L : LayoutTypes) (t : Ty) where
  d : Nat
  n : Nat
  h : L.find? t = some (d, n)

def Found.of (L : LayoutTypes) (T : TypeTable) (t : Ty) : Except EncodeGaps (Found L t) :=
  match h : L.find? t with
  | some (d, n) => .ok ⟨d, n, h⟩
  | none => .error (lacks T t)

abbrev Found.view {L : LayoutTypes} {t : Ty} (F : Found L t) (x : Tm (L.sort t)) (hs : L.sort t = .dt (L.dtOf t) := by rfl) :
    Tm (.dt F.d) :=
  x.cast (by rw [hs, LayoutTypes.dtOf_eq F.h])

theorem Found.of_eq {L : LayoutTypes} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : Found.of L T t = .ok ⟨d, n, h⟩ := by
  unfold Found.of
  split
  · rename_i h'
    cases h.symm.trans h'
    rfl
  · simp_all


def collD (T : TypeTable) (c : Ty) (item : List Ty) : Except EncodeGaps (Nat × Nat × Nat) := need (lacks T c) (L.coll? c item)

variable {L} in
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

end

namespace LayoutTypes

theorem index_push (L : LayoutTypes) (t : Ty) (n : Nat) (h : ¬(L.find? t).isSome) (u : Ty) :
    (L.index.insert t (L.types.length, n))[u]? = LayoutTypes.findFrom u (L.types ++ [(t, n)]) 0 := by
  rw [Std.HashMap.getElem?_insert, LayoutTypes.findFrom_append, ← L.index_eq u]
  have h0 : LayoutTypes.findFrom t L.types 0 = none := Option.not_isSome_iff_eq_none.1 (L.find?_eq_findFrom t ▸ h)
  by_cases e : t = u
  · subst e
    simp [LayoutTypes.findFrom, Ty_same_rfl, L.index_eq t, h0]
  · have hs : (Ty.same t u).isSome = false := by
      cases hc : Ty.same t u with
      | none => rfl
      | some p => exact absurd p.down e
    simp [LayoutTypes.findFrom, hs, e]

def push (L : LayoutTypes) (t : Ty) (n : Nat := 0) : LayoutTypes :=
  if h : (L.find? t).isSome then L
  else { L with types := L.types ++ [(t, n)], index := L.index.insert t (L.types.length, n),
                index_eq := index_push L t n h }

section
variable (slots : Ty → Nat) (dsl : LayoutTypes → Dsl → List Ty → LayoutTypes)

/-- The layout with every type a value of `t` holds, `t` last; a declared type after its variants' field types. -/
def addTyWith (T : TypeTable) (L : LayoutTypes) : Ty → LayoutTypes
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

def addTysWith (T : TypeTable) (L : LayoutTypes) (ts : List Ty) : LayoutTypes := foldlMem ts L fun u _ L => addTyWith slots dsl T L u

def addTyssWith (T : TypeTable) (L : LayoutTypes) (vs : List (Alt Ty)) : LayoutTypes :=
  foldlMem vs L fun a _ L => addTysWith slots dsl T L a.tys

@[simp] theorem addTysWith_nil {T : TypeTable} {L : LayoutTypes} : addTysWith slots dsl T L [] = L := rfl
@[simp] theorem addTysWith_cons {T : TypeTable} {L : LayoutTypes} {t : Ty} {ts : List Ty} :
    addTysWith slots dsl T L (t :: ts) = addTysWith slots dsl T (addTyWith slots dsl T L t) ts := rfl

@[simp] theorem addTyssWith_nil {T : TypeTable} {L : LayoutTypes} : addTyssWith slots dsl T L [] = L := rfl
@[simp] theorem addTyssWith_cons {T : TypeTable} {L : LayoutTypes} {a : Alt Ty} {vs : List (Alt Ty)} :
    addTyssWith slots dsl T L (a :: vs) = addTyssWith slots dsl T (addTysWith slots dsl T L a.tys) vs := rfl

theorem addTyWith_tuple {T : TypeTable} {L : LayoutTypes} {ts : List Ty} :
    addTyWith slots dsl T L (.tuple ts) = (addTysWith slots dsl T L ts).push (.tuple ts) := by
  rw [addTyWith]; rfl
theorem addTyWith_adt {T : TypeTable} {L : LayoutTypes} {n : TypeName} {a : List Ty} :
    addTyWith slots dsl T L (.adt n a) = (addTyssWith slots dsl T L (TypeDecl.altsAt T n a)).push (.adt n a) := by
  rw [addTyWith]; rfl
theorem addTyWith_fn {T : TypeTable} {L : LayoutTypes} {ps : List Ty} {r : Ty} :
    addTyWith slots dsl T L (.fn ps r) = addTyWith slots dsl T (addTysWith slots dsl T L ps) r := by
  rw [addTyWith]; rfl

variable (F : Ty → List (List Ty))

/-- The request type of the event `e`, whose constructors have the fields `F e`. -/
def addRequest (T : TypeTable) (L : LayoutTypes) (e : Ty) : LayoutTypes :=
  ((F e).foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L).push (.dsl .request [e])

def requestSlots : Ty → Nat
  | .list (.dsl .request [e]) => if (F e).isEmpty then 0 else slots (.list (.dsl .request [e]))
  | t => slots t

def addTys (T : TypeTable) (L : LayoutTypes) (ts : List Ty) : LayoutTypes :=
  addTysWith (requestSlots slots F) (fun L k a => match k, a with
    | .request, [e] => addRequest (requestSlots slots F) F T L e | _, _ => L) T L ts

end

def sort? (L : LayoutTypes) (t : Ty) : Option SmtSort :=
  match t.primSort? with
  | some s => some s
  | none => (L.find? t).map fun (d, _) => .dt d

def datatype? (F : Ty → List (List Ty)) (T : TypeTable) (L : LayoutTypes) : Ty × Nat → Option Datatype
  | (.tuple ts, _) => do pure ⟨[← ts.mapM L.sort?]⟩
  -- A datatype needs a constructor (SMT-LIB declares none without one), so a type without variants gets one that codes
  -- no value; so does the request datatype with no kind.
  | (.adt i a, _) => match TypeDecl.altsAt T i a with
    | [] => some ⟨[[]]⟩
    | vs => do pure ⟨← vs.mapM (·.tys.mapM L.sort?)⟩
  | (.id, _) => some ⟨[[.int, .str], [.str]]⟩
  | (.bag t, n) | (.list t, n) => do pure ⟨[List.replicate n (← L.sort? (.tuple [Ty.bool, t]))]⟩
  | (.table k v, n) => do pure ⟨[List.replicate n (← L.sort? (.tuple [Ty.bool, k, v]))]⟩
  | (.dsl .request [e], _) => match F e with
    | [] => some ⟨[[]]⟩
    | fss => do pure ⟨← fss.mapM (·.mapM L.sort?)⟩
  | _ => none


end LayoutTypes

/-- The layout's datatypes, declared under the table `T'`. -/
def Layout.datatypes? (L : Layout T) (T' : TypeTable) : Option (List Datatype) :=
  L.types.mapM (L.toLayoutTypes.datatype? L.requestFields T')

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

end Tazuna.Smt
