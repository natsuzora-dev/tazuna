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
  /-- `ref` is the construct the gap comes from, where it comes from one (`EncodeGap.at`). -/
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
/-- A hash of a type for `Layout.index`: a declared type by its name and arguments alone, so equal types hash alike and the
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

section
variable {L : Layout}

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
  if !(Ty.tuple fields).isStructureFree T then .unencodable (.function (.tuple fields))
  else if Ty.sorteds T fields then .layout (.externalKind name) else .unencodable (.unsortable (.tuple fields))

section
variable (L : Layout)

structure SortedLayout (T : TypeTable) : Prop where
  types : ∀ p ∈ L.types, p.1.sorted T = true
  externals : ∀ k ∈ L.externals, Ty.sorteds T k.fields = true ∧ (Ty.tuple k.fields).isStructureFree T = true
  owns : ∀ k ∈ L.owns, Ty.sorteds T k.fields = true ∧ (Ty.tuple k.fields).isStructureFree T = true

/-- Restriction: a layout sorted under a pushed table is sorted under the table before. -/
theorem SortedLayout.pull {T : TypeTable} {d : CheckedDecl T.has} (h : SortedLayout L (T.push d)) : SortedLayout L T where
  types p hp := Ty.sorted_pull d _ (h.types p hp)
  externals k hk := ⟨Ty.sorted_pull d (.tuple _) (h.externals k hk).1, Ty.isStructureFree_pull d _ (h.externals k hk).2⟩
  owns k hk := ⟨Ty.sorted_pull d (.tuple _) (h.owns k hk).1, Ty.isStructureFree_pull d _ (h.owns k hk).2⟩
end

section
variable (L : Layout)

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

structure Found (L : Layout) (t : Ty) where
  d : Nat
  n : Nat
  h : L.find? t = some (d, n)

def Found.of (L : Layout) (T : TypeTable) (t : Ty) : Except EncodeGaps (Found L t) :=
  match h : L.find? t with
  | some (d, n) => .ok ⟨d, n, h⟩
  | none => .error (lacks T t)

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
theorem addTyWith_adt {T : TypeTable} {L : Layout} {n : TypeName} {a : List Ty} :
    addTyWith slots dsl T L (.adt n a) = (addTyssWith slots dsl T L (TypeDecl.altsAt T n a)).push (.adt n a) := by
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

end Tazuna.Smt
