import Tazuna.Semantics.Eval
import Tazuna.Smt.Slots
import Tazuna.Semantics.OwnKey
import Tazuna.Semantics.Sites
import Tazuna.Semantics.Bounded

/-! The encoding of typed IR expressions as SMT terms. It follows `eval` clause by clause: a value of a first-order
type is coded as a term, a list too (slots in order, sized by its type's longest literal), and a function as a Lean
function on codes, so lambdas, calls, globals and built-ins encode the way they evaluate. Each code comes with a
condition, a Bool term that holds when no collection outgrew the slots its layout gives it; a caller states it as
the bound it checks within. Whatever has no exact encoding is a gap with its reason (`EncodeGap`), never approximated.

Types become sorts by a `Layout`: Int, String and Date are SMT Ints and Strings, Bool is SMT Bool, and every other
first-order type is a datatype the layout lists. `encode_agrees` proves that in every model where the condition
holds, the code denotes what `eval` computes. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- A construct a spec can write that the fragment leaves out. -/
inductive Unencodable where
  /-- A value of the type is a function or a handle where the encoding needs a term. -/
  | function (t : Ty)
  /-- The type has no `==` term: a function, a type variable or a structure value other than a fresh-id source. -/
  | equality (t : Ty)
  /-- A handle, command or query named by an expression that is no literal. -/
  | dynamicName
  | builtin (name : String)
  /-- A kept function whose result is effects. -/
  | effectClosure
  /-- A value of the type holds a type variable or a structure value (a service, a machine), which have no sort. -/
  | unsortable (t : Ty)
  /-- A value the spec writes of the type (a listed caller, a machine's initial state) holds a collection with more
  items than the type's slots: a bound is below it. -/
  | slots (t : Ty)
  /-- A value of the type, written or decoded as a whole, holds a table whose key is no plain value, so its
  well-formedness (distinct keys) has no term. -/
  | tableKey (t : Ty)
deriving Repr

/-- What a layout lacks that an encoding needs. A layout built for the program has none of these. -/
inductive LayoutGap where
  /-- The datatype of the type, a datatype a default or a constant of it needs, or slots for a constant of it. -/
  | type (t : Ty)
  /-- A variant of the effect datatype for the kind of effect, or a pending shape or external for it. -/
  | effectKind (name : String)
  /-- An instance table with fewer slots than its machine's instance bag. -/
  | instanceSlots (t : Ty)
deriving Repr

/-- Why an expression has no encoding: a construct of the spec the fragment leaves out, or a gap in the layout. -/
inductive EncodeGap where
  | unencodable (l : Unencodable)
  | layout (g : LayoutGap)
deriving Repr

/-- An encoder's terms with their condition: what the terms ask of the values (exact against the step's `Fits`). -/
structure Encoded (α : Type) where
  out : α
  cond : Term

/-- One kind of effect a program writes: a request to the external command (with a rejection type) or query `name`
of these types, from the event type `event`, whose `on_answer` and (for a query) `ensures` are written at these
sites. An effect of the kind is coded by its variant of the effect datatype, whose fields are what varies: the input
and the values each site captured. -/
structure EffectKey where
  event : Ty
  name : String
  input : Ty
  output : Ty
  rejection : Option Ty
  ensures : Ensures (fun _ => SiteKey) input output rejection
  answer : SiteKey

/-- The types of the values a query's `ensures` site captured; none for a command, which has no `ensures`. -/
def _root_.Tazuna.Ir.Ensures.keyΓ {i o : Ty} : {j : Option Ty} → Ensures (fun _ => SiteKey) i o j → List Ty
  | _, .command => []
  | _, .query s => s.Γ

/-- The types of what varies among the effects of a kind. -/
def EffectKey.fields (k : EffectKey) : List Ty :=
  [k.input, .tuple k.ensures.keyΓ, .tuple k.answer.Γ]

/-- The types an own kind's internal step builds values of beyond its command's or query's: the captured values'
tuple, and for a command the `Ok(Nil)` or `Error` its `on_answer` takes. -/
def _root_.Tazuna.Ir.OwnKey.stepTys : OwnKey → List Ty
  | .command _ _ _ _ j a => [Ty.nil, Ty.result Ty.nil j, .tuple a.Γ]
  | .query _ _ _ _ _ a => [.tuple a.Γ]

/-- The datatypes a script declares: each type in the list is datatype `D<i>` by its position, with the number of
slots it holds when it is a bag, a table or a list. `effects` and `owns` list the kinds of effect values the script
codes: the type `Effect(event)` is a datatype with one variant per kind of that event type, requests first.
`written` is the scope's bounds by position, which a script asks of its states and inputs where they are below the
slots. -/
structure Layout where
  types : List (Ty × Nat) := []
  effects : List EffectKey := []
  owns : List OwnKey := []
  written : Written := {}

/-- The request kinds of effect of the event type `e`, in the order of their variants. -/
def Layout.effectsOf (L : Layout) (e : Ty) : List EffectKey := L.effects.filter fun k => (Ty.same k.event e).isSome

/-- The own kinds of effect of the event type `e`, in the order of their variants, after the request kinds'. -/
def Layout.ownsOf (L : Layout) (e : Ty) : List OwnKey := L.owns.filter fun k => (Ty.same k.event e).isSome

/-- The fields of every variant of the effect datatype of the event type `e`. -/
def Layout.effectFields (L : Layout) (e : Ty) : List (List Ty) :=
  (L.effectsOf e).map (·.fields) ++ (L.ownsOf e).map (·.fields)

def optSame {α : Type} (f : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some a, some b => f a b
  | _, _ => false

/-- Whether two kinds of effect are the same kind. -/
def EffectKey.same (a b : EffectKey) : Bool :=
  (Ty.same a.event b.event).isSome && a.name == b.name && (Ty.same a.input b.input).isSome &&
    (Ty.same a.output b.output).isSome && optSame (fun x y => (Ty.same x y).isSome) a.rejection b.rejection &&
    optSame SiteKey.same a.ensures.get? b.ensures.get? && a.answer.same b.answer

/-- The datatype index and slot count of the first type of `ts` the same as `t`, counting indices from `d`. -/
def Layout.findFrom (t : Ty) : List (Ty × Nat) → Nat → Option (Nat × Nat)
  | [], _ => none
  | (u, n) :: ts, d => if (Ty.same u t).isSome then some (d, n) else findFrom t ts (d + 1)

/-- The datatype index and slot count of a type. It walks the table counting indices instead of pairing them first
with `zipIdx`, whose list was rebuilt on every call and took most of the engine's time on a large spec;
`Layout.find?_eq` states it as that pairing. -/
def Layout.find? (L : Layout) (t : Ty) : Option (Nat × Nat) := Layout.findFrom t L.types 0

/-- The datatype of the bag, list or table type `c`, its slot count, and the datatype of its slots, each a flag and
the items `item`. -/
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
  Layout.findFrom_eq t L.types 0

/-- The datatype a type's values are coded with: the layout's index for it, or one past the layout's datatypes for a
type the layout lacks, which no script declares, so no term of it is built from a found datatype. -/
def Layout.dtOf (L : Layout) (t : Ty) : Nat :=
  match L.find? t with
  | some (d, _) => d
  | none => L.types.length

/-- The sort that codes values of a type: Int, String and Bool by type, any other type its datatype (`Layout.dtOf`). -/
@[reducible] def Layout.sort (L : Layout) : Ty → SmtSort
  | .int | .point _ | .span | .dsl .fresh _ => .int
  | .str => .str
  | .bool => .bool
  | t => .dt (L.dtOf t)

theorem Layout.dtOf_eq {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : L.dtOf t = d := by
  simp [Layout.dtOf, h]

/-- A term of the datatype the layout found for `t`, as a term of `t`'s sort; `rfl` shows `hs` for a type whose
constructor is no Int, String or Bool one. -/
@[simp] def TTerm.ofFound {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) (x : TTerm (.dt d))
    (hs : L.sort t = .dt (L.dtOf t) := by rfl) : TTerm (L.sort t) :=
  x.cast (by rw [hs, Layout.dtOf_eq h])

/-- A kept function's code: where it is written, the types of the values it captured, and their terms. It is static,
so an effect that holds it names the site in its variant (defunctionalization in the encoder). -/
structure ClosureCode where
  key : SiteKey
  env : List Term

/-- How a value of a structure type is coded: a kept function by its closure code; a handle to an external's command
or to an own command or query by its name; a handle to an external's query by its name and its `ensures`; anything
else by a term. Static codes (all but a term) let an effect that holds one name it in its variant
(defunctionalization in the encoder). -/
inductive DslCoding where
  | closure | name | nameEnsures | term

/-- The code of each coding, a term of the sort `s` for terms. -/
def DslCoding.Code (s : SmtSort) : DslCoding → Type
  | .closure => ClosureCode
  | .name => String
  | .nameEnsures => String × ClosureCode
  | .term => TTerm s

/-- How the structure type's values are coded. -/
def _root_.Tazuna.Ir.Dsl.coding : Dsl → DslCoding
  | .closure => .closure
  | .externalCommand | .command | .query => .name
  | .externalQuery => .nameEnsures
  | .spec | .service | .machine | .reaction | .external | .source | .declared | .effect | .subscription | .firing
  | .anyService | .anyMachine | .timers | .model | .scope | .values | .domain | .budget | .bound | .collection | .response
  | .scenario | .step | .requester | .fresh | .effectClosure | .inputKind | .explore => .term

abbrev DslCode (L : Layout) (k : Dsl) (a : List Ty) : Type := k.coding.Code (L.sort (.dsl k a))

mutual
/-- How a value of a type is coded: a term for first-order types, a Lean function on codes for a function. A list
is a term too: slots, like a bag's, whose occupied ones hold the items in order. -/
def Code (L : Layout) : Ty → Type
  | .fn ps r => Codes L ps → Except EncodeGap (Code L r × Term)
  | .dsl k a => DslCode L k a
  | .bool => TTerm .bool
  | .int | .point _ | .span => TTerm .int
  | .str => TTerm .str
  | t => TTerm (L.sort t)
def Codes (L : Layout) : List Ty → Type
  | [] => Unit
  | t :: ts => Code L t × Codes L ts
end

section
variable {L : Layout}

/-- The term of a structure value's code, when it has one. -/
def DslCoding.term? {s : SmtSort} : (c : DslCoding) → c.Code s → Option Term
  | .term, x => some x.raw
  | .closure, _ | .name, _ | .nameEnsures, _ => none

/-- The code of a term, when terms code the structure type's values. -/
def DslCoding.ofTerm? {s : SmtSort} : (c : DslCoding) → Term → Option (c.Code s)
  | .term, x => some ⟨x⟩
  | .closure, _ | .name, _ | .nameEnsures, _ => none

/-- The code shared (`Term.share`) when it is a term. -/
def DslCoding.share {s : SmtSort} : (c : DslCoding) → c.Code s → c.Code s
  | .term, x => TTerm.share x
  | .closure, s | .name, s | .nameEnsures, s => s

/-- A code with its condition, or why there is none. -/
scoped notation:max "Enc " α:max => Except EncodeGap (α × Term)

/-- Each global's code. -/
def Encs (L : Layout) : List Ty → Type
  | [] => Unit
  | t :: ts => Enc (Code L t) × Encs L ts

/-- Conjunction, leaving out a `true`. -/
def andTRaw : Term → Term → Term
  | .bool true, b => b
  | a, .bool true => a
  | a, b => .and a b

/-- Conjunction, leaving out a `true`. -/
def andT (a b : TTerm .bool) : TTerm .bool :=
  match a.raw, b.raw with
  | .bool true, _ => b
  | _, .bool true => a
  | _, _ => .and a b

@[simp] theorem andT_raw (a b : TTerm .bool) : (andT a b).raw = andTRaw a.raw b.raw := by
  unfold andT andTRaw; split <;> simp_all

def Code.term? : (t : Ty) → Code L t → Option Term
  | .fn .., _ => none
  | .dsl k _, s => k.coding.term? s
  | .list _, s | .tuple _, s | .adt .., s | .param _, s | .bag _, s | .table .., s | .id, s =>
    some (TTerm.raw s)
  | .bool, s => some (TTerm.raw s)
  | .int, s | .point _, s | .span, s => some (TTerm.raw s)
  | .str, s => some (TTerm.raw s)

def Code.ofTerm? : (t : Ty) → Term → Option (Code L t)
  | .fn .., _ => none
  | .dsl k _, s => k.coding.ofTerm? s
  | .list _, s | .tuple _, s | .adt .., s | .param _, s | .bag _, s | .table .., s | .id, s =>
    some ⟨s⟩
  | .bool, s => some ⟨s⟩
  | .int, s | .point _, s | .span, s => some ⟨s⟩
  | .str, s => some ⟨s⟩

/-- Whether a value of the type is coded by a term: the type is no function, and a structure type's values are coded by
terms (`Dsl.coding`). Only the type's top constructor decides it, as `Code` does. -/
def _root_.Tazuna.Ir.Ty.termCoded : Ty → Bool
  | .fn .. => false
  | .dsl k _ => match k.coding with
    | .term => true
    | .closure | .name | .nameEnsures => false
  | .list _ | .int | .str | .tuple _ | .adt .. | .param _ | .bag _ | .table .. | .point _ | .id | .span | .bool => true

theorem Code.term?_isSome : (t : Ty) → t.termCoded = true → (c : Code L t) → (Code.term? t c).isSome
  | .fn .., h, _ => by simp [Ty.termCoded] at h
  | .dsl k _, h, _ => by cases k <;> simp_all [Ty.termCoded, Dsl.coding, Code.term?, DslCoding.term?]
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl

theorem Code.ofTerm?_isSome : (t : Ty) → t.termCoded = true → (x : Term) → (Code.ofTerm? (L := L) t x).isSome
  | .fn .., h, _ => by simp [Ty.termCoded] at h
  | .dsl k _, h, _ => by cases k <;> simp_all [Ty.termCoded, Dsl.coding, Code.ofTerm?, DslCoding.ofTerm?] <;> rfl
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl

/-- The term of a code at a type whose values terms code; `rfl` shows it for a type its constructor shows it of. -/
def Code.term (t : Ty) (c : Code L t) (h : t.termCoded = true := by rfl) : Term :=
  (Code.term? t c).get (Code.term?_isSome t h c)

/-- The code of a term at a type whose values terms code; `rfl` shows it for a type its constructor shows it of. -/
def Code.ofTerm (t : Ty) (x : Term) (h : t.termCoded = true := by rfl) : Code L t :=
  (Code.ofTerm? t x).get (Code.ofTerm?_isSome t h x)

theorem Code.term?_eq {t : Ty} {c : Code L t} {h : t.termCoded = true} : Code.term? t c = some (Code.term t c h) := by
  simp [Code.term]

theorem Code.ofTerm?_eq {t : Ty} {x : Term} {h : t.termCoded = true} : Code.ofTerm? (L := L) t x = some (Code.ofTerm (L := L) t x h) := by
  simp [Code.ofTerm]

/-- Data that holds no function, as a captured value's type, is coded by terms. -/
theorem _root_.Tazuna.Ir.Ty.termCoded_of_data : {t : Ty} → t.isData = true → t.holdsFn = false → t.termCoded = true
  | .fn .., _, h => by simp [Ty.holdsFn] at h
  | .dsl k _, hd, _ => by simp only [Ty.isData, beq_iff_eq] at hd; subst hd; rfl
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl

/-- A type `==` may compare, as every wire type is, is coded by terms. -/
theorem _root_.Tazuna.Ir.Ty.termCoded_of_comparable : {t : Ty} → t.comparable = true → t.termCoded = true
  | .fn .., h => by simp [Ty.comparable] at h
  | .dsl k _, h => by simp only [Ty.comparable, beq_iff_eq] at h; subst h; rfl
  | .list _, _ | .int, _ | .str, _ | .tuple _, _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl

/-- The code shared (`Term.share`) when it is a term: a bound variable may be used any number of times. -/
def Code.share : (t : Ty) → Code L t → Code L t
  | .fn .., s => s
  | .dsl k _, s => k.coding.share s
  | .list _, s | .tuple _, s | .adt .., s | .param _, s | .bag _, s | .table .., s | .id, s =>
    TTerm.share s
  | .bool, s => TTerm.share s
  | .int, s | .point _, s | .span, s => TTerm.share s
  | .str, s => TTerm.share s

def Codes.share : (ts : List Ty) → Codes L ts → Codes L ts
  | [], () => ()
  | t :: ts, (s, ss) => (Code.share t s, Codes.share ts ss)

def Codes.terms? : (ts : List Ty) → Codes L ts → Option (List Term)
  | [], () => some []
  | t :: ts, (s, ss) => do pure ((← Code.term? t s) :: (← Codes.terms? ts ss))

def Codes.ofTerms? : (ts : List Ty) → List Term → Option (Codes L ts)
  | [], [] => some ()
  | t :: ts, s :: ss => do pure ((← Code.ofTerm? t s), (← Codes.ofTerms? ts ss))
  | _, _ => none

/-- The code of a structure value from a term of its type's sort, where terms code the type's values. -/
def DslCoding.ofSorted? {s : SmtSort} : (c : DslCoding) → TTerm s → Option (c.Code s)
  | .term, x => some x
  | .closure, _ | .name, _ | .nameEnsures, _ => none

/-- The code of a term of the type's sort: the term itself where terms code the type's values, none for a function or
a handle. -/
def Code.ofSorted? : (t : Ty) → TTerm (L.sort t) → Option (Code L t)
  | .fn .., _ => none
  | .dsl k _, x => k.coding.ofSorted? x
  | .list _, x | .tuple _, x | .adt .., x | .param _, x | .bag _, x | .table .., x | .id, x => some x
  | .bool, x => some x
  | .int, x | .point _, x | .span, x => some x
  | .str, x => some x

theorem Code.ofSorted?_eq : (t : Ty) → (x : TTerm (L.sort t)) → Code.ofSorted? t x = Code.ofTerm? t x.raw
  | .fn .., _ => rfl
  | .dsl k _, _ => by cases k <;> rfl
  | .list _, _ | .tuple _, _ | .adt .., _ | .param _, _ | .bag _, _ | .table .., _ | .id, _ | .bool, _ | .int, _
  | .point _, _ | .span, _ | .str, _ => rfl

theorem Code.ofSorted?_isSome (t : Ty) (h : t.termCoded = true) (x : TTerm (L.sort t)) : (Code.ofSorted? t x).isSome := by
  rw [Code.ofSorted?_eq]; exact Code.ofTerm?_isSome t h x.raw

/-- The code of a term of the type's sort at a type whose values terms code; `rfl` shows it for a type its
constructor shows it of. -/
def Code.ofSorted (t : Ty) (x : TTerm (L.sort t)) (h : t.termCoded = true := by rfl) : Code L t :=
  (Code.ofSorted? t x).get (Code.ofSorted?_isSome t h x)

theorem Code.ofSorted_eq {t : Ty} {x : TTerm (L.sort t)} {h : t.termCoded = true} :
    Code.ofSorted (L := L) t x h = Code.ofTerm t x.raw h := by
  have e := Code.ofSorted?_eq (L := L) t x
  simp only [Code.ofSorted, Code.ofTerm]
  exact Option.get_congr e

theorem Code.ofTerm?_ofSorted {t : Ty} {x : TTerm (L.sort t)} {h : t.termCoded = true} :
    Code.ofTerm? (L := L) t x.raw = some (Code.ofSorted t x h) := by
  rw [Code.ofSorted_eq]; exact Code.ofTerm?_eq

/-- The codes of fields `j`, `j + 1`, ... of constructor `k` of the datatype `d` of `x`, each read by a selector of its
field type's sort, the sort the layout declares the field with; none where a field's values are no terms. -/
def Codes.sels? (d k : Nat) (x : TTerm (.dt d)) : (ts : List Ty) → Nat → Option (Codes L ts)
  | [], _ => some ()
  | t :: ts, j => do pure ((← Code.ofSorted? t (.sel d k j x)), (← Codes.sels? d k x ts (j + 1)))

theorem Codes.sels?_eq (d k : Nat) (x : TTerm (.dt d)) : (ts : List Ty) → (j : Nat) →
    Codes.sels? (L := L) d k x ts j = Codes.ofTerms? ts ((List.range ts.length).map fun i => .sel d k (j + i) x.raw)
  | [], _ => rfl
  | t :: ts, j => by
    have e : (List.range (ts.length + 1)).map (fun i => Term.sel d k (j + i) x.raw) =
        Term.sel d k j x.raw :: (List.range ts.length).map (fun i => Term.sel d k (j + 1 + i) x.raw) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 2
      funext i
      simp only [Function.comp]
      congr 1
      omega
    rw [List.length_cons, e]
    simp only [Codes.sels?, Codes.ofTerms?, Code.ofSorted?_eq, Codes.sels?_eq d k x ts (j + 1), TTerm.sel]

/-- The term of a structure value's code, of the type's sort, where terms code the type's values. -/
def DslCoding.sorted? {s : SmtSort} : (c : DslCoding) → c.Code s → Option (TTerm s)
  | .term, x => some x
  | .closure, _ | .name, _ | .nameEnsures, _ => none

/-- The term of a code, of the type's sort; none for a function or a handle (the inverse of `Code.ofSorted?`). -/
def Code.sorted? : (t : Ty) → Code L t → Option (TTerm (L.sort t))
  | .fn .., _ => none
  | .dsl k _, x => k.coding.sorted? x
  | .list _, x | .tuple _, x | .adt .., x | .param _, x | .bag _, x | .table .., x | .id, x => some x
  | .bool, x => some x
  | .int, x | .point _, x | .span, x => some x
  | .str, x => some x

/-- `if c then a else b` on codes of first-order types. -/
def Code.ite? (t : Ty) (c : TTerm .bool) (a b : Code L t) : Option (Code L t) := do
  Code.ofSorted? t (.ite c (← Code.sorted? t a) (← Code.sorted? t b))

theorem Code.ite?_eq (t : Ty) (c : TTerm .bool) (a b : Code L t) :
    Code.ite? t c a b = (do Code.ofTerm? t (.ite c.raw (← Code.term? t a) (← Code.term? t b))) := by
  cases t <;> try rfl
  rename_i k _; cases k <;> rfl

def Codes.append : {a b : List Ty} → Codes L a → Codes L b → Codes L (a ++ b)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, Codes.append xs ys)

def _root_.Tazuna.Ir.Var.code : {Γ : List Ty} → {t : Ty} → Var Γ t → Codes L Γ → Code L t
  | _ :: _, _, .here, (s, _) => s
  | _ :: _, _, .there v, (_, ss) => v.code ss

def _root_.Tazuna.Ir.Var.enc : {Γ : List Ty} → {t : Ty} → Var Γ t → Encs L Γ → Enc (Code L t)
  | _ :: _, _, .here, (s, _) => s
  | _ :: _, _, .there v, (_, ss) => v.enc ss

def absT (a : TTerm .int) : TTerm .int := .ite (.lt a (.int 0)) (.sub (.int 0) a) a

/-- Gleam's `/`: truncating, and zero for a zero divisor. SMT-LIB's `div` is Euclidean, so it divides magnitudes. -/
def tdivT (x y : TTerm .int) : TTerm .int :=
  .ite (.eq y (.int 0)) (.int 0)
    (.ite (.eq (.lt x (.int 0)) (.lt y (.int 0))) (.div (absT x) (absT y)) (.sub (.int 0) (.div (absT x) (absT y))))

/-- Gleam's `%`: the remainder takes the dividend's sign, and is zero for a zero divisor. -/
def tmodT (x y : TTerm .int) : TTerm .int :=
  .ite (.eq y (.int 0)) (.int 0)
    (.ite (.lt x (.int 0)) (.sub (.int 0) (.mod (absT x) (absT y))) (.mod (absT x) (absT y)))

end

end Tazuna.Smt

namespace Tazuna.Ir

mutual
/-- Whether the type has an SMT sort: data with no function or type variable inside, an effect
of such an event type, or a fresh-id source. The program's types include those of the spec's structure (lists of declarations, services);
those values are never coded, so they get no datatype. -/
def Ty.sorted : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .param _ | .fn .. => false
  | .list t | .bag t => Ty.sorted t
  | .tuple ts => Ty.sorteds ts
  | .adt _ _ vs => Ty.sortedss vs
  | .table k v => Ty.sorted k && Ty.sorted v
  | .dsl .effect [e] => Ty.sorted e
  | .dsl k _ => k == .fresh
def Ty.sorteds : List Ty → Bool
  | [] => true
  | t :: ts => Ty.sorted t && Ty.sorteds ts
def Ty.sortedss : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.sorteds ts && Ty.sortedss vs
end

mutual
/-- Whether every datatype of the type has an SMT sort: a function's parameters and result have theirs, any other
type has a sort. A function is coded by a Lean function, so it needs no sort of its own. -/
def Ty.sortable : Ty → Bool
  | .fn ps r => Ty.sortables ps && Ty.sortable r
  | t => t.sorted
def Ty.sortables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.sortable t && Ty.sortables ts
end


mutual
/-- Whether SMT-LIB's `=` on codes is Gleam's `==`: the code of a value is unique, so no bag or table (whose slots
can hold the same items in another order), no list (whose free slots can sit anywhere and hold anything) and nothing
without a term. -/
def Ty.eqable : Ty → Bool
  | .int | .str | .point _ | .id | .dsl .fresh _ | .span | .bool => true
  | .tuple ts => Ty.eqables ts
  | .adt _ _ vs => Ty.eqabless vs
  | .list _ | .fn .. | .param _ | .bag _ | .table .. | .dsl _ _ => false
def Ty.eqables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.eqable t && Ty.eqables ts
def Ty.eqabless : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.eqables ts && Ty.eqabless vs
end

mutual
/-- Data with a sort is comparable: a sort rules out functions and type variables, data rules out structure values. -/
theorem Ty.comparable_of_sorted : (t : Ty) → t.sorted = true → t.isData = true → t.comparable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn .., h, _ => by simp [Ty.sorted] at h
  | .list t, h, hd | .bag t, h, hd =>
    Ty.comparable_of_sorted t (by simpa [Ty.sorted] using h) (by simpa [Ty.isData] using hd)
  | .table k v, h, hd => by
    simp only [Ty.sorted, Ty.isData, Bool.and_eq_true] at h hd
    simp [Ty.comparable, Ty.comparable_of_sorted k h.1 hd.1, Ty.comparable_of_sorted v h.2 hd.2]
  | .tuple ts, h, hd => Ty.comparables_of_sorteds ts h hd
  | .adt _ _ vs, h, hd => Ty.comparabless_of_sortedss vs h hd
  | .dsl k _, _, hd => by simpa [Ty.comparable, Ty.isData] using hd
theorem Ty.comparables_of_sorteds : (ts : List Ty) → Ty.sorteds ts = true → Ty.isDatas ts = true →
    Ty.comparables ts = true
  | [], _, _ => rfl
  | t :: ts, h, hd => by
    simp only [Ty.sorteds, Ty.isDatas, Bool.and_eq_true] at h hd
    simp [Ty.comparables, Ty.comparable_of_sorted t h.1 hd.1, Ty.comparables_of_sorteds ts h.2 hd.2]
theorem Ty.comparabless_of_sortedss : (vs : List (List Ty)) → Ty.sortedss vs = true → Ty.isDatass vs = true →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ts :: vs, h, hd => by
    simp only [Ty.sortedss, Ty.isDatass, Bool.and_eq_true] at h hd
    simp [Ty.comparabless, Ty.comparables_of_sorteds ts h.1 hd.1, Ty.comparabless_of_sortedss vs h.2 hd.2]
end

end Tazuna.Ir

namespace Tazuna.Smt

open Tazuna.Ir

/-- The layout lacks the datatype of `t`: a gap when `t` has a sort, else the limit that it has none. -/
def lacks (t : Ty) : EncodeGap := if t.sorted then .layout (.type t) else .unencodable (.unsortable t)

/-- The layout lacks the kind of effect with these fields: a gap when they are data with sorts, else the limit. -/
def lacksKind (name : String) (fields : List Ty) : EncodeGap :=
  if !(Ty.tuple fields).isData then .unencodable (.function (.tuple fields))
  else if Ty.sorteds fields then .layout (.effectKind name) else .unencodable (.unsortable (.tuple fields))

section
variable (L : Layout)

/-- Every datatype of the layout has a sort, so a type it finds has one, and every kind of effect's fields are data
with sorts. -/
structure SortedLayout : Prop where
  types : ∀ p ∈ L.types, p.1.sorted = true
  effects : ∀ k ∈ L.effects, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isData = true
  owns : ∀ k ∈ L.owns, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isData = true

end

/-- An own kind's fields in a sorted layout are comparable, so a model's value of them decodes wherever it codes
data (`decode_of_relV`). -/
theorem SortedLayout.ownsComparable {L : Layout} (hL : SortedLayout L) {e : Ty} {k : OwnKey} (hk : k ∈ L.ownsOf e) :
    ∀ t ∈ k.fields, t.comparable = true := by
  have h := hL.owns k (List.mem_filter.1 hk).1
  exact comparables_mem (Ty.comparables_of_sorteds _ h.1 (by simpa [Ty.isData] using h.2))
where
  comparables_mem : {ts : List Ty} → Ty.comparables ts = true → ∀ t ∈ ts, t.comparable = true
    | [], _, _, ht => by cases ht
    | _ :: _, hc, _, ht => by
      simp only [Ty.comparables, Bool.and_eq_true] at hc
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hc.1
      · exact comparables_mem hc.2 _ ht

/-- Selects field `j` of whichever of the constructors `k`, `k + 1`, ..., `k + n` built `x`; every one of them has
the field. -/
def fieldT {s : SmtSort} (d j : Nat) (x : TTerm (.dt d)) : Nat → Nat → TTerm s
  | k, 0 => .sel d k j x
  | k, n + 1 => .ite (.is d k x) (.sel d k j x) (fieldT d j x (k + 1) n)

section
variable (L : Layout)

/-- Constructor `k` of ADT `i` with the fields' terms. -/
def adtCtor (i : Nat) (args : List Ty) (vs : List (List Ty)) (k : Nat) (fs : List Term) :
    Except EncodeGap (TTerm (L.sort (.adt i args vs))) :=
  match h : L.find? (.adt i args vs) with
  | some (d, _) => .ok (TTerm.ofFound h (.ctor d k fs))
  | none => .error (lacks (.adt i args vs))

/-- Constructor `k` of the custom type `t` at the fields `fs`, with its index and variants read off `t`. -/
def ctorOf : (t : Ty) → Nat → List Term → Except EncodeGap (TTerm (L.sort t))
  | .adt i args vs, k, fs => adtCtor L i args vs k fs
  | t, _, _ => .error (lacks t)

def tupleD (ts : List Ty) : Except EncodeGap Nat :=
  match L.find? (.tuple ts) with
  | some (d, _) => .ok d
  | none => .error (lacks (.tuple ts))

def need {α : Type} (r : EncodeGap) : Option α → Except EncodeGap α
  | some a => .ok a
  | none => .error r

/-- The datatype index and slot count of a type, a gap when the layout lacks it. -/
abbrev Layout.findE (L : Layout) (t : Ty) : Except EncodeGap (Nat × Nat) := need (lacks t) (L.find? t)

/-- A type the layout lists: its datatype index and slot count, with the lookup that found them. -/
structure Found (L : Layout) (t : Ty) where
  d : Nat
  n : Nat
  h : L.find? t = some (d, n)

/-- The type's lookup in the layout, a gap when the layout lacks it. -/
def Found.of (L : Layout) (t : Ty) : Except EncodeGap (Found L t) :=
  match h : L.find? t with
  | some (d, n) => .ok ⟨d, n, h⟩
  | none => .error (lacks t)

/-- A term of the found datatype as a term of the type's sort (`TTerm.ofFound`). -/
abbrev Found.term {L : Layout} {t : Ty} (F : Found L t) (x : TTerm (.dt F.d)) (hs : L.sort t = .dt (L.dtOf t) := by rfl) :
    TTerm (L.sort t) :=
  TTerm.ofFound F.h x hs

/-- A term of the type's sort as a term of the datatype the layout found for it. -/
abbrev Found.view {L : Layout} {t : Ty} (F : Found L t) (x : TTerm (L.sort t)) (hs : L.sort t = .dt (L.dtOf t) := by rfl) :
    TTerm (.dt F.d) :=
  x.cast (by rw [hs, Layout.dtOf_eq F.h])

theorem Found.of_eq {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : Found.of L t = .ok ⟨d, n, h⟩ := by
  unfold Found.of
  split
  · rename_i h'
    cases h.symm.trans h'
    rfl
  · simp_all

variable {L} in
/-- The term of a code, a gap at a type whose values are functions or handles. -/
abbrev Code.termE (t : Ty) (c : Code L t) : Except EncodeGap Term := need (.unencodable (.function t)) (Code.term? t c)

variable {L} in
/-- The term of a code, of the type's sort, a gap at a type whose values are functions or handles. -/
abbrev Code.sortedE (t : Ty) (c : Code L t) : Except EncodeGap (TTerm (L.sort t)) :=
  need (.unencodable (.function t)) (Code.sorted? t c)

variable {L} in
theorem Code.sorted?_raw {t : Ty} {c : Code L t} {x : TTerm (L.sort t)} (h : Code.sorted? t c = some x) :
    Code.term? t c = some x.raw := by
  cases t with
  | dsl k _ =>
    cases k <;> simp only [Code.sorted?, Dsl.coding, DslCoding.sorted?, reduceCtorEq] at h <;>
      exact congrArg (fun y => some (TTerm.raw y)) (Option.some.inj h)
  | fn => simp [Code.sorted?] at h
  | _ => simp only [Code.sorted?] at h; exact congrArg (fun y => some (TTerm.raw y)) (Option.some.inj h)

variable {L} in
theorem Code.sorted?_isSome : (t : Ty) → t.termCoded = true → (c : Code L t) → (Code.sorted? t c).isSome
  | .fn .., h, _ => by simp [Ty.termCoded] at h
  | .dsl k _, h, _ => by cases k <;> first | rfl | simp_all [Ty.termCoded, Dsl.coding]
  | .list _, _, _ | .int, _, _ | .str, _, _ | .tuple _, _, _ | .adt .., _, _ | .param _, _, _
  | .bag _, _, _ | .table .., _, _ | .id, _, _ | .bool, _, _ | .point _, _, _ | .span, _, _ => rfl

variable {L} in
/-- The term of a code, of the type's sort, at a type whose values terms code. -/
def Code.sorted (t : Ty) (c : Code L t) (h : t.termCoded = true := by rfl) : TTerm (L.sort t) :=
  (Code.sorted? t c).get (Code.sorted?_isSome t h c)

variable {L} in
theorem Code.sorted_raw {t : Ty} {c : Code L t} {h : t.termCoded = true} :
    (Code.sorted t c h).raw = Code.term t c h :=
  Option.some.inj ((Code.sorted?_raw (c := c) (Option.some_get (Code.sorted?_isSome t h c)).symm).symm.trans Code.term?_eq)

variable {L} in
/-- The code of a term of the type's sort, a gap when `t`'s values are functions or handles. -/
abbrev Code.ofSortedE (t : Ty) (x : TTerm (L.sort t)) : Except EncodeGap (Code L t) :=
  need (.unencodable (.function t)) (Code.ofSorted? t x)

mutual
/-- Whether the value coded by `s` matches the pattern, as a Bool term, and the codes of the variables it binds. -/
def encodePat {t : Ty} {Δ : List Ty} : Pat t Δ → Code L t → Except EncodeGap (TTerm .bool × Codes L Δ)
  | .wild, _ => .ok (.bool true, ())
  | .bind, s => .ok (.bool true, (s, ()))
  | .int n, s => .ok (.eq s (.int n), ())
  | .str lit, s => .ok (.eq s (.str lit), ())
  | .bool b, s => .ok (if b then s else .not s, ())
  | @Pat.tuple ts _ ps, s => do
    let F ← Found.of L (.tuple ts)
    let fs ← need (.unencodable (.function (.tuple ts))) (Codes.sels? F.d 0 (F.view s) ts 0)
    encodePats ps fs
  | @Pat.ctor i args vs _ v ps, s => do
    let F ← Found.of L (.adt i args vs)
    let fs ← need (.unencodable (.function (.tuple (vs.get v)))) (Codes.sels? F.d v (F.view s) (vs.get v) 0)
    let (m', δ) ← encodePats ps fs
    pure (andT (.is F.d v (F.view s)) m', δ)
  | .as p, s => do
    let (m, δ) ← encodePat p s
    pure (m, Codes.append δ (s, ()))
def encodePats {ts : List Ty} {Δ : List Ty} : Pats ts Δ → Codes L ts → Except EncodeGap (TTerm .bool × Codes L Δ)
  | .nil, () => .ok (.bool true, ())
  | .cons p ps, (s, ss) => do
    let (m1, δ1) ← encodePat p s
    let (m2, δ2) ← encodePats ps ss
    pure (andT m1 m2, Codes.append δ1 δ2)
end

section
variable (dsl : Dsl → List Ty → Option Term)

mutual
/-- A term of the type's sort, with `dsl` giving one for a structure type. -/
def defaultWith : Ty → Option Term
  | .int | .point _ | .span => some (.int 0)
  | .bool => some (.bool false)
  | .str => some (.str (str! ""))
  | .adt i a vs => do
    let (d, _) ← L.find? (.adt i a vs)
    pure (.ctor d 0 (← firstWith vs))
  | .tuple ts => do
    let (d, _) ← L.find? (.tuple ts)
    pure (.ctor d 0 (← defaultsWith ts))
  | .id => do
    let (d, _) ← L.find? .id
    pure (.ctor d 0 [.int 0, .str (str! "")])
  | .bag t => do
    let (d, n, dt) ← L.coll? (.bag t) [t]
    pure (slotsTerm (ss := [L.sort t]) d dt (List.replicate n (.bool false, ⟨← defaultWith t⟩, ()))).raw
  | .table k v => do
    let (d, n, dt) ← L.coll? (.table k v) [k, v]
    pure (slotsTerm (ss := [L.sort k, L.sort v]) d dt (List.replicate n
      (.bool false, ⟨← defaultWith k⟩, ⟨← defaultWith v⟩, ()))).raw
  | .list t => do
    let (d, n, dt) ← L.coll? (.list t) [t]
    pure (slotsTerm (ss := [L.sort t]) d dt (List.replicate n (.bool false, ⟨← defaultWith t⟩, ()))).raw
  | .dsl k a => dsl k a
  | .fn .. | .param _ => none
def defaultsWith : List Ty → Option (List Term)
  | [] => some []
  | t :: ts => do pure ((← defaultWith t) :: (← defaultsWith ts))
def firstWith : List (List Ty) → Option (List Term)
  | [] => some []
  | fs :: _ => defaultsWith fs
end

end

/-- A fresh-id source's term of its counter's sort; no other structure type has one. -/
def freshDefault : Dsl → List Ty → Option Term
  | .fresh, _ => some (.int 0)
  | _, _ => none

/-- A value of the effect datatype of the event type `e`: its first kind with a term of each field's sort, or the
datatype's one constructor when no kind exists. -/
def effectDefault (e : Ty) : Option (TTerm (L.sort (.dsl .effect [e]))) := do
  let _ ← L.find? (.dsl .effect [e])
  match (L.effectFields e).head? with
  | none => pure (.ctor (L.dtOf (.dsl .effect [e])) 0 [])
  | some fs => pure (.ctor (L.dtOf (.dsl .effect [e])) 0 (← fs.mapM (defaultWith L freshDefault)))

/-- A term of the type's sort, for the items of free slots, which no value reads. An effect has one too, any value
of its datatype, so a list of effects has free slots; a fresh-id source has its counter's, an Int. -/
def defaultT : Ty → Option Term :=
  defaultWith L fun
    | .effect, [e] => (effectDefault L e).map TTerm.raw
    | .fresh, _ => some (.int 0)
    | _, _ => none

/-- The datatype of a bag or table type, its slot count, and the datatype of its slots. -/
def collD (c : Ty) (item : List Ty) : Except EncodeGap (Nat × Nat × Nat) := need (lacks c) (L.coll? c item)

theorem mapM_some_length {α β : Type} (g : α → Option β) : (xs : List α) → (ys : List β) → xs.mapM g = some ys →
    ys.length = xs.length
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx, bind, Option.bind] at h
    | some y =>
      cases hxs : xs.mapM g with
      | none => simp [hx, hxs, bind, Option.bind] at h
      | some ys' =>
        simp only [hx, hxs, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp [mapM_some_length g xs ys' hxs]

/-- A term of the type's sort, for the items of free slots. -/
def defaultS (t : Ty) : Option (TTerm (L.sort t)) := (defaultT L t).map fun x => ⟨x⟩

def defaultsS : (item : List Ty) → Option (SlotItems (item.map L.sort))
  | [] => some ()
  | t :: ts => do pure ((← defaultS L t), (← defaultsS ts))

/-- A term of each item type, for the items of free slots. -/
def defaultItems (item : List Ty) : Except EncodeGap (SlotItems (item.map L.sort)) := need (lacks (.tuple item)) (defaultsS L item)

/-- `n` free slots. -/
def emptySlots (item : List Ty) (n : Nat) : Except EncodeGap (List (Slot (item.map L.sort))) := do
  pure (List.replicate n (.bool false, ← defaultItems L item))

/-- The collection of type `c` with items `item` holding the slots `S`, carried into its own slot count, with the
condition that they fit. -/
def collOf (c : Ty) (item : List Ty) (S : List (Slot (item.map L.sort)))
    (hs : L.sort c = .dt (L.dtOf c) := by rfl) :
    Except EncodeGap (TTerm (L.sort c) × Term) := do
  let (d, n, dt) ← collD L c item
  let dflt ← defaultItems L item
  let rs := resizeSlots d dt dflt n S
  pure ((slotsTerm (L.dtOf c) dt rs.1).cast hs.symm, rs.2.raw)

/-- The codes of items of the types `ts`. -/
def Codes.ofItems? : (ts : List Ty) → SlotItems (ts.map L.sort) → Option (Codes L ts)
  | [], () => some ()
  | t :: ts, (x, xs) => do pure ((← Code.ofSorted? t x), (← Codes.ofItems? ts xs))

theorem Codes.ofItems?_eq : (ts : List Ty) → (xs : SlotItems (ts.map L.sort)) →
    Codes.ofItems? (L := L) ts xs = Codes.ofTerms? ts xs.raws
  | [], () => rfl
  | t :: ts, (x, xs) => by simp only [Codes.ofItems?, Codes.ofTerms?, Code.ofSorted?_eq, Codes.ofItems?_eq ts xs, SlotItems.raws]

variable {L} in
/-- A function's code applied to a slot's items. -/
def slotApply {ps : List Ty} {r : Ty} (f : Codes L ps → Except EncodeGap (Code L r × Term)) (xs : SlotItems (ps.map L.sort)) :
    Except EncodeGap (Code L r × Term) := do
  f (← need (.unencodable (.function (.tuple ps))) (Codes.ofItems? L ps xs))

variable {L} in
/-- A function's code applied to each slot's items: the term of its result and its condition. -/
def slotTerms {ps : List Ty} {r : Ty} {ss : List SmtSort} (f : Codes L ps → Except EncodeGap (Code L r × Term))
    (S : List (Slot ss)) (hss : ps.map L.sort = ss := by rfl) : Except EncodeGap (List (TTerm (L.sort r) × Term)) :=
  S.mapM fun sl => do
    let (v, c) ← slotApply f (sl.2.cast hss.symm)
    pure (← Code.sortedE r v, c)

/-- A builder of `==` terms on two terms of the sort `s`. -/
abbrev EqT (s : SmtSort) := TTerm s → TTerm s → TTerm .bool

/-- A builder of `==` terms for each type of a list, at its sort. -/
def EqFns (L : Layout) : List Ty → Type
  | [] => Unit
  | t :: ts => EqT (L.sort t) × EqFns L ts

/-- The `==` builders of each list of types (`EqFns`). -/
def EqFnss (L : Layout) : List (List Ty) → Type
  | [] => Unit
  | ts :: vs => EqFns L ts × EqFnss L vs

/-- Whether a slot's key differs from `key` by the key equality `eq`, as `table.delete` compares: in either
direction. -/
def keepQs {sk sv : SmtSort} (eq : EqT sk) (key : TTerm sk) (S : List (Slot [sk, sv])) : List (TTerm .bool) :=
  S.map fun (_, xs) => .not (.or (eq key xs.1) (eq xs.1 key))

/-- The table's slots after `table.insert`: the key's slot freed, then the entry in the first free slot. -/
def putSlots {sk sv : SmtSort} (eq : EqT sk) (S : List (Slot [sk, sv])) (k : TTerm sk) (v : TTerm sv) :
    List (Slot [sk, sv]) × Term :=
  let (S', p) := insertSlots (k, v, ()) (.bool true) (filterSlots S (keepQs eq k S))
  (S', .not p.raw)

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β} :
    f <$> x = .ok b ↔ ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> simp [Functor.map, Except.map]

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem need_ok {α : Type} {w : EncodeGap} {o : Option α} {a : α} : need w o = .ok a ↔ o = some a := by
  cases o <;> simp [need]

/-- The slots `T` where `f` holds and `S` where it does not, slot by slot. -/
def iteSlots {ss : List SmtSort} (f : TTerm .bool) (T S : List (Slot ss)) : List (Slot ss) :=
  List.zipWith (fun a b => (.ite f a.1 b.1, SlotItems.ite f a.2 b.2)) T S

/-- The table's slots after `table.insert` of each pair a list's slots hold, occupied ones in order, shared after each
insertion, with the condition that each found a slot. `dp` is the pairs' datatype, `eq` the key equality. -/
def putFrom {sk sv : SmtSort} (eq : EqT sk) (d dt dp : Nat) :
    List (Slot [sk, sv]) → List (Slot [.dt dp]) → List (Slot [sk, sv]) × Term
  | S, [] => (S, ttRaw)
  | S, (f, xs) :: P =>
    let (S', c) := putSlots eq S (.sel dp 0 0 xs.1) (.sel dp 0 1 xs.1)
    let T := iteSlots f S' S
    let (S'', c') := putFrom eq d dt dp (slotsOf d dt T.length [sk, sv] (slotsTerm d dt T)) P
    (S'', andTRaw (.ite f.raw c ttRaw) c')

/-- A list literal: its items in the first slots of the list's datatype, the others free, with the condition that
they fit. -/
def listOf (t : Ty) (items : List (TTerm (L.sort t))) : Except EncodeGap (TTerm (L.sort (.list t)) × Term) := do
  let (_, n, dt) ← collD L (.list t) [t]
  let dflt ← need (lacks t) (defaultS L t)
  if items.length ≤ n then
    pure (slotsTerm (ss := [L.sort t]) (L.dtOf (.list t)) dt (items.map ((TTerm.bool true, ·, ())) ++
      List.replicate (n - items.length) (TTerm.bool false, dflt, ())), ttRaw)
  else pure (slotsTerm (ss := [L.sort t]) (L.dtOf (.list t)) dt [], .bool false)

/-- Whether each slot's key is `key` by the key equality `eq`. -/
def hitQs {s : SmtSort} {ss : List SmtSort} (eq : EqT s) (key : TTerm s) (S : List (Slot (s :: ss))) :
    List (TTerm .bool) :=
  S.map fun sl => eq key sl.2.1

/-- A lookup of `key` in a table's slots by the key equality `eq`: whether an occupied slot has the key, and the value
of the first that has it (`dv` when none has). A table's keys are unique, so the first is the only one, whatever the
slots' order. -/
def lookupT {sk sv : SmtSort} (eq : EqT sk) (key : TTerm sk) (dv : TTerm sv) (S : List (Slot [sk, sv])) :
    TTerm .bool × TTerm sv :=
  (anySlotT S (hitQs eq key S), TTerm.pickT dv (List.zipWith (fun sl q => (sl.1, q, sl.2.2.1)) S (hitQs eq key S)))

/-- How often `x` occurs among the occupied slots' items, by the item equality `eq`. -/
def countEqT {s : SmtSort} (eq : EqT s) (x : TTerm s) (S : List (Slot [s])) : TTerm .int := countT S (hitQs eq x S)

/-- `==` on bags: as many items, and each item of the first occurs as often in the second. -/
def bagEqT {s : SmtSort} (eq : EqT s) (A B : List (Slot [s])) : TTerm .bool :=
  .and (.eq (sizeT A) (sizeT B)) (allSlotT A (A.map fun sl => .eq (countEqT eq sl.2.1 A) (countEqT eq sl.2.1 B)))

/-- `==` on tables: as many entries, and each key of the first has a value in the second that `eq` finds equal, keys
compared by `keq`. -/
def tableEqT {sk sv : SmtSort} (keq : EqT sk) (eq : EqT sv) (dv : TTerm sv) (A B : List (Slot [sk, sv])) : TTerm .bool :=
  .and (.eq (sizeT A) (sizeT B))
    (allSlotT A (A.map fun sl => .and (lookupT keq sl.2.1 dv B).1 (eq sl.2.2.1 (lookupT keq sl.2.1 dv B).2)))

/-- The item of the `k`-th occupied slot among `S`, where `r` counts the occupied slots before them; `dv` when fewer
than `k + 1` are occupied. The counts are the same terms for every `k`, so a script defines each once. -/
def nthT {s : SmtSort} (dv : TTerm s) (k : Nat) : TTerm .int → List (Slot [s]) → TTerm s
  | _, [] => dv
  | r, (f, xs) :: S => .ite (.and f (.eq r (.int k))) xs.1 (nthT dv k (.share (.add r (.ite f (.int 1) (.int 0)))) S)

/-- `==` on lists: as many items, and the items at each position equal by `eq`. A list's free slots may sit between
occupied ones, so the `k`-th item is the `k`-th occupied slot's (`nthT`), not the `k`-th slot's. -/
def listEqT {s : SmtSort} (eq : EqT s) (dv : TTerm s) (A B : List (Slot [s])) : TTerm .bool :=
  let n := (sizeT A).share
  .and (.eq n (sizeT B)) (allT ((List.range A.length).map fun k =>
    .or (.not (.lt (.int (k : Nat)) n)) (eq (nthT dv k (.int 0) A).share (nthT dv k (.int 0) B).share)))

/-- `==` on fields `j`, `j + 1`, ... of constructor `k` of datatype `d`, each by its own equality at its sort. -/
def fieldsEqT (d k : Nat) : Nat → (ts : List Ty) → EqFns L ts → TTerm (.dt d) → TTerm (.dt d) → TTerm .bool
  | _, [], _, _, _ => .bool true
  | j, _ :: ts, (f, fs), x, y => .and (f (.sel d k j x) (.sel d k j y)) (fieldsEqT d k (j + 1) ts fs x y)

/-- `==` on a custom type whose variants are constructors `k`, `k + 1`, ... of datatype `d`: the same constructor
with equal fields. -/
def altsEqT (d : Nat) : Nat → (vs : List (List Ty)) → EqFnss L vs → TTerm (.dt d) → TTerm (.dt d) → TTerm .bool
  | _, [], _, _, _ => .bool false
  | k, ts :: vs, (fs, fss), x, y =>
    .or (.and (.is d k x) (.and (.is d k y) (fieldsEqT L d k 0 ts fs x y))) (altsEqT d (k + 1) vs fss x y)

/-- The term of a value of `t` that free slots hold, of `t`'s sort, a gap when the layout lacks a datatype it needs. -/
abbrev defaultSE (t : Ty) : Except EncodeGap (TTerm (L.sort t)) := need (lacks t) (defaultS L t)

mutual
/-- Gleam's `==` on two terms of the type: SMT-LIB's `=` where codes are unique, multiset or map equality over the
slots of bags and tables, whose slots can hold the same items in another order, position by position over the
occupied slots of lists, whose free slots may sit between occupied ones, and field by field through tuples and
custom types that hold them. -/
def eqFn : (t : Ty) → Except EncodeGap (EqT (L.sort t))
  | .int | .str | .point _ | .id | .span | .bool => .ok .eq
  | .dsl k a => if k == .fresh then .ok .eq else .error (.unencodable (.equality (.dsl k a)))
  | .tuple ts => if Ty.eqables ts then .ok .eq else do
    let F ← Found.of L (.tuple ts)
    let fs ← eqFns ts
    pure fun x y => fieldsEqT L F.d 0 0 ts fs (F.view x).share (F.view y).share
  | .adt i a vs => if Ty.eqabless vs then .ok .eq else do
    let F ← Found.of L (.adt i a vs)
    let fss ← eqFnss vs
    pure fun x y => altsEqT L F.d 0 vs fss (F.view x).share (F.view y).share
  | .bag a => do
    let (d, n, dt) ← collD L (.bag a) [a]
    let f ← eqFn a
    pure fun x y => bagEqT f (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] x) (slotsOf (L.dtOf (.bag a)) dt n [L.sort a] y)
  | .table k v => do
    let (d, n, dt) ← collD L (.table k v) [k, v]
    let dv ← defaultSE L v
    let kf ← eqFn k
    let f ← eqFn v
    pure fun x y =>
      tableEqT kf f dv (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] x) (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] y)
  | .list a => do
    let (d, n, dt) ← collD L (.list a) [a]
    let dv ← defaultSE L a
    let f ← eqFn a
    pure fun x y => listEqT f dv (slotsOf (L.dtOf (.list a)) dt n [L.sort a] x) (slotsOf (L.dtOf (.list a)) dt n [L.sort a] y)
  | t@(.fn ..) | t@(.param _) => .error (.unencodable (.equality t))
def eqFns : (ts : List Ty) → Except EncodeGap (EqFns L ts)
  | [] => .ok ()
  | t :: ts => do pure ((← eqFn t), (← eqFns ts))
def eqFnss : (vs : List (List Ty)) → Except EncodeGap (EqFnss L vs)
  | [] => .ok ()
  | ts :: vs => do pure ((← eqFns ts), (← eqFnss vs))
end

/-- Gleam's `==` on two codes. -/
def eqCode (t : Ty) (x y : Code L t) : Except EncodeGap (TTerm .bool) := do
  let f ← eqFn L t
  pure (f (← Code.sortedE t x) (← Code.sortedE t y))

/-- The table's slots and the lookup of the key's code in them. -/
def lookupCode (k v : Ty) (t : TTerm (L.sort (.table k v))) (key : TTerm (L.sort k)) : Except EncodeGap (TTerm .bool × TTerm (L.sort v)) := do
  let (_, n, dt) ← collD L (.table k v) [k, v]
  let eq ← eqFn L k
  let dv ← defaultSE L v
  pure (lookupT eq key dv (slotsOf (L.dtOf (.table k v)) dt n [L.sort k, L.sort v] t))

def encodeBin {a b c : Ty} : BinOp a b c → Code L a → Code L b → Except EncodeGap (Code L c)
  | .add, x, y => .ok (.add x y)
  | .sub, x, y => .ok (.sub x y)
  | .mul, x, y => .ok (.mul x y)
  | .div, x, y => .ok (tdivT x y)
  | .mod, x, y => .ok (tmodT x y)
  | .lt, x, y => .ok (TTerm.lt x y)
  | .le, x, y => .ok (TTerm.le x y)
  | .gt, x, y => .ok (TTerm.lt y x)
  | .ge, x, y => .ok (TTerm.le y x)
  | .and, x, y => .ok (TTerm.and x y)
  | .or, x, y => .ok (TTerm.or x y)
  | .concat, x, y => .ok (TTerm.cat x y)
  | @BinOp.eq t _, x, y => do .ok (← eqCode L t x y)
  | @BinOp.ne t _, x, y => do .ok (.not (← eqCode L t x y))

/-- `bag.min_by` (`lt` is `<`) or `bag.max_by` (`lt` is `>`) of the bag `b` by the key function `f`: the item of
the occupied slot whose key beats every other occupied slot's, `Tie` when none does and a slot is occupied, `Empty`
when none is. A slot wins when its own key is the only one among the occupied slots that fails to beat it. -/
def pickCode (lt : TTerm .int → TTerm .int → TTerm .bool) (a : Ty) (b : TTerm (L.sort (.bag a))) (f : Codes L [a] → Except EncodeGap (Code L .int × Term)) :
    Except EncodeGap (TTerm (L.sort (Ty.result a Ty.pickError)) × Term) := do
  let (d, n, dt) ← collD L (.bag a) [a]
  let S := slotsOf (L.dtOf (.bag a)) dt n [L.sort a] b
  let R ← slotTerms f S
  let ks := R.map fun r => TTerm.share (s := .int) r.1
  let ws := ks.map fun k => TTerm.share (.eq (countT S (ks.map fun k' => .not (lt k k'))) (.int 1))
  let dv ← defaultSE L a
  let found ← ctorOf L (Ty.result a Ty.pickError) 0
    [(TTerm.pickT dv (List.zipWith (fun sl w => (sl.1, w, sl.2.1)) S ws)).raw]
  let tie ← ctorOf L (Ty.result a Ty.pickError) 1 [(← ctorOf L Ty.pickError 1 []).raw]
  let empty ← ctorOf L (Ty.result a Ty.pickError) 1 [(← ctorOf L Ty.pickError 0 []).raw]
  pure (.ite (anySlotT S ws) found (.ite (anySlotT S (S.map fun _ => .bool true)) tie empty), guardsTRaw S (R.map (·.2)))

/-- An effect of the kind `key`: its variant of the effect datatype, with the input and the terms of the values the
`ensures` and `on_answer` sites captured. -/
def effectT (key : EffectKey) (input : Term) (ens answer : List Term) :
    Except EncodeGap (TTerm (L.sort (.dsl .effect [key.event]))) := do
  let F ← Found.of L (.dsl .effect [key.event])
  let k ← need (lacksKind key.name key.fields) ((L.effectsOf key.event).findIdx? (·.same key))
  let de ← tupleD L key.ensures.keyΓ
  let da ← tupleD L key.answer.Γ
  pure (F.term (.ctor F.d k [input, .ctor de 0 ens, .ctor da 0 answer]))

/-- An effect of the own kind `key`: its variant of the effect datatype, after the request kinds', with the input and
the terms of the values the `on_answer` site captured. -/
def ownT (key : OwnKey) (input : Term) (answer : List Term) :
    Except EncodeGap (TTerm (L.sort (.dsl .effect [key.event]))) := do
  let F ← Found.of L (.dsl .effect [key.event])
  let k ← need (lacksKind key.name key.fields) ((L.ownsOf key.event).findIdx? (·.same key))
  let da ← tupleD L key.answer.Γ
  pure (F.term (.ctor F.d ((L.effectsOf key.event).length + k) [input, .ctor da 0 answer]))

/-- The code of each built-in that has an exact encoding: a table of term builders indexed by the built-in. -/
def primCode (p : Prim) (args : List Ty) (h : p.ok args = true) : Except EncodeGap (Code L (p.ty.inst args)) :=
  match p, args, h with
  | .length, _, _ => .ok fun (s, ()) => .ok (TTerm.len s, ttRaw)
  | .dateFromEpochDay, _, _ => .ok fun (n, ()) => .ok (n, ttRaw)
  | .dateAddDays, _, _ => .ok fun (d, n, ()) => .ok (.add d n, ttRaw)
  | .dateDaysBetween, _, _ => .ok fun (a, b, ()) => .ok (.sub b a, ttRaw)
  | .durationMilliseconds, _, _ | .durationToMilliseconds, _, _ => .ok fun (n, ()) => .ok (n, ttRaw)
  | .durationSeconds, _, _ => .ok fun (n, ()) => .ok (n.scale 1000, ttRaw)
  | .durationMinutes, _, _ => .ok fun (n, ()) => .ok (n.scale 60000, ttRaw)
  | .durationHours, _, _ => .ok fun (n, ()) => .ok (n.scale 3600000, ttRaw)
  | .durationAdd, _, _ => .ok fun (a, b, ()) => .ok (.add a b, ttRaw)
  | .instantAdd, _, _ => .ok fun (d, n, ()) => .ok (.add d n, ttRaw)
  | .instantDiff, _, _ => .ok fun (a, b, ()) => .ok (.sub b a, ttRaw)
  | .instantIsBefore, _, _ => .ok fun (a, b, ()) => .ok (TTerm.lt a b, ttRaw)
  | .instantIsAfter, _, _ => .ok fun (a, b, ()) => .ok (TTerm.lt b a, ttRaw)
  | .require, args, _ => .ok fun (holds, rej, next, ()) => do
    let (v, c) ← next ()
    let r ← Code.termE _ rej
    let a := (Ty.param 0).inst args
    let e := (Ty.param 1).inst args
    let err ← ctorOf L (Ty.result a e) 1 [r]
    pure (.ite holds v err, .ite holds.raw c ttRaw)
  | .bagSize, args, _ => .ok fun (b, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    pure (sizeT (slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b), ttRaw)
  | .bagFilter, args, _ => .ok fun (b, f, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let S := slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b
    let R ← slotTerms f S
    pure (slotsTerm (L.dtOf (.bag ((Ty.param 0).inst args))) dt (filterSlots S (R.map (·.1))), guardsTRaw S (R.map (·.2)))
  | .bagCount, args, _ => .ok fun (b, f, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let S := slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b
    let R ← slotTerms f S
    pure (countT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .bagSum, args, _ => .ok fun (b, f, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let S := slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b
    let R ← slotTerms f S
    pure (sumSlotT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .bagMap, args, _ => .ok fun (b, f, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let S := slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b
    let R ← slotTerms f S
    let (r, c) ← collOf L (.bag ((Ty.param 1).inst args)) [(Ty.param 1).inst args]
      (mapSlots (ss' := [L.sort ((Ty.param 1).inst args)]) (fun _ q => (q, ())) S (R.map (·.1)))
    pure (r, andTRaw (guardsTRaw S (R.map (·.2))) c)
  | .bagAny, args, _ => .ok fun (b, f, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let S := slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b
    let R ← slotTerms f S
    pure (anySlotT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .bagAll, args, _ => .ok fun (b, f, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let S := slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b
    let R ← slotTerms f S
    pure (allSlotT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .bagInsert, args, _ => .ok fun (b, x, ()) => do
    let (d, n, dt) ← collD L (.bag ((Ty.param 0).inst args)) [(Ty.param 0).inst args]
    let xt ← Code.sortedE _ x
    let (S', p) := insertSlots (xt, ()) (.bool true) (slotsOf (L.dtOf (.bag ((Ty.param 0).inst args))) dt n [L.sort ((Ty.param 0).inst args)] b)
    pure (slotsTerm (L.dtOf (.bag ((Ty.param 0).inst args))) dt S', .not p.raw)
  | .bagContains, args, _ => .ok fun (b, x, ()) => do
    let a := (Ty.param 0).inst args
    let (d, n, dt) ← collD L (.bag a) [a]
    let eq ← eqFn L a
    let xt ← Code.sortedE _ x
    let S := slotsOf (L.dtOf (.bag a)) dt n [L.sort ((Ty.param 0).inst args)] b
    pure (anySlotT S (hitQs eq xt S), ttRaw)
  | .bagMinBy, args, _ => .ok fun (b, f, ()) => pickCode L (fun k k' => .lt k k') ((Ty.param 0).inst args) b f
  | .bagMaxBy, args, _ => .ok fun (b, f, ()) => pickCode L (fun k k' => .lt k' k) ((Ty.param 0).inst args) b f
  | .tableNew, args, _ => .ok fun () => do
    let k := (Ty.param 0).inst args
    let v := (Ty.param 1).inst args
    let (d, n, dt) ← collD L (.table k v) [k, v]
    pure (slotsTerm (L.dtOf (.table k v)) dt (← emptySlots L [k, v] n), ttRaw)
  | .tableSize, args, _ => .ok fun (t, ()) => do
    let (d, n, dt) ← collD L (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      [(Ty.param 0).inst args, (Ty.param 1).inst args]
    pure (sizeT (slotsOf (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t), ttRaw)
  | .tableFilter, args, _ => .ok fun (t, f, ()) => do
    let (d, n, dt) ← collD L (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      [(Ty.param 0).inst args, (Ty.param 1).inst args]
    let S := slotsOf (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    let R ← slotTerms f S
    pure (slotsTerm (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt (filterSlots S (R.map (·.1))), guardsTRaw S (R.map (·.2)))
  | .tableMap, args, _ => .ok fun (t, f, ()) => do
    let k := (Ty.param 0).inst args
    let (d, n, dt) ← collD L (.table k ((Ty.param 1).inst args)) [k, (Ty.param 1).inst args]
    let S := slotsOf (L.dtOf (.table k ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    let R ← slotTerms f S
    let (r, c) ← collOf L (.table k ((Ty.param 2).inst args)) [k, (Ty.param 2).inst args]
      (mapSlots (ss := [L.sort k, L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort k, L.sort ((Ty.param 2).inst args)]) (fun (x, _) q => (x, q, ())) S (R.map (·.1)))
    pure (r, andTRaw (guardsTRaw S (R.map (·.2))) c)
  | .tableKeys, args, _ => .ok fun (t, ()) => do
    let k := (Ty.param 0).inst args
    let (d, n, dt) ← collD L (.table k ((Ty.param 1).inst args)) [k, (Ty.param 1).inst args]
    let S := slotsOf (L.dtOf (.table k ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    collOf L (.bag k) [k] (mapSlots (ss := [L.sort k, L.sort ((Ty.param 1).inst args)]) (ss' := [L.sort k]) (fun (x, _) _ => (x, ())) S (S.map fun _ => TTerm.bool true))
  | .tableValues, args, _ => .ok fun (t, ()) => do
    let v := (Ty.param 1).inst args
    let (d, n, dt) ← collD L (.table ((Ty.param 0).inst args) v) [(Ty.param 0).inst args, v]
    let S := slotsOf (L.dtOf (.table ((Ty.param 0).inst args) v)) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    collOf L (.bag v) [v] (mapSlots (ss := [L.sort ((Ty.param 0).inst args), L.sort v]) (ss' := [L.sort v]) (fun (_, y, _) _ => (y, ())) S (S.map fun _ => TTerm.bool true))
  | .tableCount, args, _ => .ok fun (t, f, ()) => do
    let (d, n, dt) ← collD L (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      [(Ty.param 0).inst args, (Ty.param 1).inst args]
    let S := slotsOf (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    let R ← slotTerms f S
    pure (countT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .tableAny, args, _ => .ok fun (t, f, ()) => do
    let (d, n, dt) ← collD L (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      [(Ty.param 0).inst args, (Ty.param 1).inst args]
    let S := slotsOf (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    let R ← slotTerms f S
    pure (anySlotT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .tableAll, args, _ => .ok fun (t, f, ()) => do
    let (d, n, dt) ← collD L (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))
      [(Ty.param 0).inst args, (Ty.param 1).inst args]
    let S := slotsOf (L.dtOf (.table ((Ty.param 0).inst args) ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    let R ← slotTerms f S
    pure (allSlotT S (R.map (·.1)), guardsTRaw S (R.map (·.2)))
  | .tableRemove, args, _ => .ok fun (t, key, ()) => do
    let k := (Ty.param 0).inst args
    let (d, n, dt) ← collD L (.table k ((Ty.param 1).inst args)) [k, (Ty.param 1).inst args]
    let eq ← eqFn L k
    let kt ← Code.sortedE _ key
    let S := slotsOf (L.dtOf (.table k ((Ty.param 1).inst args))) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t
    pure (slotsTerm (L.dtOf (.table k ((Ty.param 1).inst args))) dt (filterSlots S (keepQs eq kt S)), ttRaw)
  | .tableInsert, args, _ => .ok fun (t, key, val, ()) => do
    let k := (Ty.param 0).inst args
    let v := (Ty.param 1).inst args
    let (d, n, dt) ← collD L (.table k v) [k, v]
    let eq ← eqFn L k
    let kt ← Code.sortedE _ key
    let vt ← Code.sortedE _ val
    let (S', c) := putSlots eq (slotsOf (L.dtOf (.table k v)) dt n [L.sort ((Ty.param 0).inst args), L.sort ((Ty.param 1).inst args)] t) kt vt
    pure (slotsTerm (L.dtOf (.table k v)) dt S', c)
  | .bagFromList, args, _ => .ok fun (items, ()) => do
    let a := (Ty.param 0).inst args
    let (dl, nl, dt) ← collD L (.list a) [a]
    collOf L (.bag a) [a] (slotsOf (L.dtOf (.list a)) dt nl [L.sort a] items)
  | .tableFromList, args, _ => .ok fun (pairs, ()) => do
    let k := (Ty.param 0).inst args
    let v := (Ty.param 1).inst args
    let (d, n, dt) ← collD L (.table k v) [k, v]
    let (dl, nl, dtl) ← collD L (.list (.tuple [k, v])) [.tuple [k, v]]
    let eq ← eqFn L k
    let dp ← tupleD L [k, v]
    let (S, c) := putFrom eq d dt dp (← emptySlots L [k, v] n) (slotsOf (L.dtOf (.list (.tuple [k, v]))) dtl nl [.dt dp] pairs)
    pure (slotsTerm (L.dtOf (.table k v)) dt S, c)
  | .tableGet, args, _ => .ok fun (t, key, ()) => do
    let v := (Ty.param 1).inst args
    let kt ← Code.sortedE _ key
    let (hit, found) ← lookupCode L ((Ty.param 0).inst args) v t kt
    let ok ← ctorOf L (Ty.result v Ty.nil) 0 [found.raw]
    let nil ← ctorOf L Ty.nil 0 []
    pure (.ite hit ok (← ctorOf L (Ty.result v Ty.nil) 1 [nil.raw]), ttRaw)
  | .tableLookup, args, _ => .ok fun (t, key, rej, next, ()) => do
    let kt ← Code.sortedE _ key
    let (hit, found) ← lookupCode L ((Ty.param 0).inst args) ((Ty.param 1).inst args) t kt
    let fc ← Code.ofSortedE ((Ty.param 1).inst args) found
    let (r, c) ← next (fc, ())
    let rt ← Code.termE _ rej
    let a := (Ty.param 2).inst args
    let e := (Ty.param 3).inst args
    pure (.ite hit r (← ctorOf L (Ty.result a e) 1 [rt]), .ite hit.raw c ttRaw)
  | .fresh, _, _ => .ok fun (step, label, ()) => do
    let F ← Found.of L .id
    pure (F.term (.ctor F.d 0 [(TTerm.raw step), TTerm.raw label]), ttRaw)
  | .outsideId, _, _ => .ok fun (name, ()) => do
    let F ← Found.of L .id
    pure (F.term (.ctor F.d 1 [TTerm.raw name]), ttRaw)
  | .externalCommand, _, _ => .ok fun (name, ()) => match name with
    | .str n => .ok (n.1, ttRaw)
    | _ => .error (.unencodable .dynamicName)
  | .externalQuery, _, _ => .ok fun (name, ens, ()) => match name with
    | .str n => .ok ((n.1, ens), ttRaw)
    | _ => .error (.unencodable .dynamicName)
  | .requestCommand, args, _ => .ok fun (name, input, oa, ()) => do
    let it ← Code.termE _ input
    let key : EffectKey := ⟨(Ty.param 0).inst args, name, (Ty.param 1).inst args, (Ty.param 2).inst args,
      some ((Ty.param 3).inst args), .command, oa.key⟩
    pure (← effectT L key it [] oa.env, ttRaw)
  | .requestQuery, args, _ => .ok fun ((name, ens), input, oa, ()) => do
    let it ← Code.termE _ input
    let key : EffectKey := ⟨(Ty.param 0).inst args, name, (Ty.param 1).inst args, (Ty.param 2).inst args, none,
      .query ens.key, oa.key⟩
    pure (← effectT L key it ens.env oa.env, ttRaw)
  | .command, _, _ => .ok fun (name, _, _, _, _, ()) => match name with
    | .str n => .ok (n.1, ttRaw)
    | _ => .error (.unencodable .dynamicName)
  | .query, _, _ => .ok fun (name, _, _, _, ()) => match name with
    | .str n => .ok (n.1, ttRaw)
    | _ => .error (.unencodable .dynamicName)
  | .sendCommand, args, _ => .ok fun (name, input, oa, ()) => do
    let it ← Code.termE _ input
    let key : OwnKey := .command ((Ty.param 1).inst args) name ((Ty.param 2).inst args) ((Ty.param 3).inst args)
      ((Ty.param 4).inst args) oa.key
    pure (← ownT L key it oa.env, ttRaw)
  | .sendQuery, args, _ => .ok fun (name, input, oa, ()) => do
    let it ← Code.termE _ input
    let key : OwnKey := .query ((Ty.param 1).inst args) name ((Ty.param 2).inst args) ((Ty.param 3).inst args)
      ((Ty.param 4).inst args) oa.key
    pure (← ownT L key it oa.env, ttRaw)
  -- The built-ins that build a spec, a model or a scenario: the encoded fragment holds none of them.
  | p@.spec, _, _ | p@.service, _, _ | p@.eraseService, _, _ | p@.machine, _, _ | p@.eraseMachine, _, _ | p@.timers, _, _
  | p@.noTimers, _, _ | p@.lateByAtMost, _, _ | p@.noBound, _, _ | p@.reaction, _, _ | p@.external, _, _
  | p@.source, _, _ | p@.declareCommand, _, _ | p@.declareQuery, _, _ | p@.declareSource, _, _
  | p@.declareExternalCommand, _, _ | p@.declareExternalQuery, _, _ | p@.subscribe, _, _ | p@.model, _, _
  | p@.scope, _, _ | p@.explore, _, _ | p@.values, _, _ | p@.commandInput, _, _ | p@.queryInput, _, _ | p@.sourceInput, _, _
  | p@.externalCommandInput, _, _ | p@.externalQueryInput, _, _ | p@.ints, _, _ | p@.strings, _, _ | p@.dates, _, _ | p@.outsideIds, _, _
  | p@.budgetQuestions, _, _ | p@.budgetScriptBytes, _, _ | p@.budgetLargestScriptBytes, _, _
  | p@.budgetStates, _, _ | p@.budgetTransitions, _, _ | p@.budgetUndecided, _, _
  | p@.bound, _, _ | p@.tableField, _, _ | p@.bagField, _, _ | p@.listField, _, _ | p@.machineInstances, _, _ | p@.response, _, _ | p@.scenario, _, _ | p@.stepCommand, _, _ | p@.stepQuery, _, _ | p@.stepWait, _, _
  | p@.stepTimer, _, _ | p@.stepAnswerCommand, _, _ | p@.stepAnswerQuery, _, _ | p@.stepEvent, _, _
  | p@.fromMachine, _, _ | p@.fromReaction, _, _ | p@.stepCommandThen, _, _
    => .error (.unencodable (.builtin p.sig.name))

variable {G : List Ty} (gs : Encs L G)

mutual
/-- The code of an expression whose variables have the codes `σ`, with its condition. -/
def encode {Γ : List Ty} {t : Ty} : Expr G Γ t → Codes L Γ → Enc (Code L t)
  | .int n, _ => .ok (.int n, ttRaw)
  | .str s, _ => .ok (.str s, ttRaw)
  | .bool b, _ => .ok (.bool b, ttRaw)
  | .var v, σ => .ok (v.code σ, ttRaw)
  | .global v, _ => v.enc gs
  | @ExprAt.ctor _ _ _ i args vs v es, σ => do
    let (ss, c) ← encodes es σ
    let fs ← need (.unencodable (.function (.tuple (vs.get v)))) (Codes.terms? _ ss)
    pure (← adtCtor L i args vs v.val fs, c)
  | @ExprAt.field _ _ _ i args vs ft _ k _ e, σ => do
    let (x, c) ← encode e σ
    match h : L.find? (.adt i args vs) with
    | some (d, n) =>
      let F : Found L (.adt i args vs) := ⟨d, n, h⟩
      pure (← need (.unencodable (.function ft)) (Code.ofSorted? ft (fieldT d k (F.view x) 0 (vs.length - 1))), c)
    | none => .error (lacks (.adt i args vs))
  | @ExprAt.index _ _ _ ts e k, σ => do
    let (x, c) ← encode e σ
    let F ← Found.of L (.tuple ts)
    pure (← need (.unencodable (.function (ts.get k))) (Code.ofSorted? (ts.get k) (.sel F.d 0 k.val (F.view x))), c)
  | @ExprAt.update _ _ _ i args fs e p, σ => do
    let (x, c) ← encode e σ
    match h : L.find? (.adt i args [fs]) with
    | some (d, _) =>
      let (ys, c') ← encodePatch p σ (fun j => .sel d 0 j (TTerm.raw x)) 0
      pure (TTerm.ofFound h (.ctor d 0 ys), andTRaw c c')
    | none => .error (lacks (.adt i args [fs]))
  | .call f args, σ => do
    let (sf, c1) ← encode f σ
    let (ss, c2) ← encodes args σ
    let (r, c3) ← sf (Codes.share _ ss)
    pure (r, andTRaw c1 (andTRaw c2 c3))
  | .lam body, σ => .ok (fun xs => encode body (Codes.append xs σ), ttRaw)
  | .let_ e body, σ => do
    let (s, c1) ← encode e σ
    let (r, c2) ← encode body (Code.share _ s, σ)
    pure (r, andTRaw c1 c2)
  | .case e cs _, σ => do
    let (s, c1) ← encode e σ
    let (r, c2) ← encodeCase cs rfl σ (Code.share _ s)
    pure (r, andTRaw c1 c2)
  | @ExprAt.list _ _ _ t items, σ => do
    let (ss, c1) ← encodeItems items σ
    let ts ← ss.mapM fun s => Code.sortedE t s
    let (r, c2) ← listOf L t ts
    pure (r, andTRaw c1 c2)
  | @ExprAt.tuple _ _ _ ts es, σ => do
    let (ss, c) ← encodes es σ
    let fs ← need (.unencodable (.function (.tuple ts))) (Codes.terms? _ ss)
    let F ← Found.of L (.tuple ts)
    pure (F.term (.ctor F.d 0 fs), c)
  | .bin op l r, σ => do
    let (x, c1) ← encode l σ
    let (y, c2) ← encode r σ
    pure (← encodeBin L op x y, andTRaw c1 c2)
  | .not e, σ => do
    let (x, c) ← encode e σ
    pure (.not x, c)
  | .neg e, σ => do
    let (x, c) ← encode e σ
    pure (.sub (.int 0) x, c)
  | .prim p args h, _ => do pure (← primCode L p args h, ttRaw)
  | @ExprAt.close _ _ _ Γ' _ site env _ _ _ _, σ => do
    let (ss, c) ← encodes env σ
    let ts ← need (.unencodable (.function (.tuple Γ'))) (Codes.terms? _ ss)
    pure (⟨⟨site, Γ'⟩, ts⟩, c)
  | .closeEffect .., _ => .error (.unencodable .effectClosure)
def encodes {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → Codes L Γ → Enc (Codes L ts)
  | .nil, _ => .ok ((), ttRaw)
  | .cons e es, σ => do
    let (s, c1) ← encode e σ
    let (ss, c2) ← encodes es σ
    pure ((s, ss), andTRaw c1 c2)
def encodeItems {Γ : List Ty} {t : Ty} : Items G Γ t → Codes L Γ → Enc (List (Code L t))
  | .nil, _ => .ok ([], ttRaw)
  | .cons e es, σ => do
    let (s, c1) ← encode e σ
    let (ss, c2) ← encodeItems es σ
    pure (s :: ss, andTRaw c1 c2)
/-- The terms of the updated fields, from field `j`; `keep j` is field `j` of the old value. -/
def encodePatch {Γ : List Ty} {ts : List Ty} : Patch G Γ ts → Codes L Γ → (Nat → Term) → Nat → Enc (List Term)
  | .nil, _, _, _ => .ok ([], ttRaw)
  | .keep rest, σ, keep, j => do
    let (ys, c) ← encodePatch rest σ keep (j + 1)
    pure (keep j :: ys, c)
  | @PatchAt.set _ _ _ t _ e rest, σ, keep, j => do
    let (s, c1) ← encode e σ
    let y ← Code.termE t s
    let (ys, c2) ← encodePatch rest σ keep (j + 1)
    pure (y :: ys, andTRaw c1 c2)
/-- The clauses' value as a chain of `ite` over their match conditions; `none` when there is no clause. The last
clause needs no test: exhaustiveness rules out falling past it. -/
def encodeClauses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → Codes L Γ → Code L t →
    Except EncodeGap (Option (Code L r × Term))
  | .nil, _, _ => .ok none
  | .cons p body rest, σ, s => do
    let (m, δ) ← encodePat L p s
    let (vb, cb) ← encode body (Codes.append δ σ)
    match ← encodeClauses rest σ s with
    | none => pure (some (vb, cb))
    | some (vr, cr) => pure (some (← need (.unencodable (.function r)) (Code.ite? r m vb vr), .ite m.raw cb cr))
  | .guarded p g body rest, σ, s => do
    let (m, δ) ← encodePat L p s
    let (vg, cg) ← encode g (Codes.append δ σ)
    let (vb, cb) ← encode body (Codes.append δ σ)
    match ← encodeClauses rest σ s with
    | none => pure (some (vb, andTRaw cg cb))
    | some (vr, cr) =>
      pure (some (← need (.unencodable (.function r)) (Code.ite? r (.and m vg) vb vr),
        .ite m.raw (andTRaw cg (.ite vg.raw cb cr)) cr))
/-- The code of a case's clauses, of which there is one at least: `encodeClauses` without the empty list. -/
def encodeCase {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → ne = true → Codes L Γ →
    Code L t → Enc (Code L r)
  | .nil, h, _, _ => nomatch h
  | .cons p body rest, _, σ, s => do
    let (m, δ) ← encodePat L p s
    let (vb, cb) ← encode body (Codes.append δ σ)
    match ← encodeClauses rest σ s with
    | none => pure (vb, cb)
    | some (vr, cr) => pure (← need (.unencodable (.function r)) (Code.ite? r m vb vr), .ite m.raw cb cr)
  | .guarded p g body rest, _, σ, s => do
    let (m, δ) ← encodePat L p s
    let (vg, cg) ← encode g (Codes.append δ σ)
    let (vb, cb) ← encode body (Codes.append δ σ)
    match ← encodeClauses rest σ s with
    | none => pure (vb, andTRaw cg cb)
    | some (vr, cr) =>
      pure (← need (.unencodable (.function r)) (Code.ite? r (.and m vg) vb vr),
        .ite m.raw (andTRaw cg (.ite vg.raw cb cr)) cr)
end

/-- A case's clauses code as the list of them does, where there is one at least. -/
theorem encodeClauses_case {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (cs : Clauses G Γ t r sh ne)
    (h : ne = true) (σ : Codes L Γ) (s : Code L t) : encodeClauses L gs cs σ s = some <$> encodeCase L gs cs h σ s := by
  cases cs with
  | nil => cases h
  | cons p body rest =>
    simp only [encodeClauses, encodeCase, map_bind]
    congr; funext; congr; funext; congr; funext o
    cases o <;> simp
  | guarded p g body rest =>
    simp only [encodeClauses, encodeCase, map_bind]
    congr; funext; congr; funext; congr; funext; congr; funext o
    cases o <;> simp

end

/-- Each global's code, from the ones before it. -/
def _root_.Tazuna.Ir.Defs.encode (L : Layout) : {G : List Ty} → Defs G → Encs L G
  | [], .nil => ()
  -- A model's value or a scenario has no sort, and no service's step reads one.
  | _ :: _, .snoc defs t body =>
    let gs := defs.encode L
    (if t.outsideSteps then .error (.unencodable (.unsortable t)) else Smt.encode L gs body (), gs)

/-! Layouts for scripts: the datatypes an expression meets, each after the datatypes its fields use. -/

namespace Layout

/-- The layout with `t` as its next datatype, unless it already has it. -/
def push (L : Layout) (t : Ty) (n : Nat := 0) : Layout :=
  if (L.find? t).isSome then L else { L with types := L.types ++ [(t, n)] }

section
variable (slots : Ty → Nat) (dsl : Layout → Dsl → List Ty → Layout)

mutual
/-- The layout with every datatype `t` needs: its fields' types first, so each datatype refers only to earlier
ones. A bag, table or list gets `slots` of its type, each a tuple of an occupied flag and the item. `dsl` adds what a
structure type needs. -/
def addTyWith (L : Layout) : Ty → Layout
  | .tuple ts => (addTysWith L ts).push (.tuple ts)
  | .adt i a vs => (addTyssWith L vs).push (.adt i a vs)
  | .id => L.push .id
  | .list t => ((addTyWith L t).push (.tuple [Ty.bool, t])).push (.list t) (slots (.list t))
  | .fn ps r => addTyWith (addTysWith L ps) r
  | .bag t => ((addTyWith L t).push (.tuple [Ty.bool, t])).push (.bag t) (slots (.bag t))
  | .table k v => (((addTyWith (addTyWith L k) v)).push (.tuple [Ty.bool, k, v])).push (.table k v) (slots (.table k v))
  | .dsl k a => dsl L k a
  | .int | .str | .point _ | .param _ | .span | .bool => L
def addTysWith (L : Layout) : List Ty → Layout
  | [] => L
  | t :: ts => addTysWith (addTyWith L t) ts
def addTyssWith (L : Layout) : List (List Ty) → Layout
  | [] => L
  | ts :: vs => addTyssWith (addTysWith L ts) vs
end

/-- The effect datatype of the event type `e`, after the types of its kinds' fields, which are data. -/
def addEffect (L : Layout) (e : Ty) : Layout :=
  ((L.effectFields e).foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L).push (.dsl .effect [e])

/-- The slot count of each type, except that a list of effects of an event type no effect kind names has none: no
effect value of that type has a code, so every list of them that has one is empty. -/
def effectSlots (L : Layout) : Ty → Nat
  | .list (.dsl .effect [e]) => if (L.effectFields e).isEmpty then 0 else slots (.list (.dsl .effect [e]))
  | t => slots t

/-- The layout with every datatype the types `ts` need, an effect type's included. -/
def addTys (L : Layout) (ts : List Ty) : Layout :=
  addTysWith (effectSlots slots L) (fun L k a => match k, a with
    | .effect, [e] => addEffect (effectSlots slots L) L e | _, _ => L) L ts

end

/-- The sort that codes values of a first-order type. -/
def srt? (L : Layout) (t : Ty) : Option SmtSort :=
  match t with
  | .int | .point _ | .span | .dsl .fresh _ => some .int
  | .str => some .str
  | .bool => some .bool
  | t => (L.find? t).map fun (d, _) => .dt d

/-- The declaration of a layout entry's datatype. -/
def datatype? (L : Layout) : Ty × Nat → Option Datatype
  | (.tuple ts, _) => do pure ⟨[← ts.mapM L.srt?]⟩
  -- A datatype needs a constructor (SMT-LIB declares none without one), so a type without variants gets one that codes
  -- no value; so does the effect datatype with no kind.
  | (.adt _ _ [], _) => some ⟨[[]]⟩
  | (.adt _ _ vs, _) => do pure ⟨← vs.mapM (·.mapM L.srt?)⟩
  | (.id, _) => some ⟨[[.int, .str], [.str]]⟩
  | (.bag t, n) | (.list t, n) => do pure ⟨[List.replicate n (← L.srt? (.tuple [Ty.bool, t]))]⟩
  | (.table k v, n) => do pure ⟨[List.replicate n (← L.srt? (.tuple [Ty.bool, k, v]))]⟩
  | (.dsl .effect [e], _) => match L.effectFields e with
    | [] => some ⟨[[]]⟩
    | fss => do pure ⟨← fss.mapM (·.mapM L.srt?)⟩
  | _ => none

def datatypes? (L : Layout) : Option (List Datatype) := L.types.mapM L.datatype?

end Layout

section
variable {G : List Ty}

mutual
/-- The type of every node of an expression, which a layout for it must cover. -/
def ExprAt.tys {Γ : List Ty} {t : Ty} : Expr G Γ t → List Ty
  | .ctor _ es => t :: ExprsAt.tys es
  | .field _ _ _ e => t :: ExprAt.tys e
  | .index e _ => t :: ExprAt.tys e
  | .update e p => t :: ExprAt.tys e ++ PatchAt.tys p
  | .call f args => t :: ExprAt.tys f ++ ExprsAt.tys args
  | .lam body => t :: ExprAt.tys body
  | .let_ e body => t :: ExprAt.tys e ++ ExprAt.tys body
  | @ExprAt.case _ _ _ u _ _ e cs _ => t :: u :: ExprAt.tys e ++ ClausesAt.tys cs
  | .list items => t :: ItemsAt.tys items
  | .tuple es => t :: ExprsAt.tys es
  | .bin _ l r => t :: ExprAt.tys l ++ ExprAt.tys r
  | .not e | .neg e => t :: ExprAt.tys e
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => t :: ExprsAt.tys env ++ ExprAt.tys body
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => [t]
def ExprsAt.tys {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → List Ty
  | .nil => []
  | .cons e es => ExprAt.tys e ++ ExprsAt.tys es
def ItemsAt.tys {Γ : List Ty} {t : Ty} : Items G Γ t → List Ty
  | .nil => []
  | .cons e es => ExprAt.tys e ++ ItemsAt.tys es
def PatchAt.tys {Γ : List Ty} {ts : List Ty} : Patch G Γ ts → List Ty
  | .nil => []
  | .keep rest => PatchAt.tys rest
  | .set e rest => ExprAt.tys e ++ PatchAt.tys rest
def ClausesAt.tys {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List Ty
  | .nil => []
  | .cons _ body rest => ExprAt.tys body ++ ClausesAt.tys rest
  | .guarded _ g body rest => ExprAt.tys g ++ ExprAt.tys body ++ ClausesAt.tys rest
end

end

/-- The types an expression computes with: every node's, the kept functions it writes included. -/
def tysC : Collect Ty := fun _ e => ExprAt.tys e

section
variable {G : List Ty}

mutual
/-- The type and length of every list literal of an expression but a scenario's, which no step runs. A list type's
longest literal is its slot count; a list from an input can be longer, so a verdict's bounds name it. -/
def ExprAt.lits {Γ : List Ty} {t : Ty} : Expr G Γ t → List (Ty × Nat)
  | .list items => (t, ItemsAt.len items) :: ItemsAt.lits items
  | .ctor _ es | .tuple es => ExprsAt.lits es
  | .field _ _ _ e | .index e _ | .lam e | .not e | .neg e => ExprAt.lits e
  | .update e p => ExprAt.lits e ++ PatchAt.lits p
  | .call f args => if f.scenarioPrim then [] else ExprAt.lits f ++ ExprsAt.lits args
  | .let_ e body | .bin _ e body => ExprAt.lits e ++ ExprAt.lits body
  | .case e cs _ => ExprAt.lits e ++ ClausesAt.lits cs
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.lits env ++ ExprAt.lits body
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
def ExprsAt.lits {Γ : List Ty} {ts : List Ty} : Exprs G Γ ts → List (Ty × Nat)
  | .nil => []
  | .cons e es => ExprAt.lits e ++ ExprsAt.lits es
def ItemsAt.lits {Γ : List Ty} {t : Ty} : Items G Γ t → List (Ty × Nat)
  | .nil => []
  | .cons e es => ExprAt.lits e ++ ItemsAt.lits es
def ItemsAt.len {Γ : List Ty} {t : Ty} : Items G Γ t → Nat
  | .nil => 0
  | .cons _ es => ItemsAt.len es + 1
def PatchAt.lits {Γ : List Ty} {ts : List Ty} : Patch G Γ ts → List (Ty × Nat)
  | .nil => []
  | .keep rest => PatchAt.lits rest
  | .set e rest => ExprAt.lits e ++ PatchAt.lits rest
def ClausesAt.lits {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List (Ty × Nat)
  | .nil => []
  | .cons _ body rest => ExprAt.lits body ++ ClausesAt.lits rest
  | .guarded _ g body rest => ExprAt.lits g ++ ExprAt.lits body ++ ClausesAt.lits rest
end

end

/-- The type and length of every list literal an expression writes. -/
def litsC : Collect (Ty × Nat) := fun _ e => ExprAt.lits e

/-- The list type whose literals write a collection's items: a list's own, a bag's of its items and a table's of its
pairs, as `bag.from_list` and `table.from_list` take them. -/
def Ty.itemList : Ty → Option Ty
  | .list a => some (.list a)
  | .bag a => some (.list a)
  | .table k v => some (.list (.tuple [k, v]))
  | _ => none

/-- The longest literal among `lits` of the list type that writes the type's items (`Ty.itemList`), 0 for a type
with none. -/
def longestLit (lits : List (Ty × Nat)) (t : Ty) : Nat := match Ty.itemList t with
  | some l => lits.foldl (fun m (u, k) => if (Ty.same u l).isSome then max m k else m) 0
  | none => 0

mutual
/-- Each list, bag and table inside a value, the value itself first, as its type with how many items it holds. -/
def Ty.sizes : (t : Ty) → t.den → List (Ty × Nat)
  | .list t, xs => (.list t, (show List t.den from xs).length) :: (show List t.den from xs).flatMap (Ty.sizes t)
  | .bag t, xs => (.bag t, (show List t.den from xs).length) :: (show List t.den from xs).flatMap (Ty.sizes t)
  | .table k w, x => (.table k w, x.1.length) :: x.1.flatMap fun e => Ty.sizes k e.1 ++ Ty.sizes w e.2
  | .tuple ts, x => Ty.sizesVs ts x
  | .adt _ _ vs, x => Ty.sizesAlts vs x
  | _, _ => []
def Ty.sizesVs : (ts : List Ty) → Ty.dens ts → List (Ty × Nat)
  | [], _ => []
  | t :: ts, (x, xs) => Ty.sizes t x ++ Ty.sizesVs ts xs
def Ty.sizesAlts : (vs : List (List Ty)) → Ty.alts vs → List (Ty × Nat)
  | [], _ => []
  | fs :: _, .inl x => Ty.sizesVs fs x
  | _ :: vs, .inr y => Ty.sizesAlts vs y
end

/-- The most items a collection of the type holds among `caps` (`Ty.sizes`), 0 for a type with none and for a type
that is no collection. -/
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

/-- The slot count of each type: every collection at least the longest literal that writes its items, so a value the
spec writes fits, and at least `base`, its bound. -/
def listSlots (base : Ty → Nat) (lits : List (Ty × Nat)) (t : Ty) : Nat := max (base t) (longestLit lits t)

end Tazuna.Smt
