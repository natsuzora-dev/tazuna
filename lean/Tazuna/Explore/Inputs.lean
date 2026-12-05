import Tazuna.Semantics.Run

/-! The inputs `explore` tries from a state, TLC's next-state relation over the constants a model gives: per input kind,
every value its type allows over the leaves the rules' limits, the model and the state give (`Domain`). An Int, String
or Date field takes the values of its place (`Place`), an id one the service made that an out line showed and the state
still holds, an outside id the state holds or the spec names, or one of the kind's `outside_ids`, an instant one of the
times a step can tell apart (`Node.times`), and a list, bag or table at most explore's `items_at_most` items. A fresh-id
source takes none: it never crosses the wire. Every choice is a list in a fixed order, so the inputs and their order are
a function of the state. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

/-- Where a leaf of an input sits, which picks the Ints, Strings and Dates it takes: the caller, the input itself (an
answer or an event for those kinds), or field `index` of the type at `decl` in the program's type table. -/
inductive Place where
  | caller
  | input
  | field (decl index : Nat)
deriving DecidableEq

/-- The place of field `k` of a value of the type at `i` that sits at `here`. A prelude type's fields (`Option`'s,
`Result`'s) keep their container's place, as they name no field of the spec. -/
def Place.enter (here : Place) (i k : Nat) : Place := if i < PreludeTy.all.length then here else .field i k

/-- The place of the `k`th item of a list of types: `decl`'s field, or the container's place for a tuple's items. -/
def Place.item (here : Place) (decl : Option Nat) (k : Nat) : Place :=
  match decl with
  | some i => here.enter i k
  | none => here

/-- What the leaves of one input kind's values range over, the Ints, Strings and Dates per place. -/
structure Domain where
  ints : Place → List Int
  strs : Place → List Str
  dates : Place → List Int
  ids : List IdV
  instants : List Int
  items : Nat

/-- Every list of at most `n` items of `xs`. -/
def seqs {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: xs.flatMap fun x => (seqs xs n).map (x :: ·)

/-- Every list of at most `n` items of `xs` whose positions in `xs` do not decrease (`strict`: increase): each
multiset (each set) of `xs` once. -/
def picks {α : Type} (strict : Bool) : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => [[]]
  | x :: xs, n + 1 => (picks strict (if strict then xs else x :: xs) n).map (x :: ·) ++ picks strict xs (n + 1)
termination_by xs n => (n, xs.length)

/-- Every way to give each key one of the values `vs`, in the keys' order. -/
def pairsOf {α β : Type} (vs : List β) : List α → List (List (α × β))
  | [] => [[]]
  | k :: ks => vs.flatMap fun x => (pairsOf vs ks).map ((k, x) :: ·)

mutual
/-- The values of the type explore tries at the place `p`. A list's, bag's or table's items and a tuple's items sit at
their container's place. -/
def cands (d : Domain) (p : Place) : (t : Ty) → List t.den0
  | .int | .span => d.ints p
  | .str => d.strs p
  | .bool => [true, false]
  | .point .ms => d.instants
  | .point .day => d.dates p
  | .id => d.ids
  | .list t => seqs (cands d p t) d.items
  | .bag t => picks false (cands d p t) d.items
  | .table k v =>
    let vs := cands d p v
    (picks true (cands d p k) d.items).flatMap fun ks =>
      (pairsOf vs ks).filterMap fun xs =>
        if h : KeysUnique (Ty.semWith Dsl.base k).2 xs then some ⟨xs, h⟩ else none
  | .tuple ts => candss d p none 0 ts
  | .adt i _ vs => candAlts d p i vs
  | .fn .. | .param _ | .dsl .. => []
/-- The values of the types `ts` from the `k`th on, the items of a tuple at `p` (`decl` none) or the fields of a
variant of the type at `decl`. -/
def candss (d : Domain) (p : Place) (decl : Option Nat) (k : Nat) : (ts : List Ty) → List (Ty.semsWith Dsl.base ts).1
  | [] => [()]
  | t :: ts => (cands d (p.item decl k) t).flatMap fun x => (candss d p decl (k + 1) ts).map (x, ·)
def candAlts (d : Domain) (p : Place) (i : Nat) : (vs : List (List Ty)) → List (Ty.semAltsWith Dsl.base vs).1
  | [] => []
  | fs :: vs => (candss d p (some i) 0 fs).map .inl ++ (candAlts d p i vs).map .inr
end

end Tazuna.Explore
