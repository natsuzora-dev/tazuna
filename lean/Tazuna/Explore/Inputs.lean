import Tazuna.Semantics.Run

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

inductive Place where
  | caller
  | payload
  | field (decl : DeclaredName) (index : Nat)
deriving DecidableEq

def Place.enter (here : Place) (type : TypeName) (k : Nat) : Place :=
  match type with
  | .prelude _ => here
  | .declared n => .field n k

def Place.item (here : Place) (decl : Option TypeName) (k : Nat) : Place :=
  match decl with
  | some i => here.enter i k
  | none => here

structure Domain where
  ints : Place → List Int
  strs : Place → List Str
  dates : Place → List Int
  ids : List IdV
  instants : List Int
  items : Nat

def seqs {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: xs.flatMap fun x => (seqs xs n).map (x :: ·)

def picks {α : Type} (strict : Bool) : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => [[]]
  | x :: xs, n + 1 => (picks strict (if strict then xs else x :: xs) n).map (x :: ·) ++ picks strict xs (n + 1)
termination_by xs n => (n, xs.length)

def pairsOf {α β : Type} (vs : List β) : List α → List (List (α × β))
  | [] => [[]]
  | k :: ks => vs.flatMap fun x => (pairsOf vs ks).map ((k, x) :: ·)

variable {T : TypeTable}

/-- Every tuple whose `k`-th value (counting from `k0`) is one of `f t _ k`, in order (the first value varies slowest). -/
def tupleChoices {D : Dsl → List Ty → Carrier} : (ts : List Ty) →
    ((t : Ty) → t ∈ ts → Nat → List (Ty.semWith D T t).1) → (k0 : Nat) → List (Ty.semsWith D T ts).1
  | [], _, _ => [()]
  | _ :: ts, f, k => (f _ List.mem_cons_self k).flatMap fun x =>
    (tupleChoices ts (fun t' h => f t' (List.mem_cons_of_mem _ h)) (k + 1)).map (x, ·)

/-- Every value of the variants `vs` whose fields are one of `f v`, variant by variant. -/
def altChoices {D : Dsl → List Ty → Carrier} : (vs : List (Alt Ty)) →
    ((v : Fin vs.length) → List (Ty.semsWith D T (vs.get v).tys).1) → List (Ty.semAltsWith D T vs).1
  | [], _ => []
  | _ :: vs, f => (f ⟨0, by simp⟩).map .inl ++ (altChoices vs fun v => f v.succ).map .inr

def cands (d : Domain) (p : Place) : (t : Ty) → List (t.den0 T)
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
        if h : KeysUnique (Ty.semWith Dsl.base T k).2 xs then some ⟨xs, h⟩ else none
  | .tuple ts => tupleChoices ts (fun t _ k => cands d (p.item none k) t) 0
  | .adt i args => (altChoices (TypeDecl.altsAt T i args) fun _ =>
      tupleChoices _ (fun t _ k => cands d (p.item (some i) k) t) 0).map Adt.ofAlts
  | .fn .. | .param _ | .dsl .. => []
termination_by t => t.size T

end Tazuna.Explore
