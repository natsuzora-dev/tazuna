import Tazuna.Semantics.Run

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

inductive Place where
  | caller
  | payload
  | field (decl index : Nat)
deriving DecidableEq

def Place.enter (here : Place) (i k : Nat) : Place := if i < PreludeTy.all.length then here else .field i k

def Place.item (here : Place) (decl : Option Nat) (k : Nat) : Place :=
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

mutual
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
def candss (d : Domain) (p : Place) (decl : Option Nat) (k : Nat) : (ts : List Ty) → List (Ty.semsWith Dsl.base ts).1
  | [] => [()]
  | t :: ts => (cands d (p.item decl k) t).flatMap fun x => (candss d p decl (k + 1) ts).map (x, ·)
def candAlts (d : Domain) (p : Place) (i : Nat) : (vs : List (Alt Ty)) → List (Ty.semAltsWith Dsl.base vs).1
  | [] => []
  | ⟨_, fs⟩ :: vs => (candFields d p (some i) 0 fs).map .inl ++ (candAlts d p i vs).map .inr
def candFields (d : Domain) (p : Place) (decl : Option Nat) (k : Nat) : (ts : List (Field Ty)) → List (Ty.semFieldsWith Dsl.base ts).1
  | [] => [()]
  | ⟨_, t⟩ :: ts => (cands d (p.item decl k) t).flatMap fun x => (candFields d p decl (k + 1) ts).map (x, ·)
end

end Tazuna.Explore
