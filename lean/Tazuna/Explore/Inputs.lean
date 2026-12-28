import Tazuna.Semantics.BehaviorTarget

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
  instants : Thunk (List Int)
  items : Nat

/-- Values in an order, each made where it is asked for: a few of many cost only themselves. -/
structure Choices (α : Type) where
  size : Nat
  get : Fin size → α

section
variable {α β γ : Type}

def Choices.empty : Choices α := ⟨0, nofun⟩

def Choices.ofList (xs : List α) : Choices α :=
  let xs := xs.toArray
  ⟨xs.size, fun i => xs[i]⟩

def Choices.toList (c : Choices α) : List α := List.ofFn c.get

def Choices.map (f : α → β) (c : Choices α) : Choices β := ⟨c.size, fun i => f (c.get i)⟩

/-- Those of `a`, then those of `b`. -/
def Choices.append (a b : Choices α) : Choices α :=
  ⟨a.size + b.size, fun i => if h : i < a.size then a.get ⟨i, h⟩ else b.get ⟨i - a.size, by omega⟩⟩

def Choices.all (cs : List (Choices α)) : Choices α := cs.foldr .append .empty

/-- `f` of each of `a` with each of `b`, those of `a` varying slowest. -/
def Choices.times (f : α → β → γ) (a : Choices α) (b : Choices β) : Choices γ :=
  ⟨a.size * b.size, fun i =>
    have h : 0 < b.size := Nat.pos_of_ne_zero fun h => by have := i.isLt; simp [h] at this
    f (a.get ⟨i / b.size, (Nat.div_lt_iff_lt_mul h).2 i.isLt⟩) (b.get ⟨i % b.size, Nat.mod_lt _ h⟩)⟩

#guard (((Choices.ofList [1, 2]).times (·, ·) (.ofList ["a", "b", "c"])).append (.ofList [(3, "d")])).toList ==
  [(1, "a"), (1, "b"), (1, "c"), (2, "a"), (2, "b"), (2, "c"), (3, "d")]

end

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

variable {T : Program}

/-- Every tuple whose `k`-th value (counting from `k0`) is one of `f t _ k`, in order (the first value varies slowest). -/
def tupleChoices {D : Dsl → List Ty → Carrier} : (ts : List Ty) →
    ((t : Ty) → t ∈ ts → Nat → Choices (Ty.semWith D T t).1) → (k0 : Nat) → Choices (Ty.semsWith D T ts).1
  | [], _, _ => .ofList [()]
  | _ :: ts, f, k => (f _ List.mem_cons_self k).times (·, ·)
    (tupleChoices ts (fun t' h => f t' (List.mem_cons_of_mem _ h)) (k + 1))

/-- Every value of the variants `vs` whose fields are one of `f v`, variant by variant. -/
def altChoices {D : Dsl → List Ty → Carrier} : (vs : List (Alt Ty)) →
    ((v : Fin vs.length) → Choices (Ty.semsWith D T (vs.get v).tys).1) → Choices (Ty.semAltsWith D T vs).1
  | [], _ => .empty
  | _ :: vs, f => ((f ⟨0, by simp⟩).map .inl).append ((altChoices vs fun v => f v.succ).map .inr)

/-- The values tried of the type at the place whose outermost constructor `keep` keeps. Those of a collection are all
made at once, as `items` is small. -/
def cands (d : Domain) (p : Place) (t : Ty) (keep : Option String → Bool := fun _ => true) : Choices (t.den0 T) :=
  match t with
  | .int | .span => .ofList (d.ints p)
  | .str => .ofList (d.strs p)
  | .bool => .ofList ([true, false].filter fun b => keep (variantOf (T := T) .bool b))
  | .point .ms => .ofList d.instants.get
  | .point .day => .ofList (d.dates p)
  | .id => .ofList d.ids
  | .list t => .ofList (seqs (cands d p t).toList d.items)
  | .bag t => .ofList (picks false (cands d p t).toList d.items)
  | .table k v =>
    let vs := (cands d p v).toList
    .ofList <| (picks true (cands d p k).toList d.items).flatMap fun ks =>
      (pairsOf vs ks).filterMap fun xs =>
        if h : KeysUnique (Ty.semWith Dsl.base T k).2 xs then some ⟨xs, h⟩ else none
  | .tuple ts => tupleChoices ts (fun t _ k => cands d (p.item none k) t) 0
  | .adt i args =>
    let alts := TypeDecl.altsAt T i args
    (altChoices alts fun a => if keep (variantName alts a) then
      tupleChoices _ (fun t _ k => cands d (p.item (some i) k) t) 0 else .empty).map Adt.ofAlts
  | .fn .. | .param _ | .dsl .. => .empty
termination_by t.size T

end Tazuna.Explore
