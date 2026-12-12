import Tazuna.Trace.Tree

namespace Tazuna.Trace

open Tazuna.Ir

abbrev PartialBinding1 (κ : Type) := List (κ × String)

namespace PartialBinding1

variable {κ : Type} [DecidableEq κ]

def keyOf (b : PartialBinding1 κ) (s : String) : Option κ := (b.find? (·.2 == s)).map (·.1)

/-- The name `b` binds `k` to, else the name `f` gives it. -/
def over (b : PartialBinding1 κ) (f : κ → String) (k : κ) : String :=
  match b.lookup k with
  | some s => s
  | none => f k

def Binds (b : PartialBinding1 κ) (k : κ) : Prop := ∃ s, (k, s) ∈ b

structure OneToOne (b : PartialBinding1 κ) : Prop where
  keys : ∀ k s s', (k, s) ∈ b → (k, s') ∈ b → s = s'
  names : ∀ k k' s, (k, s) ∈ b → (k', s) ∈ b → k = k'

structure Grows (b : PartialBinding1 κ) (ks : List κ) (b' : PartialBinding1 κ) : Prop where
  keeps : ∀ p ∈ b, p ∈ b'
  new : ∀ p ∈ b', p ∈ b ∨ p.1 ∈ ks
  covers : ∀ k ∈ ks, b'.Binds k
  one : b'.OneToOne

end PartialBinding1

structure PartialBinding where
  ids : PartialBinding1 IdV := []
  wires : PartialBinding1 Nat := []

structure PartialBinding.OneToOne (b : PartialBinding) : Prop where
  ids : b.ids.OneToOne
  wires : b.wires.OneToOne

def PartialBinding.Binds (b : PartialBinding) : Key → Prop
  | .id x => b.ids.Binds x
  | .wire n => b.wires.Binds n

structure Grows (b : PartialBinding) (ks : List Key) (b' : PartialBinding) : Prop where
  ids : b.ids.Grows (Key.ids ks) b'.ids
  wires : b.wires.Grows (Key.wires ks) b'.wires

theorem Grows.one {b b' : PartialBinding} {ks : List Key} (h : Grows b ks b') : b'.OneToOne := ⟨h.ids.one, h.wires.one⟩

theorem Grows.covers {b b' : PartialBinding} {ks : List Key} (h : Grows b ks b') : ∀ k ∈ ks, b'.Binds k
  | .id _, hk => h.ids.covers _ (Key.mem_ids.2 hk)
  | .wire _, hk => h.wires.covers _ (Key.mem_wires.2 hk)

def idNames (n : Nat) : List String := (List.range n).map fun j => s!"id{j + 1}"

structure PartialBinding.Ok (ns : PartialBinding) : Prop where
  fresh : ∀ p ∈ ns.ids, ∀ s, p.1 ≠ .named s
  names : ns.ids.map (·.2) = idNames ns.ids.length

theorem PartialBinding.ok_empty : ({} : PartialBinding).Ok := ⟨nofun, rfl⟩

def wireNames (n : Nat) : List String := (List.range n).map fun j => s!"r{j + 1}"

structure PartialBinding.Good (ns : PartialBinding) : Prop where
  ok : ns.Ok
  keys : (ns.ids.map (·.1)).Nodup
  wkeys : (ns.wires.map (·.1)).Nodup
  wnames : ns.wires.map (·.2) = wireNames ns.wires.length

structure PartialBinding.Sub (ns ns' : PartialBinding) : Prop where
  ids : ∀ p ∈ ns.ids, p ∈ ns'.ids
  wires : ∀ p ∈ ns.wires, p ∈ ns'.wires

theorem PartialBinding.Sub.refl (ns : PartialBinding) : ns.Sub ns := ⟨fun _ h => h, fun _ h => h⟩

theorem PartialBinding.Sub.trans {a b c : PartialBinding} (h : a.Sub b) (h' : b.Sub c) : a.Sub c :=
  ⟨fun p hp => h'.ids p (h.ids p hp), fun p hp => h'.wires p (h.wires p hp)⟩

end Tazuna.Trace
