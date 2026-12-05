import Tazuna.Trace.Tree

namespace Tazuna.Trace

open Tazuna.Ir

abbrev Bind1 (κ : Type) := List (κ × String)

namespace Bind1

variable {κ : Type} [DecidableEq κ]

def keyOf (b : Bind1 κ) (s : String) : Option κ := (b.find? (·.2 == s)).map (·.1)

-- A key the binding leaves unbound has no name; `Reads` binds every key a window shows.
set_option linter.tazuna.silentDefault false in
def name (b : Bind1 κ) (k : κ) : String := (b.lookup k).getD ""

def Binds (b : Bind1 κ) (k : κ) : Prop := ∃ s, (k, s) ∈ b

structure OneToOne (b : Bind1 κ) : Prop where
  keys : ∀ k s s', (k, s) ∈ b → (k, s') ∈ b → s = s'
  names : ∀ k k' s, (k, s) ∈ b → (k', s) ∈ b → k = k'

structure Grows (b : Bind1 κ) (ks : List κ) (b' : Bind1 κ) : Prop where
  keeps : ∀ p ∈ b, p ∈ b'
  new : ∀ p ∈ b', p ∈ b ∨ p.1 ∈ ks
  covers : ∀ k ∈ ks, b'.Binds k
  one : b'.OneToOne

end Bind1

structure Bind where
  ids : Bind1 IdV := []
  wires : Bind1 Nat := []

structure Bind.OneToOne (b : Bind) : Prop where
  ids : b.ids.OneToOne
  wires : b.wires.OneToOne

def Bind.Binds (b : Bind) : Key → Prop
  | .id x => b.ids.Binds x
  | .wire n => b.wires.Binds n

structure Grows (b : Bind) (ks : List Key) (b' : Bind) : Prop where
  ids : b.ids.Grows (Key.ids ks) b'.ids
  wires : b.wires.Grows (Key.wires ks) b'.wires

theorem Grows.one {b b' : Bind} {ks : List Key} (h : Grows b ks b') : b'.OneToOne := ⟨h.ids.one, h.wires.one⟩

theorem Grows.covers {b b' : Bind} {ks : List Key} (h : Grows b ks b') : ∀ k ∈ ks, b'.Binds k
  | .id _, hk => h.ids.covers _ (Key.mem_ids.2 hk)
  | .wire _, hk => h.wires.covers _ (Key.mem_wires.2 hk)

def idNames (n : Nat) : List String := (List.range n).map fun j => s!"id{j + 1}"

structure Bind.Ok (ns : Bind) : Prop where
  fresh : ∀ p ∈ ns.ids, ∀ s, p.1 ≠ .named s
  names : ns.ids.map (·.2) = idNames ns.ids.length

theorem Bind.ok_empty : ({} : Bind).Ok := ⟨nofun, rfl⟩

def wireNames (n : Nat) : List String := (List.range n).map fun j => s!"r{j + 1}"

structure Bind.Good (ns : Bind) : Prop where
  ok : ns.Ok
  keys : (ns.ids.map (·.1)).Nodup
  wkeys : (ns.wires.map (·.1)).Nodup
  wnames : ns.wires.map (·.2) = wireNames ns.wires.length

structure Bind.Sub (ns ns' : Bind) : Prop where
  ids : ∀ p ∈ ns.ids, p ∈ ns'.ids
  wires : ∀ p ∈ ns.wires, p ∈ ns'.wires

theorem Bind.Sub.refl (ns : Bind) : ns.Sub ns := ⟨fun _ h => h, fun _ h => h⟩

theorem Bind.Sub.trans {a b c : Bind} (h : a.Sub b) (h' : b.Sub c) : a.Sub c :=
  ⟨fun p hp => h'.ids p (h.ids p hp), fun p hp => h'.wires p (h.wires p hp)⟩

end Tazuna.Trace
