import Tazuna.Trace.Tree

/-! A binding of the spec's fresh ids and wire ids to a trace's names: the writer builds one as it names ids, verify
reads a trace by one. Both rest on its names being one to one (`Bind.OneToOne`): verify grows a binding so
(`Grows`), and the writer's naming scheme keeps it so (`Bind.Good`, which implies it: `Bind.Good.one`). -/

namespace Tazuna.Trace

open Tazuna.Ir

/-- One space's names: each of the spec's keys with the trace's name for it. -/
abbrev Bind1 (κ : Type) := List (κ × String)

namespace Bind1

variable {κ : Type} [DecidableEq κ]

/-- The key a name reads as. -/
def keyOf (b : Bind1 κ) (s : String) : Option κ := (b.find? (·.2 == s)).map (·.1)

-- A key the binding leaves unbound has no name; `Reads` binds every key a window shows.
set_option linter.tazuna.silentDefault false in
def name (b : Bind1 κ) (k : κ) : String := (b.lookup k).getD ""

def Binds (b : Bind1 κ) (k : κ) : Prop := ∃ s, (k, s) ∈ b

/-- No key has two names, and no name two keys. -/
structure OneToOne (b : Bind1 κ) : Prop where
  keys : ∀ k s s', (k, s) ∈ b → (k, s') ∈ b → s = s'
  names : ∀ k k' s, (k, s) ∈ b → (k', s) ∈ b → k = k'

/-- `b'` is `b` grown one to one by names for keys among `ks`, and names every key of `ks`. -/
structure Grows (b : Bind1 κ) (ks : List κ) (b' : Bind1 κ) : Prop where
  keeps : ∀ p ∈ b, p ∈ b'
  new : ∀ p ∈ b', p ∈ b ∨ p.1 ∈ ks
  covers : ∀ k ∈ ks, b'.Binds k
  one : b'.OneToOne

end Bind1

/-- The implementation's names for the spec's ids and wire ids. -/
structure Bind where
  ids : Bind1 IdV := []
  wires : Bind1 Nat := []

structure Bind.OneToOne (b : Bind) : Prop where
  ids : b.ids.OneToOne
  wires : b.wires.OneToOne

def Bind.Binds (b : Bind) : Key → Prop
  | .id x => b.ids.Binds x
  | .wire n => b.wires.Binds n

/-- `b'` is `b` grown one to one by names for keys among `ks`, space by space. -/
structure Grows (b : Bind) (ks : List Key) (b' : Bind) : Prop where
  ids : b.ids.Grows (Key.ids ks) b'.ids
  wires : b.wires.Grows (Key.wires ks) b'.wires

theorem Grows.one {b b' : Bind} {ks : List Key} (h : Grows b ks b') : b'.OneToOne := ⟨h.ids.one, h.wires.one⟩

theorem Grows.covers {b b' : Bind} {ks : List Key} (h : Grows b ks b') : ∀ k ∈ ks, b'.Binds k
  | .id _, hk => h.ids.covers _ (Key.mem_ids.2 hk)
  | .wire _, hk => h.wires.covers _ (Key.mem_wires.2 hk)

/-- The names `id1`, `id2`, ... the writer gives the first `n` fresh ids it names. -/
def idNames (n : Nat) : List String := (List.range n).map fun j => s!"id{j + 1}"

/-- What the names keep: only fresh ids are named, and the `K`-th is `idK`, so no two share a name. -/
structure Bind.Ok (ns : Bind) : Prop where
  fresh : ∀ p ∈ ns.ids, ∀ s, p.1 ≠ .named s
  names : ns.ids.map (·.2) = idNames ns.ids.length

theorem Bind.ok_empty : ({} : Bind).Ok := ⟨nofun, rfl⟩

/-- The wire names `r1`, `r2`, ... the writer gives the first `n` requests it names. -/
def wireNames (n : Nat) : List String := (List.range n).map fun j => s!"r{j + 1}"

/-- What the writer's names keep beside `Bind.Ok`: an id or wire id has one name, and wire names are `r1`, `r2`, ...
in order, so no two wire ids share one. -/
structure Bind.Good (ns : Bind) : Prop where
  ok : ns.Ok
  keys : (ns.ids.map (·.1)).Nodup
  wkeys : (ns.wires.map (·.1)).Nodup
  wnames : ns.wires.map (·.2) = wireNames ns.wires.length

/-- `ns'` names every id and wire id `ns` names as `ns` does: `Bind1.Grows.keeps` in both spaces, without the new
names' keys and coverage, which the writer does not fix in advance. -/
structure Bind.Sub (ns ns' : Bind) : Prop where
  ids : ∀ p ∈ ns.ids, p ∈ ns'.ids
  wires : ∀ p ∈ ns.wires, p ∈ ns'.wires

theorem Bind.Sub.refl (ns : Bind) : ns.Sub ns := ⟨fun _ h => h, fun _ h => h⟩

theorem Bind.Sub.trans {a b c : Bind} (h : a.Sub b) (h' : b.Sub c) : a.Sub c :=
  ⟨fun p hp => h'.ids p (h.ids p hp), fun p hp => h'.wires p (h.wires p hp)⟩

end Tazuna.Trace
