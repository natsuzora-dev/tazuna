import Tazuna.Semantics.Data

/-! A binding of the spec's fresh ids and wire ids to a trace's names: the writer builds one as it names ids, verify
reads a trace by one. -/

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

end Tazuna.Trace
