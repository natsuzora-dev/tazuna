import Tazuna.Semantics.Step

/-! The written bounds of a scope as a predicate on states and inputs: what prove's verdicts and explore's states speak
of. A bound names a field of the records (by its index, `CollectionV.field?`) or a machine's table of instances and
bounds that collection's items; `collections_at_most` bounds every other list, bag and table a state or an input
holds, the items of a named collection included. The number of pending requests is not written here: their table's
slots are `collections_at_most` (`stepSlots`), and the values a request carries were computed when it was sent, so
like every value a step computes they are bounded by their type's slots only. -/

namespace Tazuna.Ir

/-- The written bounds by position, apart from the types they bound: `collections_at_most` (none: no bound beyond the
slots, for a layout no scope gave), the `at_most` of each named field of the records by its index, and of each named
machine's table of instances by its name. -/
structure Written where
  atMost : Option Nat := none
  fields : List (Nat × Nat) := []
  machines : List (String × Nat) := []

/-- Whether `k` items are within the bound `n`; none bounds nothing. -/
def Written.le : Option Nat → Nat → Bool
  | some n, k => decide (k ≤ n)
  | none, _ => true

/-- The written bounds of a scope's bounds. -/
def BoundsV.written {r : Ty} (b : BoundsV r) : Written where
  atMost := some b.collectionsAtMostNat
  fields := b.bounds.filterMap fun c => c.of.field?.map (·, c.atMostNat)
  machines := b.bounds.filterMap fun c => match c.of with
    | .instances m _ _ => some (m, c.atMostNat)
    | _ => none

mutual
/-- Every list, bag and table inside the value, the value itself included, has at most `n` items. -/
def Ty.atMost (n : Option Nat) : (t : Ty) → t.den0 → Bool
  | .list t, xs => Written.le n (show List t.den0 from xs).length && (show List t.den0 from xs).all (Ty.atMost n t)
  | .bag t, xs => Written.le n (show List t.den0 from xs).length && (show List t.den0 from xs).all (Ty.atMost n t)
  | .table k w, x => Written.le n x.1.length && x.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2
  | .tuple ts, x => Ty.atMosts n ts x
  | .adt _ _ vs, x => Ty.atMostAlts n vs x
  | _, _ => true
def Ty.atMosts (n : Option Nat) : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → Bool
  | [], _ => true
  | t :: ts, (x, xs) => Ty.atMost n t x && Ty.atMosts n ts xs
def Ty.atMostAlts (n : Option Nat) : (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Bool
  | [], _ => true
  | fs :: _, .inl x => Ty.atMosts n fs x
  | _ :: vs, .inr y => Ty.atMostAlts n vs y
end

/-- A named collection within its bound `m`, and the collections inside its items within `n`. -/
def Ty.named (n : Option Nat) (m : Nat) : (t : Ty) → t.den0 → Bool
  | .list t, xs => decide ((show List t.den0 from xs).length ≤ m) && (show List t.den0 from xs).all (Ty.atMost n t)
  | .bag t, xs => decide ((show List t.den0 from xs).length ≤ m) && (show List t.den0 from xs).all (Ty.atMost n t)
  | .table k w, x => decide (x.1.length ≤ m) && x.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2
  | t, x => Ty.atMost n t x

/-- A field of the records within the written bounds: its bound where one names its index `j`. -/
def Written.field (w : Written) (j : Nat) (t : Ty) (x : t.den0) : Bool :=
  match w.fields.lookup j with
  | some m => Ty.named w.atMost m t x
  | none => Ty.atMost w.atMost t x

/-- The fields from index `j` on within the written bounds. -/
def Written.fieldsFrom (w : Written) : Nat → (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → Bool
  | _, [], _ => true
  | j, t :: ts, (x, xs) => w.field j t x && w.fieldsFrom (j + 1) ts xs

/-- Whichever variant's fields within the written bounds. -/
def Written.alts (w : Written) : (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Bool
  | [], _ => true
  | fs :: _, .inl x => w.fieldsFrom 0 fs x
  | _ :: vs, .inr y => w.alts vs y

/-- The records within the written bounds: a named field within its bound, every other collection within
`collections_at_most`. -/
def Written.records (w : Written) : (t : Ty) → t.den0 → Bool
  | .adt _ _ vs, x => w.alts vs x
  | t, x => Ty.atMost w.atMost t x

/-- The bound of a machine's table of instances: its bound where one names it, else `collections_at_most`. -/
def Written.machine (w : Written) (name : String) : Option Nat := (w.machines.lookup name).orElse fun _ => w.atMost

/-- Each machine's instances within the written bounds: their number within the machine's bound, and the collections
inside their keys and states within `collections_at_most`. -/
def Written.instances (w : Written) {r e : Ty} : (ms : List (MachineV r e)) → Step.Machines ms → Bool
  | [], .nil => true
  | m :: _, .cons insts sms => Written.le (w.machine m.name) insts.1.length &&
      insts.1.all (fun i => Ty.atMost w.atMost m.key i.key && Ty.atMost w.atMost m.state i.state) && w.instances _ sms

/-- A state within the written bounds: its records and its machines' instances. -/
def Written.state (w : Written) {v : ServiceV} (s : State v) : Bool :=
  w.records v.records s.records && w.instances v.machines s.machines

/-- An input within the written bounds: every collection it carries within `collections_at_most`. -/
def Written.input (w : Written) {v : ServiceV} : Input v → Bool
  | .command _ caller input | .query _ caller input => Ty.atMost w.atMost _ caller && Ty.atMost w.atMost _ input
  | .answer _ ⟨t, value⟩ => Ty.atMost w.atMost t value
  | .event _ value => Ty.atMost w.atMost _ value
  | .clock _ none => true
  | .clock _ (some t) => Ty.atMost w.atMost _ t.key

end Tazuna.Ir
