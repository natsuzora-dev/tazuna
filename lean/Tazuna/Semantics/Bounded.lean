import Tazuna.Semantics.Step

namespace Tazuna.Ir

/-- The written bounds by position, apart from the types they bound: `bounds`' `max_items` (none: no bound beyond the
slots, for a layout no scope gave), the `max_items` of each named field of the records by its index, and of each named
machine's table of instances by its name. -/
structure Written where
  atMost : Option Nat := none
  fields : List (Nat × Nat) := []
  machines : List (String × Nat) := []

/-- Whether `k` items are within the bound `n`; none bounds nothing. -/
def Written.le : Option Nat → Nat → Bool
  | some n, k => decide (k ≤ n)
  | none, _ => true

def BoundsV.written {r : Ty} (b : BoundsV r) : Written where
  atMost := some b.maxItemsNat
  fields := b.except.filterMap fun c => c.of.field?.map (·, c.maxItemsNat)
  machines := b.except.filterMap fun c => match c.of with
    | .instances m _ _ => some (m, c.maxItemsNat)
    | _ => none

mutual
/-- Every list, bag and table inside the value, the value itself included, has at most `n` items. -/
def Ty.atMost (n : Option Nat) : (t : Ty) → t.den0 → Bool
  | .list t, xs => Written.le n (show List t.den0 from xs).length && (show List t.den0 from xs).all (Ty.atMost n t)
  | .bag t, xs => Written.le n (show List t.den0 from xs).length && (show List t.den0 from xs).all (Ty.atMost n t)
  | .table k w, x => Written.le n x.1.length && x.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2
  | .tuple ts, x => Ty.atMosts n ts x
  | .adt _ _ vs, x => Ty.atMostAlts n vs x
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => true
def Ty.atMosts (n : Option Nat) : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → Bool
  | [], _ => true
  | t :: ts, (x, xs) => Ty.atMost n t x && Ty.atMosts n ts xs
def Ty.atMostAlts (n : Option Nat) : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Bool
  | [], _ => true
  | ⟨_, fs⟩ :: _, .inl x => Ty.atMostFields n fs x
  | _ :: vs, .inr y => Ty.atMostAlts n vs y
def Ty.atMostFields (n : Option Nat) : (ts : List (Field Ty)) → (Ty.semFieldsWith Dsl.base ts).1 → Bool
  | [], _ => true
  | ⟨_, t⟩ :: ts, (x, xs) => Ty.atMost n t x && Ty.atMostFields n ts xs
end

theorem Ty.atMostFields_toDens (n : Option Nat) : (fs : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base fs).1) →
    Ty.atMostFields n fs x = Ty.atMosts n (fs.map Field.ty) (Fields.toDens x)
  | [], _ => rfl
  | ⟨_, _⟩ :: fs, (_, xs) => by simp only [Ty.atMostFields, Ty.atMostFields_toDens n fs xs]; rfl

/-- A named collection within its bound `m`, and the collections inside its items within `n`. -/
def Ty.named (n : Option Nat) (m : Nat) : (t : Ty) → t.den0 → Bool
  | .list t, xs => decide ((show List t.den0 from xs).length ≤ m) && (show List t.den0 from xs).all (Ty.atMost n t)
  | .bag t, xs => decide ((show List t.den0 from xs).length ≤ m) && (show List t.den0 from xs).all (Ty.atMost n t)
  | .table k w, x => decide (x.1.length ≤ m) && x.1.all fun e => Ty.atMost n k e.1 && Ty.atMost n w e.2
  | t, x => Ty.atMost n t x

def Written.field (w : Written) (j : Nat) (t : Ty) (x : t.den0) : Bool :=
  match w.fields.lookup j with
  | some m => Ty.named w.atMost m t x
  | none => Ty.atMost w.atMost t x

def Written.fieldsFrom (w : Written) : Nat → (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → Bool
  | _, [], _ => true
  | j, t :: ts, (x, xs) => w.field j t x && w.fieldsFrom (j + 1) ts xs

def Written.alts (w : Written) : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Bool
  | [], _ => true
  | ⟨_, fs⟩ :: _, .inl x => w.fieldsFrom 0 (fs.map Field.ty) (Fields.toDens x)
  | _ :: vs, .inr y => w.alts vs y

def Written.records (w : Written) : (t : Ty) → t.den0 → Bool
  | .adt _ _ vs, x => w.alts vs x
  | t, x => Ty.atMost w.atMost t x

def Written.machine (w : Written) (name : String) : Option Nat := (w.machines.lookup name).orElse fun _ => w.atMost

def Written.instances (w : Written) {r e : Ty} : (ms : List (MachineV r e)) → Step.Machines ms → Bool
  | [], .nil => true
  | m :: _, .cons insts sms => Written.le (w.machine m.name) insts.1.length &&
      insts.1.all (fun i => Ty.atMost w.atMost m.key i.key && Ty.atMost w.atMost m.state i.state) && w.instances _ sms

def Written.state (w : Written) {v : ServiceV} (s : State v) : Bool :=
  w.records v.records s.records && w.instances v.machines s.machines

def Written.input (w : Written) {v : ServiceV} : Input v → Bool
  | .command _ caller payload | .query _ caller payload => Ty.atMost w.atMost _ caller && Ty.atMost w.atMost _ payload
  | .response _ ⟨t, value⟩ => Ty.atMost w.atMost t value
  | .event _ value => Ty.atMost w.atMost _ value
  | .clock _ => true
  | .timer t => Ty.atMost w.atMost _ t.key

end Tazuna.Ir
