import Tazuna.Semantics.Step

namespace Tazuna.Ir

variable {T : Signatures}

/-- The written bounds by position, apart from the types they bound: `bounds`' `max_items` (none: no bound beyond the
slots, for a layout no scope gave), the `max_items` of each named field of the data by its index, and of each named
machine's table of instances by its name. -/
structure Written where
  maxItems : Option Nat := none
  fields : List (Nat × Nat) := []
  machines : List (String × Nat) := []

/-- Whether `k` items are within the bound `n`; none bounds nothing. -/
def Written.le : Option Nat → Nat → Bool
  | some n, k => decide (k ≤ n)
  | none, _ => true

def BoundsV.written {T : Program} {d : Ty} (b : BoundsV T Nat d) : Written where
  maxItems := some b.maxItems
  fields := b.except.filterMap fun c => c.of.field?.map (·, c.maxItems)
  machines := b.except.filterMap fun c => match c.of with
    | .instances m _ _ => some (m, c.maxItems)
    | _ => none

/-- Every list, bag and table inside the value, the value itself included, has at most `n` items. -/
def Ty.maxItemsOk (n : Option Nat) : (t : Ty) → t.den0 T → Bool
  | .list t, xs => Written.le n (show List (t.den0 T) from xs).length && (show List (t.den0 T) from xs).all (Ty.maxItemsOk n t)
  | .bag t, xs => Written.le n (show List (t.den0 T) from xs).length && (show List (t.den0 T) from xs).all (Ty.maxItemsOk n t)
  | .table k w, x => Written.le n x.1.length && x.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2
  | .tuple ts, x => Dens.all ts x fun t _ y => Ty.maxItemsOk n t y
  | .adt _ _, x => Dens.all _ (Alts.view (Adt.toAlts x)).2 fun t _ y => Ty.maxItemsOk n t y
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => true
termination_by t => t.size T

/-- `Ty.maxItemsOk` of each value of a tuple. -/
abbrev Ty.maxItemsOks (n : Option Nat) (ts : List Ty) (x : (Ty.semsWith Dsl.base T ts).1) : Bool :=
  Dens.all ts x fun t _ y => Ty.maxItemsOk n t y

/-- `Ty.maxItemsOk` of the fields of a value of variants. -/
abbrev Ty.maxItemsOkAlts (n : Option Nat) (vs : List (Alt Ty)) (x : (Ty.semAltsWith Dsl.base T vs).1) : Bool :=
  Ty.maxItemsOks n _ (Alts.view x).2

theorem Ty.maxItemsOk_tuple (n : Option Nat) (ts : List Ty) (x : (Ty.tuple ts).den0 T) :
    Ty.maxItemsOk n (.tuple ts) x = Ty.maxItemsOks n ts x := by simp only [Ty.maxItemsOk]

theorem Ty.maxItemsOk_adt (n : Option Nat) (m : TypeName) (args : List Ty) (x : (Ty.adt m args).den0 T) :
    Ty.maxItemsOk n (.adt m args) x = Ty.maxItemsOkAlts n _ (Adt.toAlts x) := by simp only [Ty.maxItemsOk]

/-- A named collection within its bound `m`, and the collections inside its items within `n`. -/
def Ty.named (n : Option Nat) (m : Nat) : (t : Ty) → t.den0 T → Bool
  | .list t, xs => decide ((show List (t.den0 T) from xs).length ≤ m) && (show List (t.den0 T) from xs).all (Ty.maxItemsOk n t)
  | .bag t, xs => decide ((show List (t.den0 T) from xs).length ≤ m) && (show List (t.den0 T) from xs).all (Ty.maxItemsOk n t)
  | .table k w, x => decide (x.1.length ≤ m) && x.1.all fun e => Ty.maxItemsOk n k e.1 && Ty.maxItemsOk n w e.2
  | t, x => Ty.maxItemsOk n t x

def Written.field (w : Written) (j : Nat) (t : Ty) (x : t.den0 T) : Bool :=
  match w.fields.lookup j with
  | some m => Ty.named w.maxItems m t x
  | none => Ty.maxItemsOk w.maxItems t x

def Written.fieldsFrom (w : Written) : Nat → (ts : List Ty) → (Ty.semsWith Dsl.base T ts).1 → Bool
  | _, [], _ => true
  | j, t :: ts, (x, xs) => w.field j t x && w.fieldsFrom (j + 1) ts xs

def Written.alts (w : Written) : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base T vs).1 → Bool
  | [], _ => true
  | ⟨_, fs⟩ :: _, .inl x => w.fieldsFrom 0 (fs.map Field.ty) x
  | _ :: vs, .inr y => w.alts vs y

def Written.data (w : Written) : (t : Ty) → t.den0 T → Bool
  | .adt _ _, x => w.alts _ (Adt.toAlts x)
  | t, x => Ty.maxItemsOk w.maxItems t x

def Written.machine (w : Written) (name : String) : Option Nat := (w.machines.lookup name).orElse fun _ => w.maxItems

def Written.instances (w : Written) {d e : Ty} : (ms : List (MachineV T d e)) → Step.Machines ms → Bool
  | [], .nil => true
  | m :: _, .cons insts sms => Written.le (w.machine m.name) insts.1.length &&
      insts.1.all (fun i => Ty.maxItemsOk w.maxItems m.key i.key && Ty.maxItemsOk w.maxItems m.state i.state) && w.instances _ sms

def Written.state (w : Written) {v : ServiceV T} (s : State v) : Bool :=
  w.data v.data s.data && w.instances v.machines s.machines

def Written.input (w : Written) {v : ServiceV T} : Input v → Bool
  | .command _ caller payload | .query _ caller payload => Ty.maxItemsOk w.maxItems _ caller && Ty.maxItemsOk w.maxItems _ payload
  | .response _ ⟨t, value⟩ => Ty.maxItemsOk w.maxItems t value
  | .event _ value => Ty.maxItemsOk w.maxItems _ value
  | .clock _ => true
  | .timer t => Ty.maxItemsOk w.maxItems _ t.key

end Tazuna.Ir
