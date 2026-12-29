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

/-- The bound the value is past: `n`, where some list, bag or table inside it, the value itself included, has more items. -/
def Ty.past (n : Nat) (t : Ty) (x : t.den0 T) : List Nat := if Ty.maxItemsOk (.some n) t x then [] else [n]

/-- The bounds a named collection is past: its own, `m`, and `n` where a collection inside its items is. -/
def Ty.namedPast (n m : Nat) : (t : Ty) → t.den0 T → List Nat
  | .list t, xs => (if (show List (t.den0 T) from xs).length ≤ m then [] else [m]) ++
      if (show List (t.den0 T) from xs).all (Ty.maxItemsOk (.some n) t) then [] else [n]
  | .bag t, xs => (if (show List (t.den0 T) from xs).length ≤ m then [] else [m]) ++
      if (show List (t.den0 T) from xs).all (Ty.maxItemsOk (.some n) t) then [] else [n]
  | .table k w, x => (if x.1.length ≤ m then [] else [m]) ++
      if x.1.all fun e => Ty.maxItemsOk (.some n) k e.1 && Ty.maxItemsOk (.some n) w e.2 then [] else [n]
  | t, x => Ty.past n t x

theorem Ty.past_nil {n : Nat} {t : Ty} {x : t.den0 T} : Ty.past n t x = [] ↔ Ty.maxItemsOk (.some n) t x = true := by
  unfold Ty.past; split <;> simp_all

theorem Ty.namedPast_nil {n m : Nat} {t : Ty} {x : t.den0 T} : Ty.namedPast n m t x = [] ↔ Ty.named (.some n) m t x = true := by
  cases t <;> first
    | exact Ty.past_nil
    | (simp only [Ty.namedPast, Ty.named, List.append_eq_nil_iff, Bool.and_eq_true, decide_eq_true_eq]
       exact and_congr (by split <;> simp_all) (by split <;> simp only [*, iff_self, List.cons_ne_nil, Bool.false_eq_true]))

/-- A value the spec writes that a run takes as a state or an input, at the call that writes it: the service's data at the
start, a machine's state when an instance starts, or a caller, by its command or query and its position in what `outside`
lists, from 1. -/
inductive SpecValue (T : Signatures) where
  | data (ref : NodeRef) (ty : Ty) (value : ty.den0 T)
  | state (machine : String) (ref : NodeRef) (ty : Ty) (value : ty.den0 T)
  | caller (request : String) (position : Nat) (ref : NodeRef) (ty : Ty) (value : ty.den0 T)

/-- Every such value of the service. Every field of every declaration is named, so one more field a declaration can keep a
value in does not compile here. -/
def ServiceIn.specValues {O N : Type} : ServiceIn T O N → List (SpecValue T)
  | ⟨⟨⟨data, _event, caller⟩, _name, initial, _apply, declarations, _subscriptions, machines, _reactions, _invariants, _deadlines,
      _cascadeLimit, ref⟩, _declared⟩ =>
    let callers (request : String) (ref : NodeRef) (xs : List (caller.den0 T)) : List (SpecValue T) :=
      (xs.zipIdx 1).map fun (x, k) => .caller request k ref caller x
    .data ref data initial ::
      machines.map (fun ⟨⟨_key, state⟩, name, _instances, initial, _on, _timers, _entry, _invariants, ref⟩ =>
        .state name ref state initial) ++
      declarations.flatMap fun
        | .command ⟨handle, _payload, _rejection, xs, _validates, _decide, _ensures, ref⟩ => callers handle.name ref xs.1
        | .query ⟨handle, _payload, _result, xs, _validates, _resolve, ref⟩ => callers handle.name ref xs.1
        | .ownCommand ⟨_handle, _payload, _rejection, (), _validates, _decide, _ensures, _ref⟩
        | .ownQuery ⟨_handle, _payload, _result, (), _validates, _resolve, _ref⟩
        | .externalCommand _handle _payload _result _rejection _ref
        | .externalQuery _handle _payload _result _ensures _ref
        | .topic _handle _event _ref => []

/-- Which value the spec writes is past the bounds: the data, by the field where it is of a custom type, a machine's
state, or a caller. -/
inductive PastValue where
  | data (field : Option String)
  | state (machine : String)
  | caller (request : String) (position : Nat)

/-- A value the spec writes past `maxItems`, a bound the model writes. -/
structure PastBounds where
  value : PastValue
  maxItems : Nat
  ref : NodeRef

section
variable {T : Program} {d : Ty} (b : BoundsV T Nat d)

def BoundsV.fieldPast (j : Nat) (t : Ty) (x : t.den0 T) : List Nat :=
  match b.written.fields.lookup j with
  | some m => Ty.namedPast b.maxItems m t x
  | none => Ty.past b.maxItems t x

/-- The fields of the value past their bounds, each by its wire key with the bound. -/
def BoundsV.fieldsPast : Nat → (fs : List (Field Ty)) → (Ty.semsWith Dsl.base T (fs.map Field.ty)).1 → List (String × Nat)
  | _, [], _ => []
  | j, f :: fs, (x, xs) => (b.fieldPast j f.ty x).map (wireKey f.label j, ·) ++ fieldsPast (j + 1) fs xs

def BoundsV.altsPast : (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base T vs).1 → List (String × Nat)
  | [], _ => []
  | ⟨_, fs⟩ :: _, .inl x => b.fieldsPast 0 fs x
  | _ :: vs, .inr y => altsPast vs y

def BoundsV.dataPast : (t : Ty) → t.den0 T → List (Option String × Nat)
  | .adt _ _, x => (b.altsPast _ (Adt.toAlts x)).map fun (key, n) => (some key, n)
  | t, x => (Ty.past b.maxItems t x).map (none, ·)

theorem BoundsV.fieldPast_nil {j : Nat} {t : Ty} {x : t.den0 T} : b.fieldPast j t x = [] ↔ b.written.field j t x = true := by
  unfold fieldPast Written.field
  split
  · exact Ty.namedPast_nil
  · exact Ty.past_nil

theorem BoundsV.fieldsPast_nil : (j : Nat) → (fs : List (Field Ty)) → (x : (Ty.semsWith Dsl.base T (fs.map Field.ty)).1) →
    (b.fieldsPast j fs x = [] ↔ b.written.fieldsFrom j (fs.map Field.ty) x = true)
  | _, [], _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | j, f :: fs, (x, xs) => by
    show _ ++ b.fieldsPast (j + 1) fs xs = [] ↔ (b.written.field j f.ty x && b.written.fieldsFrom (j + 1) (fs.map Field.ty) xs) = true
    rw [List.append_eq_nil_iff, List.map_eq_nil_iff, b.fieldPast_nil, fieldsPast_nil (j + 1) fs xs, Bool.and_eq_true]

theorem BoundsV.altsPast_nil : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base T vs).1) →
    (b.altsPast vs x = [] ↔ b.written.alts vs x = true)
  | [], x => nomatch x
  | ⟨_, fs⟩ :: _, .inl x => b.fieldsPast_nil 0 fs x
  | _ :: vs, .inr x => altsPast_nil vs x

theorem BoundsV.dataPast_nil {t : Ty} {x : t.den0 T} : b.dataPast t x = [] ↔ b.written.data t x = true := by
  cases t with
  | adt => exact List.map_eq_nil_iff.trans (b.altsPast_nil _ _)
  | _ => exact List.map_eq_nil_iff.trans Ty.past_nil

/-- What of the value is past the written bounds. -/
def SpecValue.past : SpecValue T → List PastBounds
  | .data ref t x => (b.dataPast t x).map fun (field, n) => ⟨.data field, n, ref⟩
  | .state machine ref t x => (Ty.past b.maxItems t x).map (⟨.state machine, ·, ref⟩)
  | .caller request k ref t x => (Ty.past b.maxItems t x).map (⟨.caller request k, ·, ref⟩)

def ServiceIn.pastBounds {O N : Type} (v : ServiceIn T O N) (b : BoundsV T Nat v.data) : List PastBounds :=
  v.specValues.flatMap (·.past b)

section
variable {O N : Type} {v : ServiceIn T O N} {b : BoundsV T Nat v.data} (h : v.pastBounds b = [])
include h

theorem ServiceIn.data_within : b.written.data v.data v.initial = true := by
  refine b.dataPast_nil.1 (List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 h (.data v.ref v.data v.initial) ?_))
  obtain ⟨⟨⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  exact List.mem_append_left _ List.mem_cons_self

theorem ServiceIn.state_within {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    Ty.maxItemsOk (some b.maxItems) m.state m.initial = true := by
  refine Ty.past_nil.1 (List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 h (.state m.name m.ref m.state m.initial) ?_))
  obtain ⟨⟨⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))

theorem ServiceIn.caller_within {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) {c : v.caller.den0 T}
    (hc : c ∈ x.callers.1) : Ty.maxItemsOk (some b.maxItems) v.caller c = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  refine Ty.past_nil.1 (List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 h (.caller x.name (1 + i) x.ref v.caller x.callers.1[i]) ?_))
  obtain ⟨⟨⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
  refine List.mem_append_right _ (List.mem_flatMap.2 ⟨d, hd, ?_⟩)
  cases d <;> cases hx
  exact List.mem_map.2 ⟨(_, 1 + i), List.mk_mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, by simp [hi]⟩, rfl⟩

end
end

end Tazuna.Ir
