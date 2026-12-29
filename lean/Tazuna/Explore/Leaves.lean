import Tazuna.Semantics.Step

/-! What a state holds, in the order it stands in it. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- What `read` gives of the value and of every value within it, from the outside in and left to right. -/
def readIn {α : Type} (read : (t : Ty) → t.den0 T → List α) (t : Ty) (x : t.den0 T) : List α :=
  read t x ++ match t, x with
  | .list t, xs | .bag t, xs => xs.flatMap (readIn read t)
  | .tuple ts, x => (Dens.mapMem ts x fun t _ y => readIn read t y).flatten
  | .adt _ _, x =>
    let y := Alts.view (Adt.toAlts x)
    (Dens.mapMem _ y.2 fun t _ z => readIn read t z).flatten
  | .table k v, x => x.1.flatMap fun e => readIn read k e.1 ++ readIn read v e.2
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => []
termination_by t.size T

def mix (tag : UInt64) (parts : List UInt64) : UInt64 := parts.foldl mixHash tag

/-- A hash of the value. The entries of a bag or a table count in any order, as they do for whether two are equal. -/
def valueHash : (t : Ty) → t.den0 T → UInt64
  | .int, n | .point _, n | .span, n => hash (show Int from n)
  | .str, s => hash (show Str from s).1
  | .bool, b => hash (show Bool from b)
  | .id, i => hash (show IdV from i)
  | .list t, xs => mix 1 (List.map (valueHash t) xs)
  | .bag t, xs => unordered (List.map (valueHash t) xs)
  | .table k v, x => unordered (x.1.map fun e => mix 2 [valueHash k e.1, valueHash v e.2])
  | .tuple ts, x => mix 3 (Dens.mapMem ts x fun t _ y => valueHash t y)
  | .adt _ _, x =>
    let y := Alts.view (Adt.toAlts x)
    mix y.1.val.toUInt64 (Dens.mapMem _ y.2 fun t _ z => valueHash t z)
  | .fn .., _ | .param _, _ | .dsl .., _ => 0
termination_by t => t.size T
where
  unordered (hashes : List UInt64) : UInt64 := mix hashes.length.toUInt64 [hashes.foldl (· + ·) 0]

abbrev Part (T : Ir.Program) := (t : Ty) × t.den0 T

def partsIn : (t : Ty) → t.den0 T → List (Part T) := readIn fun t x => [⟨t, x⟩]

def heldOf (parts : List (Part T)) (t : Ty) : List (t.den0 T) :=
  parts.filterMap fun ⟨u, x⟩ => if h : u = t then some (h ▸ x) else none

/-- The type and every type of a value within one of it. -/
def tysIn (T : TypeTable) (t : Ty) : List Ty :=
  t :: match t with
  | .list t | .bag t => tysIn T t
  | .tuple ts => ts.attach.flatMap fun ⟨t, _⟩ => tysIn T t
  | .adt i args => (TypeDecl.altsAt T i args).attach.flatMap fun ⟨a, _⟩ => a.tys.attach.flatMap fun ⟨t, _⟩ => tysIn T t
  | .table k v => tysIn T k ++ tysIn T v
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => []
termination_by t.size T

def idLeaf : (t : Ty) → t.den0 T → List IdV
  | .id, n => [n]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

def instantLeaf : (t : Ty) → t.den0 T → List Int
  | .point .ms, d => [d]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point .day, _ | .span, _ | .id, _ | .dsl .., _ => []

section
variable {α : Type} (read : (t : Ty) → t.den0 T → List α)

def requesterParts : Requester T → List α
  | .machine _ ⟨t, k⟩ => readIn read t k
  | .reaction _ => []

def funParts {t : Ty} (f : Fun T t) : List α := readIn read (.tuple f.Γ) f.env

def pendingParts {e : Ty} (p : Pending T e) : List α :=
  requesterParts read p.requester ++ readIn read p.request.payload p.request.value ++
    (p.request.ensures.get?.toList.flatMap (funParts read)) ++ funParts read p.request.onResponse

def machineParts {d e : Ty} {ms : List (MachineV T d e)} (l : Machines ms) : List α :=
  l.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => readIn read m.key i.key ++ readIn read m.state i.state

def stateParts {v : ServiceV T} (s : State v) : List α :=
  readIn read v.data s.data ++ machineParts read s.machines ++ s.pending.flatMap (pendingParts read)

end

end Tazuna.Explore
