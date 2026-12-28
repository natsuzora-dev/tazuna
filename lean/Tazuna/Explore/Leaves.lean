import Tazuna.Explore.Inputs

/-! The ids and instants a state holds, in the order they stand in it. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

/-- The leaves of a value, left to right, each read by `leaf`. -/
def leavesIn {α : Type} (leaf : (t : Ty) → t.den0 T → List α) : (t : Ty) → t.den0 T → List α
  | .list t, xs | .bag t, xs => xs.flatMap (leavesIn leaf t)
  | .tuple ts, x => (Dens.mapMem ts x fun t _ y => leavesIn leaf t y).flatten
  | .adt _ _, x =>
    let y := Alts.view (Adt.toAlts x)
    (Dens.mapMem _ y.2 fun t _ z => leavesIn leaf t z).flatten
  | .table k v, x => x.1.flatMap fun e => leavesIn leaf k e.1 ++ leavesIn leaf v e.2
  | .int, x => leaf .int x
  | .str, x => leaf .str x
  | .bool, x => leaf .bool x
  | .fn ps r, x => leaf (.fn ps r) x
  | .param k, x => leaf (.param k) x
  | .point u, x => leaf (.point u) x
  | .span, x => leaf .span x
  | .id, x => leaf .id x
  | .dsl k a, x => leaf (.dsl k a) x
termination_by t => t.size T

def idLeaf : (t : Ty) → t.den0 T → List IdV
  | .id, n => [n]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

def instantLeaf : (t : Ty) → t.den0 T → List Int
  | .point .ms, d => [d]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point .day, _ | .span, _ | .id, _ | .dsl .., _ => []

section Leaves
variable {α : Type} (leaf : (t : Ty) → t.den0 T → List α)

def requesterLeaves : Requester T → List α
  | .machine _ ⟨t, k⟩ => leavesIn leaf t k
  | .reaction _ => []

def funLeaves {t : Ty} (f : Fun T t) : List α := leavesIn leaf (.tuple f.Γ) f.env

def pendingLeaves {e : Ty} (p : Pending T e) : List α :=
  requesterLeaves leaf p.requester ++ leavesIn leaf p.request.payload p.request.value ++
    (p.request.ensures.get?.toList.flatMap (funLeaves leaf)) ++ funLeaves leaf p.request.onResponse

def machineLeaves {d e : Ty} {ms : List (MachineV T d e)} (l : Machines ms) : List α :=
  l.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => leavesIn leaf m.key i.key ++ leavesIn leaf m.state i.state

def stateLeaves {v : ServiceV T} (s : State v) : List α :=
  leavesIn leaf v.data s.data ++ machineLeaves leaf s.machines ++ s.pending.flatMap (pendingLeaves leaf)

end Leaves

end Tazuna.Explore
