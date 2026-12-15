import Tazuna.Explore.Inputs

namespace Tazuna.Explore

variable {T : List Ir.TypeDecl}

open Tazuna.Ir Tazuna.Ir.Step

mutual
def leavesIn {α : Type} (leaf : (t : Ty) → t.den0 → List α) : (t : Ty) → t.den0 → List α
  | .list t, xs | .bag t, xs => xs.flatMap (leavesIn leaf t)
  | .tuple ts, x => leavessIn leaf ts x
  | .adt _ _ vs, x => leavesAltsIn leaf vs x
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
def leavessIn {α : Type} (leaf : (t : Ty) → t.den0 → List α) : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → List α
  | [], () => []
  | t :: ts, (x, xs) => leavesIn leaf t x ++ leavessIn leaf ts xs
def leavesAltsIn {α : Type} (leaf : (t : Ty) → t.den0 → List α) :
    (vs : List (Alt Ty)) → (Ty.semAltsWith Dsl.base vs).1 → List α
  | [], x => nomatch x
  | ⟨_, fs⟩ :: _, .inl x => leaveFieldsIn leaf fs x
  | _ :: vs, .inr y => leavesAltsIn leaf vs y
def leaveFieldsIn {α : Type} (leaf : (t : Ty) → t.den0 → List α) : (ts : List (Field Ty)) → (Ty.semFieldsWith Dsl.base ts).1 → List α
  | [], () => []
  | ⟨_, t⟩ :: ts, (x, xs) => leavesIn leaf t x ++ leaveFieldsIn leaf ts xs
end

def idLeaf : (t : Ty) → t.den0 → List IdV
  | .id, n => [n]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

def instantLeaf : (t : Ty) → t.den0 → List Int
  | .point .ms, d => [d]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point .day, _ | .span, _ | .id, _ | .dsl .., _ => []

def ctrLeaf : (t : Ty) → t.den0 → List Nat
  | .id, .fresh c _ => [c]
  | .dsl .fresh _, n => [show Nat from n]
  | .id, .named _ | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

def siteKey (s : SiteId) : ErlangTerm := .tuple [.bin s.global, .int s.ordinal]

def funKey (σ : Nat → Nat) (δ : Int) {t : Ty} (f : Fun T t) : ErlangTerm :=
  .tuple [siteKey f.source.site, Ty.canonBy σ δ (.tuple f.Γ) f.env]

def labelKey : Option String → ErlangTerm
  | none => .list []
  | some s => .list [.bin s]

mutual
def tyKey : Ty → ErlangTerm
  | .int => .int 0
  | .str => .int 1
  | .list t => .tuple [.int 2, tyKey t]
  | .tuple ts => .tuple [.int 3, .list (tysKey ts)]
  | .fn ps r => .tuple [.int 4, .list (tysKey ps), tyKey r]
  | .adt i a vs => .tuple [.int 5, .int i, .list (tysKey a), .list (tyssKey vs)]
  | .param k => .tuple [.int 6, .int k]
  | .bag t => .tuple [.int 7, tyKey t]
  | .table k v => .tuple [.int 8, tyKey k, tyKey v]
  | .point u => .tuple [.int 9, .int u.ctorIdx]
  | .id => .int 10
  | .span => .int 13
  | .bool => .int 14
  | .dsl k a => .tuple [.int 12, .int k.ctorIdx, .list (tysKey a)]
def tysKey : List Ty → List ErlangTerm
  | [] => []
  | t :: ts => tyKey t :: tysKey ts
def tyssKey : List (Alt Ty) → List ErlangTerm
  | [] => []
  | ⟨n, ts⟩ :: vs => .tuple [.list (fieldsKey ts), .bin n, .list ((ts.map Field.label).map labelKey)] :: tyssKey vs
def fieldsKey : List (Field Ty) → List ErlangTerm
  | [] => []
  | ⟨_, t⟩ :: ts => tyKey t :: fieldsKey ts
end

def requesterKey (σ : Nat → Nat) (δ : Int) : Requester → ErlangTerm
  | .machine n ⟨t, k⟩ => .tuple [.bin n, tyKey t, Ty.canonBy σ δ t k]
  | .reaction n => .bin n

def ensuresKey (σ : Nat → Nat) (δ : Int) {i o : Ty} : {j : Option Ty} → Ensures (Fun T) i o j → ErlangTerm
  | _, .command => .atom ""
  | _, .query f => funKey σ δ f

def pendingKey (σ : Nat → Nat) (ω : Nat → Nat) (δ : Int) {e : Ty} (p : Pending T e) : ErlangTerm :=
  .tuple [.int (ω p.id), requesterKey σ δ p.requester, .bin p.external, .bin p.request.handle.module, .bin p.request.handle.name,
    .tuple [tyKey p.request.payload, tyKey p.request.result, .list (p.request.rejection.toList.map tyKey)],
    Ty.canonBy σ δ p.request.payload p.request.value, ensuresKey σ δ p.request.ensures,
    funKey σ δ p.request.onResponse]

section Leaves
variable {α : Type} (leaf : (t : Ty) → t.den0 → List α)

def requesterLeaves : Requester → List α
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

def rankGo (xs : Array Nat) (x : Nat) (lo hi : Nat) (h : hi ≤ xs.size) : Nat :=
  if hlt : lo < hi then
    if xs[(lo + hi) / 2]'(by omega) < x then rankGo xs x ((lo + hi) / 2 + 1) hi h
    else rankGo xs x lo ((lo + hi) / 2) (by omega)
  else lo
termination_by hi - lo

def rankIn (xs : Array Nat) (x : Nat) : Nat := rankGo xs x 0 xs.size (Nat.le_refl _)

def belowOf (xs : List Nat) (base : Nat) : Array Nat := ((xs.filter (· < base)).mergeSort (· ≤ ·)).toArray

def renameBelow (cs : Array Nat) (base c : Nat) : Nat := if c < base then rankIn cs c else cs.size + (c - base)

end Tazuna.Explore
