import Tazuna.Explore.Inputs

namespace Tazuna.Explore

variable {T : Ir.TypeTable}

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

section
variable {α : Type} {leaf : (t : Ty) → t.den0 T → List α}
theorem leavesIn_tuple_nil (z : (Ty.tuple []).den0 T) : leavesIn leaf (.tuple []) z = [] := by
  simp only [leavesIn]; rfl
theorem leavesIn_tuple_cons {t : Ty} {ts : List Ty} (z : (Ty.tuple (t :: ts)).den0 T) :
    leavesIn leaf (.tuple (t :: ts)) z = leavesIn leaf t z.1 ++ leavesIn leaf (.tuple ts) z.2 := by
  have h : ∀ w : (Ty.tuple ts).den0 T,
      leavesIn leaf (.tuple ts) w = (Dens.mapMem ts w fun t _ y => leavesIn leaf t y).flatten := by
    intro w; simp only [leavesIn]
  rw [h z.2]; simp only [leavesIn]
  obtain ⟨x, xs⟩ := z
  rw [Dens.mapMem_cons, List.flatten_cons]
theorem leavesIn_single {t : Ty} (w : t.den0 T) :
    leavesIn leaf (.tuple [t]) ((w, ()) : (Ty.tuple [t]).den0 T) = leavesIn leaf t w :=
  (leavesIn_tuple_cons _).trans ((congrArg _ (leavesIn_tuple_nil _)).trans (List.append_nil _))
theorem leavesIn_point {u : TimeUnit} (w : (Ty.point u).den0 T) : leavesIn leaf (.point u) w = leaf (.point u) w := by
  simp only [leavesIn]
theorem leavesIn_adt {n : TypeName} {a : List Ty} (z : (Ty.adt n a).den0 T) :
    leavesIn leaf (.adt n a) z =
      (Dens.mapMem _ (Alts.view (Adt.toAlts z)).2 fun t _ y => leavesIn leaf t y).flatten := by
  simp only [leavesIn]
theorem leavesIn_bag {t : Ty} (xs : (Ty.bag t).den0 T) : leavesIn leaf (.bag t) xs = xs.flatMap (leavesIn leaf t) := by
  simp only [leavesIn]
end

def idLeaf : (t : Ty) → t.den0 T → List IdV
  | .id, n => [n]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

def instantLeaf : (t : Ty) → t.den0 T → List Int
  | .point .ms, d => [d]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point .day, _ | .span, _ | .id, _ | .dsl .., _ => []

def ctrLeaf : (t : Ty) → t.den0 T → List Nat
  | .id, .fresh c _ => [c]
  | .dsl .fresh _, n => [show Nat from n]
  | .id, .named _ | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

mutual
def tyKey : Ty → ErlangTerm
  | .int => .int 0
  | .str => .int 1
  | .list t => .tuple [.int 2, tyKey t]
  | .tuple ts => .tuple [.int 3, .list (tysKey ts)]
  | .fn ps r => .tuple [.int 4, .list (tysKey ps), tyKey r]
  | .adt i a => .tuple [.int 5, .bin i.text, .list (tysKey a)]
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
end

def siteKey (s : SiteId) : ErlangTerm := .tuple [.bin s.global.name, .list (tysKey s.global.args), .int s.ordinal]

def funKey (σ : Nat → Nat) (δ : Int) {t : Ty} (f : Fun T t) : ErlangTerm :=
  .tuple [siteKey f.source.site, Ty.canonBy σ δ (.tuple f.Γ) f.env]

def requesterKey (σ : Nat → Nat) (δ : Int) : Requester T → ErlangTerm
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
