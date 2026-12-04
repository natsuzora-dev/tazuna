import Tazuna.Explore.Inputs

/-! The key `explore` dedupes states by, exact as TLC's state set with a view and symmetry (Lamport, "Real Time is
Really Simple", sec 4.1): two states share a key when they are the same once the step counters their ids came from are
renamed, the wire ids of their pending requests likewise, and every instant is read relative to the state's time. A
number below the next one a step takes is renamed to its rank among those the state holds, and one from there on keeps
its distance from it, so a step cannot tell two such states apart: no spec can write an instant or a counter, and the
canonical order compares fresh ids only by their counters' order, which the renaming keeps. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

mutual
/-- The leaves `leaf` reads from a value's scalars, in no particular order. -/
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
    (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → List α
  | [], x => nomatch x
  | fs :: _, .inl x => leavessIn leaf fs x
  | _ :: vs, .inr y => leavesAltsIn leaf vs y
end

/-- An id leaf. -/
def idLeaf : (t : Ty) → t.den0 → List IdV
  | .id, n => [n]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

/-- An instant leaf. -/
def instantLeaf : (t : Ty) → t.den0 → List Int
  | .point .ms, d => [d]
  | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _ | .bag _, _
  | .table .., _ | .point .day, _ | .span, _ | .id, _ | .dsl .., _ => []

/-- A step-counter leaf: of a fresh id or a fresh-id source. -/
def ctrLeaf : (t : Ty) → t.den0 → List Nat
  | .id, .fresh c _ => [c]
  | .dsl .fresh _, n => [show Nat from n]
  | .id, .named _ | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

def siteKey (s : SiteId) : ErlangTerm := .tuple [.bin s.global, .int s.ordinal]

/-- A kept function as a term: its site and the values it captured. Sites are told apart by name (`SitesUnique`), so
the site gives the source. -/
def funKey (σ : Nat → Nat) (δ : Int) {t : Ty} (f : Fun t) : ErlangTerm :=
  .tuple [siteKey f.source.site, Ty.canonBy σ δ (.tuple f.Γ) f.env]

mutual
/-- A type as a term, one per type: a pending request's types are part of it. -/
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
def tyssKey : List (List Ty) → List ErlangTerm
  | [] => []
  | ts :: vs => .list (tysKey ts) :: tyssKey vs
end

def requesterKey (σ : Nat → Nat) (δ : Int) : Requester → ErlangTerm
  | .machine n ⟨t, k⟩ => .tuple [.bin n, tyKey t, Ty.canonBy σ δ t k]
  | .reaction n => .bin n

/-- A query's `ensures` as a term; a command's answers keep no rules, so its place holds the empty atom. -/
def ensuresKey (σ : Nat → Nat) (δ : Int) {i o : Ty} : {j : Option Ty} → Ensures Fun i o j → ErlangTerm
  | _, .command => .atom ""
  | _, .query f => funKey σ δ f

/-- A pending request as a term, its wire id renamed by `ω`. -/
def pendingKey (σ : Nat → Nat) (ω : Nat → Nat) (δ : Int) {e : Ty} (p : Pending e) : ErlangTerm :=
  .tuple [.int (ω p.id), requesterKey σ δ p.requester, .bin p.external, .bin p.request.name,
    .tuple [tyKey p.request.input, tyKey p.request.output, .list (p.request.rejection.toList.map tyKey)],
    Ty.canonBy σ δ p.request.input p.request.value, ensuresKey σ δ p.request.ensures,
    funKey σ δ p.request.onAnswer]

section Leaves
variable {α : Type} (leaf : (t : Ty) → t.den0 → List α)

def requesterLeaves : Requester → List α
  | .machine _ ⟨t, k⟩ => leavesIn leaf t k
  | .reaction _ => []

/-- The leaves of the values a kept function captured. -/
def funLeaves {t : Ty} (f : Fun t) : List α := leavesIn leaf (.tuple f.Γ) f.env

/-- The leaves a pending request holds: in its requester, its value and the values its kept functions captured. -/
def pendingLeaves {e : Ty} (p : Pending e) : List α :=
  requesterLeaves leaf p.requester ++ leavesIn leaf p.request.input p.request.value ++
    (p.request.ensures.get?.toList.flatMap (funLeaves leaf)) ++ funLeaves leaf p.request.onAnswer

/-- The leaves of the instances of machines `l`. -/
def machineLeaves {r e : Ty} {ms : List (MachineV r e)} (l : Machines ms) : List α :=
  l.toSigma.flatMap fun ⟨m, insts⟩ => insts.1.flatMap fun i => leavesIn leaf m.key i.key ++ leavesIn leaf m.state i.state

/-- The leaves the state holds as data: in its records, its machines' instances and its pending requests. -/
def stateLeaves {v : ServiceV} (s : State v) : List α :=
  leavesIn leaf v.records s.records ++ machineLeaves leaf s.machines ++ s.pending.flatMap (pendingLeaves leaf)

end Leaves

/-- Where `x` goes among the sorted `xs` between `lo` and `hi`: binary search. -/
def rankGo (xs : Array Nat) (x : Nat) (lo hi : Nat) (h : hi ≤ xs.size) : Nat :=
  if hlt : lo < hi then
    if xs[(lo + hi) / 2]'(by omega) < x then rankGo xs x ((lo + hi) / 2 + 1) hi h
    else rankGo xs x lo ((lo + hi) / 2) (by omega)
  else lo
termination_by hi - lo

/-- The numbers of the sorted `xs` below `x`: its rank. -/
def rankIn (xs : Array Nat) (x : Nat) : Nat := rankGo xs x 0 xs.size (Nat.le_refl _)

/-- The numbers of `xs` below `base`, sorted. -/
def belowOf (xs : List Nat) (base : Nat) : Array Nat := ((xs.filter (· < base)).mergeSort (· ≤ ·)).toArray

/-- A number below `base` as its rank among the sorted `cs`, and one at or past `base` as the count of `cs` plus its
distance from `base`, so the numbers a step takes from `base` on keep their place whatever `base` is. -/
def renameBelow (cs : Array Nat) (base c : Nat) : Nat := if c < base then rankIn cs c else cs.size + (c - base)

end Tazuna.Explore
