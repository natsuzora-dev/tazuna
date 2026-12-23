import Tazuna.Smt.State
import Tazuna.Smt.Bounds

/-! How many items each collection of a service has room for in its scripts. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

-- `reachLits` and `reachCaps` are irreducible: elaborating a type that holds the layout (`CheckedService`) would
-- otherwise unfold every function of the service.
@[irreducible] def reachLits (U : ProgramUses T) (v : ServiceV T) : List (Ty × Nat) :=
  (rootFuns v).flatMap (·.2.row U.lits.1)

@[irreducible] def reachCaps (v : ServiceV T) : List (Ty × Nat) :=
  (rootFuns v).flatMap fun (r : AnyClosure T) => Ty.sizes (T := T) (.tuple r.2.Γ) (Ty.up (.tuple r.2.Γ) r.2.site.hΓ r.2.env)

/-- The collection types a value of the type holds, the type's own first. -/
def Ty.collections (T : TypeTable) : Ty → List Ty
  | .list a => .list a :: Ty.collections T a
  | .bag a => .bag a :: Ty.collections T a
  | .table k w => .table k w :: Ty.collections T k ++ Ty.collections T w
  | .tuple ts => ts.flatMap fun t => Ty.collections T t
  | .adt i a => (TypeDecl.altsAt T i a).attach.flatMap fun ⟨a0, _⟩ => a0.tys.attach.flatMap fun ⟨t, _⟩ => Ty.collections T t
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => []
termination_by t => t.size T

def heldTys {v : ServiceV T} (lf : LayoutFacts v) : List Ty :=
  v.data :: v.caller :: v.commands.map (·.payload) ++ v.queries.map (·.payload) ++
    lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event) ++
    v.machines.flatMap fun m => [m.key, m.state]

/-- The collection types a service's state, inputs and responses hold. -/
def heldColls {v : ServiceV T} (lf : LayoutFacts v) : List Ty := (heldTys lf).flatMap (Ty.collections T)

def stepSlots (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) (t : Ty) : Nat :=
  let written (t : Ty) : Nat := max (longestLit lits t) (longestCap caps t)
  let bound : Nat := match t with
    | .table k w =>
      let own := boundSlots b (.table k w)
      if v.machines.any (fun m => (Ty.same m.table (.table k w)).isSome) then
        max (max own (boundSlots b (.bag k))) (written (.bag k))
      else own
    | .list a =>
      if held.any (fun u => (Ty.same u (.list a)).isSome) || b.except.any (·.bounds (.list a)) then
        writtenSlots b (.list a)
      else 0
    | t => boundSlots b t
  max bound (written t)

def NoSlots (S : Ty → Nat) : Prop := ∀ t, (∀ u, t ≠ .bag u) → (∀ u, t ≠ .list u) → (∀ k w, t ≠ .table k w) → S t = 0

/-- How many items the scripts of `v` give each collection type, and what the scope says of single collections. A script
of one step takes those of its whole service, since a state holds what other steps wrote. -/
structure Slots (v : ServiceV T) where
  count : Ty → Nat
  written : Written
  collections : NoSlots count
  /-- What the service's functions captured fits. -/
  caps : ∀ t, longestCap (reachCaps v) t ≤ count t
  /-- A machine's keys, all of them, fit where its instances do. -/
  instances : ∀ m ∈ v.machines, count (.bag m.key) ≤ count m.table

section
variable (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat))

theorem stepSlots_noCollection : NoSlots (stepSlots v b held lits caps) := by
  intro t hb hl ht
  cases t with
  | table k w => exact absurd rfl (ht k w)
  | list a => exact absurd rfl (hl a)
  | bag a => exact absurd rfl (hb a)
  | _ => rfl

theorem stepSlots_cap_ge (t : Ty) : longestCap caps t ≤ stepSlots v b held lits caps t := by
  simp only [stepSlots]; omega

theorem stepSlots_table_ge (k w : Ty) : boundSlots b (.table k w) ≤ stepSlots v b held lits caps (.table k w) := by
  simp only [stepSlots]; split <;> omega

theorem stepSlots_instances (m : MachineV T v.data v.event) (hm : m ∈ v.machines) :
    stepSlots v b held lits caps (.bag m.key) ≤ stepSlots v b held lits caps m.table := by
  have h : v.machines.any (fun m' => (Ty.same m'.table (.table m.key m.state)).isSome) = true :=
    List.any_eq_true.2 ⟨m, hm, Ty_same_self _⟩
  show stepSlots v b held lits caps (.bag m.key) ≤ stepSlots v b held lits caps (.table m.key m.state)
  simp only [stepSlots, h, ↓reduceIte, boundSlots, Ty.itemList, longestLit]
  omega

end

/-- The slots a scope's bounds give the service. -/
def Slots.ofBounds {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) : Slots v where
  count := stepSlots v b (heldColls lf) (reachLits lf.uses v) (reachCaps v)
  written := b.written
  collections := stepSlots_noCollection v b _ _ _
  caps := stepSlots_cap_ge v b _ _ _
  instances := stepSlots_instances v b _ _ _

/-- No collection is given fewer slots than the scope writes for it. -/
theorem maxItems_le_count {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) {c : BoundV T Nat v.data}
    (hc : c ∈ b.except) : c.maxItems ≤ (Slots.ofBounds lf b).count c.of.ty := by
  refine Nat.le_trans (maxItems_le_slots b c hc) ?_
  have hany : b.except.any (·.bounds c.of.ty) = true := List.any_eq_true.2 ⟨c, hc, by simp [BoundV.bounds, Ty_same_self]⟩
  simp only [Slots.ofBounds]
  rcases hty : c.of with ⟨k, w, f⟩ | ⟨a, f⟩ | ⟨a, f⟩ | ⟨m, k, w⟩ <;> rw [hty] at hany <;> simp only [CollectionV.ty] at hany ⊢
  · exact stepSlots_table_ge v b _ _ _ k w
  · simp only [stepSlots, boundSlots]; omega
  · simp only [stepSlots, hany, Bool.or_true, ↓reduceIte]; omega
  · exact stepSlots_table_ge v b _ _ _ k w

end Tazuna.Smt
