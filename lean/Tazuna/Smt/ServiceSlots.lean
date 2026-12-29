import Tazuna.Smt.State
import Tazuna.Smt.Bounds

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

-- `reachLits` and `reachCaps` are irreducible: elaborating a type that holds the layout (`CheckedService`) would
-- otherwise unfold every function of the service.
@[irreducible] def reachLits (U : ProgramUses T) (v : ServiceV T) : List (Ty × Nat) :=
  (askedFuns v).flatMap (·.2.row U.lits.1)

@[irreducible] def reachCaps (v : ServiceV T) : List (Ty × Nat) :=
  (askedFuns v).flatMap fun (r : AnyClosure T) => Ty.sizes (T := T.toTypeTable) (.tuple r.2.Γ) r.2.env

/-- The collection types a value of the type holds, the type's own first. -/
def Ty.collections (T : TypeTable) : Ty → List Ty
  | .list a => .list a :: Ty.collections T a
  | .bag a => .bag a :: Ty.collections T a
  | .table k w => .table k w :: Ty.collections T k ++ Ty.collections T w
  | .tuple ts => ts.flatMap fun t => Ty.collections T t
  | .adt i a => (TypeDecl.altsAt T i a).attach.flatMap fun ⟨a0, _⟩ => a0.tys.attach.flatMap fun ⟨t, _⟩ => Ty.collections T t
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => []
termination_by t => t.size T

/-- How many items each collection type has room for, as data: `rest` for a table or a bag with no number of its own, none for a list. -/
structure Counts where
  rest : Nat
  own : List (Ty × Nat)

def Counts.usual (rest : Nat) : Ty → Nat
  | .table .. | .bag _ => rest
  | .int | .str | .bool | .list _ | .tuple _ | .fn .. | .adt .. | .param _ | .point _ | .span | .id | .dsl .. => 0

theorem Ty.mem_collections_adt {T : TypeTable} {i : TypeName} {a : List Ty} {a0 : Alt Ty} (h0 : a0 ∈ TypeDecl.altsAt T i a) {t u : Ty}
    (ht : t ∈ a0.tys) (hu : u ∈ Ty.collections T t) : u ∈ Ty.collections T (.adt i a) := by
  simp only [Ty.collections, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  exact ⟨a0, h0, t, ht, hu⟩

theorem Ty.isColl_of_mem {T : TypeTable} {u : Ty} : (t : Ty) → u ∈ Ty.collections T t → ∀ n, Counts.usual n u = n ∨ ∃ a, u = .list a
  | .list a, h, n => by
    simp only [Ty.collections, List.mem_cons] at h
    exact h.elim (fun e => .inr ⟨a, e⟩) fun h => Ty.isColl_of_mem a h n
  | .bag a, h, n => by
    simp only [Ty.collections, List.mem_cons] at h
    exact h.elim (fun e => .inl (e ▸ rfl)) fun h => Ty.isColl_of_mem a h n
  | .table k w, h, n => by
    simp only [Ty.collections, List.cons_append, List.mem_cons, List.mem_append] at h
    exact h.elim (fun e => .inl (e ▸ rfl)) fun h => h.elim (Ty.isColl_of_mem k · n) (Ty.isColl_of_mem w · n)
  | .tuple ts, h, n => by
    simp only [Ty.collections, List.mem_flatMap] at h
    obtain ⟨t, ht, h⟩ := h
    exact Ty.isColl_of_mem t h n
  | .adt i a, h, n => by
    simp only [Ty.collections, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at h
    obtain ⟨a0, h0, t, ht, h⟩ := h
    exact Ty.isColl_of_mem t h n
  | .int, h, _ | .str, h, _ | .bool, h, _ | .fn .., h, _ | .param _, h, _ | .point _, h, _ | .span, h, _ | .id, h, _
  | .dsl .., h, _ => by simp only [Ty.collections] at h; exact absurd h List.not_mem_nil
termination_by t => t.size T

/-- The types of the values the spec writes itself: the data at the start, a machine's first state, a listed caller. -/
def writtenTys (v : ServiceV T) : List Ty := v.data :: v.caller :: v.machines.map (·.state)

def heldTys {v : ServiceV T} (lf : LayoutFacts v) : List Ty :=
  v.data :: v.caller :: v.commands.map (·.payload) ++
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

def Counts.at (c : Counts) (t : Ty) : Nat := match c.own.find? fun p => (Ty.same p.1 t).isSome with
  | some p => p.2
  | none => Counts.usual c.rest t

def filledBy : Ty → List Ty
  | .list a => .list a :: .bag a :: match a with
    | .tuple [k, w] => [.table k w]
    | _ => []
  | _ => []

section
variable (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat))

def ownTys : List Ty :=
  dedupBy (fun a b => (Ty.same a b).isSome)
    (b.except.map (·.of.ty) ++ v.machines.map (·.table) ++ held ++ lits.flatMap (fun p => filledBy p.1) ++ caps.map (·.1))

def Counts.of : Counts where
  rest := b.maxItems
  own := byName (fun p => Canonical.ty T p.1 "") ((ownTys v b held lits caps).filterMap fun t =>
    let n := stepSlots v b held lits caps t
    if n = Counts.usual b.maxItems t then none else some (t, n))

theorem longestLit_none {t : Ty} (h : t ∉ lits.flatMap fun p => filledBy p.1) : longestLit lits t = 0 := by
  unfold longestLit
  split
  · rename_i l hl
    suffices ∀ xs : List (Ty × Nat), (∀ p ∈ xs, t ∉ filledBy p.1) → ∀ m, xs.foldl (fun m (u, k) => if (Ty.same u l).isSome then max m k else m) m = m from
      this lits (fun p hp ht => h (List.mem_flatMap.2 ⟨p, hp, ht⟩)) 0
    intro xs
    induction xs with
    | nil => exact fun _ _ => rfl
    | cons p xs ih =>
      intro hp m
      have hn : (Ty.same p.1 l).isSome = false := by
        refine Bool.eq_false_iff.2 fun e => hp p List.mem_cons_self ?_
        rw [eq_of_same e]
        cases t <;> cases hl <;> simp [filledBy]
      rw [List.foldl_cons]
      simp only [hn, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) m
  · rfl

theorem longestCap_none {t : Ty} (h : t ∉ caps.map (·.1)) : longestCap caps t = 0 := by
  unfold longestCap
  split
  · rw [List.filter_eq_nil_iff.2 fun p hp e => h (List.mem_map.2 ⟨p, hp, eq_of_same e⟩)]; rfl
  · rfl

theorem writtenSlots_none {t : Ty} (h : t ∉ b.except.map (·.of.ty)) : writtenSlots b t = b.maxItems := by
  unfold writtenSlots
  suffices ∀ xs : List (BoundV T Nat v.data), (∀ c ∈ xs, c.of.ty ≠ t) → ∀ m, xs.foldl (fun m c => if c.bounds t then max c.maxItems m else m) m = m from
    this b.except (fun c hc e => h (List.mem_map.2 ⟨c, hc, e⟩)) _
  intro xs
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons c xs ih =>
    intro hc m
    have hn : c.bounds t = false := Bool.eq_false_iff.2 fun e => hc c List.mem_cons_self (eq_of_same e)
    rw [List.foldl_cons, hn]
    exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) m

theorem stepSlots_usual {t : Ty} (h : t ∉ ownTys v b held lits caps) : stepSlots v b held lits caps t = Counts.usual b.maxItems t := by
  rw [ownTys, mem_dedupBy ty_same_iff] at h
  simp only [List.mem_append, not_or] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hw := writtenSlots_none v b h1
  have none_of {xs : List Ty} (h : t ∉ xs) : (xs.any fun u => (Ty.same u t).isSome) = false :=
    Bool.eq_false_iff.2 fun e => by obtain ⟨u, hu, e⟩ := List.any_eq_true.1 e; exact h (eq_of_same e ▸ hu)
  have hx : b.except.any (·.bounds t) = false := by
    rw [← none_of h1, List.any_map]; rfl
  have hm : v.machines.any (fun m => (Ty.same m.table t).isSome) = false := by
    rw [← none_of h2, List.any_map]; rfl
  simp only [stepSlots, longestLit_none lits h4, longestCap_none caps h5]
  cases t <;> simp only [Counts.usual, boundSlots, hw, hm, hx, none_of h3] <;> simp

theorem Counts.of_at (t : Ty) : (Counts.of v b held lits caps).at t = stepSlots v b held lits caps t := by
  have mem {p : Ty × Nat} : p ∈ (Counts.of v b held lits caps).own ↔ p.1 ∈ ownTys v b held lits caps ∧ p.2 = stepSlots v b held lits caps p.1 ∧
      p.2 ≠ Counts.usual b.maxItems p.1 := by
    obtain ⟨u, n⟩ := p
    simp only [Counts.of, mem_byName, List.mem_filterMap]
    constructor
    · rintro ⟨w, hw, h⟩
      split at h <;> cases h
      exact ⟨hw, rfl, ‹_›⟩
    · rintro ⟨hw, rfl, h⟩; exact ⟨u, hw, by simp [h]⟩
  unfold Counts.at
  split
  · rename_i p hp
    have := eq_of_same (a := p.1) (b := t) (List.find?_some (p := fun p : Ty × Nat => (Ty.same p.1 t).isSome) hp)
    exact this ▸ (mem.1 (List.mem_of_find?_eq_some hp)).2.1
  · rename_i hp
    by_cases ho : t ∈ ownTys v b held lits caps
    · refine Classical.byContradiction fun hne => ?_
      have := List.find?_eq_none.1 hp (t, stepSlots v b held lits caps t) (mem.2 ⟨ho, rfl, fun e => hne e.symm⟩)
      exact this (Ty_same_self t)
    · exact (stepSlots_usual v b held lits caps ho).symm

end

/-- How many items the scripts of `v` give each collection type, and what the scope says of single collections. A script
of one step takes those of its whole service, since a state holds what other steps wrote. -/
structure Slots (v : ServiceV T) where
  counts : Counts
  bounds : BoundsV T Nat v.data
  rest : ∀ u ∈ writtenTys v, ∀ t ∈ Ty.collections T u, bounds.maxItems ≤ counts.at t
  except : ∀ c ∈ bounds.except, c.maxItems ≤ counts.at c.of.ty
  caps : ∀ t, longestCap (reachCaps v) t ≤ counts.at t
  instances : ∀ m ∈ v.machines, counts.at (.bag m.key) ≤ counts.at m.table

abbrev Slots.count {v : ServiceV T} (sl : Slots v) : Ty → Nat := sl.counts.at

section
variable (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat))

theorem stepSlots_cap_ge (t : Ty) : longestCap caps t ≤ stepSlots v b held lits caps t := by
  simp only [stepSlots]; omega

theorem stepSlots_table_ge (k w : Ty) : boundSlots b (.table k w) ≤ stepSlots v b held lits caps (.table k w) := by
  simp only [stepSlots]; split <;> omega

theorem stepSlots_except {c : BoundV T Nat v.data} (hc : c ∈ b.except) : c.maxItems ≤ stepSlots v b held lits caps c.of.ty := by
  refine Nat.le_trans (maxItems_le_slots b c hc) ?_
  have hany : b.except.any (·.bounds c.of.ty) = true := List.any_eq_true.2 ⟨c, hc, by simp [BoundV.bounds, Ty_same_self]⟩
  rcases hty : c.of with ⟨k, w, f⟩ | ⟨a, f⟩ | ⟨a, f⟩ | ⟨m, k, w⟩ <;> rw [hty] at hany <;> simp only [CollectionV.ty] at hany ⊢
  · exact stepSlots_table_ge v b held lits caps k w
  · simp only [stepSlots, boundSlots]; omega
  · simp only [stepSlots, hany, Bool.or_true, ↓reduceIte]; omega
  · exact stepSlots_table_ge v b held lits caps k w

theorem stepSlots_rest {held : List Ty} {t : Ty} (ht : t ∈ held) (hc : ∀ n, Counts.usual n t = n ∨ ∃ a, t = .list a) :
    b.maxItems ≤ stepSlots v b held lits caps t := by
  have hw (t : Ty) : b.maxItems ≤ writtenSlots b t := (writtenSlots_ge t b.except _).1
  have hh (a : Ty) (h : .list a ∈ held) : held.any (fun u => (Ty.same u (.list a)).isSome) = true :=
    List.any_eq_true.2 ⟨_, h, Ty_same_self _⟩
  cases t with
  | table k w => exact Nat.le_trans (hw _) (stepSlots_table_ge v b held lits caps k w)
  | bag a => have := hw (.bag a); simp only [stepSlots, boundSlots]; omega
  | list a => have := hw (.list a); simp only [stepSlots, hh a ht, Bool.true_or, ↓reduceIte]; omega
  | _ => have := hc 1; simp [Counts.usual] at this

theorem stepSlots_instances (m : MachineV T v.data v.event) (hm : m ∈ v.machines) :
    stepSlots v b held lits caps (.bag m.key) ≤ stepSlots v b held lits caps m.table := by
  have h : v.machines.any (fun m' => (Ty.same m'.table (.table m.key m.state)).isSome) = true :=
    List.any_eq_true.2 ⟨m, hm, Ty_same_self _⟩
  show stepSlots v b held lits caps (.bag m.key) ≤ stepSlots v b held lits caps (.table m.key m.state)
  simp only [stepSlots, h, ↓reduceIte, boundSlots, Ty.itemList, longestLit]
  omega

end

theorem writtenTys_held {v : ServiceV T} (lf : LayoutFacts v) : ∀ u ∈ writtenTys v, u ∈ heldTys lf := by
  intro u hu
  simp only [writtenTys, List.mem_cons, List.mem_map] at hu
  rcases hu with rfl | rfl | ⟨m, hm, rfl⟩ <;> simp only [heldTys, List.mem_append, List.mem_cons, List.mem_flatMap]
  · simp
  · simp
  · exact .inr ⟨m, hm, by simp⟩

def Slots.ofBounds {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) : Slots v where
  counts := .of v b (heldColls lf) (reachLits lf.uses v) (reachCaps v)
  bounds := b
  rest u hu t ht := Counts.of_at .. ▸ stepSlots_rest v b _ _ (List.mem_flatMap.2 ⟨u, writtenTys_held lf u hu, ht⟩) (Ty.isColl_of_mem u ht)
  except c hc := Counts.of_at .. ▸ stepSlots_except v b _ _ _ hc
  caps t := Counts.of_at .. ▸ stepSlots_cap_ge v b _ _ _ t
  instances m hm := by rw [Counts.of_at, Counts.of_at]; exact stepSlots_instances v b _ _ _ m hm

theorem maxItems_le_count {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) {c : BoundV T Nat v.data}
    (hc : c ∈ b.except) : c.maxItems ≤ (Slots.ofBounds lf b).count c.of.ty := (Slots.ofBounds lf b).except c hc

end Tazuna.Smt
