import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Embed

/-! A checked service's state in its own layout: the well-formedness term of its symbolic state is always built
(`wf_isSome`), and a state embeds exactly when it fits its slots (`embedState_ofService`), with no hypothesis left
about the types: check establishes them (`Checked.stateTysOk`) and the layout holds their datatypes (`ofService_has`). -/

namespace Tazuna.Smt

open Tazuna.Ir


section
variable {L : Layout} {D : Dsl → List Ty → Prop}

/-- The pending table's well-formedness term is built where its entries' is: its keys are wire ids. -/
theorem wf_pending_isSome {e : Ty} {shs : List (PendingShape e)} (hh : Layout.HasWith L D (pendingTable shs))
    (he : (pendingEntry shs).embeddable = true) (hk : (pendingEntry shs).plainKeys = true) (x : Term (L.sort (pendingTable shs))) :
    (atomsT L .wf (pendingTable shs) x).isSome = true := by
  obtain ⟨-, hw, hf1, hf2⟩ := hh
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
  simp only [pendingTable] at hd hdt ⊢
  simp only [atomsT, Layout.coll?_of hd hdt]
  simp only [Ty.eqable, Bool.true_or, ↓reduceIte, Option.isSome_map]
  refine (mapM_isSome_iff _ _).2 fun sl _ => ?_
  rw [Option.isSome_map]
  obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := .wf) _ hw he (fun _ => hk) sl.2.2.1)
  simp [hcw]

theorem embeddable_pending {e : Ty} {shs : List (PendingShape e)} (he : (pendingEntry shs).embeddable = true) :
    (pendingTable shs).embeddable = true := by
  simp only [pendingTable, Ty.embeddable, Bool.and_eq_true]; exact ⟨rfl, he⟩

end

section
variable {G : List Ty} (defs : Defs G) {T : List TypeDecl} {v : ServiceV} {bnd : BoundsV v.records}

/-- Every step type of a checked service has a sort, so its datatypes are in the service's layout. -/
theorem stepTys_has (hk : Checked defs.sites T v) : ∀ t ∈ stepTys v, (Layout.ofService v bnd).Has t := by
  obtain ⟨⟨her, -⟩, hms, hep, -, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 hk.stateTysOk
  have hsort : ∀ t ∈ stepTys v, t.sortable = true := by
    intro t ht
    simp only [stepTys, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at ht
    rcases ht with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact sortable_of_embeddable _ her
    · exact sortable_of_embeddable _ hee
    · exact sortable_of_embeddable _ hec
    · exact sortable_of_sorted _ (by simp [Ty.origin, Ty.sorted, Ty.sorteds, Ty.sortedss, sorted_of_embeddable _ hec])
    · exact sortable_of_sorted _ (by simp [Ty.sorted, sorted_of_embeddable _ hee])
    · exact sortable_of_embeddable _ (embeddable_pending hep)
    · rfl
    · exact sortable_of_embeddable _ (hms m hm).1
    · have h := sorted_of_embeddable _ (hms m hm).1
      simp only [MachineV.table, Ty.sorted, Bool.and_eq_true] at h
      exact sortable_of_sorted _ (by simp [Ty.sorted, Ty.sorteds, h.1])
    · exact sortable_of_sorted _ (by simp [Ty.sorted, sorted_of_embeddable _ hee])
  exact fun t ht => ofService_has v bnd t (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ ht), hsort t ht⟩)

/-- A layout codes a service's state: the state's types have terms (`stateTysOk`) and every step type's datatypes are
in the layout, so the state's terms are always built (`wf_isSome`). A checked service's own layout codes its state
(`stateCoded_ofService`); any other layout is tested (`Decidable`). -/
structure StateCoded (L : Layout) (v : ServiceV) : Prop where
  ok : v.stateTysOk = true
  has : ∀ t ∈ stepTys v, L.Has t

instance {L : Layout} {v : ServiceV} : Decidable (StateCoded L v) :=
  decidable_of_iff (v.stateTysOk = true ∧ ∀ t ∈ stepTys v, L.Has t) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem stateCoded_ofService (hk : Checked defs.sites T v) : StateCoded (Layout.ofService v bnd) v :=
  ⟨hk.stateTysOk, stepTys_has defs hk⟩

/-- The well-formedness term of a symbolic state is always built in a layout that codes the state. -/
theorem wf_isSome {L : Layout} (coded : StateCoded L v) (S : SymState L v (shapes v)) : (S.wf L).isSome = true := by
  have hs := coded.has
  obtain ⟨⟨her, hkr⟩, hms, hep, hkp, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (atomsT_isSome (W := .wf) v.records (hs _ (by simp [stepTys])) her (fun _ => hkr) S.records)
  obtain ⟨cp, hcp⟩ := Option.isSome_iff_exists.1
    (wf_pending_isSome (hs _ (by simp [stepTys])) hep hkp S.pending)
  obtain ⟨cm, hcm⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (W := .wf) v.machines
    (fun m hm => ⟨hs _ (table_mem_stepTys hm), (hms m hm).1, fun _ => (hms m hm).2⟩) S.machines)
  simp only [SymState.wf, wfPending, hc, hcp, hcm, Option.bind_some, Option.isSome_map, Option.isSome_some]

/-- A checked service's state embeds in its layout exactly when its records, pending table and instance tables fit
their slots: no assumption about the types is left. -/
theorem embedState_ofService (hk : Checked defs.sites T v) (s : State v) (pv : PendingVal (shapes v)) :
    (embedState (Layout.ofService v bnd) s pv).isSome ↔
      FitsV (Layout.ofService v bnd) v.records (Ty.up _ v.records_data s.records) ∧
        FitsV (Layout.ofService v bnd) (pendingTable (shapes v)) pv ∧
        MachinesFit (Layout.ofService v bnd) s.machines := by
  have hs := stepTys_has (bnd := bnd) defs hk
  obtain ⟨⟨her, -⟩, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  exact embedState_iff s pv (hs _ (by simp [stepTys])) her (hs _ (by simp [stepTys])) (embeddable_pending hep)
    (fun m hm => ⟨hs _ (table_mem_stepTys hm), (hms m hm).1⟩)

/-- A layout that codes the state holds the pending table, so the wire-id invariant's term is built. -/
theorem pendingBelowT_isSome {L : Layout} (coded : StateCoded L v) (pending : Term (L.sort (pendingTable (shapes v)))) (nextId : Term .int) :
    (pendingBelowT L (shapes v) pending nextId).toOption.isSome = true := by
  obtain ⟨x, hx⟩ := collD_of_has_table (coded.has (pendingTable (shapes v)) (by simp [stepTys]))
  simp only [pendingBelowT, pendingTable] at hx ⊢; rw [hx]; rfl

end

end Tazuna.Smt
