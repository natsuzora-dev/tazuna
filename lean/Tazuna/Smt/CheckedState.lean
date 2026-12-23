import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Embed

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir


namespace LayoutFacts
variable {v : ServiceV T} (lf : LayoutFacts v)

include lf in
/-- The layout's pending entry has SMT values when the service's pending types do. -/
theorem entry_embeddable (he : ∀ t ∈ pendingTys v, t.embeddable T = true) :
    pendingEntry.embeddable lf.table = true := by
  rw [pendingEntry]
  exact Ty.embeddable_adt.2 fun a ha t ht => lf.ofPush ((Ty.embeddable_push _ (lf.pending_within (lf.mem_pendingTys ha ht))).trans
    (he t (lf.mem_pendingTys ha ht)))

include lf in
theorem entry_isStructureFree : pendingEntry.isStructureFree lf.table = true := by
  rw [pendingEntry, Ty.isStructureFree_adt, lf.altsAt, lf.isStructureFreess_push lf.fields_within]
  exact lf.structureFree_spec

include lf in
theorem entry_keysKeyable (hk : ∀ t ∈ pendingTys v, t.keysKeyable T = true) :
    pendingEntry.keysKeyable lf.table = true := by
  simp only [pendingEntry, Ty.keysKeyable_adt, List.all_eq_true]
  exact fun a ha t ht => lf.ofPush ((Ty.keysKeyable_push _ (lf.pending_within (lf.mem_pendingTys ha ht))).trans
    (hk t (lf.mem_pendingTys ha ht)))

include lf in
/-- The layout table reads a state type the spec's table embeds as sorted. -/
theorem sorted_state {t : Ty} (ht : t ∈ v.stateTys) (he : t.embeddable T = true) : t.sorted lf.table = true :=
  lf.ofPush ((Ty.sorted_push _ (lf.within t ht)).trans (sorted_of_embeddable t he))

include lf in
/-- What the layout holds of a state type under its table, it holds under the spec's table. -/
theorem has_state {L : Layout T} {D : Dsl → List Ty → Prop} {t : Ty} (ht : t ∈ v.stateTys)
    (h : LayoutTypes.HasWith L D lf.table t) : LayoutTypes.HasWith L D T t :=
  (LayoutTypes.HasWith_push lf.decl t (lf.within t ht)).1 (lf.toPush (motive := fun T => LayoutTypes.HasWith L D T.toTypeTable t) h)

/-- What the layout holds under its layout table, it holds under the spec's table. -/
theorem has_pull {L : Layout T} {t : Ty} (h : L.Has lf.table t) : L.Has T t :=
  Layout.Has_pull lf.decl (lf.toPush (motive := fun T => L.Has T.toTypeTable t) h)

/-- A layout sorted under the layout table is sorted under the spec's table. -/
theorem sortedLayout_pull {L : Layout T} (h : SortedLayout L lf.table) : SortedLayout L T :=
  (lf.toPush (motive := fun T => SortedLayout L T.toTypeTable) h).pull

end LayoutFacts

theorem data_mem_stateTys {v : ServiceV T} : v.data ∈ v.stateTys := by simp [ServiceIn.stateTys]

theorem table_mem_stateTys {v : ServiceV T} {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    m.table ∈ v.stateTys := by
  simp only [ServiceIn.stateTys]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm)))

section
variable {L : Layout T} {D : Dsl → List Ty → Prop} {v : ServiceV T}

theorem embeddable_pending {T' : TypeTable} (he : pendingEntry.embeddable T' = true) :
    pendingTable.embeddable T' = true := by
  simp only [pendingTable, Ty.embeddable_table, Bool.and_eq_true]; exact ⟨by simp [Ty.embeddable_dsl], he⟩


/-- The pending table's well-formedness check has terms. -/
theorem wfPending_isSome {lf : LayoutFacts v} (hh : LayoutTypes.HasWith L D lf.table pendingTable)
    (he : pendingEntry.embeddable lf.table = true) (hk : pendingEntry.keysKeyable lf.table = true)
    {b : TermTable} : (atomsT (b := b) L .wf lf.table pendingTable).isSome := by
  obtain ⟨-, hw, hf1, hf2⟩ := LayoutTypes.HasWith_table.1 hh
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
  obtain ⟨pw, hpw⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (b := b) (W := .wf) _ hw he fun _ => hk)
  show (atomsT (b := b) L .wf lf.table (.table (.dsl .fresh []) pendingEntry)).isSome
  rw [atomsT]
  simp [LayoutTypes.coll?_of hd hdt, hpw, atomsT, Ty.eqable_dsl]
end

section
variable {W : NodeRef → Prop} {v : ServiceV T} {bnd : BoundsV T Nat v.data}

theorem stepTys_has (hk : Checked T.sites W v) (lf : LayoutFacts v) :
    ∀ t ∈ stepTys v, (Layout.ofService lf bnd).Has lf.table t := by
  obtain ⟨⟨her, -⟩, hms, hep, ⟨hee, -⟩, ⟨hec, -⟩⟩ := stateTysOk_iff.1 hk.stateTysOk
  have hev := lf.sorted_state (by simp [ServiceIn.stateTys]) hee
  have hsort : ∀ t ∈ stepTys v, t.sortable lf.table = true := by
    intro t ht
    refine sortable_of_sorted _ ?_
    simp only [stepTys, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at ht
    rcases ht with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
    · exact lf.sorted_state data_mem_stateTys her
    · exact hev
    · exact lf.sorted_state (by simp [ServiceIn.stateTys]) hec
    · simp [hev]
    · exact sorted_of_embeddable _ (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1))
    · simp
    · exact lf.sorted_state (table_mem_stateTys hm) (hms m hm).1
    · have h := lf.sorted_state (table_mem_stateTys hm) (hms m hm).1
      simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at h
      simp [h.1]
    · simp [hev]
  exact fun t ht => ofService_has lf bnd t (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ ht), hsort t ht⟩)

/-- The layout `L` codes the service's state: its types have SMT values (`ok`) and `L` holds each step type under
the service's layout table (`has`). -/
structure StateCoded (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) : Prop where
  ok : v.stateTysOk = true
  has : ∀ t ∈ stepTys v, L.Has lf.table t

instance {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} : Decidable (StateCoded L lf) :=
  decidable_of_iff (v.stateTysOk = true ∧ ∀ t ∈ stepTys v, L.Has lf.table t)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem stateCoded_ofService (hk : Checked T.sites W v) (lf : LayoutFacts v) : StateCoded
    (Layout.ofService lf bnd) lf :=
  ⟨hk.stateTysOk, stepTys_has hk lf⟩

theorem wf_isSome {L : Layout T} (lf : LayoutFacts v) (coded : StateCoded L lf) {t : TermTable} (S : StateIn L v t) :
    (S.wf L lf).isSome := by
  have hs := coded.has
  obtain ⟨⟨her, hkr⟩, hms, hep, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨fd, hfd⟩ := Option.isSome_iff_exists.1
    (atomsT_isSome (b := t) (W := .wf) v.data (lf.has_state data_mem_stateTys (hs _ (by simp [stepTys]))) her fun _ => hkr)
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.1 (wfPending_isSome (hs _ (by simp [stepTys]))
    (lf.entry_embeddable fun t ht => (hep t ht).1) (lf.entry_keysKeyable fun t ht => (hep t ht).2) (b := t))
  obtain ⟨fm, hfm⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (b := t) (W := .wf) v.machines
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (hs _ (table_mem_stepTys hm)), (hms m hm).1, fun _ => (hms m hm).2⟩))
  simp [StateIn.wf, hfd, hfp, hfm]

theorem embedState_ofService (hk : Checked T.sites W v) (lf : LayoutFacts v) (s : State v) (pv : PendingVal lf) :
    (embedState (Layout.ofService lf bnd) s pv).isSome ↔
      FitsV (T := T) (Layout.ofService lf bnd) v.data (Ty.up _ v.data_isStructureFree s.data) ∧
        FitsV (T := lf.table) (Layout.ofService lf bnd) pendingTable pv ∧
        MachinesFit (Layout.ofService lf bnd) s.machines := by
  have hs := stepTys_has (bnd := bnd) hk lf
  obtain ⟨⟨her, -⟩, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  exact embedState_iff s pv (lf.has_state data_mem_stateTys (hs _ (by simp [stepTys]))) her (hs _ (by simp [stepTys]))
    (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1))
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (hs _ (table_mem_stepTys hm)), (hms m hm).1⟩)

end

end Tazuna.Smt
