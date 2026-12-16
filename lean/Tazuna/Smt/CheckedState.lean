import Tazuna.Smt.ServiceLayout
import Tazuna.Smt.Embed

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir


namespace LayoutFacts
variable {v : ServiceV T} (lf : LayoutFacts v)

include lf in
/-- The layout's pending entry has SMT values when the service's pending types do. -/
theorem entry_embeddable (he : ∀ t ∈ pendingTys v, t.embeddable T = true) :
    (pendingEntry T).embeddable lf.table = true := by
  rw [pendingEntry]
  exact Ty.embeddable_adt.2 fun a ha t ht => (lf.table_eq ▸ Ty.embeddable_push _ (lf.pending_within (lf.mem_pendingTys ha ht))).trans
    (he t (lf.mem_pendingTys ha ht))

include lf in
theorem entry_keysKeyable (hk : ∀ t ∈ pendingTys v, t.keysKeyable T = true) :
    (pendingEntry T).keysKeyable lf.table = true := by
  simp only [pendingEntry, Ty.keysKeyable_adt, List.all_eq_true]
  exact fun a ha t ht => (lf.table_eq ▸ Ty.keysKeyable_push _ (lf.pending_within (lf.mem_pendingTys ha ht))).trans
    (hk t (lf.mem_pendingTys ha ht))

include lf in
/-- The layout table reads a state type the spec's table embeds as sorted. -/
theorem sorted_state {t : Ty} (ht : t ∈ v.stateTys) (he : t.embeddable T = true) : t.sorted lf.table = true :=
  (lf.table_eq ▸ Ty.sorted_push _ (lf.within t ht)).trans (sorted_of_embeddable t he)

include lf in
/-- What the layout holds of a state type under its table, it holds under the spec's table. -/
theorem has_state {L : Layout} {D : Dsl → List Ty → Prop} {t : Ty} (ht : t ∈ v.stateTys)
    (h : Layout.HasWith L D lf.table t) : Layout.HasWith L D T t :=
  (Layout.HasWith_push lf.decl t (lf.within t ht)).1 (lf.table_eq ▸ h)

/-- What the layout holds under its layout table, it holds under the spec's table. -/
theorem has_pull {L : Layout} {t : Ty} (h : L.Has lf.table t) : L.Has T t :=
  Layout.Has_pull lf.decl (lf.table_eq ▸ h)

/-- A layout sorted under the layout table is sorted under the spec's table. -/
theorem sortedLayout_pull {L : Layout} (h : SortedLayout L lf.table) : SortedLayout L T :=
  (lf.table_eq ▸ h : SortedLayout L (T.push lf.decl)).pull

end LayoutFacts

theorem data_mem_stateTys {v : ServiceV T} : v.data ∈ v.stateTys := by simp [ServiceIn.stateTys]

theorem table_mem_stateTys {v : ServiceV T} {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    m.table ∈ v.stateTys := by
  simp only [ServiceIn.stateTys]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hm)))

section
variable {L : Layout} {D : Dsl → List Ty → Prop} {v : ServiceV T}

theorem wf_pending_isSome {lf : LayoutFacts v} (hh : Layout.HasWith L D lf.table (pendingTable T))
    (he : (pendingEntry T).embeddable lf.table = true) (hk : (pendingEntry T).keysKeyable lf.table = true)
    (x : Term (L.sort (pendingTable T))) : (atomsT L .wf lf.table (pendingTable T) x).isSome = true := by
  obtain ⟨-, hw, hf1, hf2⟩ := Layout.HasWith_table.1 hh
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 hf1
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf2
  revert x
  show ∀ x : Term (L.sort (.table (.dsl .fresh []) (pendingEntry T))),
    (atomsT L .wf lf.table (.table (.dsl .fresh []) (pendingEntry T)) x).isSome = true
  intro x
  simp only [atomsT, Layout.coll?_of hd hdt]
  simp only [Ty.eqable, Bool.true_or, ↓reduceIte, Option.isSome_map]
  refine (mapM_isSome_iff _ _).2 fun sl _ => ?_
  rw [Option.isSome_map]
  obtain ⟨cw, hcw⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := .wf) _ hw he (fun _ => hk) sl.2.2.1)
  simp [hcw]

theorem embeddable_pending {T' : TypeTable} (he : (pendingEntry T).embeddable T' = true) :
    (pendingTable T).embeddable T' = true := by
  simp only [pendingTable, Ty.embeddable_table, Bool.and_eq_true]; exact ⟨by simp [Ty.embeddable_dsl], he⟩

end

section
variable {G : List Ty} (defs : Defs T G) {v : ServiceV T} {bnd : BoundsV T Nat v.data}

theorem stepTys_has (hk : Checked defs.sites v) (lf : LayoutFacts v) :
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
    · simp [Ty.sorteds]
    · exact lf.sorted_state (table_mem_stateTys hm) (hms m hm).1
    · have h := lf.sorted_state (table_mem_stateTys hm) (hms m hm).1
      simp only [MachineV.table, Ty.sorted_table, Bool.and_eq_true] at h
      simp [Ty.sorteds, h.1]
    · simp [hev]
  exact fun t ht => ofService_has lf bnd t (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_left _ ht), hsort t ht⟩)

/-- The layout `L` codes the service's state: its types have SMT values (`ok`) and `L` holds each step type under
the service's layout table (`has`). -/
structure StateCoded (L : Layout) {v : ServiceV T} (lf : LayoutFacts v) : Prop where
  ok : v.stateTysOk = true
  has : ∀ t ∈ stepTys v, L.Has lf.table t

instance {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} : Decidable (StateCoded L lf) :=
  decidable_of_iff (v.stateTysOk = true ∧ ∀ t ∈ stepTys v, L.Has lf.table t)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem stateCoded_ofService (hk : Checked defs.sites v) (lf : LayoutFacts v) : StateCoded (Layout.ofService lf bnd) lf :=
  ⟨hk.stateTysOk, stepTys_has defs hk lf⟩

theorem wf_isSome {L : Layout} (lf : LayoutFacts v) (coded : StateCoded L lf) (S : SymState L v) : (S.wf L lf).isSome = true := by
  have hs := coded.has
  obtain ⟨⟨her, hkr⟩, hms, hep, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (atomsT_isSome (W := .wf) v.data (lf.has_state data_mem_stateTys (hs _ (by simp [stepTys]))) her (fun _ => hkr) S.data)
  obtain ⟨cp, hcp⟩ := Option.isSome_iff_exists.1
    (wf_pending_isSome (hs _ (by simp [stepTys])) (lf.entry_embeddable fun t ht => (hep t ht).1)
      (lf.entry_keysKeyable fun t ht => (hep t ht).2) S.pending)
  obtain ⟨cm, hcm⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome (W := .wf) v.machines
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (hs _ (table_mem_stepTys hm)), (hms m hm).1, fun _ => (hms m hm).2⟩)
    S.machines)
  simp only [SymState.wf, wfPending, hc, hcp, hcm, Option.bind_some, Option.isSome_map, Option.isSome_some]

theorem embedState_ofService (hk : Checked defs.sites v) (lf : LayoutFacts v) (s : State v) (pv : PendingVal lf) :
    (embedState (Layout.ofService lf bnd) s pv).isSome ↔
      FitsV (T := T) (Layout.ofService lf bnd) v.data (Ty.up _ v.data_isStructureFree s.data) ∧
        FitsV (T := lf.table) (Layout.ofService lf bnd) (pendingTable T) pv ∧
        MachinesFit (Layout.ofService lf bnd) s.machines := by
  have hs := stepTys_has (bnd := bnd) defs hk lf
  obtain ⟨⟨her, -⟩, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  exact embedState_iff s pv (lf.has_state data_mem_stateTys (hs _ (by simp [stepTys]))) her (hs _ (by simp [stepTys]))
    (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1))
    (fun m hm => ⟨lf.has_state (table_mem_stateTys hm) (hs _ (table_mem_stepTys hm)), (hms m hm).1⟩)

theorem pendingBelowT_isSome {lf : LayoutFacts v} {L : Layout} (coded : StateCoded L lf) (pending : Term (L.sort (pendingTable T))) (nextId : Term .int) :
    (pendingBelowT L lf pending nextId).toOption.isSome = true := by
  obtain ⟨x, hx⟩ := collD_of_has_table (coded.has (pendingTable T) (by simp [stepTys]))
  simp only [pendingBelowT, pendingTable] at hx ⊢; rw [hx]; rfl

end

end Tazuna.Smt
