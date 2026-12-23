import Tazuna.Smt.StepNoGap
import Tazuna.Smt.Unroll
import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Smt.CodeInjective
import Tazuna.Smt.Fire
import Tazuna.Smt.Decide
import Tazuna.Smt.Unsat

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {T : Signatures} {L : Layout T}

theorem emptyTable_isSome {k w : Ty} {x : (Ty.table k w).den T} {hx : x.1 = []} (hc : (L.find? (.table k w)).isSome = true)
    (ht : (L.find? (.tuple (Ty.bool :: [k, w]))).isSome = true) (hi : (G.defaultsS L T [k, w]).isSome = true) :
    (emptyTable L k w hx).isSome := by
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hi
  have hc := LayoutTypes.coll?_of hd hdt
  unfold emptyTable
  split
  · rfl
  · rename_i hn
    exact absurd hb (hn _ _ _ _ hc)

end

section
variable {T : Program} {L : Layout T} (hL : SortedLayout L T)
include hL

theorem noInstances_isSome {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (∀ m ∈ ms, L.Has T m.table ∧ m.table.sorted T = true) → (noInstances L ms).isSome
  | [], _ => rfl
  | m :: ms, h => by
    obtain ⟨hh, hs⟩ := h m (by simp)
    obtain ⟨hk, hw, ht, hf⟩ := LayoutTypes.HasWith_table.1 hh
    have hst : m.key.sorted T = true ∧ m.state.sorted T = true := by
      simpa [MachineV.table] using hs
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (emptyTable_isSome (x := Ty.up (T := T) m.table m.table_isStructureFree ⟨[], List.Pairwise.nil⟩)
      (hx := List.eq_nil_of_length_eq_zero (Ty.up_table_length m.key m.state m.table_isStructureFree ⟨[], List.Pairwise.nil⟩))
      hf ht (defaultsS_isSome hL (by simp [hk, hw, hst])))
    obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 (noInstances_isSome ms fun m' hm' => h m' (by simp [hm']))
    simp [noInstances, hc, hcs]

end

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

theorem initState_ofService (c : CheckedSpec T W) {v : ServiceV T} (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services)
    (he : (embedV (T := T) (Layout.ofService lf bnd) v.data (Ty.up _ v.data_isStructureFree v.initial)).isSome = true) :
    (initState (Layout.ofService lf bnd) lf).isSome := by
  have hk := c.checked v hv
  have hs := stepTys_has (bnd := bnd) hk lf
  have hL := sorted_ofService (bnd := bnd) c hv lf
  obtain ⟨-, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  obtain ⟨-, hw1, ht1, hf1⟩ := LayoutTypes.HasWith_table.1 (hs pendingTable (by simp [stepTys]))
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (embedT_isSome.trans he)
  have hi : ∀ u ∈ [Ty.dsl .fresh [], pendingEntry], (Layout.ofService lf bnd).Has lf.table u ∧
      u.sorted lf.table = true ∧ u.isStructureFree lf.table = true := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨LayoutTypes.HasWith_dsl.2 trivial, by simp, by simp⟩
    · exact ⟨hw1, sorted_of_embeddable _ (lf.entry_embeddable fun t ht => (hep t ht).1),
        lf.entry_isStructureFree⟩
  obtain ⟨pb, hpb⟩ := Option.isSome_iff_exists.1
    (emptyTable_isSome (L := (Layout.ofService lf bnd).toLayoutTypes.bare (T := lf.table)) (x := ⟨[], List.Pairwise.nil⟩) (hx := rfl)
      hf1 ht1 (defaultsS_isSome_isStructureFree hi))
  obtain ⟨tb', htb⟩ := Option.isSome_iff_exists.1 (noInstances_isSome (lf.sortedLayout_pull hL) v.machines fun m hm =>
    ⟨lf.has_pull (hs _ (table_mem_stepTys hm)), sorted_of_embeddable _ (hms m hm).1⟩)
  simp [initState, hy, hpb, htb]

theorem valueTys_keysKeyable {v : ServiceV T} {lf : LayoutFacts v} (hK : ∀ t ∈ v.wireTys, t.keysKeyable T = true)
    (k : StepKind v) : ∀ t ∈ k.valueTys lf, t.keysKeyable T = true := by
  have hline : ∀ what t, (what, t) ∈ v.lineTypes → t.keysKeyable T = true := fun _ _ h => hK _ (ServiceIn.wire_of_line h)
  have hcaller := hline "caller" v.caller (by simp [ServiceIn.lineTypes])
  intro t ht
  cases k with
  | command i =>
    simp [StepKind.valueTys, StepKind.values] at ht
    rcases ht with rfl | rfl
    · exact hcaller
    · exact hline ((v.commands.get i).name ++ " payload") _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ i, by simp⟩)))))
  | query i =>
    simp [StepKind.valueTys, StepKind.values] at ht
    rcases ht with rfl | rfl
    · exact hcaller
    · exact hline ((v.queries.get i).name ++ " payload") _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ i, by simp⟩))))
  | response k =>
    simp [StepKind.valueTys, StepKind.values] at ht
    subst ht
    obtain ⟨-, ho, hj⟩ := shapes_wire (lf.mem_shapes (List.getElem_mem (lf.shapeAt k).2))
    change (lf.shape k).result ∈ _ at ho
    change ∀ j ∈ (lf.shape k).rejection, _ at hj
    change (responseTy (lf.shape k).result (lf.shape k).rejection).keysKeyable T = true
    generalize lf.shape k = sh at ho hj ⊢
    cases hr : sh.rejection with
    | none => exact hK _ ho
    | some j => simp [responseTy, Ty.result, Alt.tys, hK _ ho, hK _ (hj j hr)]
  | event i =>
    simp [StepKind.valueTys, StepKind.values] at ht
    subst ht
    exact hK _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.get_mem _ i)))))
  | clock => simp [StepKind.valueTys, StepKind.values] at ht
  | timer j =>
    simp [StepKind.valueTys, StepKind.values] at ht
    subst ht
    exact hK _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ j)))

section
variable (v : ServiceV T) {bnd : BoundsV T Nat v.data}

/-- What encoding an input kind needs of its types: each is within the spec's table and the layout holds it under
the table it is built in, and each value type's tables have keyable keys. -/
def KindAvail (lf : LayoutFacts v) (k : StepKind v) : Prop :=
  (∀ t ∈ k.tys lf, t.within T.has = true ∧ Avail (Layout.ofService lf bnd) lf.table t) ∧
    ∀ t ∈ k.valueTys lf, t.keysKeyable T = true

/-- The spec-level reading of `KindAvail`: each type is available under the spec's table. -/
theorem KindAvail.spec {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data}
    {k : StepKind v} (ha : KindAvail (bnd := bnd) v lf k) :
    ∀ t ∈ k.tys lf, Avail (Layout.ofService lf bnd) T t :=
  fun t ht => lf.avail_pull (ha.1 t ht).2 (ha.1 t ht).1

theorem KindAvail.valueTys {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data}
    {k : StepKind v} (ha : KindAvail (bnd := bnd) v lf k) :
    ∀ t ∈ k.valueTys lf, Avail (Layout.ofService lf bnd) T t :=
  fun _ ht => ha.spec _ (StepKind.mem_tys_of_valueTys ht)

theorem key_avail {lf : LayoutFacts v} {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    m.key.within T.has = true ∧ Avail (Layout.ofService lf bnd) lf.table m.key := by
  have hkw := (lf.tys.machines _ hm).1
  refine ⟨hkw, fun hs => ?_⟩
  have hs' : (Ty.tuple [m.key]).sorted lf.table = true := by
    simp only [Ty.sorted_tuple, Ty.sorteds_cons, Ty.sorteds_nil, Bool.and_true]; exact hs
  exact (got_tuple ⟨avail_layout lf bnd (List.mem_append_left _ (List.mem_append_left _ (keyTuple_mem_stepTys hm))) hs',
    hs'⟩ _ (List.mem_singleton_self _)).1

variable (hK : ∀ t ∈ v.wireTys, t.keysKeyable T = true)
include hK

theorem kindAvail {lf : LayoutFacts v} (k : StepKind v) : KindAvail (bnd := bnd) v lf k := by
  refine ⟨?_, valueTys_keysKeyable hK k⟩
  have lay := fun {t : Ty} (hu : t ∈ stepTys v ++ reachTys lf.uses v bnd ++ useTys lf (Layout.kindsOf lf))
      (hw : t.within T.has = true) =>
    (⟨hw, avail_layout lf bnd hu⟩ :
      t.within T.has = true ∧ Avail (Layout.ofService lf bnd) lf.table t)
  have use := fun {t : Ty} (hu : t ∈ useTys lf (Layout.kindsOf lf)) => lay (List.mem_append_right _ hu)
  have hint : Ty.int.within T.has = true ∧ Avail (Layout.ofService lf bnd) lf.table .int :=
    ⟨rfl, avail_int⟩
  have hcaller := lay (t := v.caller) (List.mem_append_left _ (List.mem_append_left _ (by simp [stepTys])))
    lf.tys.caller
  cases k with
  | command i =>
    have hi := use (t := (v.commands.get i).payload) (by
      simp only [useTys, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, by simp⟩))))))) (lf.command_within (List.get_mem _ i))
    exact List.forall_mem_cons.2 ⟨hcaller, List.forall_mem_cons.2 ⟨hi, nofun⟩⟩
  | query i =>
    have hi := use (t := (v.queries.get i).payload) (by
      simp only [useTys, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, by simp⟩)))))) (lf.query_within (List.get_mem _ i))
    exact List.forall_mem_cons.2 ⟨hcaller, List.forall_mem_cons.2 ⟨hi, nofun⟩⟩
  | response j =>
    have hi := use (t := responseTy (lf.shape j).result (lf.shape j).rejection) (by
      simp only [useTys, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨(lf.shape j), List.getElem_mem _, rfl⟩)) (lf.shapesWithin _ (List.getElem_mem _)).2
    intro t ht
    simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl
    · exact hint
    · exact hi
  | event i =>
    have hi := use (t := (v.subscriptions.get i).event) (by
      simp only [useTys, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))) (lf.tys.subscriptions _ (List.get_mem _ i))
    exact List.forall_mem_cons.2 ⟨hi, nofun⟩
  | clock =>
    intro t ht
    simp only [StepKind.tys, StepKind.values, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht; exact hint
  | timer j => exact List.forall_mem_cons.2 ⟨key_avail v (List.get_mem _ j), nofun⟩

end

structure ReportedGap (W : NodeRef → Prop) where
  lacks : Unencodable
  ref : Option (RefIn W)

def EncodeGap.reported : (r : EncodeGap) → r.Placed W → ReportedGap W
  | .unencodable l none, _ => ⟨l, none⟩
  | .unencodable l (some ref), h => ⟨l, some ⟨ref, h ref rfl⟩⟩
  | .layout _, h => h.elim

theorem lacksType_named {L : Layout T} {t : Ty} (ha : Avail L T t) (hk : t.keysKeyable T = true)
    (hn : ¬ TyCoded L T t) :
    (lacksType T t).Placed W := by
  unfold lacksType
  split
  · exact nofun
  · rename_i he
    simp only [Bool.not_eq_true', Bool.not_eq_false] at he
    exact absurd ⟨ha (sorted_of_embeddable t he), he, hk⟩ hn

section
variable {c : CheckedSpec T W} {v : ServiceV T} (hv : v ∈ c.spec.services) (lf : LayoutFacts v)
    {bnd : BoundsV T Nat v.data}
include hv

/-- Each type of `kindTys` is available at the service's own layout and its tables' keys are keyable: each is the type
of an input kind's value, or the caller's or the event's. -/
theorem kindTys_avail {t : Ty} (ht : t ∈ kindTys v lf) :
    Avail (Layout.ofService lf bnd) T t ∧ t.keysKeyable T = true := by
  have hK := (c.checked v hv).wireKeysKeyable
  have hg := serviceGot_ofService (bnd := bnd) hv lf
  have one : ∀ k : StepKind v, t ∈ k.valueTys lf →
      Avail (Layout.ofService lf bnd) T t ∧ t.keysKeyable T = true := fun k h =>
    ⟨(kindAvail (bnd := bnd) v hK k).valueTys t h, (kindAvail (bnd := bnd) v hK k).2 t h⟩
  simp only [kindTys, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ht
  rcases ht with (((((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl
  · exact ⟨avail_of_got hg.caller, hK _ (ServiceIn.wire_of_line (what := "caller") (by simp [ServiceIn.lineTypes]))⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.command i) (by simp [StepKind.valueTys, StepKind.values])
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.query i) (by simp [StepKind.valueTys, StepKind.values])
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.response (k.cast lf.length_shapes)) (by simp [StepKind.valueTys, StepKind.values])
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.event i) (by simp [StepKind.valueTys, StepKind.values])
  · have hk := key_avail (bnd := bnd) (lf := lf) v hx
    exact ⟨lf.avail_pull hk.2 hk.1, hK _ (List.mem_append_right _ (List.mem_map_of_mem hx))⟩
  · obtain ⟨-, -, -, ⟨-, hep⟩, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
    exact ⟨avail_of_got hg.event, hep⟩

/-- The errors of the service's input types and initial state at its own layout are gaps check reports. -/
theorem inputs_ofService :
    ∀ t, AllReported W ((Report.check (t := t) (InputsCoded.check (Layout.ofService lf bnd) lf)).both fun _ =>
      .one (BuildE.orGap (initGap (Layout.ofService lf bnd) v) (initState (Layout.ofService lf bnd) lf))) := fun _ => by
  refine allReported_both (allReported_check fun r hr => ?_) fun _ => allReported_one (p := fun _ => True) ?_
  · unfold InputsCoded.check at hr
    split at hr
    · cases hr
    · simp only [errorsOf, List.mem_map, List.mem_filter] at hr
      obtain ⟨t, ⟨ht, hn⟩, rfl⟩ := hr
      obtain ⟨ha, hk⟩ := kindTys_avail hv lf ht
      exact reportable_one (lacksType_named ha hk (by simpa using hn))
  · unfold initGap
    split
    · rename_i he; exact soundG_orGap (initState_ofService c lf hv he)
    · exact soundG_orGap_of fun _ => nofun

end

end Tazuna.Smt
