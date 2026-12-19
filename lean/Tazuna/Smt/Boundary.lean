import Tazuna.Smt.StepNoGap
import Tazuna.Smt.Unroll
import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Smt.DecodeRel
import Tazuna.Smt.CodeInjective
import Tazuna.Smt.Fire
import Tazuna.Smt.Decide
import Tazuna.Smt.Unsat

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

variable {tb : Nat}
section
variable {L : Layout}

theorem within_lacksType {t : Ty} (h : t.within tb = true) : (lacksType T t).within tb = true := by
  unfold lacksType; split
  · exact h
  · rfl

end

theorem OTotal.mk_some_bind {α β : Type} {a : α} {f : α → OptionT B β} (h : OTotal (f a)) :
    OTotal (OptionT.mk (Pure.pure (some a) : B (Option α)) >>= f) :=
  h

section
variable {L : Layout} (hL : SortedLayout L T)
include hL

theorem collT_total {c : Ty} {item : List Ty} {xs : List (SlotItems (item.map L.sort))} {d n : Nat}
    {hs : L.sort c = .dt (L.dtOf c)} (hc : L.find? c = some (d, n)) (ht : (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : ∀ u ∈ item, L.Has T u ∧ u.sorted T = true) (hlen : xs.length ≤ n) : OTotal (collT L T c item xs hs) := by
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  unfold collT
  rw [Layout.coll?_of hc hdt]
  refine OTotal.mk_some_bind (OTotal.bind (fun st => ?_) fun _ => ?_)
  · obtain ⟨x, hx⟩ := defaultItems_ok hL hi st
    change (((defaultItems L T item).run st).1.toOption).isSome = true
    rw [hx]; rfl
  · simp only [hlen, ↓reduceIte]; otot

theorem tablesOf_total {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (∀ m ∈ ms, L.Has T m.table ∧ m.table.sorted T = true) → OTotal (initState.tablesOf L ms)
  | [], _ => OTotal.pure _
  | m :: ms, h => by
    obtain ⟨hh, hs⟩ := h m (by simp)
    obtain ⟨hk, hw, ht, hf⟩ := Layout.HasWith_table.1 hh
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    have hst : m.key.sorted T = true ∧ m.state.sorted T = true := by
      simpa [MachineV.table] using hs
    simp only [initState.tablesOf]
    exact OTotal.bind (collT_total hL (xs := []) (hs := rfl) hd ht (by simp [hk, hw, hst]) (by simp)) fun _ =>
      OTotal.bind (tablesOf_total ms fun m' hm' => h m' (by simp [hm'])) fun _ => OTotal.pure _

end

theorem initState_ofService (c : CheckedSpec T) {v : ServiceV T} (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services)
    (he : (embedV (T := T) (Layout.ofService lf bnd) v.data (Ty.up _ v.data_isStructureFree v.initial)).isSome = true) :
    OTotal (initState (Layout.ofService lf bnd) lf) := by
  have hk := c.checked v hv
  have hs := stepTys_has (bnd := bnd) c.program.defs hk lf
  have hL := sorted_ofService (bnd := bnd) lf
  obtain ⟨-, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  obtain ⟨-, hw1, ht1, hf1⟩ := Layout.HasWith_table.1 (hs (pendingTable T) (by simp [stepTys]))
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf1
  unfold initState
  refine OTotal.bind (OTotal.mk_some (embedT_isSome.trans he)) fun _ => OTotal.bind (OTotal.lift _) fun _ =>
    OTotal.bind (collT_total hL (xs := []) (hs := rfl) hd ht1 (fun u hu => ?_) (by simp)) fun _ =>
    OTotal.bind (tablesOf_total (lf.sortedLayout_pull hL) v.machines fun m hm =>
      ⟨lf.has_pull (hs _ (table_mem_stepTys hm)), sorted_of_embeddable _ (hms m hm).1⟩) fun _ => by otot
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨Layout.HasWith_dsl.2 trivial, by simp⟩
  · exact ⟨hw1, sorted_of_embeddable _ (lf.entry_embeddable fun t ht => (hep t ht).1)⟩

theorem valueTys_keysKeyable {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} (hK : ∀ t ∈ v.wireTys, t.keysKeyable T = true)
    (inp : SymInput L v lf n) : ∀ t ∈ inp.valueTys, t.keysKeyable T = true := by
  have hline : ∀ what t, (what, t) ∈ v.lineTypes → t.keysKeyable T = true := fun _ _ h => hK _ (ServiceIn.wire_of_line h)
  have hcaller := hline "caller" v.caller (by simp [ServiceIn.lineTypes])
  intro t ht
  cases inp with
  | command i _ _ =>
    simp [SymInput.valueTys, SymInput.slots] at ht
    rcases ht with rfl | rfl
    · exact hcaller
    · exact hline ((v.commands.get i).name ++ " payload") _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ i, by simp⟩)))))
  | query i _ _ =>
    simp [SymInput.valueTys, SymInput.slots] at ht
    rcases ht with rfl | rfl
    · exact hcaller
    · exact hline ((v.queries.get i).name ++ " payload") _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.get_mem _ i, by simp⟩))))
  | response k _ _ _ =>
    simp [SymInput.valueTys, SymInput.slots] at ht
    subst ht
    obtain ⟨-, ho, hj⟩ := shapes_wire (lf.mem_shapes (List.getElem_mem k.2))
    cases hr : lf.shapes[k].rejection with
    | none => simpa [responseTy, hr] using hK _ ho
    | some j =>
      simp [responseTy, Ty.result, Alt.tys, hK _ ho, hK _ (hj j hr)]
  | event i _ =>
    simp [SymInput.valueTys, SymInput.slots] at ht
    subst ht
    exact hK _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (List.get_mem _ i)))))
  | clock _ => simp [SymInput.valueTys, SymInput.slots] at ht
  | timer j _ =>
    simp [SymInput.valueTys, SymInput.slots] at ht
    subst ht
    exact hK _ (List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ j)))

section
variable (v : ServiceV T) {bnd : BoundsV T Nat v.data}

/-- What encoding an input kind needs of its types: each is within the spec's table and the layout holds it under
the table it is built in, and each value type's tables have keyable keys. -/
def KindAvail {lf : LayoutFacts v} {n : Nat} (inp : SymInput (Layout.ofService lf bnd) v lf n) : Prop :=
  (∀ t ∈ inp.tys, t.within T.size = true ∧ Avail T.layoutSize (Layout.ofService lf bnd) lf.table t) ∧
    ∀ t ∈ inp.valueTys, t.keysKeyable T = true

/-- The spec-level reading of `KindAvail`: each type is available under the spec's table. -/
theorem KindAvail.spec {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} {n : Nat}
    {inp : SymInput (Layout.ofService lf bnd) v lf n} (ha : KindAvail (bnd := bnd) v inp) :
    ∀ t ∈ inp.tys, Avail T.layoutSize (Layout.ofService lf bnd) T t :=
  fun t ht => lf.avail_pull (ha.1 t ht).2 (ha.1 t ht).1

theorem KindAvail.valueTys {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} {n : Nat}
    {inp : SymInput (Layout.ofService lf bnd) v lf n} (ha : KindAvail (bnd := bnd) v inp) :
    ∀ t ∈ inp.valueTys, Avail T.layoutSize (Layout.ofService lf bnd) T t :=
  fun _ ht => ha.spec _ (SymInput.mem_tys_of_valueTys ht)

variable (hK : ∀ t ∈ v.wireTys, t.keysKeyable T = true)
include hK

theorem kindAvail {lf : LayoutFacts v} {n : Nat} (inp : SymInput (Layout.ofService lf bnd) v lf n) :
    KindAvail (bnd := bnd) v inp := by
  refine ⟨?_, valueTys_keysKeyable hK inp⟩
  have lay := fun {t : Ty} (hu : t ∈ stepTys v ++ reachTys v bnd ++ useTys lf (Layout.kindsOf lf))
      (hw : t.within T.size = true) =>
    (⟨hw, avail_layout lf bnd hu (Ty.within_mono (Nat.le_succ _) t hw)⟩ :
      t.within T.size = true ∧ Avail T.layoutSize (Layout.ofService lf bnd) lf.table t)
  have use := fun {t : Ty} (hu : t ∈ useTys lf (Layout.kindsOf lf)) => lay (List.mem_append_right _ hu)
  have hint : Ty.int.within T.size = true ∧ Avail T.layoutSize (Layout.ofService lf bnd) lf.table .int :=
    ⟨rfl, avail_int⟩
  have hcaller := lay (t := v.caller) (List.mem_append_left _ (List.mem_append_left _ (by simp [stepTys])))
    lf.tys.caller
  cases inp with
  | command i x y =>
    have hi := use (t := (v.commands.get i).payload) (by
      simp only [useTys, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, by simp⟩))))))) (lf.command_within (List.get_mem _ i))
    simp only [List.get_eq_getElem] at hi
    simp [SymInput.tys, SymInput.slots, hcaller, hi]
  | query i x y =>
    have hi := use (t := (v.queries.get i).payload) (by
      simp only [useTys, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, by simp⟩)))))) (lf.query_within (List.get_mem _ i))
    simp only [List.get_eq_getElem] at hi
    simp [SymInput.tys, SymInput.slots, hcaller, hi]
  | response j k x y =>
    have hi := use (t := responseTy lf.shapes[j].result lf.shapes[j].rejection) (by
      simp only [useTys, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨lf.shapes[j], List.getElem_mem _, rfl⟩)) (lf.shapesWithin _ (List.getElem_mem _)).2
    intro t ht
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl
    · exact hint
    · exact hi
  | event i x =>
    have hi := use (t := (v.subscriptions.get i).event) (by
      simp only [useTys, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩))) (lf.tys.subscriptions _ (List.get_mem _ i))
    simp only [List.get_eq_getElem] at hi
    simp [SymInput.tys, SymInput.slots, hi]
  | clock x =>
    intro t ht
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht; exact hint
  | timer j k =>
    have hkw := (lf.tys.machines _ (List.get_mem _ j)).1
    have ht := lay (t := .tuple [(v.machines.get j).key])
      (List.mem_append_left _ (List.mem_append_left _ (keyTuple_mem_stepTys (List.get_mem _ j))))
      (Ty.within_tuple.2 fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact hkw)
    have hk : Avail T.layoutSize (Layout.ofService lf bnd) lf.table (v.machines.get j).key :=
      ⟨Ty.within_tuple.1 ht.2.within _ (List.mem_singleton_self _), fun hs => by
        have hs' : (Ty.tuple [(v.machines.get j).key]).sorted lf.table = true := by
          simp only [Ty.sorted_tuple, Ty.sorteds_cons, Ty.sorteds_nil, Bool.and_true]; exact hs
        exact (got_tuple ⟨ht.2 hs', hs', ht.2.within⟩ _ (List.mem_singleton_self _)).1⟩
    intro t ht
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht; exact ⟨hkw, hk⟩

end


section
variable {c : CheckedSpec T} {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
  {lf : LayoutFacts v} (senv : ServiceEnv (Layout.ofService lf bnd) c.P v lf)
include hv

end

section
variable {c : CheckedSpec T} {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
  (senv : ServiceEnv (Layout.ofService lf bnd) c.P v lf) {coded : StateCoded (Layout.ofService lf bnd) lf}
include hv

end


def EncodeGap.reported : (r : EncodeGap) → r.isLayout = false → Unencodable
  | .unencodable l _, _ => l
  | .layout _, h => absurd h (by simp [EncodeGap.isLayout])

def EncodeGap.place? : EncodeGap → Option SpecPlace
  | .unencodable _ lf => lf
  | .layout _ => none

theorem lacksType_reported {L : Layout} {t : Ty} (ha : Avail tb L T t) (hk : t.keysKeyable T = true) (hn : ¬ TyCoded L T t) :
    (lacksType T t).isLayout = false ∧ (lacksType T t).within tb = true := by
  refine ⟨?_, within_lacksType ha.within⟩
  unfold lacksType
  split
  · rfl
  · rename_i he
    simp only [Bool.not_eq_true', Bool.not_eq_false] at he
    exact absurd ⟨ha (sorted_of_embeddable t he), he, hk⟩ hn

section
variable {c : CheckedSpec T} {v : ServiceV T} (hv : v ∈ c.spec.services) (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data}
include hv

/-- Each type of `kindTys` is available at the service's own layout and its tables' keys are keyable: each is the type
of an input kind's value, or the caller's or the event's. -/
theorem kindTys_avail {t : Ty} (ht : t ∈ kindTys v lf) :
    Avail T.layoutSize (Layout.ofService lf bnd) T t ∧ t.keysKeyable T = true := by
  have hK := (c.checked v hv).wireKeysKeyable
  have hg := serviceGot_ofService (bnd := bnd) hv lf
  have one : ∀ (inp : SymInput (Layout.ofService lf bnd) v lf 1), t ∈ inp.valueTys →
      Avail T.layoutSize (Layout.ofService lf bnd) T t ∧ t.keysKeyable T = true := fun inp h =>
    ⟨(kindAvail (bnd := bnd) v hK inp).valueTys t h, (kindAvail (bnd := bnd) v hK inp).2 t h⟩
  simp only [kindTys, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ht
  rcases ht with (((((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl
  · exact ⟨avail_of_got hg.caller, hK _ (ServiceIn.wire_of_line (what := "caller") (by simp [ServiceIn.lineTypes]))⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.command i 0 1) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.query i 0 1) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.response k 0 0 1) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.event i 0) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.timer j 0) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨-, -, -, ⟨-, hep⟩, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
    exact ⟨avail_of_got hg.event, hep⟩

/-- The errors of the service's input types and initial state at its own layout are gaps check reports. -/
theorem inputs_ofService :
    AllReported T.layoutSize (bothAll (pure (InputsCoded.check (Layout.ofService lf bnd) lf))
      (singleB (needO (initGap (Layout.ofService lf bnd) v) (initState (Layout.ofService lf bnd) lf)))) := by
  refine allReported_bothAll (allReported_pure fun r hr => ?_) (allReported_singleB (p := fun _ => True) ?_)
  · unfold InputsCoded.check at hr
    split at hr
    · cases hr
    · simp only [errorsOf, List.mem_map, List.mem_filter] at hr
      obtain ⟨t, ⟨ht, hn⟩, rfl⟩ := hr
      obtain ⟨ha, hk⟩ := kindTys_avail hv lf ht
      exact reportable_one (lacksType_reported ha hk (by simpa using hn))
  · unfold initGap
    split
    · rename_i he; exact soundM_needO (initState_ofService c lf hv he)
    · exact soundM_needO_of ⟨rfl, Ty.within_mono (Nat.le_succ _) _ (c.within v hv).decl.data⟩ fun _ _ _ => trivial

end

end Tazuna.Smt
