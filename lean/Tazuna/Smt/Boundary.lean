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

theorem sort?_of_has : (t : Ty) → L.Has T t → t.sorted T = true → (L.sort? t).isSome = true
  | .tuple _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_tuple.1 h).2
  | .adt _ _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_adt.1 h).2
  | .id, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_id.1 h)
  | .list _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_list.1 h).2.2
  | .bag _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_bag.1 h).2.2
  | .table _ _, h, hs => Layout.sort?_of_find _ hs (Layout.HasWith_table.1 h).2.2.2
  | .int, _, _ | .str, _, _ | .point _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn _ _, _, hs | .param _, _, hs => by simp at hs
  | .dsl k a, hh, hs => by
    replace hh := Layout.HasWith_dsl.1 hh
    by_cases hk : ∃ e, k = .request ∧ a = [e]
    · obtain ⟨e, rfl, rfl⟩ := hk
      exact Layout.sort?_of_find _ hs hh.2
    · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩] at hs
      cases k <;> first | rfl | simp at hs

theorem sound_lacks_sorted {α : Type} {t : Ty} {o : Option α} (ha : Avail tb L T t)
    (hf : t.sorted T = true → L.Has T t → o.isSome = true) : Sound tb (fun a => o = some a) (need (lacks T t) o) :=
  sound_need (fun ho => by
    cases hg : (lacks T t).isLayout with
    | false => rfl
    | true => have hs := lacks_gap hg; have := hf hs (ha hs); simp [ho] at this) (within_lacks ha.within)

theorem sound_sort? {t : Ty} (ha : Avail tb L T t) : Sound tb (fun a => L.sort? t = some a) (need (lacks T t) (L.sort? t)) :=
  sound_lacks_sorted ha fun hs hh => sort?_of_has t hh hs

theorem within_lacksType {t : Ty} (h : t.within tb = true) : (lacksType T t).within tb = true := by
  unfold lacksType; split
  · exact h
  · rfl

end

section
variable {L : Layout} (hL : SortedLayout L T)
include hL

theorem collT_isSome {c : Ty} {item : List Ty} {xs : List (SlotItems (item.map L.sort))} {d n : Nat}
    {hs : L.sort c = .dt (L.dtOf c)} (hc : L.find? c = some (d, n)) (ht : (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : ∀ u ∈ item, L.Has T u ∧ u.sorted T = true) (hlen : xs.length ≤ n) : (collT L T c item xs hs).isSome = true := by
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL hi)
  have hy : (defaultItems L T item).toOption = some ds := by simp [defaultItems, need_ok.2 hds, Except.toOption]
  simp [collT, Layout.coll?_of hc hdt, hy, hlen]

theorem tablesOf_isSome {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (∀ m ∈ ms, L.Has T m.table ∧ m.table.sorted T = true) → (initState.tablesOf L ms).isSome = true
  | [], _ => rfl
  | m :: ms, h => by
    obtain ⟨hh, hs⟩ := h m (by simp)
    obtain ⟨hk, hw, ht, hf⟩ := Layout.HasWith_table.1 hh
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    have hst : m.key.sorted T = true ∧ m.state.sorted T = true := by
      simpa [MachineV.table] using hs
    obtain ⟨t, htt⟩ := Option.isSome_iff_exists.1 (collT_isSome hL (xs := []) (hs := rfl) hd ht
      (by simp [hk, hw, hst]) (by simp))
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (tablesOf_isSome ms fun m' hm' => h m' (by simp [hm']))
    simp only [initState.tablesOf, MachineV.table] at htt ⊢
    simp only [htt, hu, Option.bind_some]; rfl

end

theorem initState_ofService (c : CheckedSpec T) {v : ServiceV T} (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services)
    (he : (embedV (T := T) (Layout.ofService lf bnd) v.data (Ty.up _ v.data_isStructureFree v.initial)).isSome = true) :
    (initState (Layout.ofService lf bnd) lf).isSome = true := by
  have hk := c.checked v hv
  have hs := stepTys_has (bnd := bnd) c.program.defs hk lf
  have hL := sorted_ofService (bnd := bnd) lf
  obtain ⟨-, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (embedT_isSome.trans he)
  obtain ⟨-, hw1, ht1, hf1⟩ := Layout.HasWith_table.1 (hs (pendingTable T) (by simp [stepTys]))
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (collT_isSome hL (xs := []) (hs := rfl) hd ht1
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨Layout.HasWith_dsl.2 trivial, by simp⟩
      · exact ⟨hw1, sorted_of_embeddable _ (lf.entry_embeddable fun t ht => (hep t ht).1)⟩) (by simp))
  obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.1 (tablesOf_isSome (lf.sortedLayout_pull hL) v.machines fun m hm =>
    ⟨lf.has_pull (hs _ (table_mem_stepTys hm)), sorted_of_embeddable _ (hms m hm).1⟩)
  simp only [initState, pendingTable] at hq ⊢
  simp [hr, hq, htb]

theorem mem_placeKinds {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} :
    (ks : List (Nat × (Nat → SymInput L v lf n))) → (b : Nat) → ∀ inp ∈ (placeKinds ks b).1, ∃ k ∈ ks, ∃ b', inp = k.2 b'
  | [], _, _, h => by simp [placeKinds] at h
  | (w, f) :: ks, b, inp, h => by
    simp only [placeKinds, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(w, f), by simp, b, rfl⟩
    · obtain ⟨k, hk, b', rfl⟩ := mem_placeKinds ks (b + w) inp h
      exact ⟨k, by simp [hk], b', rfl⟩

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

theorem unrollKinds_avail {lf : LayoutFacts v} {n : Nat} {a : Bool} : ∀ k ∈ unrollKinds v lf n a, ∀ b, KindAvail (bnd := bnd) v (k.2 b) := by
  intro k hk b
  replace hk := mem_unrollKinds hk
  rcases hk with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hk) | ⟨i, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩)
  · exact kindAvail v hK _
  · exact kindAvail v hK _
  · split at hk
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hk
      obtain ⟨j, -, x, rfl⟩ := hk
      exact kindAvail v hK _
    · simp at hk
  · exact kindAvail v hK _
  · exact kindAvail v hK _
  · exact kindAvail v hK _

theorem stepInputs_avail {lf : LayoutFacts v} {n b : Nat} : ∀ inp ∈ stepInputs v lf n b, KindAvail (bnd := bnd) v inp :=
  fun inp _ => kindAvail v hK inp

end


theorem sound_error {α : Type} {p : α → Prop} {x : Except EncodeGap α} {r : EncodeGap} (h : Sound tb p x) (hx : x = .error r) :
    r.isLayout = false ∧ r.within tb = true := by
  subst hx; exact h

section
variable {c : CheckedSpec T} {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
  {lf : LayoutFacts v} (senv : ServiceEnv (Layout.ofService lf bnd) c.P v lf)
include hv

theorem unrollKind_gap (S : SymState (Layout.ofService lf bnd) v) (shown : List (Term .bool × Term ((Layout.ofService lf bnd).sort .id))) (sel : Term .int) (inp : SymInput (Layout.ofService lf bnd) v lf senv.nT)
    {x : SymInput (Layout.ofService lf bnd) v lf senv.nT × EncodeGap}
    (h : unrollKind (Layout.ofService lf bnd) c.P v senv .taken S shown sel inp = .error x) : (x.2.isLayout = false ∧ x.2.within T.layoutSize = true) := by
  unfold unrollKind at h
  cases h1 : encodeStep (Layout.ofService lf bnd) c.P v senv S inp with
  | error r => simp only [h1] at h; cases h; exact sound_error (encodeStep_ofService hv senv S inp) h1
  | ok t => simp only [h1] at h; cases h

theorem unrollOne_gap (S : SymState (Layout.ofService lf bnd) v) (shown : List (Term .bool × Term ((Layout.ofService lf bnd).sort .id))) (i b : Nat) (f : Option (PickKind v)) :
    ∀ p ∈ (unrollOne (Layout.ofService lf bnd) c.P v senv .taken S shown i b f).gaps, (p.2.isLayout = false ∧ p.2.within T.layoutSize = true) := by
  intro p hp
  simp only [unrollOne, List.mem_filterMap, List.mem_map, List.mem_filter] at hp
  obtain ⟨r, ⟨inp, ⟨hinp, -⟩, rfl⟩, hr⟩ := hp
  split at hr
  · rename_i x hx; cases hr
    obtain ⟨k, hk, b', rfl⟩ := mem_placeKinds _ _ inp hinp
    exact unrollKind_gap hv senv S shown _ _ hx
  · cases hr

theorem unrollOne_avail (S : SymState (Layout.ofService lf bnd) v) (shown : List (Term .bool × Term ((Layout.ofService lf bnd).sort .id))) (i b : Nat) (f : Option (PickKind v)) :
    ∀ t ∈ (unrollOne (Layout.ofService lf bnd) c.P v senv .taken S shown i b f).tys, Avail T.layoutSize (Layout.ofService lf bnd) T t := by
  intro t ht
  simp only [unrollOne, List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨inp, hinp, ht⟩
  · exact avail_int
  · obtain ⟨k, hk, b', rfl⟩ := mem_placeKinds _ _ inp hinp
    exact (unrollKinds_avail v (c.checked v hv).wireKeysKeyable k hk b').spec t ht

theorem unrollSteps_gap : (S : SymState (Layout.ofService lf bnd) v) → (shown : List (Term .bool × Term ((Layout.ofService lf bnd).sort .id))) → (i b : Nat) → (fs : List (Option (PickKind v))) →
    (∀ p ∈ (unrollSteps (Layout.ofService lf bnd) c.P v senv S shown i b fs).gaps, (p.2.isLayout = false ∧ p.2.within T.layoutSize = true)) ∧
      ∀ t ∈ (unrollSteps (Layout.ofService lf bnd) c.P v senv S shown i b fs).tys,
        Avail T.layoutSize (Layout.ofService lf bnd) T t
  | _, _, _, _, [] => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | S, shown, i, b, f :: fs => by
    have ih := unrollSteps_gap (unrollOne (Layout.ofService lf bnd) c.P v senv .taken S shown i b f).step.after
      (shown ++ (unrollOne (Layout.ofService lf bnd) c.P v senv .taken S shown i b f).step.shows) (i + 1)
      (unrollOne (Layout.ofService lf bnd) c.P v senv .taken S shown i b f).next fs
    refine ⟨fun p hp => ?_, fun t ht => ?_⟩
    · simp only [unrollSteps, List.mem_append] at hp
      rcases hp with hp | hp
      · exact unrollOne_gap hv senv S shown i b f p hp
      · exact ih.1 p hp
    · simp only [unrollSteps, List.mem_append] at ht
      rcases ht with ht | ht
      · exact unrollOne_avail hv senv S shown i b f t ht
      · exact ih.2 t ht

theorem unrollBase_ofService (fs : List (Option (PickKind v))) :
    Sound T.layoutSize (fun B => ∀ p ∈ B.gaps, (p.2.isLayout = false ∧ p.2.within T.layoutSize = true))
      (unrollBase (Layout.ofService lf bnd) c.P v senv fs) := by
  unfold unrollBase extendBase
  have hu := unrollSteps_gap hv senv (initBase _ c.P v senv).last ((initBase _ c.P v senv).steps.flatMap (·.shows))
    (initBase _ c.P v senv).steps.length (initBase _ c.P v senv).tys.length fs
  refine sound_bind (sound_mapM _ fun t ht => sound_mono (sound_sort? (hu.2 t ht)) fun _ _ => trivial) fun _ _ => ?_
  intro p hp
  rw [(initBase_ok _ c.P v senv).2.2.2.2.2.2, List.nil_append] at hp
  exact hu.1 p hp
end

theorem stateTys_avail (v : ServiceV T) {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hS : ∀ t ∈ stepTys v, t.within tb = true) :
    ∀ t ∈ stateTys v, Avail tb (Layout.ofService lf bnd) lf.table t := by
  have step := fun {t : Ty} (ht : t ∈ stepTys v) =>
    avail_layout lf bnd (List.mem_append_left _ (List.mem_append_left _ ht)) (hS t ht)
  intro t ht
  simp only [stateTys, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨f, -, rfl⟩ | ⟨m, hm, rfl⟩
  · cases f
    · exact step (by simp [stepTys, StateField.ty])
    · exact avail_int
    · exact avail_int
    · exact avail_int
    · exact step (by simp [stepTys, StateField.ty])
  · exact step (table_mem_stepTys hm)

section
variable {c : CheckedSpec T} {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
  (senv : ServiceEnv (Layout.ofService lf bnd) c.P v lf) {coded : StateCoded (Layout.ofService lf bnd) lf}
include hv

theorem stepAsk_ofService (inp : SymInput (Layout.ofService lf bnd) v lf senv.nT)
    (hinp : inp ∈ stepInputs v lf senv.nT (stateWidth v)) :
    Sound T.layoutSize (fun _ => True) (stepAsk (Layout.ofService lf bnd) c.P v senv coded inp) := by
  have h := serviceGot_ofService (bnd := bnd) hv lf
  have chk := c.checked v hv
  have ha := stepInputs_avail (bnd := bnd) v chk.wireKeysKeyable inp hinp
  unfold stepAsk stepAskWith
  refine sound_bind (sound_self (encodeStep_ofService hv senv _ inp)) fun t _ => ?_
  refine sound_bind (shapesT_sound (lf.sortedLayout_pull h.sorted) v.machines h.machines senv.machines _ _) fun _ _ => ?_
  refine sound_bind (encodeInstChecks_sound v.machines h.machines senv.machines _ _ _)
    fun ⟨checks, ck⟩ _ => ?_
  refine sound_bind (sound_mapM _ fun ty hty => sound_mono (sound_sort? (by
    rcases List.mem_append.1 hty with hty | hty
    · exact stateTys_avail v (stepTys_within hv) ty hty
    · exact (ha.1 ty hty).2)) fun _ _ => trivial) fun vars _ => trivial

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
    exact one (.command i (.var 0) (.var 1)) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.query i (.var 0) (.var 1)) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.response k 0 (.var 0) (.var 1)) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.event i (.var 0)) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hx
    exact one (.timer j (.var 0)) (by simp [SymInput.valueTys, SymInput.slots])
  · obtain ⟨-, -, -, ⟨-, hep⟩, -⟩ := stateTysOk_iff.1 (c.checked v hv).stateTysOk
    exact ⟨avail_of_got hg.event, hep⟩

/-- The errors of the service's input types and initial state at its own layout are gaps check reports. -/
theorem inputs_ofService :
    ∀ r ∈ errorsOf (both (InputsCoded.check (Layout.ofService lf bnd) lf)
      (Defined.of (need (initGap (Layout.ofService lf bnd) v) (initState (Layout.ofService lf bnd) lf)))),
      r.isLayout = false ∧ r.within T.layoutSize = true := by
  intro r hr
  rw [errorsOf_both, List.mem_append] at hr
  rcases hr with hr | hr
  · unfold InputsCoded.check at hr
    split at hr
    · cases hr
    · simp only [errorsOf, List.mem_map, List.mem_filter] at hr
      obtain ⟨t, ⟨ht, hn⟩, rfl⟩ := hr
      obtain ⟨ha, hk⟩ := kindTys_avail hv lf ht
      exact lacksType_reported ha hk (by simpa using hn)
  · refine errorsOf_defined (sound_need (fun h0 => ?_) ?_) r hr
    · unfold initGap; split
      · rename_i he; have := initState_ofService c lf hv he; simp [h0] at this
      · rfl
    · unfold initGap; split
      · rfl
      · exact Ty.within_mono (Nat.le_succ _) _ (c.within v hv).decl.data

end

end Tazuna.Smt
