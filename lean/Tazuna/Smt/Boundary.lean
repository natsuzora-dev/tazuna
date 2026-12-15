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

variable {T : List Ir.TypeDecl}

variable {ks : Array Ir.DeclKey}
open Tazuna.Ir

variable {tb : Nat}
section
variable {L : Layout}

theorem sort?_of_has : (t : Ty) → L.Has t → t.sorted = true → (L.sort? t).isSome = true
  | .tuple _, ⟨_, hf⟩, hs | .adt _ _ _, ⟨_, hf⟩, hs => Layout.sort?_of_find _ hs hf
  | .id, hf, hs => Layout.sort?_of_find _ hs hf
  | .list _, ⟨_, _, hf⟩, hs | .bag _, ⟨_, _, hf⟩, hs => Layout.sort?_of_find _ hs hf
  | .table _ _, ⟨_, _, _, hf⟩, hs => Layout.sort?_of_find _ hs hf
  | .int, _, _ | .str, _, _ | .point _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn _ _, _, hs | .param _, _, hs => by simp [Ty.sorted] at hs
  | .dsl k a, hh, hs => by
    cases k <;> try (simp [Ty.sorted] at hs; done)
    case fresh => rfl
    case rule => rfl
    case request =>
      match a, hh with
      | [e], hh => exact Layout.sort?_of_find _ hs hh.2
      | [], _ | _ :: _ :: _, _ => simp [Ty.sorted] at hs

theorem sound_lacks_sorted {α : Type} {t : Ty} {o : Option α} (ha : Avail tb L t)
    (hf : t.sorted = true → L.Has t → o.isSome = true) : Sound tb (fun a => o = some a) (need (lacks t) o) :=
  sound_need (fun ho => by
    cases hg : (lacks t).isLayout with
    | false => rfl
    | true => have hs := lacks_gap hg; have := hf hs (ha hs); simp [ho] at this) (within_lacks ha.within)

theorem sound_sort? {t : Ty} (ha : Avail tb L t) : Sound tb (fun a => L.sort? t = some a) (need (lacks t) (L.sort? t)) :=
  sound_lacks_sorted ha fun hs hh => sort?_of_has t hh hs

theorem within_lacksType {t : Ty} (h : t.within tb = true) : (lacksType t).within tb = true := by
  unfold lacksType; split
  · exact h
  · rfl

theorem within_lacksTypes {ts : List Ty} (h : ∀ t ∈ ts, t.within tb = true) : (lacksTypes ts).within tb = true := by
  unfold lacksTypes; split
  · rename_i t ht; exact within_lacksType (h t (List.mem_of_find?_eq_some ht))
  · rfl

theorem sound_lacksType {α : Type} {t : Ty} {o : Option α} (ha : Avail tb L t)
    (hf : L.Has t → t.embeddable = true → o.isSome = true) :
    Sound tb (fun a => o = some a) (need (lacksType t) o) :=
  sound_need (hw := within_lacksType ha.within) fun ho => by
    unfold lacksType
    split
    · rfl
    · rename_i he
      simp only [Bool.not_eq_true', Bool.not_eq_false] at he
      have := hf (ha (sorted_of_embeddable t he)) he
      simp [ho] at this

theorem sound_lacksTypes_of {α : Type} {ts : List Ty} {o : Option α} (hw : ∀ t ∈ ts, t.within tb = true)
    (hf : (∀ t ∈ ts, t.embeddable = true) → o.isSome = true) :
    Sound tb (fun a => o = some a) (need (lacksTypes ts) o) :=
  sound_need (hw := within_lacksTypes hw) fun ho => by
    unfold lacksTypes
    split
    · rename_i t ht
      have hb := List.find?_some ht
      unfold lacksType
      split
      · rfl
      · rename_i he; simp_all
    · rename_i hn
      have := hf fun t ht => by simpa using List.find?_eq_none.1 hn t ht
      simp [ho] at this

theorem sound_lacksTypes {α : Type} {ts : List Ty} {o : Option α} (ha : ∀ t ∈ ts, Avail tb L t)
    (hf : (∀ t ∈ ts, L.Has t ∧ t.embeddable = true) → o.isSome = true) :
    Sound tb (fun a => o = some a) (need (lacksTypes ts) o) :=
  sound_lacksTypes_of (fun t ht => (ha t ht).within) fun h => hf fun t ht => ⟨ha t ht (sorted_of_embeddable t (h t ht)), h t ht⟩

end

section
variable {L : Layout} (hL : SortedLayout L)
include hL

theorem collT_isSome {c : Ty} {item : List Ty} {xs : List (SlotItems (item.map L.sort))} {d n : Nat}
    {hs : L.sort c = .dt (L.dtOf c)} (hc : L.find? c = some (d, n)) (ht : (L.find? (.tuple (Ty.bool :: item))).isSome = true)
    (hi : ∀ u ∈ item, L.Has u ∧ u.sorted = true) (hlen : xs.length ≤ n) : (collT L c item xs hs).isSome = true := by
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  obtain ⟨ds, hds⟩ := Option.isSome_iff_exists.1 (defaultsS_isSome hL hi)
  have hy : (defaultItems L item).toOption = some ds := by simp [defaultItems, need_ok.2 hds, Except.toOption]
  simp [collT, Layout.coll?_of hc hdt, hy, hlen]

theorem tablesOf_isSome {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (∀ m ∈ ms, L.Has m.table ∧ m.table.sorted = true) → (initState.tablesOf L v ms).isSome = true
  | [], _ => rfl
  | m :: ms, h => by
    obtain ⟨⟨hk, hw, ht, hf⟩, hs⟩ := h m (by simp)
    obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf
    have hst : m.key.sorted = true ∧ m.state.sorted = true := by
      simpa [MachineV.table, Ty.sorted] using hs
    obtain ⟨t, htt⟩ := Option.isSome_iff_exists.1 (collT_isSome hL (xs := []) (hs := rfl) hd ht
      (by simp [hk, hw, hst]) (by simp))
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (tablesOf_isSome ms fun m' hm' => h m' (by simp [hm']))
    simp only [initState.tablesOf, MachineV.table] at htt ⊢
    simp only [htt, hu, Option.bind_some]; rfl

end

theorem initState_ofService (c : CheckedSpec T) {v : ServiceV T} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
    (he : (embedV (T := T) (Layout.ofService ks v bnd) v.data (Ty.up _ v.data_isStructureFree v.initial)).isSome = true) :
    (initState (Layout.ofService ks v bnd) v).isSome = true := by
  have hk := c.checked v hv
  have hs := stepTys_has (ks := ks) (bnd := bnd) c.program.defs hk
  have hL := sorted_ofService (ks := ks) (bnd := bnd) v
  obtain ⟨⟨her, -⟩, hms, hep, -, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (embedT_isSome.trans he)
  have hp : (Layout.ofService ks v bnd).Has (pendingTable (shapes v)) := hs _ (by simp [stepTys])
  obtain ⟨-, hw1, ht1, hf1⟩ := hp
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hf1
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (collT_isSome hL (xs := []) (hs := rfl) hd ht1
    (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact ⟨trivial, rfl⟩
      · exact ⟨hw1, sorted_of_embeddable _ hep⟩) (by simp))
  obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.1 (tablesOf_isSome hL v.machines fun m hm =>
    ⟨hs _ (table_mem_stepTys hm),
      sorted_of_embeddable _ (hms m hm).1⟩)

  simp [initState, hr, pendingTable, hq, htb]

theorem mem_placeKinds {L : Layout} {v : ServiceV T} {shs : List (PendingShape T v.event)} {n : Nat} :
    (ks : List (Nat × (Nat → SymInput L v shs n))) → (b : Nat) → ∀ inp ∈ (placeKinds ks b).1, ∃ k ∈ ks, ∃ b', inp = k.2 b'
  | [], _, _, h => by simp [placeKinds] at h
  | (w, f) :: ks, b, inp, h => by
    simp only [placeKinds, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨(w, f), by simp, b, rfl⟩
    · obtain ⟨k, hk, b', rfl⟩ := mem_placeKinds ks (b + w) inp h
      exact ⟨k, by simp [hk], b', rfl⟩

theorem valueTys_keysKeyable {L : Layout} {v : ServiceV T} {n : Nat} (hK : ∀ t ∈ v.wireTys, t.keysKeyable = true)
    (inp : SymInput L v (shapes v) n) (hu : ∀ t a b, inp ≠ .unmatched t a b) : ∀ t ∈ inp.valueTys, t.keysKeyable = true := by
  have hline : ∀ what t, (what, t) ∈ v.lineTypes → t.keysKeyable = true := fun _ _ h => hK _ (ServiceIn.wire_of_line h)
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
    obtain ⟨-, ho, hj⟩ := shapes_wire (List.getElem_mem k.2)
    cases hr : (shapes v)[k].rejection with
    | none => simpa [responseTy, hr] using hK _ ho
    | some j =>
      simp [responseTy, Ty.result, Ty.keysKeyable, Ty.keysKeyabless, Ty.keysKeyableFields, hK _ ho, hK _ (hj j hr)]
  | unmatched t a b => exact absurd rfl (hu t a b)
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

/-- What encoding an input kind needs of its types: the layout holds each, and each value type's tables have keyable
keys. -/
def KindAvail (tb : Nat) {n : Nat} (inp : SymInput (Layout.ofService ks v bnd) v (shapes v) n) : Prop :=
  (∀ t ∈ inp.tys, Avail tb (Layout.ofService ks v bnd) t) ∧ ∀ t ∈ inp.valueTys, t.keysKeyable = true

theorem KindAvail.valueTys {v : ServiceV T} {bnd : BoundsV T Nat v.data} {n : Nat}
    {inp : SymInput (Layout.ofService ks v bnd) v (shapes v) n} (ha : KindAvail (ks := ks) (bnd := bnd) v tb inp) :
    ∀ t ∈ inp.valueTys, Avail tb (Layout.ofService ks v bnd) t :=
  fun _ ht => ha.1 _ (SymInput.mem_tys_of_valueTys ht)

variable (hS : ∀ t ∈ stepTys v, t.within tb = true) (hU : ∀ t ∈ useTys v (Layout.kindsOf ks v), t.within tb = true)
  (hK : ∀ t ∈ v.wireTys, t.keysKeyable = true)
include hS hU hK

theorem kindAvail {n : Nat} (inp : SymInput (Layout.ofService ks v bnd) v (shapes v) n) (hu : ∀ t a b, inp ≠ .unmatched t a b) :
    KindAvail (ks := ks) (bnd := bnd) v tb inp := by
  refine ⟨?_, valueTys_keysKeyable hK inp hu⟩
  have hcaller := avail_stepTy (ks := ks) (bnd := bnd) v hS (t := v.caller) (by simp [stepTys])
  cases inp with
  | command i x y =>
    have hi := avail_use (ks := ks) (bnd := bnd) v hU (t := (v.commands.get i).payload) (by
      simp only [useTys, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, by simp⟩)))))))
    simp only [List.get_eq_getElem] at hi
    simp [SymInput.tys, SymInput.slots, hcaller, hi]
  | query i x y =>
    have hi := avail_use (ks := ks) (bnd := bnd) v hU (t := (v.queries.get i).payload) (by
      simp only [useTys, List.mem_append, List.mem_flatMap, List.mem_cons]
      exact .inl (.inl (.inl (.inl (.inl (.inr ⟨_, List.get_mem _ i, by simp⟩))))))
    simp only [List.get_eq_getElem] at hi
    simp [SymInput.tys, SymInput.slots, hcaller, hi]
  | response j k x y =>
    have hi := avail_use (ks := ks) (bnd := bnd) v hU (t := responseTy (shapes v)[j].result (shapes v)[j].rejection) (by
      simp only [useTys, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨_, List.getElem_mem _, rfl⟩))
    have hi' : Avail tb (Layout.ofService ks v bnd) (responseTy (shapes v)[j.1].result (shapes v)[j.1].rejection) := hi
    intro t ht
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl
    · exact avail_int
    · exact hi'
  | unmatched t x y => exact absurd rfl (hu t x y)
  | event i x =>
    have hi := avail_use (ks := ks) (bnd := bnd) v hU (t := (v.subscriptions.get i).event) (by
      simp only [useTys, List.mem_append, List.mem_map]
      exact .inl (.inl (.inr ⟨_, List.get_mem _ i, rfl⟩)))
    simp only [List.get_eq_getElem] at hi
    simp [SymInput.tys, SymInput.slots, hi]
  | clock x =>
    intro t ht
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht; exact avail_int
  | timer j k =>
    have ht := avail_stepTy (ks := ks) (bnd := bnd) v hS (t := .tuple [(v.machines.get j).key])
      (keyTuple_mem_stepTys (List.get_mem _ j))
    have hk : Avail tb (Layout.ofService ks v bnd) (v.machines.get j).key :=
      ⟨Ty.within_tuple.1 ht.within _ (List.mem_singleton_self _), fun hs => by
        have hs' : (Ty.tuple [(v.machines.get j).key]).sorted = true := by
          simp only [Ty.sorted, Ty.sorteds, Bool.and_true]; exact hs
        exact (got_tuple ⟨ht hs', hs', ht.within⟩ _ (List.mem_singleton_self _)).1⟩
    intro t ht
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_singleton] at ht
    subst ht; exact hk

theorem unrollKinds_avail {n : Nat} {a : Bool} : ∀ k ∈ unrollKinds v (shapes v) n a, ∀ b, KindAvail (ks := ks) (bnd := bnd) v tb (k.2 b) := by
  intro k hk b
  replace hk := mem_unrollKinds hk
  rcases hk with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hk) | ⟨i, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩)
  · exact kindAvail v hS hU hK _ fun _ _ _ h => by cases h
  · exact kindAvail v hS hU hK _ fun _ _ _ h => by cases h
  · split at hk
    · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hk
      obtain ⟨j, -, x, rfl⟩ := hk
      exact kindAvail v hS hU hK _ fun _ _ _ h => by cases h
    · simp at hk
  · exact kindAvail v hS hU hK _ fun _ _ _ h => by cases h
  · exact kindAvail v hS hU hK _ fun _ _ _ h => by cases h
  · exact kindAvail v hS hU hK _ fun _ _ _ h => by cases h

theorem stepInputs_avail {n b : Nat} : ∀ inp ∈ stepInputs v (shapes v) n b, KindAvail (ks := ks) (bnd := bnd) v tb inp := by
  intro inp hinp
  refine kindAvail v hS hU hK inp fun t x y h => ?_
  subst h
  simp [mem_stepInputs] at hinp

end

section
variable {L : Layout} {v : ServiceV T} {shs : List (PendingShape T v.event)} {n : Nat}

theorem inputWf_isSome (inp : SymInput L v shs n)
    (h : ∀ t ∈ inp.valueTys, L.Has t ∧ t.embeddable = true ∧ t.keysKeyable = true) : (inp.wf L).isSome = true := by
  have w := fun t (ht : t ∈ inp.valueTys) x => atomsT_isSome (W := .wf) t (h t ht).1 (h t ht).2.1 (fun _ => (h t ht).2.2) x
  cases inp with
  | command i caller payload =>
    obtain ⟨c1, h1⟩ := Option.isSome_iff_exists.1 (w v.caller (by simp [SymInput.valueTys, SymInput.slots]) caller)
    obtain ⟨c2, h2⟩ := Option.isSome_iff_exists.1 (w (v.commands.get i).payload (by simp [SymInput.valueTys, SymInput.slots]) payload)
    simp only [List.get_eq_getElem] at h2; simp [SymInput.wf, h1, h2]
  | query i caller payload =>
    obtain ⟨c1, h1⟩ := Option.isSome_iff_exists.1 (w v.caller (by simp [SymInput.valueTys, SymInput.slots]) caller)
    obtain ⟨c2, h2⟩ := Option.isSome_iff_exists.1 (w (v.queries.get i).payload (by simp [SymInput.valueTys, SymInput.slots]) payload)
    simp only [List.get_eq_getElem] at h2; simp [SymInput.wf, h1, h2]
  | response k j to value | unmatched t to value | event i value =>
    simp only [SymInput.wf, Option.isSome_map]; exact w _ (by simp [SymInput.valueTys, SymInput.slots]) value
  | clock advance => rfl
  | timer j k => exact w _ (by simp [SymInput.valueTys, SymInput.slots]) k

theorem validT_sound (inp : SymInput L v (shapes v) n) (fresh : Term .int) (ha : ∀ t ∈ inp.valueTys, Avail tb L t) :
    Sound tb (fun _ => True) (inp.validT L fresh) := by
  have nm := fun t (ht : t ∈ inp.valueTys) x => sound_lacksType (o := atomsT L (.names fresh) t x) (ha t ht)
    fun hh he => atomsT_isSome (W := .names fresh) t hh he nofun x
  cases inp with
  | command i caller payload =>
    exact sound_bind (nm v.caller (by simp [SymInput.valueTys, SymInput.slots]) caller) fun _ _ =>
      sound_bind (nm (v.commands.get i).payload (by simp [SymInput.valueTys, SymInput.slots]) payload) fun _ _ => trivial
  | query | clock | timer | unmatched => trivial
  | response k j to value | event i value => exact sound_mono (nm _ (by simp [SymInput.valueTys, SymInput.slots]) value) fun _ _ => trivial

theorem wfIn_sound (inp : SymInput L v shs n) (ha : ∀ t ∈ inp.valueTys, Avail tb L t)
    (hk : ∀ t ∈ inp.valueTys, t.keysKeyable = true) :
    Sound tb (fun c => inp.wf L = some c) (need (lacksTypes inp.valueTys) (inp.wf L)) :=
  sound_lacksTypes ha fun h => inputWf_isSome inp fun t ht => ⟨(h t ht).1, (h t ht).2, hk t ht⟩

end

theorem sound_error {α : Type} {p : α → Prop} {x : Except EncodeGap α} {r : EncodeGap} (h : Sound tb p x) (hx : x = .error r) :
    r.isLayout = false ∧ r.within tb = true := by
  subst hx; exact h

section
variable {c : CheckedSpec T} {v : ServiceV T} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
  (senv : ServiceEnv (Layout.ofService ks v bnd) c.P v (shapes v))
include hv

theorem unrollKind_gap (S : SymState (Layout.ofService ks v bnd) v (shapes v)) (shown : List (Term .bool × Term ((Layout.ofService ks v bnd).sort .id))) (sel : Term .int) (inp : SymInput (Layout.ofService ks v bnd) v (shapes v) senv.nT) (ha : KindAvail (ks := ks) (bnd := bnd) v (T.length + 1) inp)
    {x : SymInput (Layout.ofService ks v bnd) v (shapes v) senv.nT × EncodeGap}
    (h : unrollKind (Layout.ofService ks v bnd) c.P v senv .taken S shown sel inp = .error x) : (x.2.isLayout = false ∧ x.2.within (T.length + 1) = true) := by
  unfold unrollKind at h
  cases h1 : encodeStep (Layout.ofService ks v bnd) c.P v senv S inp with
  | error r => simp only [h1] at h; cases h; exact sound_error (encodeStep_ofService hv senv S inp) h1
  | ok t =>
    cases h2 : inp.validT (Layout.ofService ks v bnd) S.fresh with
    | error r => simp only [h1, h2] at h; cases h; exact sound_error (validT_sound inp S.fresh ha.valueTys) h2
    | ok valid =>
      cases h3 : need (lacksTypes inp.valueTys) (inp.wf (Layout.ofService ks v bnd)) with
      | error r => simp only [h1, h2, h3] at h; cases h; exact sound_error (wfIn_sound inp ha.valueTys ha.2) h3
      | ok wf => simp only [h1, h2, h3] at h; cases h

theorem unrollOne_gap (S : SymState (Layout.ofService ks v bnd) v (shapes v)) (shown : List (Term .bool × Term ((Layout.ofService ks v bnd).sort .id))) (i b : Nat) (f : Option (PickKind v)) :
    ∀ p ∈ (unrollOne (Layout.ofService ks v bnd) c.P v senv .taken S shown i b f).gaps, (p.2.isLayout = false ∧ p.2.within (T.length + 1) = true) := by
  intro p hp
  simp only [unrollOne, List.mem_filterMap, List.mem_map, List.mem_filter] at hp
  obtain ⟨r, ⟨inp, ⟨hinp, -⟩, rfl⟩, hr⟩ := hp
  split at hr
  · rename_i x hx; cases hr
    obtain ⟨k, hk, b', rfl⟩ := mem_placeKinds _ _ inp hinp
    exact unrollKind_gap hv senv S shown _ _ (unrollKinds_avail v (stepTys_within hv) (useTys_within hv) (c.checked v hv).wireKeysKeyable k hk b') hx
  · cases hr

theorem unrollOne_avail (S : SymState (Layout.ofService ks v bnd) v (shapes v)) (shown : List (Term .bool × Term ((Layout.ofService ks v bnd).sort .id))) (i b : Nat) (f : Option (PickKind v)) :
    ∀ t ∈ (unrollOne (Layout.ofService ks v bnd) c.P v senv .taken S shown i b f).tys, Avail (T.length + 1) (Layout.ofService ks v bnd) t := by
  intro t ht
  simp only [unrollOne, List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨inp, hinp, ht⟩
  · exact avail_int
  · obtain ⟨k, hk, b', rfl⟩ := mem_placeKinds _ _ inp hinp
    exact (unrollKinds_avail v (stepTys_within hv) (useTys_within hv) (c.checked v hv).wireKeysKeyable k hk b').1 t ht

theorem unrollSteps_gap : (S : SymState (Layout.ofService ks v bnd) v (shapes v)) → (shown : List (Term .bool × Term ((Layout.ofService ks v bnd).sort .id))) → (i b : Nat) → (fs : List (Option (PickKind v))) →
    (∀ p ∈ (unrollSteps (Layout.ofService ks v bnd) c.P v senv S shown i b fs).gaps, (p.2.isLayout = false ∧ p.2.within (T.length + 1) = true)) ∧
      ∀ t ∈ (unrollSteps (Layout.ofService ks v bnd) c.P v senv S shown i b fs).tys,
        Avail (T.length + 1) (Layout.ofService ks v bnd) t
  | _, _, _, _, [] => ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | S, shown, i, b, f :: fs => by
    have ih := unrollSteps_gap (unrollOne (Layout.ofService ks v bnd) c.P v senv .taken S shown i b f).step.after
      (shown ++ (unrollOne (Layout.ofService ks v bnd) c.P v senv .taken S shown i b f).step.shows) (i + 1)
      (unrollOne (Layout.ofService ks v bnd) c.P v senv .taken S shown i b f).next fs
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
    Sound (T.length + 1) (fun B => ∀ p ∈ B.gaps, (p.2.isLayout = false ∧ p.2.within (T.length + 1) = true))
      (unrollBase (Layout.ofService ks v bnd) c.P v senv fs) := by
  unfold unrollBase
  refine sound_bind (p := fun B0 => B0.gaps = []) ?_ fun B0 hB0 => ?_
  · unfold initBase
    refine sound_bind (sound_need (fun h0 => ?_) ?_) fun S0 _ => ?_
    · unfold initGap; split
      · rename_i he; have := initState_ofService c hv he; simp [h0] at this
      · rfl
    · unfold initGap; split
      · rfl
      · exact Ty.within_mono (Nat.le_succ _) _ (c.within v hv).decl.data
    exact rfl
  unfold extendBase
  have hu := unrollSteps_gap hv senv B0.last (B0.steps.flatMap (·.shows)) B0.steps.length B0.tys.length fs
  refine sound_bind (sound_mapM _ fun t ht => sound_mono (sound_sort? (hu.2 t ht)) fun _ _ => trivial) fun _ _ => ?_
  intro p hp
  rw [hB0, List.nil_append] at hp
  exact hu.1 p hp

end

theorem stateTys_avail (v : ServiceV T) {bnd : BoundsV T Nat v.data} (hS : ∀ t ∈ stepTys v, t.within tb = true) :
    ∀ t ∈ stateTys v (shapes v), Avail tb (Layout.ofService ks v bnd) t := by
  intro t ht
  simp only [stateTys, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨f, -, rfl⟩ | ⟨m, hm, rfl⟩
  · cases f
    · exact avail_stepTy v hS (by simp [stepTys, StateField.ty])
    · exact avail_int
    · exact avail_int
    · exact avail_int
    · exact avail_stepTy v hS (by simp [stepTys, StateField.ty])
  · exact avail_stepTy v hS (table_mem_stepTys hm)

section
variable {c : CheckedSpec T} {v : ServiceV T} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
  (senv : ServiceEnv (Layout.ofService ks v bnd) c.P v (shapes v)) {coded : StateCoded (Layout.ofService ks v bnd) v}
include hv

theorem stepAsk_ofService (inp : SymInput (Layout.ofService ks v bnd) v (shapes v) senv.nT)
    (hinp : inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v)) :
    Sound (T.length + 1) (fun _ => True) (stepAsk (Layout.ofService ks v bnd) c.P v senv coded inp) := by
  have h := serviceGot_ofService (ks := ks) (bnd := bnd) hv
  have chk := c.checked v hv
  have ha := stepInputs_avail (ks := ks) (bnd := bnd) v (stepTys_within hv) (useTys_within hv) chk.wireKeysKeyable inp hinp
  unfold stepAsk stepAskWith
  refine sound_bind (sound_self (encodeStep_ofService hv senv _ inp)) fun t ⟨_, ht⟩ => ?_
  have hfin := serviceCode_sound h
  rw [encodeStepWith_service ht] at hfin
  refine sound_bind (wfIn_sound inp ha.valueTys ha.2) fun iwf _ => ?_
  refine sound_bind (shapesT_sound h.sorted v.machines h.machines _ _) fun _ _ => ?_
  refine sound_bind (encodeInvariants_sound hfin.2 (avail_of_got h.data) _) fun ⟨rules, ci⟩ _ => ?_
  refine sound_bind (encodeInstChecks_sound v.machines h.machines senv.machines _ _ _)
    fun ⟨checks, ck⟩ _ => ?_
  refine sound_bind (sound_mapM _ fun ty hty => sound_mono (sound_sort? (by
    rcases List.mem_append.1 hty with hty | hty
    · exact stateTys_avail v (stepTys_within hv) ty hty
    · exact ha.1 ty hty)) fun _ _ => trivial) fun vars _ => trivial

end


def EncodeGap.reported : (r : EncodeGap) → r.isLayout = false → Unencodable
  | .unencodable l _, _ => l
  | .layout _, h => absurd h (by simp [EncodeGap.isLayout])

def EncodeGap.place? : EncodeGap → Option SpecPlace
  | .unencodable _ pl => pl
  | .layout _ => none

end Tazuna.Smt
