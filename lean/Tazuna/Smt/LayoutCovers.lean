import Tazuna.Smt.NoGap

/-! The service's layout covers its program (`Covers`), so the expression encoder, run in it, has no layout gap
(NoGap): every type a site's captured values, body nodes and sends have, and every handle it names, is in
`Layout.ofService`. -/

namespace Tazuna.Smt

open Tazuna.Ir

namespace Layout

/-- Every datatype of the layout has a sort, and its kinds of effect are `K`'s. -/
def AllSorted (K L : Layout) : Prop := (∀ p ∈ L.types, p.1.sorted = true) ∧ L.effects = K.effects ∧ L.owns = K.owns

theorem allSorted_push {K L : Layout} (h : AllSorted K L) {t : Ty} (ht : t.sorted = true) (n : Nat) :
    AllSorted K (L.push t n) := by
  unfold push; split
  · exact h
  · refine ⟨fun p hp => ?_, h.2⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.1 p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

theorem sorteds_mem : {ts : List Ty} → Ty.sorteds ts = true → ∀ t ∈ ts, t.sorted = true
  | _ :: _, h, _, .head _ => by simp only [Ty.sorteds, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, t, .tail _ ht => by simp only [Ty.sorteds, Bool.and_eq_true] at h; exact sorteds_mem h.2 t ht

section
variable {slots : Ty → Nat} {dsl : Layout → Dsl → List Ty → Layout} {K : Layout}

mutual
theorem allSorted_addTyWith (hd : ∀ L k a, AllSorted K L → (Ty.dsl k a).sortable = true → AllSorted K (dsl L k a)) :
    (L : Layout) → AllSorted K L → (t : Ty) → t.sortable = true → AllSorted K (addTyWith slots dsl L t)
  | L, h, .tuple ts, ht => by
    have hs : Ty.sorteds ts = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact allSorted_push (allSorted_addTysWith hd L h ts fun t ht' => sortable_of_sorted t (sorteds_mem hs t ht'))
      (by simpa [Ty.sorted] using hs) _
  | L, h, .adt i a vs, ht => by
    have hs : Ty.sortedss vs = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact allSorted_push (allSorted_addTyssWith hd L h vs hs) (by simpa [Ty.sorted] using hs) _
  | L, h, .id, _ => allSorted_push h rfl _
  | L, h, .list t, ht => by
    have hs : t.sorted = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact allSorted_push (allSorted_push (allSorted_addTyWith hd L h t (sortable_of_sorted t hs))
      (by simp [Ty.sorted, Ty.sorteds, hs]) _) (by simpa [Ty.sorted] using hs) _
  | L, h, .bag t, ht => by
    have hs : t.sorted = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact allSorted_push (allSorted_push (allSorted_addTyWith hd L h t (sortable_of_sorted t hs))
      (by simp [Ty.sorted, Ty.sorteds, hs]) _) (by simpa [Ty.sorted] using hs) _
  | L, h, .table k v, ht => by
    have hs : k.sorted = true ∧ v.sorted = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact allSorted_push (allSorted_push (allSorted_addTyWith hd _ (allSorted_addTyWith hd L h k
      (sortable_of_sorted k hs.1)) v (sortable_of_sorted v hs.2))
      (by simp [Ty.sorted, Ty.sorteds, hs]) _) (by simp [Ty.sorted, hs]) _
  | L, h, .fn ps r, ht => by
    simp only [Ty.sortable, Bool.and_eq_true] at ht
    exact allSorted_addTyWith hd _ (allSorted_addTysWith hd L h ps (sortables_mem ht.1)) r ht.2
  | L, h, .dsl k a, ht => hd L k a h ht
  | _, h, .int, _ | _, h, .str, _ | _, h, .point _, _ | _, h, .param _, _ | _, h, .span, _ | _, h, .bool, _ => h
theorem allSorted_addTysWith (hd : ∀ L k a, AllSorted K L → (Ty.dsl k a).sortable = true → AllSorted K (dsl L k a)) :
    (L : Layout) → AllSorted K L → (ts : List Ty) → (∀ t ∈ ts, t.sortable = true) → AllSorted K (addTysWith slots dsl L ts)
  | _, h, [], _ => h
  | L, h, t :: ts, ht => allSorted_addTysWith hd _ (allSorted_addTyWith hd L h t (ht t (by simp))) ts
      fun t' h' => ht t' (by simp [h'])
theorem allSorted_addTyssWith (hd : ∀ L k a, AllSorted K L → (Ty.dsl k a).sortable = true → AllSorted K (dsl L k a)) :
    (L : Layout) → AllSorted K L → (vs : List (List Ty)) → Ty.sortedss vs = true → AllSorted K (addTyssWith slots dsl L vs)
  | _, h, [], _ => h
  | L, h, ts :: vs, hv => by
    simp only [Ty.sortedss, Bool.and_eq_true] at hv
    exact allSorted_addTyssWith hd _ (allSorted_addTysWith hd L h ts fun t ht => sortable_of_sorted t (sorteds_mem hv.1 t ht)) vs hv.2
theorem sortables_mem : {ts : List Ty} → Ty.sortables ts = true → ∀ t ∈ ts, t.sortable = true
  | _ :: _, h, _, .head _ => by simp only [Ty.sortables, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, t, .tail _ ht => by simp only [Ty.sortables, Bool.and_eq_true] at h; exact sortables_mem h.2 t ht
end

end

theorem allSorted_fold {K : Layout} (slots : Ty → Nat) : (fss : List (List Ty)) → (∀ fs ∈ fss, Ty.sorteds fs = true) →
    (L : Layout) → AllSorted K L → AllSorted K (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L)
  | [], _, _, h => h
  | fs :: fss, hf, L, h => allSorted_fold slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (allSorted_addTysWith (fun _ _ _ h _ => h) L h fs fun t ht => sortable_of_sorted t (sorteds_mem (hf fs (by simp)) t ht))

/-- The layout `addTys` builds from a layout without datatypes has only datatypes with sorts, given kinds whose
fields are data with sorts. -/
theorem allSorted_addTys (slots : Ty → Nat) (L : Layout) (hL : AllSorted L L)
    (hk : ∀ e, ∀ fs ∈ L.effectFields e, Ty.sorteds fs = true) (ts : List Ty) (hts : ∀ t ∈ ts, t.sortable = true) :
    AllSorted L (addTys slots L ts) := by
  unfold addTys
  refine allSorted_addTysWith ?_ L hL ts hts
  intro L' k a h' hka
  split
  · rename_i e
    show AllSorted L (addEffect _ L' e)
    have hf : L'.effectFields e = L.effectFields e := by
      simp [effectFields, effectsOf, ownsOf, h'.2.1, h'.2.2]
    exact allSorted_push (allSorted_fold _ _ (by rw [hf]; exact hk e) L' h') (by simpa [Ty.sortable, Ty.sorted] using hka) _
  · exact h'

end Layout

theorem effectKey_same_iff (a b : EffectKey) : a.same b = true ↔ a = b :=
  ⟨EffectKey.eq_of_same, fun h => h ▸ EffectKey.same_self a⟩

theorem ownKey_same_iff (a b : OwnKey) : a.same b = true ↔ a = b :=
  ⟨OwnKey.eq_of_same, fun h => h ▸ OwnKey.same_self a⟩

theorem ty_same_iff (a b : Ty) : (Ty.same a b).isSome = true ↔ a = b :=
  ⟨eq_of_same, fun h => h ▸ Ty_same_self a⟩

theorem requestShapesAt_site {ds : List (String × ExternalDeclaredV)} {e : Ty} {P : List AnySite} {sh : RequestShape e}
    (h : sh ∈ requestShapesAt ds e P) : sh.onAnswer.any ∈ P := by
  simp only [requestShapesAt, List.mem_flatMap] at h
  obtain ⟨⟨x, d⟩, -, hd⟩ := h
  cases d with
  | externalCommand n i o j =>
    simp only [List.mem_filterMap] at hd
    obtain ⟨⟨aΓ, a⟩, ha, hs⟩ := hd
    split at hs
    · cases hs; exact mem_sitesOf.1 ha
    · cases hs
  | externalQuery n i o f =>
    dsimp only at hd
    obtain ⟨_, -, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨⟨aΓ, a⟩, ha, hs⟩ := List.mem_filterMap.1 hd
    split at hs
    · cases hs; exact mem_sitesOf.1 ha
    · cases hs
  | command | query | source => simp at hd

theorem mem_eventTys {v : ServiceV} {Γ : List Ty} {u e : Ty} {s : DataSite Γ (.fn [u] (.list e))}
    (h : s.any ∈ reachSites v) : e ∈ eventTys v := by
  unfold eventTys
  rw [mem_dedupBy ty_same_iff]
  exact List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)

/-- The kinds of the service's layout have fields that are data with sorts. -/
theorem kindsOf_fields (v : ServiceV) :
    (∀ k ∈ (Layout.kindsOf v).effects, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isData = true) ∧
      ∀ k ∈ (Layout.kindsOf v).owns, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isData = true := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [Layout.kindsOf] at hk
    rw [mem_byName, mem_dedupBy effectKey_same_iff, List.mem_filter, Bool.and_eq_true] at hk
    exact hk.2
  · simp only [Layout.kindsOf] at hk
    rw [mem_byName, mem_dedupBy ownKey_same_iff, List.mem_filter, Bool.and_eq_true] at hk
    exact hk.2

/-- The service's layout keeps its kinds, and its datatypes have sorts. -/
theorem allSorted_ofService (v : ServiceV) {bnd : BoundsV v.records} : Layout.AllSorted (Layout.kindsOf v) (Layout.ofService v bnd) :=
  by
  obtain ⟨hK, hO⟩ := kindsOf_fields v
  exact Layout.allSorted_addTys (stepSlots v bnd (reachLits v) (reachCaps v))
    { Layout.kindsOf v with written := bnd.written } ⟨(fun _ h => nomatch h), rfl, rfl⟩ (fun e fs hfs => by
      simp only [Layout.effectFields, Layout.effectsOf, Layout.ownsOf, List.mem_append, List.mem_map,
        List.mem_filter] at hfs
      rcases hfs with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
      · exact (hK k hk).1
      · exact (hO k hk).1) ((stepTys v ++ reachTys v bnd ++ useTys v (Layout.kindsOf v)).filter Ty.sortable)
      (fun t ht => (List.mem_filter.1 ht).2)

theorem sorted_ofService (v : ServiceV) {bnd : BoundsV v.records} : SortedLayout (Layout.ofService v bnd) := by
  obtain ⟨hK, hO⟩ := kindsOf_fields v
  have hS := allSorted_ofService (bnd := bnd) v
  exact ⟨hS.1, fun k hk => hK k (hS.2.1 ▸ hk), fun k hk => hO k (hS.2.2 ▸ hk)⟩

/-- A layout that holds the rules' list has its rules' lookups. -/
theorem rulesD_of_has {L : Layout} (h : L.Has Ty.rules) : ∃ R, RulesD.of L = .ok R := by
  obtain ⟨⟨dl, n, dt⟩, hl⟩ := collD_of_has_list h
  obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 h.1.2
  have hl' := FoundColl.of_eq (t := Ty.rules) hl
  exact ⟨⟨⟨dl, n, dt, hl⟩, ⟨d, m, hd⟩⟩, by simp [RulesD.of, hl', Found.of_eq hd, bind, Except.bind, pure, Except.pure]⟩

/-- The service's layout holds every datatype a step script looks up once, so its step environment is found. -/
theorem stepEnv_ofService {G : List Ty} (defs : Defs G) {T : List TypeDecl} {v : ServiceV} {bnd : BoundsV v.records}
    (hk : Checked defs.sites T v) :
    ∃ senv, StepEnv.of (Layout.ofService v bnd) (shapes v) = .ok senv := by
  have hs := stepTys_has (bnd := bnd) defs hk
  have hoh : (Layout.ofService v bnd).Has (.dsl .effect [v.event]) := hs _ (by simp [stepTys])
  have hp : (Layout.ofService v bnd).Has (pendingTable (shapes v)) := hs _ (by simp [stepTys])
  obtain ⟨⟨dE, nE⟩, hE⟩ := Option.isSome_iff_exists.1 hoh.2
  obtain ⟨⟨dP, nP⟩, hPE⟩ := Option.isSome_iff_exists.1 hp.2.1.2
  replace hPE : (Layout.ofService v bnd).find? (pendingEntry (shapes v)) = some (dP, nP) := hPE
  obtain ⟨⟨dT, nT, dtT⟩, hT⟩ := collD_of_has_table hp
  have hee := (stateTysOk_iff.1 hk.stateTysOk).2.2.2.2.1.1
  have hd := defaultT_isSome (t := .dsl .effect [v.event])
    (sorted_ofService v) hoh (by simpa [Ty.sorted] using sorted_of_embeddable _ hee)
  change (effectDefault (Layout.ofService v bnd) v.event).isSome = true at hd
  obtain ⟨dflt, hdflt⟩ := Option.isSome_iff_exists.1 hd
  have hps : (pendingTable (shapes v)).sorted = true :=
    sorted_of_embeddable _ (embeddable_pending (stateTysOk_iff.1 hk.stateTysOk).2.2.1)
  obtain ⟨pdflt, hpdflt⟩ := Option.isSome_iff_exists.1 (defaultT_isSome (t := pendingEntry (shapes v))
    (sorted_ofService v) hp.2.1 (by simp only [pendingTable, Ty.sorted, Bool.and_eq_true] at hps; exact hps.2))
  obtain ⟨R, hR⟩ := rulesD_of_has (ofService_has v bnd Ty.rules
    (List.mem_filter.2 ⟨List.mem_append_right _ (by simp [useTys]), by decide⟩))
  obtain ⟨⟨dO, nO⟩, hO⟩ := Option.isSome_iff_exists.1 (ofService_has v bnd (Ty.option (.point .ms))
    (List.mem_filter.2 ⟨List.mem_append_right _ (by simp [useTys]), by decide⟩)).2
  unfold StepEnv.of
  split
  · rw [hR, Found.of_eq (t := Ty.option (.point .ms)) hO]; exact ⟨_, rfl⟩
  all_goals simp_all [pendingTable]

theorem requestShapesAt_mono {ds : List (String × ExternalDeclaredV)} {e : Ty} {S S' : List AnySite} (h : ∀ s ∈ S, s ∈ S')
    {sh : RequestShape e} (hsh : sh ∈ requestShapesAt ds e S) : sh ∈ requestShapesAt ds e S' := by
  simp only [requestShapesAt, List.mem_flatMap] at hsh ⊢
  obtain ⟨⟨x, d⟩, hxd, hsh⟩ := hsh
  refine ⟨(x, d), hxd, ?_⟩
  cases d with
  | externalCommand =>
    simp only [List.mem_filterMap] at hsh ⊢
    obtain ⟨a, ha, he⟩ := hsh
    exact ⟨a, sitesOf_mono h ha, he⟩
  | externalQuery =>
    obtain ⟨es, hes, hsh⟩ := List.mem_flatMap.1 hsh
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.1 hsh
    exact List.mem_flatMap.2 ⟨es, sitesOf_mono h hes, List.mem_filterMap.2 ⟨a, sitesOf_mono h ha, he⟩⟩
  | command | query | source => simp at hsh

/-- The layout covers any sites the service can meet: its request kinds have the request shapes of those sites. -/
theorem covers_uses (v : ServiceV) {bnd : BoundsV v.records} {S : List AnySite}
    (hP : ∀ s ∈ S, s ∈ reachSites v) :
    Covers (Layout.ofService v bnd) S v.declared := by
  have hS' := allSorted_ofService (bnd := bnd) v
  have hE : (Layout.ofService v bnd).effects = (Layout.kindsOf v).effects := hS'.2.1
  refine ⟨sorted_ofService v, ?_⟩
  intro e sh hsh hs hd
  have hsh := requestShapesAt_mono hP hsh
  rw [hE]
  simp only [Layout.kindsOf]
  rw [mem_byName, mem_dedupBy effectKey_same_iff, List.mem_filter, Bool.and_eq_true]
  exact ⟨List.mem_flatMap.2 ⟨e, mem_eventTys (requestShapesAt_site hsh), List.mem_map_of_mem hsh⟩, hs, hd⟩

/-- Every send one function of the step can run is covered for any of that function's sites and handles: the layout has
each own kind it makes there. -/
theorem sends_covered (v : ServiceV) {bnd : BoundsV v.records} {r : AnyClosure} (hr : r ∈ rootFuns v) {S : List AnySite}
    {Hs : List HandleSite} (hS : ∀ s ∈ S, s ∈ r.2.uses sitesC) (hH : ∀ h ∈ Hs, h ∈ r.2.uses handlesC) (hP : ∀ s ∈ S, s ∈ reachSites v) :
    ∀ w ∈ rootSends r, w.Covered (Layout.ofService v bnd) S Hs := by
  have hW : (Layout.ofService v bnd).owns = (Layout.kindsOf v).owns := (allSorted_ofService (bnd := bnd) v).2.2
  intro w hw
  refine ⟨fun n rt e c i j hh s hs hso hd => ?_, fun n rt e c i o hh s hs hso hd => ?_⟩
  · rw [hW]
    simp only [Layout.kindsOf]
    rw [mem_byName, mem_dedupBy ownKey_same_iff, List.mem_filter, Bool.and_eq_true]
    refine ⟨List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, List.mem_flatMap.2 ⟨_, handlesIn_mono hH _ hh, ?_⟩⟩⟩,
      hso, hd⟩
    simp only [ownKeys]
    exact List.mem_map.2 ⟨s, sitesOf_mono (sitesIn_mono hS) hs, rfl⟩
  · rw [hW]
    simp only [Layout.kindsOf]
    rw [mem_byName, mem_dedupBy ownKey_same_iff, List.mem_filter, Bool.and_eq_true]
    refine ⟨List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, List.mem_flatMap.2 ⟨_, handlesIn_mono hH _ hh, ?_⟩⟩⟩,
      hso, hd⟩
    simp only [ownKeys]
    have hsP : ∀ x ∈ w.sitesIn S, x ∈ reachSites v := fun x hx => hP x (sitesIn_sub hx)
    exact List.mem_flatMap.2 ⟨e, mem_eventTys (mem_sitesOf.1 (sitesOf_mono hsP hs)),
      List.mem_map.2 ⟨s, sitesOf_mono (sitesIn_mono hS) hs, rfl⟩⟩

theorem handleOk_of_named {s : SpecV} {v : ServiceV} (hv : v ∈ s.services) {H : List HandleSite} {h : HandleSite}
    (hm : h ∈ H) (hn : h.Named s) : HandleOk v.declared H h := by
  obtain ⟨n, hname, hd⟩ := hn
  refine ⟨hm, by simp [hname], fun hx => ⟨n, hname, ?_⟩⟩
  simp only [hx, Bool.not_true, Bool.false_or, List.all_eq_true] at hd
  have := hd v hv
  simpa using this

/-! Every site of the program is covered: its captured values' types, its body's node types, sites and handles are
the program's, over the definitions before its global. -/

section
variable {G : List Ty}

theorem ExprsAt.tys_types : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ u ∈ ts, u ∈ ExprsAt.tys es
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, u, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [ExprsAt.tys, ExprAt.tys_head e]
    · simp [ExprsAt.tys, ExprsAt.tys_types es u h]

variable (D : Defs G)

mutual
/-- The types a site an expression writes captures and computes with are among the expression's node types. -/
theorem ExprAt.tys_inside : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ c ∈ ExprAt.sites D e, ∀ u ∈ c.tys,
    u ∈ ExprAt.tys e
  | _, _, .int _, _, h, _, _ | _, _, .str _, _, h, _, _ | _, _, .var _, _, h, _, _ | _, _, .global _, _, h, _, _
  | _, _, .prim .., _, h, _, _ => by simp [ExprAt.sites] at h
  | _, _, .ctor _ es, c, h, u, hu => by simp [ExprAt.tys, ExprsAt.tys_inside es c h u hu]
  | _, _, .tuple es, c, h, u, hu => by simp [ExprAt.tys, ExprsAt.tys_inside es c h u hu]
  | _, _, .field _ _ _ e, c, h, u, hu => by simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
  | _, _, .index e _, c, h, u, hu => by simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
  | _, _, .not e, c, h, u, hu => by simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
  | _, _, .neg e, c, h, u, hu => by simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
  | _, _, .lam e, c, h, u, hu => by simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
  | _, _, .list items, c, h, u, hu => by simp [ExprAt.tys, ItemsAt.tys_inside items c h u hu]
  | _, _, .update e p, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
    · simp [ExprAt.tys, PatchAt.tys_inside p c h u hu]
  | _, _, .let_ e body, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
    · simp [ExprAt.tys, ExprAt.tys_inside body c h u hu]
  | _, _, .bin _ l r, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ExprAt.tys, ExprAt.tys_inside l c h u hu]
    · simp [ExprAt.tys, ExprAt.tys_inside r c h u hu]
  | _, _, .case e cs _, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ExprAt.tys, ExprAt.tys_inside e c h u hu]
    · simp [ExprAt.tys, ClausesAt.tys_inside cs c h u hu]
  | _, _, .call f args, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ExprAt.tys, ExprAt.tys_inside f c h u hu]
    · simp [ExprAt.tys, ExprsAt.tys_inside args c h u hu]
  | _, _, .close _ env _ _ _ body, c, h, u, hu => by
    simp only [ExprAt.sites, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rcases List.mem_append.1 hu with hu | hu
      · simp [ExprAt.tys, ExprsAt.tys_types env u hu]
      · simp [ExprAt.tys, hu]
    · simp [ExprAt.tys, ExprsAt.tys_inside env c h u hu]
    · simp [ExprAt.tys, ExprAt.tys_inside body c h u hu]
  | _, _, .closeEffect _ env _ _ _ _ body, c, h, u, hu => by
    simp only [ExprAt.sites, List.cons_append, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · rcases List.mem_append.1 hu with hu | hu
      · simp [ExprAt.tys, ExprsAt.tys_types env u hu]
      · simp [ExprAt.tys, hu]
    · simp [ExprAt.tys, ExprsAt.tys_inside env c h u hu]
    · simp [ExprAt.tys, ExprAt.tys_inside body c h u hu]
theorem ExprsAt.tys_inside : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ c ∈ ExprsAt.sites D es, ∀ u ∈ c.tys,
    u ∈ ExprsAt.tys es
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .cons e es, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ExprsAt.tys, ExprAt.tys_inside e c h u hu]
    · simp [ExprsAt.tys, ExprsAt.tys_inside es c h u hu]
theorem ItemsAt.tys_inside : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ c ∈ ItemsAt.sites D es, ∀ u ∈ c.tys,
    u ∈ ItemsAt.tys es
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .cons e es, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ItemsAt.tys, ExprAt.tys_inside e c h u hu]
    · simp [ItemsAt.tys, ItemsAt.tys_inside es c h u hu]
theorem PatchAt.tys_inside : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ c ∈ PatchAt.sites D p, ∀ u ∈ c.tys,
    u ∈ PatchAt.tys p
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .keep rest, c, h, u, hu => by simpa [PatchAt.tys] using PatchAt.tys_inside rest c h u hu
  | _, _, .set e rest, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [PatchAt.tys, ExprAt.tys_inside e c h u hu]
    · simp [PatchAt.tys, PatchAt.tys_inside rest c h u hu]
theorem ClausesAt.tys_inside : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} →
    (cs : Clauses G Γ t r sh ne) → ∀ c ∈ ClausesAt.sites D cs, ∀ u ∈ c.tys, u ∈ ClausesAt.tys cs
  | _, _, _, _, _, .nil, _, h, _, _ => nomatch h
  | _, _, _, _, _, .cons _ body rest, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    · simp [ClausesAt.tys, ExprAt.tys_inside body c h u hu]
    · simp [ClausesAt.tys, ClausesAt.tys_inside rest c h u hu]
  | _, _, _, _, _, .guarded _ g body rest, c, h, u, hu => by
    rcases List.mem_append.1 h with h | h
    rcases List.mem_append.1 h with h | h
    · simp [ClausesAt.tys, ExprAt.tys_inside g c h u hu]
    · simp [ClausesAt.tys, ExprAt.tys_inside body c h u hu]
    · simp [ClausesAt.tys, ClausesAt.tys_inside rest c h u hu]
end
end

end Tazuna.Smt

namespace Tazuna.Ir

mutual
/-- Whether a code's no-gap fact at the type reads no sites or handles: no kept function, handle of the program's or
function over those inside. -/
def Ty.phFree : Ty → Bool
  | .fn ps r => Ty.phFrees ps && Ty.phFree r
  | .dsl .closure _ | .dsl .externalQuery _ | .dsl .command _ | .dsl .query _ => false
  | _ => true
def Ty.phFrees : List Ty → Bool
  | [] => true
  | t :: ts => Ty.phFree t && Ty.phFrees ts
end

end Tazuna.Ir

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {P P' : List AnySite} {ds : List (String × ExternalDeclaredV)} {H H' : List HandleSite}

mutual
/-- At such a type a code has no gap behind it whatever sites and handles it is read against. -/
theorem codeOk_free : (t : Ty) → t.phFree = true → (c : Code L t) → (CodeOk L P ds H t c ↔ CodeOk L P' ds H' t c)
  | .fn ps r, h, f => by
    simp only [Ty.phFree, Bool.and_eq_true] at h
    simp only [CodeOk]
    constructor
    · intro hf xs hxs ha
      exact sound_mono (hf xs ((codesOk_free ps h.1 xs).2 hxs) ha) fun p hp => (codeOk_free r h.2 p.1).1 hp
    · intro hf xs hxs ha
      exact sound_mono (hf xs ((codesOk_free ps h.1 xs).1 hxs) ha) fun p hp => (codeOk_free r h.2 p.1).2 hp
  | .dsl k a, h, c => by
    cases k <;> simp only [Ty.phFree, Bool.false_eq_true] at h <;>
      (try rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩) <;> simp [CodeOk, DslOk]
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .list _, _, _ | .bag _, _, _
  | .tuple _, _, _ | .adt .., _, _ | .table .., _, _ | .span, _, _ | .bool, _, _ => Iff.rfl
theorem codesOk_free : (ts : List Ty) → Ty.phFrees ts = true → (cs : Codes L ts) →
    (CodesOk L P ds H ts cs ↔ CodesOk L P' ds H' ts cs)
  | [], _, () => Iff.rfl
  | t :: ts, h, (c, cs) => by
    simp only [Ty.phFrees, Bool.and_eq_true] at h
    simp only [CodesOk]
    exact and_congr (codeOk_free t h.1 c) (codesOk_free ts h.2 cs)
end

mutual
theorem phFree_of_data : (t : Ty) → t.isData = true → t.phFree = true
  | .fn ps r, h => by
    simp only [Ty.isData, Bool.and_eq_true] at h
    simp [Ty.phFree, phFrees_of_data ps h.1, phFree_of_data r h.2]
  | .dsl k _, h => by
    obtain rfl := sorted_dsl_data h
    rfl
  | .int, _ | .str, _ | .point _, _ | .id, _ | .param _, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .span, _ | .bool, _ => rfl
theorem phFrees_of_data : (ts : List Ty) → Ty.isDatas ts = true → Ty.phFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isDatas, Bool.and_eq_true] at h
    simp [Ty.phFrees, phFree_of_data t h.1, phFrees_of_data ts h.2]
end

theorem sound_free {t : Ty} (h : t.phFree = true) {x : Except EncodeGap (Code L t × TTerm .bool)}
    (hx : Sound (fun p => CodeOk L P ds H t p.1) x) : Sound (fun p => CodeOk L P' ds H' t p.1) x :=
  sound_mono hx fun p hp => (codeOk_free t h p.1).1 hp

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

/-- The definitions are covered: their sites are `P`'s, their handles accepted. -/
def DefsOk (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) {G : List Ty}
    (D : Defs G) : Prop :=
  (∀ x ∈ D.sites, x ∈ P) ∧ (∀ h ∈ D.handles, HandleOk ds H h)

/-- The source's body's sites are `P`'s and handles accepted, and the definitions it sees are covered. Its types are
another matter: a service's layout holds those of the code the service runs alone (`reachTys`). -/
def SiteOk (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) (s : AnySite) : Prop :=
  (∀ x ∈ ExprAt.sites s.source.defs s.source.body, x ∈ P) ∧ (∀ h ∈ ExprAt.handles s.source.body, HandleOk ds H h) ∧
    DefsOk P ds H s.source.defs

theorem defsOk_init {G : List Ty} {defs : Defs G} {u0 : Ty} {body : Expr G [] u0}
    (h : DefsOk P ds H (defs.snoc u0 body)) : DefsOk P ds H defs :=
  ⟨fun x hx => h.1 x (by simp [Defs.sites, Defs.collect, hx]), fun x hx => h.2 x (by simp [Defs.handles, Defs.collect, hx])⟩

/-- A source of the last global of covered definitions is covered. -/
theorem siteOk_last {G : List Ty} {defs : Defs G} {u0 : Ty} {body : Expr G [] u0}
    (h : DefsOk P ds H (defs.snoc u0 body)) {s : AnySite} (hs : s ∈ ExprAt.sites defs body) : SiteOk P ds H s := by
  have hin := ExprAt.inside defs body s hs
  obtain ⟨hbs, hbh, -, hG, hD⟩ := hin
  obtain ⟨Γ, t, ⟨_, G', D', _, b⟩⟩ := s
  simp only at hG hD hbs hbh ⊢
  subst hG
  obtain rfl := eq_of_heq hD
  exact ⟨fun x hx => h.1 x (by simp [Defs.sites, Defs.collect, sitesC, hbs x hx]),
    fun x hx => h.2 x (by simp [Defs.handles, Defs.collect, handlesC, hbh x hx]), defsOk_init h⟩

/-- Every site of covered definitions is covered. -/
theorem siteOk_of : {G : List Ty} → (defs : Defs G) → DefsOk P ds H defs → ∀ s ∈ defs.sites, SiteOk P ds H s
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .snoc defs u0 body, hd, s, h => by
    simp only [Defs.sites, Defs.collect, List.mem_append] at h
    rcases h with h | h
    · exact siteOk_of defs (defsOk_init hd) s h
    · exact siteOk_last hd h

/-- A site's node types are among those of the expression that writes it. -/
theorem nested_tys : Nested tysC := fun D e s hs y hy => ExprAt.tys_inside D e s hs y (List.mem_append_right _ hy)

/-- The captured values' codes have no layout gap where the layout holds their types and gives each collection type
at least the slots of the longest among `caps`, which lists every collection inside them: only a captured value of
a type with no sort has none. -/
theorem envCodes_sound {caps : List (Ty × Nat)}
    (hc : ∀ u, u.isData = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (Γ : List Ty) → (hd : Ty.isDatas Γ = true) → (hf : Ty.holdsFns Γ = false) → (ρ : Ty.dens Γ) →
    (∀ u ∈ Γ, Avail L u) → (∀ p ∈ Ty.sizesVs Γ ρ, p ∈ caps) →
    Sound (fun σ => envCodes L Γ hd hf ρ = .ok σ) (envCodes L Γ hd hf ρ)
  | [], _, _, (), _, _ => rfl
  | t :: Γ, hd, hf, (x, xs), ha, hs => by
    have ih := envCodes_sound hc Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 xs (fun u hu => ha u (by simp [hu]))
      fun p hp => hs p (by simp [Ty.sizesVs, hp])
    cases hy : embedT L t x with
    | none =>
      have hw := embedT_eq_none.1 hy
      by_cases hst : t.sorted = true
      · have hh := ha t (by simp) hst
        have he := (embed_iff t hh (embeddable_of_sorted t hst (isDatas_cons hd).1) x).2
          (fitsV_of_sizes hc t hh (isDatas_cons hd).1 x fun p hp => hs p (by simp [Ty.sizesVs, hp]))
        simp [hw] at he
      · simp [envCodes, hy, need, bind, Except.bind, Sound, lacks, hst, EncodeGap.isLayout]
    | some w =>
      cases hcs : envCodes L Γ (isDatas_cons hd).2 (holdsFns_cons hf).2 xs with
      | error r => rw [hcs] at ih; simp [envCodes, hy, hcs, need, bind, Except.bind, Sound]; exact ih
      | ok cs => simp [envCodes, hy, hcs, need, bind, Except.bind, Sound, pure, Except.pure]

theorem envCodes_ok : (Γ : List Ty) → (hd : Ty.isDatas Γ = true) → (hf : Ty.holdsFns Γ = false) → (ρ : Ty.dens Γ) →
    (σ : Codes L Γ) → envCodes L Γ hd hf ρ = .ok σ → (∀ u ∈ Γ, Avail L u) → CodesOk L P ds H Γ σ
  | [], _, _, (), (), _, _ => trivial
  | t :: Γ, _, _, (x, xs), (c, cs), h, ha => by
    obtain ⟨w, -, hc, hcs⟩ := envCodes_cons h
    exact ⟨codeOk_ofTerm ((Code.ofSorted?_eq _ _).symm.trans hc) (ha t (by simp)), envCodes_ok Γ _ _ xs _ hcs fun u hu => ha u (by simp [hu])⟩

/-- A source's code over codes of its captured values has no gap behind it, where what it uses is covered. -/
theorem AnySite.code_sound (hC : Covers L P ds) (s : AnySite) (hu : UsesOk L P ds H s.source.defs s.source.body)
    (hw : ∀ x ∈ s.source.body.uses sendsC s.source.defs, x.Covered L P H) (σ : Codes L s.1)
    (hσ : CodesOk L P ds H s.1 σ) : Sound (fun p => CodeOk L P ds H s.t p.1) (s.source.code L σ) :=
  encode_sound s.source.defs (s.source.defs.encode L) hC s.source.body σ hσ (fun u h => hu.1 u (List.mem_append_left _ h))
    (fun x h => hu.2.1 x (List.mem_append_left _ h)) (fun h hm => hu.2.2 h (List.mem_append_left _ hm))
    (fun x hx => hw x (List.mem_append_left _ hx)) (globs_of_uses hC hu hw)

/-- The kept functions an expression of covered definitions and the globals it reads write are `P`'s. -/
theorem usesSites_of_defsOk {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t} (hD : DefsOk P ds H D)
    (hs : ∀ x ∈ ExprAt.sites D e, x ∈ P) : ∀ x ∈ e.uses sitesC D, x ∈ P := by
  intro x hx
  simp only [ExprAt.uses, ExprAt.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨i, -, hx⟩
  · exact hs x hx
  · exact hD.1 x (Defs.uses_sub sitesC D i x hx)

/-- What a site of covered definitions uses is covered, where its node types and its globals' are available. -/
theorem usesOk_of_siteOk {s : AnySite} (h : SiteOk P ds H s)
    (ht : ∀ u ∈ s.source.body.uses tysC s.source.defs, Avail L u) : UsesOk L P ds H s.source.defs s.source.body := by
  refine ⟨ht, usesSites_of_defsOk h.2.2 h.1, fun x hx => ?_⟩
  simp only [ExprAt.uses, ExprAt.usesWith, handlesC, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨i, -, hx⟩
  · exact h.2.1 x hx
  · exact h.2.2.2 x (Defs.uses_sub handlesC _ i x hx)

end

/-- A checked spec's definitions are covered. -/
theorem defsOk_spec (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) :
    DefsOk c.P v.declared c.program.defs.handles c.program.defs :=
  ⟨fun _ h => h, fun h hm => handleOk_of_named hv hm (c.handles h hm)⟩

/-- Every site of a checked spec's program is covered, so a kept function at one of them, and a pending request's
`on_answer` and `ensures`, have codes with no layout gap behind them in a layout that holds their types. -/
theorem sites_spec (c : CheckedSpec) {v : ServiceV} (hv : v ∈ c.spec.services) :
    ∀ s ∈ c.P, SiteOk c.P v.declared c.program.defs.handles s :=
  siteOk_of c.program.defs (defsOk_spec c hv)

/-- The types each function the service's scripts run captures and computes with, and those of the globals it reads,
are available in the service's layout. -/
theorem avail_scope {v : ServiceV} {bnd : BoundsV v.records} {r : AnyClosure}
    (hr : r ∈ scopeFuns v bnd) : ∀ u ∈ r.2.Γ ++ r.2.uses tysC, Avail (Layout.ofService v bnd) u :=
  fun u hu hs => ofService_has v bnd u
    (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ (by unfold reachTys; exact List.mem_flatMap.2 ⟨r, hr, hu⟩)),
      sortable_of_sorted u hs⟩)

theorem root_scope {v : ServiceV} {bnd : BoundsV v.records} {r : AnyClosure} (hr : r ∈ rootFuns v) :
    r ∈ scopeFuns v bnd := List.mem_append_left _ hr

/-- A site's code over related captured values has no gap behind it. -/
def SiteCodeOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) (s : AnySite) :
    Prop :=
  ∀ σ : Codes L s.1, CodesOk L P ds H s.1 σ → Sound (fun p => CodeOk L P ds H s.t p.1) (s.source.code L σ)

section
variable {v : ServiceV}

theorem root_apply : v.apply.any ∈ rootFuns v := by simp [rootFuns]

theorem root_invariants : v.invariants.any ∈ rootFuns v := by simp [rootFuns]

theorem root_command {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands) :
    x.accepts.any ∈ rootFuns v ∧ x.decide.any ∈ rootFuns v ∧ x.ensures.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, or_assoc]
  exact ⟨.inr (.inr (.inl ⟨x, hx, .inl rfl⟩)), .inr (.inr (.inl ⟨x, hx, .inr (.inl rfl)⟩)),
    .inr (.inr (.inl ⟨x, hx, .inr (.inr rfl)⟩))⟩

theorem root_query {q : QueryV v.records v.caller} (hq : q ∈ v.queries) :
    q.accepts.any ∈ rootFuns v ∧ q.resolve.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, or_assoc]
  exact ⟨.inr (.inr (.inr (.inl ⟨q, hq, .inl rfl⟩))), .inr (.inr (.inr (.inl ⟨q, hq, .inr rfl⟩)))⟩

theorem root_machine {m : MachineV v.records v.event} (hm : m ∈ v.machines) :
    m.instances.any ∈ rootFuns v ∧ m.on.any ∈ rootFuns v ∧ (∀ t ∈ m.timers, t.due.any ∈ rootFuns v) ∧
      m.invariants.any ∈ rootFuns v ∧ m.effect.any ∈ rootFuns v := by
  have hin : ∀ u ∈ [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++
      [m.invariants.any, m.effect.any], u ∈ rootFuns v := fun u hu => by
    unfold rootFuns
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2
      (.inr (List.mem_flatMap.2 ⟨m, hm, hu⟩))))))))
  exact ⟨hin _ (by simp), hin _ (by simp),
    fun t ht => hin _ (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2
      ⟨t, by rw [Option.mem_def] at ht; simp [ht], rfl⟩))))), hin _ (by simp), hin _ (by simp)⟩

theorem root_reaction {x : ReactionV v.records v.event} (hx : x ∈ v.reactions) : x.react.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩)))))

theorem root_subscribe {x : SubscriptionV v.event} (hx : x ∈ v.subscribes) : x.wrap.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩))))))

theorem root_response {r : ResponseV v.records v.event} (hr : r ∈ v.responses) :
    r.after.any ∈ rootFuns v ∧ r.then_.any ∈ rootFuns v ∧ r.deadline.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inl rfl⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inl rfl)⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inr rfl)⟩))))))⟩

end

variable {L : Layout} in
/-- A source covered in a service's layout whose sites, handles and sends are among those of a function the step
runs (`rootFuns`) has a code with no layout gap behind it over codes of its captured values, where its type reads none
of the program's sites or handles. -/
theorem AnySite.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (s : AnySite)
    (h : SiteOk c.P v.declared c.program.defs.handles s) {r : AnyClosure} (hr : r ∈ rootFuns v)
    (hT : ∀ u ∈ s.source.body.uses tysC s.source.defs, u ∈ r.2.uses tysC) (hS : ∀ x ∈ s.source.body.uses sitesC s.source.defs, x ∈ r.2.uses sitesC)
    (hH : ∀ x ∈ s.source.body.uses handlesC s.source.defs, x ∈ r.2.uses handlesC) (hW : ∀ x ∈ s.source.body.uses sendsC s.source.defs, x ∈ rootSends r)
    (hfree : s.t.phFree = true) (σ : Codes (Layout.ofService v bnd) s.1)
    (hσ : CodesOk (Layout.ofService v bnd) (s.source.body.uses sitesC s.source.defs) v.declared
      (s.source.body.uses handlesC s.source.defs) s.1 σ) :
    Sound (fun p => CodeOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles s.t p.1)
      (s.source.code (Layout.ofService v bnd) σ) := by
  have hrS : ∀ x ∈ s.source.body.uses sitesC s.source.defs, x ∈ reachSites v :=
    fun x hx => by unfold reachSites; exact List.mem_flatMap.2 ⟨r, hr, hS x hx⟩
  have hu := usesOk_of_siteOk (L := Layout.ofService v bnd) h
    (fun u hu => avail_scope (root_scope hr) u (List.mem_append_right _ (hT u hu)))
  have hC := covers_uses (bnd := bnd) v hrS
  have hw := sends_covered (bnd := bnd) v hr hS hH hrS
  exact sound_free hfree (AnySite.code_sound hC s ⟨hu.1, fun _ h => h, fun x hx => ⟨hx, (hu.2.2 x hx).2⟩⟩
    (fun x hx => hw x (hW x hx)) σ hσ)

/-- A site of a checked spec's program that a function of the step uses, as a pending request's `on_answer` and
`ensures` and an own command's `on_answer` are, has a code with no layout gap behind it in each service's layout: it
is read against what it uses, which the layout covers, and its type, data, reads none of the program's sites or
handles. -/
theorem DataSite.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services)
    {Γ : List Ty} {t : Ty} (s : DataSite Γ t) (hs : s.any ∈ c.P)
    (hr : ∃ r ∈ rootFuns v, s.any ∈ r.2.uses sitesC) :
    SiteCodeOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles s.any :=
    fun σ hσ => by
  obtain ⟨r, hr, hsr⟩ := hr
  exact AnySite.code_ofService c _ (sites_spec c hv _ hs) hr (ExprAt.uses_closed nested_tys hsr)
    (ExprAt.uses_closed nested_sites hsr)
    (ExprAt.uses_closed nested_handles hsr) (fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨Γ, t, s⟩, mem_dataSites.2 hsr, hx⟩))
    (phFree_of_data _ s.ht) σ ((codesOk_free Γ (phFrees_of_data _ s.hΓ) σ).1 hσ)

/-- A kept function the step runs, at a site of a checked spec's program, has a code with no layout gap behind it in
each service's layout, where its type reads none of the program's sites or handles. -/
theorem _root_.Tazuna.Ir.Closure.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records}
    (hv : v ∈ c.spec.services) {t : Ty} (f : Closure t) (hf : f.asSite ∈ c.P) (hr : f.any ∈ rootFuns v)
    (hfree : t.phFree = true) :
    Sound (fun p => CodeOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles t p.1)
      (f.code (Layout.ofService v bnd)) := by
  have h := sites_spec c hv _ hf
  unfold Closure.code
  have hs : ∀ p ∈ Ty.sizesVs f.Γ (Ty.up _ f.source.hΓ f.env), p ∈ reachCaps v := fun p hp => by
    unfold reachCaps; exact List.mem_flatMap.2 ⟨f.any, hr, hp⟩
  exact sound_bind (envCodes_sound (caps_le_ofService v bnd) _ _ _ _
      (fun u hu => avail_scope (root_scope hr) u (List.mem_append_left _ hu)) hs) fun σ hσ =>
    AnySite.code_ofService c _ h hr
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun x hx => List.mem_append_left _ hx) hfree σ
    (envCodes_ok _ _ _ _ σ hσ fun u hu => avail_scope (root_scope hr) u (List.mem_append_left _ hu))

/-- So has one whose function is data. -/
theorem Fun.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services)
    {t : Ty} (f : Fun t) (hf : f.asSite ∈ c.P) (hr : f.any ∈ rootFuns v) :
    Sound (fun p => CodeOk (Layout.ofService v bnd) c.P v.declared c.program.defs.handles t p.1)
      (f.code (Layout.ofService v bnd)) :=
  f.toClosure.code_ofService c hv hf hr (phFree_of_data t f.ht)

end Tazuna.Smt
