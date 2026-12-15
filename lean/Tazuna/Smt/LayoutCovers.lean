import Tazuna.Smt.NoGap

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

variable {ks : Array Ir.DeclKey}

open Tazuna.Ir

variable {tb : Nat}

namespace Layout

def AllSorted (K L : Layout) : Prop := (∀ p ∈ L.types, p.1.sorted = true) ∧ L.externals = K.externals ∧ L.owns = K.owns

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
    (L : Layout) → AllSorted K L → (vs : List (Alt Ty)) → Ty.sortedss vs = true → AllSorted K (addTyssWith slots dsl L vs)
  | _, h, [], _ => h
  | L, h, ⟨_, ts⟩ :: vs, hv => by
    simp only [Ty.sortedss, Bool.and_eq_true] at hv
    rw [Ty.sortedFields_iff] at hv
    exact allSorted_addTyssWith hd _ (allSorted_addFieldsWith hd L h ts fun t ht => sortable_of_sorted t (sorteds_mem hv.1 t ht)) vs hv.2
theorem sortables_mem : {ts : List Ty} → Ty.sortables ts = true → ∀ t ∈ ts, t.sortable = true
  | _ :: _, h, _, .head _ => by simp only [Ty.sortables, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, t, .tail _ ht => by simp only [Ty.sortables, Bool.and_eq_true] at h; exact sortables_mem h.2 t ht
theorem allSorted_addFieldsWith (hd : ∀ L k a, AllSorted K L → (Ty.dsl k a).sortable = true → AllSorted K (dsl L k a)) :
    (L : Layout) → AllSorted K L → (ts : List (Field Ty)) → (∀ t ∈ ts.map Field.ty, t.sortable = true) →
    AllSorted K (addFieldsWith slots dsl L ts)
  | _, h, [], _ => h
  | L, h, ⟨_, t⟩ :: ts, ht => allSorted_addFieldsWith hd _ (allSorted_addTyWith hd L h t (ht t (by simp))) ts
      fun t' h' => ht t' (by simp [h'])
end

end

theorem allSorted_fold {K : Layout} (slots : Ty → Nat) : (fss : List (List Ty)) → (∀ fs ∈ fss, Ty.sorteds fs = true) →
    (L : Layout) → AllSorted K L → AllSorted K (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L)
  | [], _, _, h => h
  | fs :: fss, hf, L, h => allSorted_fold slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (allSorted_addTysWith (fun _ _ _ h _ => h) L h fs fun t ht => sortable_of_sorted t (sorteds_mem (hf fs (by simp)) t ht))

theorem allSorted_addTys (slots : Ty → Nat) (L : Layout) (hL : AllSorted L L)
    (hk : ∀ e, ∀ fs ∈ L.requestFields e, Ty.sorteds fs = true) (ts : List Ty) (hts : ∀ t ∈ ts, t.sortable = true) :
    AllSorted L (addTys slots L ts) := by
  unfold addTys
  refine allSorted_addTysWith ?_ L hL ts hts
  intro L' k a h' hka
  split
  · rename_i e
    show AllSorted L (addRequest _ L' e)
    have hf : L'.requestFields e = L.requestFields e := by
      simp [requestFields, externalsOf, ownsOf, h'.2.1, h'.2.2]
    exact allSorted_push (allSorted_fold _ _ (by rw [hf]; exact hk e) L' h') (by simpa [Ty.sortable, Ty.sorted] using hka) _
  · exact h'

def AllWithin (tb : Nat) (K L : Layout) : Prop := (∀ p ∈ L.types, p.1.within tb = true) ∧ L.externals = K.externals ∧ L.owns = K.owns

theorem allWithin_push {K L : Layout} (h : AllWithin tb K L) {t : Ty} (ht : t.within tb = true) (n : Nat) :
    AllWithin tb K (L.push t n) := by
  unfold push; split
  · exact h
  · refine ⟨fun p hp => ?_, h.2⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.1 p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

section
variable {slots : Ty → Nat} {dsl : Layout → Dsl → List Ty → Layout} {K : Layout}

mutual
theorem allWithin_addTyWith (hd : ∀ L k a, AllWithin tb K L → (Ty.dsl k a).within tb = true → AllWithin tb K (dsl L k a)) :
    (L : Layout) → AllWithin tb K L → (t : Ty) → t.within tb = true → AllWithin tb K (addTyWith slots dsl L t)
  | L, h, .tuple ts, ht => allWithin_push (allWithin_addTysWith hd L h ts (Ty.within_tuple.1 ht)) ht _
  | L, h, .adt i a vs, ht => allWithin_push (allWithin_addTyssWith hd L h vs (Ty.within_adt.1 ht).2.2) ht _
  | L, h, .id, _ => allWithin_push h rfl _
  | L, h, .list t, ht => by
    have ht' : t.within tb = true := by simpa using ht
    exact allWithin_push (allWithin_push (allWithin_addTyWith hd L h t ht') (by simp [ht']) _) ht _
  | L, h, .bag t, ht => by
    have ht' : t.within tb = true := by simpa using ht
    exact allWithin_push (allWithin_push (allWithin_addTyWith hd L h t ht') (by simp [ht']) _) ht _
  | L, h, .table k v, ht => by
    have hs := Ty.within_table.1 ht
    exact allWithin_push (allWithin_push (allWithin_addTyWith hd _ (allWithin_addTyWith hd L h k hs.1) v hs.2)
      (by simp [hs]) _) ht _
  | L, h, .fn ps r, ht => by
    have hs := Ty.within_fn.1 ht
    exact allWithin_addTyWith hd _ (allWithin_addTysWith hd L h ps hs.1) r hs.2
  | L, h, .dsl k a, ht => hd L k a h ht
  | _, h, .int, _ | _, h, .str, _ | _, h, .point _, _ | _, h, .param _, _ | _, h, .span, _ | _, h, .bool, _ => h
theorem allWithin_addTysWith (hd : ∀ L k a, AllWithin tb K L → (Ty.dsl k a).within tb = true → AllWithin tb K (dsl L k a)) :
    (L : Layout) → AllWithin tb K L → (ts : List Ty) → (∀ t ∈ ts, t.within tb = true) →
    AllWithin tb K (addTysWith slots dsl L ts)
  | _, h, [], _ => h
  | L, h, t :: ts, ht => allWithin_addTysWith hd _ (allWithin_addTyWith hd L h t (ht t (by simp))) ts
      fun t' h' => ht t' (by simp [h'])
theorem allWithin_addTyssWith (hd : ∀ L k a, AllWithin tb K L → (Ty.dsl k a).within tb = true → AllWithin tb K (dsl L k a)) :
    (L : Layout) → AllWithin tb K L → (vs : List (Alt Ty)) → (∀ a ∈ vs, ∀ t ∈ a.tys, t.within tb = true) →
    AllWithin tb K (addTyssWith slots dsl L vs)
  | _, h, [], _ => h
  | L, h, ⟨n, ts⟩ :: vs, hv =>
    allWithin_addTyssWith hd _ (allWithin_addFieldsWith hd L h ts fun t ht => hv ⟨n, ts⟩ (by simp) t (by simpa [Alt.tys] using ht))
      vs fun a ha => hv a (by simp [ha])
theorem allWithin_addFieldsWith (hd : ∀ L k a, AllWithin tb K L → (Ty.dsl k a).within tb = true → AllWithin tb K (dsl L k a)) :
    (L : Layout) → AllWithin tb K L → (ts : List (Field Ty)) → (∀ t ∈ ts.map Field.ty, t.within tb = true) →
    AllWithin tb K (addFieldsWith slots dsl L ts)
  | _, h, [], _ => h
  | L, h, ⟨_, t⟩ :: ts, ht => allWithin_addFieldsWith hd _ (allWithin_addTyWith hd L h t (ht t (by simp))) ts
      fun t' h' => ht t' (by simp [h'])
end

end

theorem allWithin_fold {K : Layout} (slots : Ty → Nat) : (fss : List (List Ty)) → (∀ fs ∈ fss, ∀ t ∈ fs, t.within tb = true) →
    (L : Layout) → AllWithin tb K L → AllWithin tb K (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L)
  | [], _, _, h => h
  | fs :: fss, hf, L, h => allWithin_fold slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (allWithin_addTysWith (fun _ _ _ h _ => h) L h fs (hf fs (by simp)))

theorem allWithin_addTys (slots : Ty → Nat) (L : Layout) (hL : AllWithin tb L L)
    (hk : ∀ e, ∀ fs ∈ L.requestFields e, ∀ t ∈ fs, t.within tb = true) (ts : List Ty) (hts : ∀ t ∈ ts, t.within tb = true) :
    AllWithin tb L (addTys slots L ts) := by
  unfold addTys
  refine allWithin_addTysWith ?_ L hL ts hts
  intro L' k a h' hka
  split
  · rename_i e
    show AllWithin tb L (addRequest _ L' e)
    have hf : L'.requestFields e = L.requestFields e := by
      simp [requestFields, externalsOf, ownsOf, h'.2.1, h'.2.2]
    exact allWithin_push (allWithin_fold _ _ (by rw [hf]; exact hk e) L' h') hka _
  · exact h'

end Layout

theorem ty_same_iff (a b : Ty) : (Ty.same a b).isSome = true ↔ a = b :=
  ⟨eq_of_same, fun h => h ▸ Ty_same_self a⟩

theorem externalShapesAt_site {ds : List (String × (ExternalDeclaredV T))} {e : Ty} {P : List (AnySite T)} {sh : ExternalShape T e}
    (h : sh ∈ externalShapesAt ds e P) : sh.onResponse.any ∈ P := by
  simp only [externalShapesAt, List.mem_flatMap] at h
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
  | command | query | ownCommand | ownQuery | topic => simp at hd

theorem mem_eventTys {v : ServiceV T} {Γ : List Ty} {u e : Ty} {s : StructureFreeSite T Γ (.fn [u] (.list e))}
    (h : s.any ∈ reachSites v) : e ∈ eventTys v := by
  unfold eventTys
  rw [mem_dedupBy ty_same_iff]
  exact List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)

theorem kindsOf_fields (v : ServiceV T) :
    (∀ k ∈ (Layout.kindsOf ks v).externals, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isStructureFree = true) ∧
      ∀ k ∈ (Layout.kindsOf ks v).owns, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isStructureFree = true := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [Layout.kindsOf] at hk
    rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter, Bool.and_eq_true] at hk
    exact hk.2
  · simp only [Layout.kindsOf] at hk
    rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter, Bool.and_eq_true] at hk
    exact hk.2

theorem allSorted_ofService (v : ServiceV T) {bnd : BoundsV T Nat v.data} : Layout.AllSorted (Layout.kindsOf ks v) (Layout.ofService ks v bnd) :=
  by
  obtain ⟨hK, hO⟩ := kindsOf_fields v
  exact Layout.allSorted_addTys (stepSlots v bnd (heldColls v) (reachLits v) (reachCaps v))
    { Layout.kindsOf ks v with written := bnd.written } ⟨(fun _ h => nomatch h), rfl, rfl⟩ (fun e fs hfs => by
      simp only [Layout.requestFields, Layout.externalsOf, Layout.ownsOf, List.mem_append, List.mem_map,
        List.mem_filter] at hfs
      rcases hfs with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
      · exact (hK k hk).1
      · exact (hO k hk).1) ((stepTys v ++ reachTys v bnd ++ useTys v (Layout.kindsOf ks v)).filter Ty.sortable)
      (fun t ht => (List.mem_filter.1 ht).2)

theorem sorted_ofService (v : ServiceV T) {bnd : BoundsV T Nat v.data} : SortedLayout (Layout.ofService ks v bnd) := by
  obtain ⟨hK, hO⟩ := kindsOf_fields v
  have hS := allSorted_ofService (ks := ks) (bnd := bnd) v
  exact ⟨hS.1, fun k hk => hK k (hS.2.1 ▸ hk), fun k hk => hO k (hS.2.2 ▸ hk)⟩

theorem stepEnv_ofService {G : List Ty} (defs : Defs T G) {v : ServiceV T} {bnd : BoundsV T Nat v.data}
    (hk : Checked defs.sites v) :
    ∃ senv, StepEnv.of (Layout.ofService ks v bnd) (shapes v) = .ok senv := by
  have hs := stepTys_has (ks := ks) (bnd := bnd) defs hk
  have hoh : (Layout.ofService ks v bnd).Has (.dsl .request [v.event]) := hs _ (by simp [stepTys])
  have hp : (Layout.ofService ks v bnd).Has (pendingTable (shapes v)) := hs _ (by simp [stepTys])
  obtain ⟨⟨dE, nE⟩, hE⟩ := Option.isSome_iff_exists.1 hoh.2
  obtain ⟨⟨dP, nP⟩, hPE⟩ := Option.isSome_iff_exists.1 hp.2.1.2
  replace hPE : (Layout.ofService ks v bnd).find? (pendingEntry (shapes v)) = some (dP, nP) := hPE
  obtain ⟨⟨dT, nT, dtT⟩, hT⟩ := collD_of_has_table hp
  have hee := (stateTysOk_iff.1 hk.stateTysOk).2.2.2.2.1.1
  have hd := defaultT_isSome (t := .dsl .request [v.event])
    (sorted_ofService v) hoh (by simpa [Ty.sorted] using sorted_of_embeddable _ hee)
  change (requestDefault (Layout.ofService ks v bnd) v.event).isSome = true at hd
  obtain ⟨dflt, hdflt⟩ := Option.isSome_iff_exists.1 hd
  have hps : (pendingTable (shapes v)).sorted = true :=
    sorted_of_embeddable _ (embeddable_pending (stateTysOk_iff.1 hk.stateTysOk).2.2.1)
  obtain ⟨pdflt, hpdflt⟩ := Option.isSome_iff_exists.1 (defaultT_isSome (t := pendingEntry (shapes v))
    (sorted_ofService v) hp.2.1 (by simp only [pendingTable, Ty.sorted, Bool.and_eq_true] at hps; exact hps.2))
  obtain ⟨⟨dO, nO⟩, hO⟩ := Option.isSome_iff_exists.1 (ofService_has v bnd (Ty.option (.point .ms))
    (List.mem_filter.2 ⟨List.mem_append_right _ (by simp [useTys]), by decide⟩)).2
  unfold StepEnv.of
  split
  · rw [Found.of_eq (t := Ty.option (.point .ms)) hO]; exact ⟨_, rfl⟩
  all_goals simp_all [pendingTable]

theorem externalShapesAt_mono {ds : List (String × (ExternalDeclaredV T))} {e : Ty} {S S' : List (AnySite T)} (h : ∀ s ∈ S, s ∈ S')
    {sh : ExternalShape T e} (hsh : sh ∈ externalShapesAt ds e S) : sh ∈ externalShapesAt ds e S' := by
  simp only [externalShapesAt, List.mem_flatMap] at hsh ⊢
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
  | command | query | ownCommand | ownQuery | topic => simp at hsh

theorem covers_uses (v : ServiceV T) {bnd : BoundsV T Nat v.data} {S : List (AnySite T)}
    (hP : ∀ s ∈ S, s ∈ reachSites v) (hw : ∀ s ∈ S, (Ty.tuple s.1).within tb = true) :
    Covers tb (Layout.ofService ks v bnd) S v.declared := by
  have hS' := allSorted_ofService (ks := ks) (bnd := bnd) v
  have hE : (Layout.ofService ks v bnd).externals = (Layout.kindsOf ks v).externals := hS'.2.1
  refine ⟨sorted_ofService v, hw, ?_⟩
  intro e sh hsh hs hd
  have hsh := externalShapesAt_mono hP hsh
  rw [hE]
  simp only [Layout.kindsOf]
  rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter, Bool.and_eq_true]
  exact ⟨List.mem_flatMap.2 ⟨e, mem_eventTys (externalShapesAt_site hsh), List.mem_map_of_mem hsh⟩, hs, hd⟩

theorem sends_covered (v : ServiceV T) {bnd : BoundsV T Nat v.data} {r : AnyClosure T} (hr : r ∈ rootFuns v) {S : List (AnySite T)}
    {Hs : List HandleSite} (hS : ∀ s ∈ S, s ∈ r.2.uses sitesC) (hH : ∀ h ∈ Hs, h ∈ r.2.uses handlesC) (hP : ∀ s ∈ S, s ∈ reachSites v) :
    ∀ w ∈ rootSends r, w.Covered (Layout.ofService ks v bnd) S Hs := by
  have hW : (Layout.ofService ks v bnd).owns = (Layout.kindsOf ks v).owns := (allSorted_ofService (bnd := bnd) v).2.2
  intro w hw
  refine ⟨fun n rt e i j hh s hs hso hd => ?_, fun n rt e i o hh s hs hso hd => ?_⟩
  · rw [hW]
    simp only [Layout.kindsOf]
    rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter, Bool.and_eq_true]
    refine ⟨List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, List.mem_flatMap.2 ⟨_, handlesIn_mono hH _ hh, ?_⟩⟩⟩,
      hso, hd⟩
    simp only [ownKeys]
    exact List.mem_map.2 ⟨s, sitesOf_mono (sitesIn_mono hS) hs, rfl⟩
  · rw [hW]
    simp only [Layout.kindsOf]
    rw [mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter, Bool.and_eq_true]
    refine ⟨List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, List.mem_flatMap.2 ⟨_, handlesIn_mono hH _ hh, ?_⟩⟩⟩,
      hso, hd⟩
    simp only [ownKeys]
    have hsP : ∀ x ∈ w.sitesIn S, x ∈ reachSites v := fun x hx => hP x (sitesIn_sub hx)
    exact List.mem_flatMap.2 ⟨e, mem_eventTys (mem_sitesOf.1 (sitesOf_mono hsP hs)),
      List.mem_map.2 ⟨s, sitesOf_mono (sitesIn_mono hS) hs, rfl⟩⟩

theorem handleOk_of_named {s : SpecV T} {v : ServiceV T} (hv : v ∈ s.services) {H : List HandleSite} {h : HandleSite}
    (hm : h ∈ H) (hn : h.Named s) : HandleOk v.declared H h := by
  refine ⟨hm, fun hx => ?_⟩
  simp only [HandleSite.Named, hx, Bool.not_true, Bool.false_or, List.all_eq_true] at hn
  simpa [Declares] using hn v hv


end Tazuna.Smt


namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

variable {ks : Array Ir.DeclKey}

open Tazuna.Ir

variable {tb : Nat}

section
variable {L : Layout} {P P' : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H H' : List HandleSite}

mutual
theorem codeOk_free : (t : Ty) → t.siteAndHandleFree = true → (c : Code L t) → (CodeOk tb L P ds H t c ↔ CodeOk tb L P' ds H' t c)
  | .fn ps r, h, f => by
    simp only [Ty.siteAndHandleFree, Bool.and_eq_true] at h
    simp only [CodeOk]
    constructor
    · intro hf xs hxs ha
      exact sound_mono (hf xs ((codesOk_free ps h.1 xs).2 hxs) ha) fun p hp => (codeOk_free r h.2 p.1).1 hp
    · intro hf xs hxs ha
      exact sound_mono (hf xs ((codesOk_free ps h.1 xs).1 hxs) ha) fun p hp => (codeOk_free r h.2 p.1).2 hp
  | .dsl k a, h, c => by
    cases k <;> simp only [Ty.siteAndHandleFree, Bool.false_eq_true] at h <;>
      (try rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩) <;> simp [CodeOk, DslOk]
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .list _, _, _ | .bag _, _, _
  | .tuple _, _, _ | .adt .., _, _ | .table .., _, _ | .span, _, _ | .bool, _, _ => Iff.rfl
theorem codesOk_free : (ts : List Ty) → Ty.siteAndHandleFrees ts = true → (cs : Codes L ts) →
    (CodesOk tb L P ds H ts cs ↔ CodesOk tb L P' ds H' ts cs)
  | [], _, () => Iff.rfl
  | t :: ts, h, (c, cs) => by
    simp only [Ty.siteAndHandleFrees, Bool.and_eq_true] at h
    simp only [CodesOk]
    exact and_congr (codeOk_free t h.1 c) (codesOk_free ts h.2 cs)
end


theorem sound_free {t : Ty} (h : t.siteAndHandleFree = true) {x : Except EncodeGap (Code L t × Term .bool)}
    (hx : Sound tb (fun p => CodeOk tb L P ds H t p.1) x) : Sound tb (fun p => CodeOk tb L P' ds H' t p.1) x :=
  sound_mono hx fun p hp => (codeOk_free t h p.1).1 hp

end

section
variable {L : Layout} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

def DefsOk (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) {G : List Ty}
    (D : Defs T G) : Prop :=
  (∀ x ∈ D.sites, x ∈ P) ∧ (∀ h ∈ D.handles, HandleOk ds H h)

def SiteOk (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (s : AnySite T) : Prop :=
  (∀ x ∈ ExprAt.sites s.source.defs s.source.body, x ∈ P) ∧ (∀ h ∈ ExprAt.handles s.source.body, HandleOk ds H h) ∧
    DefsOk P ds H s.source.defs

theorem defsOk_init {G : List Ty} {defs : Defs T G} {u0 : Ty} {body : Expr T G [] u0}
    (h : DefsOk P ds H (defs.snoc u0 body)) : DefsOk P ds H defs :=
  ⟨fun x hx => h.1 x (by simp [Defs.sites, Defs.collect, hx]), fun x hx => h.2 x (by simp [Defs.handles, Defs.collect, hx])⟩

theorem siteOk_last {G : List Ty} {defs : Defs T G} {u0 : Ty} {body : Expr T G [] u0}
    (h : DefsOk P ds H (defs.snoc u0 body)) {s : AnySite T} (hs : s ∈ ExprAt.sites defs body) : SiteOk P ds H s := by
  obtain ⟨hG, hD⟩ := inside_defs hs
  have hbs := nested_sites defs body s hs
  have hbh := nested_handles defs body s hs
  obtain ⟨Γ, t, ⟨_, G', D', _, b⟩⟩ := s
  simp only [sitesC, handlesC] at hG hD hbs hbh ⊢
  subst hG
  obtain rfl := eq_of_heq hD
  exact ⟨fun x hx => h.1 x (by simp [Defs.sites, Defs.collect, sitesC, hbs x hx]),
    fun x hx => h.2 x (by simp [Defs.handles, Defs.collect, handlesC, hbh x hx]), defsOk_init h⟩

theorem siteOk_of : {G : List Ty} → (defs : Defs T G) → DefsOk P ds H defs → ∀ s ∈ defs.sites, SiteOk P ds H s
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .snoc defs u0 body, hd, s, h => by
    simp only [Defs.sites, Defs.collect, List.mem_append] at h
    rcases h with h | h
    · exact siteOk_of defs (defsOk_init hd) s h
    · exact siteOk_last hd h

theorem nested_tys : Nested (T := T) tysC := fun D e s hs y hy => by
  obtain ⟨_, _, _, _, _, _, rfl, h⟩ := ExprAt.inside D (Visit.deep_of_head (V := tysV) fun _ _ => rfl) e s hs
  exact h y hy

theorem siteUses_sub : {G : List Ty} → (D : Defs T G) → ∀ s ∈ D.sites, ∀ u ∈ s.source.body.uses tysC s.source.defs,
    u ∈ D.collect tysC
  | [], .nil, _, h, _, _ => nomatch h
  | _ :: _, .snoc defs u0 body, s, h, u, hu => by
    simp only [Defs.sites, Defs.collect, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (siteUses_sub defs s h u hu)
    · obtain ⟨hG, hD⟩ := inside_defs h
      have hn := nested_tys defs body s h
      obtain ⟨Γ, t, ⟨_, G', D', _, _, b⟩⟩ := s
      simp only at hG hD hn hu ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hu
      rcases hu with hu | ⟨w, -, hu⟩
      · exact .inr (hn u hu)
      · exact .inl (Defs.uses_sub tysC _ w.2 u hu)

theorem envCodes_sound {caps : List (Ty × Nat)}
    (hc : ∀ u, u.isStructureFree = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (Γ : List Ty) → (hd : Ty.isStructureFrees Γ = true) → (hf : Ty.holdsFns Γ = false) → (ρ : Ty.dens T Γ) →
    (∀ u ∈ Γ, Avail tb L u) → (∀ p ∈ Ty.sizesVs Γ ρ, p ∈ caps) →
    Sound tb (fun σ => envCodes L Γ hd hf ρ = .ok σ) (envCodes L Γ hd hf ρ)
  | [], _, _, (), _, _ => rfl
  | t :: Γ, hd, hf, (x, xs), ha, hs => by
    have ih := envCodes_sound hc Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs (fun u hu => ha u (by simp [hu]))
      fun p hp => hs p (by simp [Ty.sizesVs, hp])
    cases hy : embedT L t x with
    | none =>
      have hw := embedT_eq_none.1 hy
      by_cases hst : t.sorted = true
      · have hh := ha t (by simp) hst
        have he := (embed_iff t hh (embeddable_of_sorted t hst (isStructureFrees_cons hd).1) x).2
          (fitsV_of_sizes hc t hh (isStructureFrees_cons hd).1 x fun p hp => hs p (by simp [Ty.sizesVs, hp]))
        simp [hw] at he
      · simp [envCodes, hy, need, bind, Except.bind, Sound, lacks, hst, EncodeGap.isLayout, EncodeGap.within,
          Unencodable.within, (ha t (by simp)).within]
    | some w =>
      cases hcs : envCodes L Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs with
      | error r => rw [hcs] at ih; simp [envCodes, hy, hcs, need, bind, Except.bind, Sound]; exact ih
      | ok cs => simp [envCodes, hy, hcs, need, bind, Except.bind, Sound, pure, Except.pure]

theorem envCodes_ok : (Γ : List Ty) → (hd : Ty.isStructureFrees Γ = true) → (hf : Ty.holdsFns Γ = false) → (ρ : Ty.dens T Γ) →
    (σ : Codes L Γ) → envCodes L Γ hd hf ρ = .ok σ → (∀ u ∈ Γ, Avail tb L u) → CodesOk tb L P ds H Γ σ
  | [], _, _, (), (), _, _ => trivial
  | t :: Γ, _, _, (x, xs), (c, cs), h, ha => by
    obtain ⟨w, -, hc, hcs⟩ := envCodes_cons h
    exact ⟨codeOk_ofSorted? (hc) (ha t (by simp)), envCodes_ok Γ _ _ xs _ hcs fun u hu => ha u (by simp [hu])⟩

theorem AnySite.code_sound (hC : Covers tb L P ds) (s : AnySite T) (hu : UsesOk tb L P ds H s.source.defs s.source.body)
    (hw : ∀ x ∈ s.source.body.uses sendsC s.source.defs, x.Covered L P H) (σ : Codes L s.1)
    (hσ : CodesOk tb L P ds H s.1 σ) : Sound tb (fun p => CodeOk tb L P ds H s.t p.1) (s.source.code L σ) :=
  encode_sound s.source.defs (s.source.defs.encode L) hC s.source.body σ hσ ⟨fun u h => hu.1 u (List.mem_append_left _ h),
    fun x h => hu.2.1 x (List.mem_append_left _ h), fun h hm => hu.2.2 h (List.mem_append_left _ hm),
    fun x hx => hw x (List.mem_append_left _ hx), globs_of_uses hC hu hw⟩

theorem usesSites_of_defsOk {G Γ : List Ty} {t : Ty} {D : Defs T G} {e : Expr T G Γ t} (hD : DefsOk P ds H D)
    (hs : ∀ x ∈ ExprAt.sites D e, x ∈ P) : ∀ x ∈ e.uses sitesC D, x ∈ P := by
  intro x hx
  simp only [ExprAt.uses, ExprAt.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨i, -, hx⟩
  · exact hs x hx
  · exact hD.1 x (Defs.uses_sub sitesC D i.2 x hx)

theorem usesOk_of_siteOk {s : AnySite T} (h : SiteOk P ds H s)
    (ht : ∀ u ∈ s.source.body.uses tysC s.source.defs, Avail tb L u) : UsesOk tb L P ds H s.source.defs s.source.body := by
  refine ⟨ht, usesSites_of_defsOk h.2.2 h.1, fun x hx => ?_⟩
  simp only [ExprAt.uses, ExprAt.usesWith, handlesC, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨i, -, hx⟩
  · exact h.2.1 x hx
  · exact h.2.2.2 x (Defs.uses_sub handlesC _ i.2 x hx)

end

theorem defsOk_spec (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) :
    DefsOk c.P v.declared c.program.defs.handles c.program.defs :=
  ⟨fun _ h => h, fun h hm => handleOk_of_named hv hm (c.handles h hm)⟩

theorem sites_spec (c : CheckedSpec T) {v : ServiceV T} (hv : v ∈ c.spec.services) :
    ∀ s ∈ c.P, SiteOk c.P v.declared c.program.defs.handles s :=
  siteOk_of c.program.defs (defsOk_spec c hv)

theorem site_within (c : CheckedSpec T) {s : AnySite T} (hs : s ∈ c.P) :
    ∀ u ∈ s.1 ++ s.source.body.uses tysC s.source.defs, u.within T.length = true := by
  intro u hu
  rcases List.mem_append.1 hu with hu | hu
  · exact Ty.within_tuple.1 (c.tys.sites s hs) u hu
  · exact c.tys.nodes u (siteUses_sub _ s hs u hu)

theorem avail_scope {v : ServiceV T} {bnd : BoundsV T Nat v.data} {r : AnyClosure T}
    (hr : r ∈ scopeFuns v bnd) : ∀ u ∈ r.2.Γ ++ r.2.uses tysC, u.within tb = true → Avail tb (Layout.ofService ks v bnd) u :=
  fun u hu hw => ⟨hw, fun hs => ofService_has v bnd u
    (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ (by unfold reachTys; exact List.mem_flatMap.2 ⟨r, hr, hu⟩)),
      sortable_of_sorted u hs⟩)⟩

theorem root_scope {v : ServiceV T} {bnd : BoundsV T Nat v.data} {r : AnyClosure T} (hr : r ∈ rootFuns v) :
    r ∈ scopeFuns v bnd := List.mem_append_left _ hr

def SiteCodeOk (tb : Nat) (L : Layout) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T))) (H : List HandleSite) (s : AnySite T) :
    Prop :=
  ∀ σ : Codes L s.1, CodesOk tb L P ds H s.1 σ → Sound tb (fun p => CodeOk tb L P ds H s.t p.1) (s.source.code L σ)

section
variable {v : ServiceV T}

theorem root_apply : v.apply.any ∈ rootFuns v := by simp [rootFuns]

theorem root_invariants : ∀ r ∈ v.invariants, r.holds.any ∈ rootFuns v := fun r hr => by
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact .inr (.inl ⟨r, hr, rfl⟩)

theorem root_command {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    (∀ r ∈ x.validates, r.holds.any ∈ rootFuns v) ∧ x.decide.any ∈ rootFuns v ∧ (∀ r ∈ x.ensures, r.holds.any ∈ rootFuns v) := by
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inl ⟨x, hx, .inl ⟨r, hr, rfl⟩⟩)), .inr (.inr (.inl ⟨x, hx, .inr (.inl rfl)⟩)),
    fun r hr => .inr (.inr (.inl ⟨x, hx, .inr (.inr ⟨r, hr, rfl⟩)⟩))⟩

theorem root_query {q : QueryV T v.data v.caller} (hq : q ∈ v.queries) :
    (∀ r ∈ q.validates, r.holds.any ∈ rootFuns v) ∧ q.resolve.any ∈ rootFuns v := by
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inr (.inl ⟨q, hq, .inl ⟨r, hr, rfl⟩⟩))), .inr (.inr (.inr (.inl ⟨q, hq, .inr rfl⟩)))⟩

theorem root_ownCommand {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    (∀ r ∈ x.validates, r.holds.any ∈ rootFuns v) ∧ x.decide.any ∈ rootFuns v ∧ (∀ r ∈ x.ensures, r.holds.any ∈ rootFuns v) := by
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inr (.inr (.inl ⟨x, hx, .inl ⟨r, hr, rfl⟩⟩)))),
    .inr (.inr (.inr (.inr (.inl ⟨x, hx, .inr (.inl rfl)⟩)))),
    fun r hr => .inr (.inr (.inr (.inr (.inl ⟨x, hx, .inr (.inr ⟨r, hr, rfl⟩)⟩))))⟩

theorem root_ownQuery {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    (∀ r ∈ q.validates, r.holds.any ∈ rootFuns v) ∧ q.resolve.any ∈ rootFuns v := by
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inr (.inr (.inr (.inl ⟨q, hq, .inl ⟨r, hr, rfl⟩⟩))))),
    .inr (.inr (.inr (.inr (.inr (.inl ⟨q, hq, .inr rfl⟩)))))⟩

theorem root_machine {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    m.instances.any ∈ rootFuns v ∧ m.on.any ∈ rootFuns v ∧ (∀ t ∈ m.timers, t.due.any ∈ rootFuns v) ∧
      (∀ r ∈ m.invariants, r.holds.any ∈ rootFuns v) ∧ m.entry.any ∈ rootFuns v := by
  have hin : ∀ u ∈ [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++
      RuleV.anys m.invariants ++ [m.entry.any], u ∈ rootFuns v := fun u hu => by
    unfold rootFuns
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2
      (.inr (List.mem_flatMap.2 ⟨m, hm, hu⟩))))))))
  exact ⟨hin _ (by simp), hin _ (by simp),
    fun t ht => hin _ (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2
      ⟨t, by rw [Option.mem_def] at ht; simp [ht], rfl⟩))))))),
    fun r hr => hin _ (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2 ⟨r, hr, rfl⟩))))),
    hin _ (by simp)⟩

theorem root_reaction {x : ReactionV T v.data v.event} (hx : x ∈ v.reactions) : x.react.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩)))))))

theorem root_subscribe {x : SubscriptionV T String v.event} (hx : x ∈ v.subscriptions) : x.wrap.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩))))))))

theorem root_deadline {r : DeadlineV T Nat v.data v.event} (hr : r ∈ v.deadlines) :
    r.after.any ∈ rootFuns v ∧ r.then_.any ∈ rootFuns v ∧ r.at_.any ∈ rootFuns v := by
  simp only [rootFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inl rfl⟩)))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inl rfl)⟩)))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inr rfl)⟩))))))))⟩

end

variable {L : Layout} in
theorem AnySite.code_ofService (c : CheckedSpec T) {v : ServiceV T} {bnd : BoundsV T Nat v.data} (s : AnySite T)
    (h : SiteOk c.P v.declared c.program.defs.handles s) (hsP : s ∈ c.P) {r : AnyClosure T} (hr : r ∈ rootFuns v)
    (hT : ∀ u ∈ s.source.body.uses tysC s.source.defs, u ∈ r.2.uses tysC) (hS : ∀ x ∈ s.source.body.uses sitesC s.source.defs, x ∈ r.2.uses sitesC)
    (hH : ∀ x ∈ s.source.body.uses handlesC s.source.defs, x ∈ r.2.uses handlesC) (hW : ∀ x ∈ s.source.body.uses sendsC s.source.defs, x ∈ rootSends r)
    (hfree : s.t.siteAndHandleFree = true) (σ : Codes (Layout.ofService ks v bnd) s.1)
    (hσ : CodesOk (T.length + 1) (Layout.ofService ks v bnd) (s.source.body.uses sitesC s.source.defs) v.declared
      (s.source.body.uses handlesC s.source.defs) s.1 σ) :
    Sound (T.length + 1) (fun p => CodeOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles s.t p.1)
      (s.source.code (Layout.ofService ks v bnd) σ) := by
  have hrS : ∀ x ∈ s.source.body.uses sitesC s.source.defs, x ∈ reachSites v :=
    fun x hx => by unfold reachSites; exact List.mem_flatMap.2 ⟨r, hr, hS x hx⟩
  have hu := usesOk_of_siteOk (L := Layout.ofService ks v bnd) h
    (fun u hu => avail_scope (root_scope hr) u (List.mem_append_right _ (hT u hu))
      (Ty.within_mono (Nat.le_succ _) u (site_within c hsP u (List.mem_append_right _ hu))))
  have hC := covers_uses (ks := ks) (bnd := bnd) v hrS fun x hx => Ty.within_mono (Nat.le_succ _) _ (c.tys.sites x (usesSites_of_defsOk h.2.2 h.1 x hx))
  have hw := sends_covered (ks := ks) (bnd := bnd) v hr hS hH hrS
  exact sound_free hfree (AnySite.code_sound hC s ⟨hu.1, fun _ h => h, fun x hx => ⟨hx, (hu.2.2 x hx).2⟩⟩
    (fun x hx => hw x (hW x hx)) σ hσ)

theorem StructureFreeSite.code_ofService (c : CheckedSpec T) {v : ServiceV T} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
    {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) (hs : s.any ∈ c.P)
    (hr : ∃ r ∈ rootFuns v, s.any ∈ r.2.uses sitesC) :
    SiteCodeOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles s.any :=
    fun σ hσ => by
  obtain ⟨r, hr, hsr⟩ := hr
  exact AnySite.code_ofService c _ (sites_spec c hv _ hs) hs hr (ExprAt.uses_closed nested_tys hsr)
    (ExprAt.uses_closed nested_sites hsr)
    (ExprAt.uses_closed nested_handles hsr) (fun x hx => List.mem_append_right _ (List.mem_flatMap.2 ⟨⟨Γ, t, s⟩, mem_structureFreeSites.2 hsr, hx⟩))
    (siteAndHandleFree_of_isStructureFree _ s.ht) σ ((codesOk_free Γ (siteAndHandleFrees_of_isStructureFree _ s.hΓ) σ).1 hσ)

theorem _root_.Tazuna.Ir.Closure.code_ofService (c : CheckedSpec T) {v : ServiceV T} {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services) {t : Ty} (f : Closure T t) (hf : f.asSite ∈ c.P) (hr : f.any ∈ rootFuns v)
    (hfree : t.siteAndHandleFree = true) :
    Sound (T.length + 1) (fun p => CodeOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles t p.1)
      (f.code (Layout.ofService ks v bnd)) := by
  have h := sites_spec c hv _ hf
  unfold Closure.code
  have hs : ∀ p ∈ Ty.sizesVs f.Γ (Ty.up _ f.source.hΓ f.env), p ∈ reachCaps v := fun p hp => by
    unfold reachCaps; exact List.mem_flatMap.2 ⟨f.any, hr, hp⟩
  exact sound_bind (envCodes_sound (caps_le_ofService v bnd) _ _ _ _
      (fun u hu => avail_scope (root_scope hr) u (List.mem_append_left _ hu)
        (Ty.within_mono (Nat.le_succ _) u (site_within c hf u (List.mem_append_left _ hu)))) hs) fun σ hσ =>
    AnySite.code_ofService c _ h hf hr
    (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun x hx => List.mem_append_left _ hx) hfree σ
    (envCodes_ok _ _ _ _ σ hσ fun u hu => avail_scope (root_scope hr) u (List.mem_append_left _ hu)
      (Ty.within_mono (Nat.le_succ _) u (site_within c hf u (List.mem_append_left _ hu))))

theorem Fun.code_ofService (c : CheckedSpec T) {v : ServiceV T} {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services)
    {t : Ty} (f : Fun T t) (hf : f.asSite ∈ c.P) (hr : f.any ∈ rootFuns v) :
    Sound (T.length + 1) (fun p => CodeOk (T.length + 1) (Layout.ofService ks v bnd) c.P v.declared c.program.defs.handles t p.1)
      (f.code (Layout.ofService ks v bnd)) :=
  f.toClosure.code_ofService c hv hf hr (siteAndHandleFree_of_isStructureFree t f.ht)

end Tazuna.Smt
