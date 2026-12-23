import Tazuna.Smt.NoGap

namespace Tazuna.Smt

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir

namespace LayoutTypes
variable {T : TypeTable}

/-- Every type of `L` has a sort under the table `T`. -/
def AllSorted (L : LayoutTypes) (T : TypeTable) : Prop := ∀ p ∈ L.types, p.1.sorted T = true

theorem allSorted_push {L : LayoutTypes} (h : AllSorted L T) {t : Ty} (ht : t.sorted T = true) (n : Nat) :
    AllSorted (L.push t n) T := by
  unfold push; split
  · exact h
  · refine fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact h p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

theorem sortables_mem : {ts : List Ty} → Ty.sortables T ts = true → ∀ t ∈ ts, t.sortable T = true
  | _ :: _, h, _, .head _ => by simp only [Ty.sortables, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, t, .tail _ ht => by simp only [Ty.sortables, Bool.and_eq_true] at h; exact sortables_mem h.2 t ht

section
variable {slots : Ty → Nat} {dsl : LayoutTypes → Dsl → List Ty → LayoutTypes}

theorem allSorted_addTyWith (hd : ∀ L k a, AllSorted L T → (Ty.dsl k a).sortable T = true → AllSorted (dsl L k a) T) :
    (L : LayoutTypes) → AllSorted L T → (t : Ty) → t.sortable T = true → AllSorted (addTyWith slots dsl T L t) T
  | L, h, .tuple ts, ht => by
    have hs : Ty.sorteds T ts = true := by simpa [Ty.sortable] using ht
    have hm : ∀ u ∈ ts, u.sorted T = true := by simpa [Ty.sorteds_iff] using hs
    rw [addTyWith_tuple]
    exact allSorted_push (foldlMem_inv (P := (AllSorted · T)) ts L _
      (fun u hu L h => allSorted_addTyWith hd L h u (sortable_of_sorted u (hm u hu))) h) (by simpa using hs) _
  | L, h, .adt i a, ht => by
    have hs : (Ty.adt i a).sorted T = true := by simpa [Ty.sortable] using ht
    have hm : ∀ v ∈ TypeDecl.altsAt T i a, ∀ u ∈ v.tys, u.sorted T = true := by simpa using hs
    rw [addTyWith_adt]
    exact allSorted_push (foldlMem_inv (P := (AllSorted · T)) _ L _ (fun v hv L h =>
      foldlMem_inv (P := (AllSorted · T)) v.tys L _
        (fun u hu L h => allSorted_addTyWith hd L h u (sortable_of_sorted u (hm v hv u hu))) h) h) hs _
  | L, h, .id, _ => by rw [addTyWith]; exact allSorted_push h (by simp) _
  | L, h, .list t, ht => by
    have hs : t.sorted T = true := by simpa [Ty.sortable] using ht
    rw [addTyWith]
    exact allSorted_push (allSorted_push (allSorted_addTyWith hd L h t (sortable_of_sorted t hs))
      (by simp [hs]) _) (by simpa using hs) _
  | L, h, .bag t, ht => by
    have hs : t.sorted T = true := by simpa [Ty.sortable] using ht
    rw [addTyWith]
    exact allSorted_push (allSorted_push (allSorted_addTyWith hd L h t (sortable_of_sorted t hs))
      (by simp [hs]) _) (by simpa using hs) _
  | L, h, .table k v, ht => by
    have hs : k.sorted T = true ∧ v.sorted T = true := by simpa [Ty.sortable] using ht
    rw [addTyWith]
    exact allSorted_push (allSorted_push (allSorted_addTyWith hd _ (allSorted_addTyWith hd L h k
      (sortable_of_sorted k hs.1)) v (sortable_of_sorted v hs.2))
      (by simp [hs]) _) (by simp [hs]) _
  | L, h, .fn ps r, ht => by
    simp only [Ty.sortable, Bool.and_eq_true] at ht
    rw [addTyWith_fn]
    exact allSorted_addTyWith hd _ (foldlMem_inv (P := (AllSorted · T)) ps L _
      (fun u hu L h => allSorted_addTyWith hd L h u (sortables_mem ht.1 u hu)) h) r ht.2
  | L, h, .dsl k a, ht => by rw [addTyWith]; exact hd L k a h ht
  | _, h, .int, _ | _, h, .str, _ | _, h, .point _, _ | _, h, .param _, _ | _, h, .span, _ | _, h, .bool, _ => by
    rw [addTyWith]; exact h
termination_by _ _ t => t.size T

theorem allSorted_addTysWith (hd : ∀ L k a, AllSorted L T → (Ty.dsl k a).sortable T = true → AllSorted (dsl L k a) T)
    (L : LayoutTypes) (h : AllSorted L T) (ts : List Ty) (ht : ∀ t ∈ ts, t.sortable T = true) :
    AllSorted (addTysWith slots dsl T L ts) T :=
  foldlMem_inv (P := (AllSorted · T)) ts L _ (fun u hu L h => allSorted_addTyWith hd L h u (ht u hu)) h

end

theorem allSorted_fold (slots : Ty → Nat) : (fss : List (List Ty)) → (∀ fs ∈ fss, Ty.sorteds T fs = true) →
    (L : LayoutTypes) → AllSorted L T → AllSorted (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L) T
  | [], _, _, h => h
  | fs :: fss, hf, L, h => allSorted_fold slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (allSorted_addTysWith (fun _ _ _ h _ => h) L h fs fun t ht =>
        sortable_of_sorted t (by have := hf fs (by simp); simp only [Ty.sorteds_iff] at this; exact this t ht))

theorem allSorted_addTys (slots : Ty → Nat) (F : Ty → List (List Ty)) (L : LayoutTypes) (hL : AllSorted L T)
    (hk : ∀ e, ∀ fs ∈ F e, Ty.sorteds T fs = true) (ts : List Ty) (hts : ∀ t ∈ ts, t.sortable T = true) :
    AllSorted (addTys slots F T L ts) T := by
  unfold addTys
  refine allSorted_addTysWith ?_ L hL ts hts
  intro L' k a h' hka
  split
  · rename_i e
    exact allSorted_push (allSorted_fold _ _ (hk e) L' h') (by simpa [Ty.sortable] using hka) _
  · exact h'

end LayoutTypes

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
    {S : List (AnySite T)} (h : s.any ∈ S) : e ∈ eventTys v S := by
  rw [mem_dedupBy ty_same_iff]
  exact List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)

theorem Layout.external_mem_kindsOf {v : ServiceV T} {lf : LayoutFacts v} {e : Ty} {k : ExternalKind T e} :
    ⟨e, .external k⟩ ∈ (Layout.kindsOf lf).requests ↔
      (e ∈ eventTys v (reachSites lf.uses v) ∧
        ∃ sh ∈ externalShapesAt v.declared e (reachSites lf.uses v), sh.toExternalKind = k) ∧
      Ty.sorteds lf.table k.fields = true := by
  have h : ⟨e, .external k⟩ ∈ (Layout.kindsOf lf).requests ↔
      ⟨e, k⟩ ∈ Layout.externalKinds lf (eventTys v (reachSites lf.uses v)) (reachSites lf.uses v) := by
    simp only [Layout.kindsOf, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨x, hx, he⟩ | ⟨x, -, he⟩) <;> cases he
      exact hx
    · exact fun h => .inl ⟨_, h, rfl⟩
  rw [h, mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter, List.mem_flatMap]
  refine and_congr_left fun _ => ⟨?_, fun ⟨he, sh, hsh, hk⟩ => ⟨e, he, List.mem_map.2 ⟨sh, hsh, by rw [hk]⟩⟩⟩
  rintro ⟨e', he, hk⟩
  obtain ⟨sh, hsh, hk⟩ := List.mem_map.1 hk
  cases hk
  exact ⟨he, sh, hsh, rfl⟩

theorem Layout.own_mem_kindsOf {v : ServiceV T} {lf : LayoutFacts v} {e : Ty} {k : OwnKind T e} :
    ⟨e, .own k⟩ ∈ (Layout.kindsOf lf).requests ↔
      (∃ r ∈ rootFuns v, ∃ w ∈ r.2.row lf.uses.sends.1, ∃ h ∈ w.handlesIn (r.2.row lf.uses.handles.1),
        ⟨e, k⟩ ∈ handleKinds (eventTys v (reachSites lf.uses v)) (w.sitesIn (r.2.row lf.uses.sites.1)) h) ∧
      Ty.sorteds lf.table k.fields = true := by
  have h : ⟨e, .own k⟩ ∈ (Layout.kindsOf lf).requests ↔
      ⟨e, k⟩ ∈ Layout.ownKinds lf ((rootFuns v).flatMap fun r => (r.2.row lf.uses.sends.1).flatMap
        (SendSite.kinds (eventTys v (reachSites lf.uses v)) (r.2.row lf.uses.sites.1) (r.2.row lf.uses.handles.1))) := by
    simp only [Layout.kindsOf, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨x, -, he⟩ | ⟨x, hx, he⟩) <;> cases he
      exact hx
    · exact fun h => .inr ⟨_, h, rfl⟩
  rw [h, mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter]
  simp only [List.mem_flatMap, SendSite.kinds]

/-- The handle is one that the kind's requests are made of. -/
def _root_.Tazuna.Ir.OwnKind.NamedBy {e : Ty} (h : HandleSite) : OwnKind T e → Prop
  | .command n i j _ _ => ∃ r, h = .ownCommand n r e i j
  | .query n i o _ _ => ∃ r, h = .ownQuery n r i o

/-- The service has the kind's command or query. -/
def _root_.Tazuna.Ir.OwnKind.Listed (v : ServiceV T) {e : Ty} : OwnKind T e → Prop
  | .command n i j _ _ => ∃ x ∈ v.ownCommands, x.handle = n ∧ x.payload = i ∧ x.rejection = j
  | .query n i o _ _ => ∃ q ∈ v.ownQueries, q.handle = n ∧ q.payload = i ∧ q.result = o

theorem of_mem_handleKinds {es : List Ty} {P : List (AnySite T)} {h : HandleSite} {e : Ty} {k : OwnKind T e}
    (hk : ⟨e, k⟩ ∈ handleKinds es P h) : k.NamedBy h ∧ k.site ∈ P := by
  unfold handleKinds at hk
  split at hk
  · split at hk
    · obtain ⟨s, hs, he⟩ := List.mem_map.1 hk
      cases he
      exact ⟨⟨_, rfl⟩, mem_sitesOf.1 hs⟩
    · cases hk
  · split at hk
    · obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨s, hs, he⟩ := List.mem_map.1 hk
      cases he
      exact ⟨⟨_, rfl⟩, mem_sitesOf.1 hs⟩
    · cases hk
  · cases hk

theorem kindsOf_sorted {v : ServiceV T} (lf : LayoutFacts v) :
    ∀ k ∈ (Layout.kindsOf lf).requests, Ty.sorteds lf.table k.2.fields = true
  | ⟨_, .external _⟩, hk => (Layout.external_mem_kindsOf.1 hk).2
  | ⟨_, .own _⟩, hk => (Layout.own_mem_kindsOf.1 hk).2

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

/-- An external kind's fields are within the spec's table: the declared payload and the sites' captured types. -/
theorem externalShapesAt_within (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) {S : List (AnySite T)}
    {e : Ty} {sh : ExternalShape T e} (hsh : sh ∈ externalShapesAt v.declared e S) :
    ∀ t ∈ sh.fields, t.within T.has = true := by
  have hw := c.within v hv
  have hp : sh.payload.within T.has = true := by
    simp only [externalShapesAt, List.mem_flatMap] at hsh
    obtain ⟨⟨x, d⟩, hd, hsh⟩ := hsh
    have hdw := hw.declared _ hd
    cases d with
    | externalCommand n i o j =>
      obtain ⟨⟨aΓ, a⟩, -, hs⟩ := List.mem_filterMap.1 hsh
      split at hs <;> cases hs
      exact hdw.1
    | externalQuery n i o f =>
      obtain ⟨s, -, hsh⟩ := List.mem_flatMap.1 hsh
      obtain ⟨⟨aΓ, a⟩, -, hs⟩ := List.mem_filterMap.1 hsh
      split at hs <;> cases hs
      exact hdw.1
    | command | query | ownCommand | ownQuery | topic => simp at hsh
  intro t ht
  simp only [ExternalKind.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact hp
  · rcases sh.ensures.capturedΓ_cases with he | ⟨s, -, he⟩ <;> simp only [ExternalKind.ensuresΓ] <;> rw [he]
    · simp
    · exact s.2.site.captures.within
  · exact sh.onResponse.site.captures.within

/-- What a service's function sends to the service itself is one of the service's own commands or queries. -/
theorem sent_own (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) {r : AnyClosure T}
    (hr : r ∈ rootFuns v) {U : ProgramUses T} {w : SendSite T} (hw : w ∈ r.2.row U.sends.1) {h : HandleSite}
    (hh : h ∈ w.handlesIn (r.2.row U.handles.1)) {e : Ty} : {k : OwnKind T e} → k.NamedBy h → k.Listed v := by
  rw [U.eq] at hw hh
  have hl := (c.checked v hv).sends h (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨w, hw, hh⟩⟩)
  rintro (_ | _) ⟨_, rfl⟩ <;> simp only [ServiceIn.lists] at hl <;> obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 hl
  · exact ⟨x, hx, HandleSite.names_ownCommand.1 hp⟩
  · exact ⟨x, hx, HandleSite.names_ownQuery.1 hp⟩

theorem sent_own_within (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) {r : AnyClosure T}
    (hr : r ∈ rootFuns v) {U : ProgramUses T} {w : SendSite T} (hw : w ∈ r.2.row U.sends.1) {h : HandleSite}
    (hh : h ∈ w.handlesIn (r.2.row U.handles.1)) {e : Ty} {k : OwnKind T e} (hk : k.NamedBy h) :
    ∀ t ∈ k.fields, t.within T.has = true := by
  have hx := sent_own c hv hr hw hh hk
  have hp : k.payload.within T.has = true := by
    cases k <;> obtain ⟨x, hx, -, rfl, -⟩ := hx
    · exact ((c.within v hv).ownCommand hx).1
    · exact ((c.within v hv).ownQuery hx).1
  intro t ht
  simp only [OwnKind.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact hp
  · exact k.site.site.captures.within

/-- The fields of the service's kinds are within the spec's table. -/
theorem kindsOf_within (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) (lf : LayoutFacts v) :
    ∀ k ∈ (Layout.kindsOf lf).requests, ∀ t ∈ k.2.fields, t.within T.has = true
  | ⟨_, .external _⟩, hk => by
    obtain ⟨⟨-, sh, hsh, rfl⟩, -⟩ := Layout.external_mem_kindsOf.1 hk
    exact externalShapesAt_within c hv hsh
  | ⟨_, .own _⟩, hk => by
    obtain ⟨⟨r, hr, w, hw, h, hh, hk⟩, -⟩ := Layout.own_mem_kindsOf.1 hk
    exact sent_own_within c hv hr hw hh (of_mem_handleKinds hk).1

/-- The service's layout is sorted under its layout table (and so under the spec's, `SortedLayout.pull`). -/
theorem sorted_ofService (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data} :
    SortedLayout (Layout.ofService lf bnd) lf.table where
  types := LayoutTypes.allSorted_addTys _ _ {} (fun _ h => absurd h List.not_mem_nil)
    (fun e fs hfs => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hfs
      exact kindsOf_sorted lf _ (Layout.mem_requestsOf.1 hk))
    _ fun t ht => (List.mem_filter.1 ht).2
  requests k hk := by
    have hs := k.2.hfields
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_iff] at hs ⊢
    exact ⟨kindsOf_sorted lf k hk, fun t ht => lf.isStructureFree_push (kindsOf_within c hv lf k hk t ht) (hs t ht)⟩

theorem stepEnv_ofService (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) {bnd : BoundsV T Nat v.data}
    {W' : NodeRef → Prop} (lf : LayoutFacts v) {t : TermTable} :
    GapsOk W' (StepEnv.of (Layout.ofService lf bnd) lf (t := t)) := by
  have hk := c.checked v hv
  have hs := stepTys_has (bnd := bnd) hk lf
  have hL := sorted_ofService (bnd := bnd) c hv lf
  have hoh : (Layout.ofService lf bnd).Has lf.table (.dsl .request [v.event]) := hs _ (by simp [stepTys])
  have hp : (Layout.ofService lf bnd).Has lf.table pendingTable := hs _ (by simp [stepTys])
  obtain ⟨⟨dE, nE⟩, hE⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_dsl.1 hoh).2
  have hpt := LayoutTypes.HasWith_table.1 hp
  obtain ⟨⟨dP, nP⟩, hPE⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_adt.1 hpt.2.1).2
  replace hPE : (Layout.ofService lf bnd).find? pendingEntry = some (dP, nP) := hPE
  obtain ⟨⟨dT, nT, dtT⟩, hT⟩ := collD_of_has_table hp
  obtain ⟨⟨her, -⟩, -, hep, ⟨hee, -⟩, -⟩ := stateTysOk_iff.1 hk.stateTysOk
  have hd := defaultT_isSome (t := .dsl .request [v.event]) (lf.sortedLayout_pull hL) (lf.has_pull hoh)
    (by simpa using sorted_of_embeddable _ hee)
  rw [G.defaultT, G.defaultWith] at hd
  have hpd := defaultT_isSome (t := pendingEntry) hL hpt.2.1
    (sorted_of_embeddable _ (lf.entry_embeddable fun t ht => (hep t ht).1))
  obtain ⟨⟨dO, nO⟩, hO⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_adt.1 (ofService_has lf bnd (Ty.option (.point .ms))
    (List.mem_filter.2 ⟨List.mem_append_right _ (by simp [useTys]), by simp [Ty.sortable, Ty.option]⟩))).2
  unfold StepEnv.of
  split
  · exact soundG_bind (soundG_orGap hd) fun _ _ _ => soundG_bind (soundG_orGap hpd) fun _ _ _ =>
      soundG_look (P := fun _ => True) (by rw [Found.of_eq (t := Ty.option (.point .ms)) hO]; trivial) fun _ _ _ => soundG_pure trivial
  all_goals simp_all [pendingTable]

/-- The layout covers the external kinds of the sites `S`. A kind the spec's table sorts is sorted under the layout's too,
since its fields are within the spec's table (`Ty.sorted_push`). -/
theorem covers_uses (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services) (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data} {S : List (AnySite T)}
    (hP : ∀ s ∈ S, s ∈ reachSites lf.uses v) :
    Covers (Layout.ofService lf bnd) S v.declared where
  sorted := lf.sortedLayout_pull (sorted_ofService c hv lf)
  requests _ sh hsh hs :=
    have hsh' := externalShapesAt_mono hP hsh
    Layout.external_mem_kindsOf.2 ⟨⟨mem_eventTys (externalShapesAt_site hsh'), sh, hsh', rfl⟩, lf.sorteds_push (externalShapesAt_within c hv hsh) hs⟩

theorem sends_covered (c : CheckedSpec T W) {v : ServiceV T} {lf : LayoutFacts v} (hv : v ∈ c.spec.services)
    {bnd : BoundsV T Nat v.data}
    {r : AnyClosure T} (hr : r ∈ rootFuns v) {S : List (AnySite T)}
    {Hs : List HandleSite} (hS : ∀ s ∈ S, s ∈ r.2.row lf.uses.sites.1) (hH : ∀ h ∈ Hs, h ∈ r.2.row lf.uses.handles.1)
        (hP : ∀ s ∈ S, s ∈ reachSites lf.uses v) :
    ∀ w ∈ r.2.row lf.uses.sends.1, w.CoversEntry (Layout.ofService lf bnd) S Hs := by
  intro w hw
  have mem : ∀ {e : Ty} {k : OwnKind T e} {h : HandleSite}, h ∈ w.handlesIn Hs → k.NamedBy h →
      ⟨e, k⟩ ∈ handleKinds (eventTys v (reachSites lf.uses v)) (w.sitesIn (r.2.row lf.uses.sites.1)) h →
      Ty.sorteds T k.fields = true → ⟨e, .own k⟩ ∈ (Layout.ofService lf bnd).requests := fun hh hn hk hs =>
    have hh := handlesIn_mono hH _ hh
    Layout.own_mem_kindsOf.2 ⟨⟨r, hr, w, hw, _, hh, hk⟩, lf.sorteds_push (sent_own_within c hv hr hw hh hn) hs⟩
  refine ⟨fun n rt e i j hh s hs hi hso => mem hh ⟨_, rfl⟩ ?_ hso, fun n rt e i o hh s hs hi hso => mem hh ⟨_, rfl⟩ ?_ hso⟩
  · simp only [handleKinds, hi, ↓reduceDIte]
    exact List.mem_map.2 ⟨s, sitesOf_mono (sitesIn_mono hS) hs, rfl⟩
  · simp only [handleKinds, hi, ↓reduceDIte]
    exact List.mem_flatMap.2 ⟨e, mem_eventTys (mem_sitesOf.1 (sitesOf_mono (fun x hx => hP x (sitesIn_sub hx)) hs)),
      List.mem_map.2 ⟨s, sitesOf_mono (sitesIn_mono hS) hs, rfl⟩⟩

theorem handleOk_of_named {s : SpecV T} {v : ServiceV T} (hv : v ∈ s.services) {H : List HandleSite} {h : HandleSite}
    (hm : h ∈ H) (hn : h.Named s) : HandleOk v.declared H h := by
  refine ⟨hm, fun hx => ?_⟩
  simp only [HandleSite.Named, hx, Bool.not_true, Bool.false_or, List.all_eq_true] at hn
  simpa [Declares] using hn v hv


end Tazuna.Smt


namespace Tazuna.Smt

variable {T : Ir.Program} {W : Ir.NodeRef → Prop}

open Tazuna.Ir

section
variable {L : Layout T} {P P' : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H H' : List HandleSite}

mutual
theorem codeOk_free : (t : Ty) → t.siteAndHandleFree = true → (c : (coded L t).Code) →
    (CodeOk W L P ds H t c ↔ CodeOk W L P' ds H' t c)
  | .fn ps r, h, f => by
    simp only [Ty.siteAndHandleFree, Bool.and_eq_true] at h
    simp only [CodeOk]
    constructor
    · intro hf u hu xs hxs ha
      exact soundG_mono (hf u hu xs ((codesOk_free ps h.1 xs.val).2 hxs) ha) fun p hp => (codeOk_free r h.2 p.1.val).1 hp
    · intro hf u hu xs hxs ha
      exact soundG_mono (hf u hu xs ((codesOk_free ps h.1 xs.val).1 hxs) ha) fun p hp => (codeOk_free r h.2 p.1.val).2 hp
  | .dsl k a, h, c => by
    cases k <;> simp only [Ty.siteAndHandleFree, Bool.false_eq_true] at h <;>
      (try rcases a with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩) <;> simp [CodeOk, DslOk]
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .list _, _, _ | .bag _, _, _
  | .tuple _, _, _ | .adt .., _, _ | .table .., _, _ | .span, _, _ | .bool, _, _ => Iff.rfl
theorem codesOk_free : (ts : List Ty) → Ty.siteAndHandleFrees ts = true → (cs : (codeds L ts).Code) →
    (CodesOk W L P ds H ts cs ↔ CodesOk W L P' ds H' ts cs)
  | [], _, () => Iff.rfl
  | t :: ts, h, (c, cs) => by
    simp only [Ty.siteAndHandleFrees, Bool.and_eq_true] at h
    simp only [CodesOk]
    exact and_congr (codeOk_free t h.1 c) (codesOk_free ts h.2 cs)
end

end

section
variable {L : Layout T} {P : List (AnySite T)} {ds : List (String × (ExternalDeclaredV T))} {H : List HandleSite}

theorem envCodes_sound {caps : List (Ty × Nat)}
    (hc : ∀ u, u.isStructureFree T = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (Γ : List Ty) → (hd : Ty.isStructureFrees T Γ = true) → (hf : Ty.holdsFns T Γ = false) → (ρ : Ty.dens T Γ) →
    (∀ u ∈ Γ, Avail L T u) → (∀ p ∈ (Dens.mapMem Γ ρ fun t _ z => Ty.sizes t z).flatten, p ∈ caps) →
    {X : TermTable} → SoundG W (fun σ => CodesOk W L P ds H Γ σ.1.val) (envCodes (L := L) Γ hd hf ρ (t := X))
  | [], _, _, (), _, _, _ => soundG_pure trivial
  | t :: Γ, hd, hf, (x, xs), ha, hs, _ => by
    refine soundG_bind (soundG_orGap_of fun hy => lacks_placed (Bool.eq_false_iff.2 fun hst => ?_)) fun _ _ _ =>
      soundG_bind (envCodes_sound hc Γ (isStructureFrees_cons hd).2 (holdsFns_cons hf).2 xs (fun u hu => ha u (by simp [hu]))
        fun p hp => hs p (by simp [Dens.mapMem_cons, hp])) fun _ _ hcs => soundG_pure
        ⟨codeOk_term (Ty.termCoded_of_isStructureFree (isStructureFrees_cons hd).1 (holdsFns_cons hf).1) (ha t (by simp)) _, hcs⟩
    have hw := embedT_eq_none.1 hy
    have hh := ha t (by simp) hst
    have he := (embed_iff t hh (embeddable_of_sorted t hst (isStructureFrees_cons hd).1) x).2
      (fitsV_of_sizes hc t hh (isStructureFrees_cons hd).1 x fun p hp => hs p (by simp [Dens.mapMem_cons, hp]))
    simp [hw] at he

end

theorem entry_within (c : CheckedSpec T W) {n : Nat} {s : Signature} (h : T.At n s) :
    ∀ u ∈ h.row (T.code.reached tysC), u.within T.has = true :=
  fun u hu => c.tys.nodes u (T.code.reached_sub tysC h u hu)

theorem site_within (c : CheckedSpec T W) {Γ : List Ty} {t : Ty} (s : T.Site Γ t) : t.within T.has = true := by
  refine entry_within c s.2 t ?_
  rw [T.code.reached_row]
  exact List.mem_append_left _ (List.mem_append_left _ (ExprAt.tys_head (T.code.site s).body))

/-- Restriction of `Avail` to the table before a push, for a type within it: the two tables sort it alike
(`Ty.sorted_push`) and the layout's holding restricts (`Layout.Has_pull`). -/
theorem Avail.pull {L : Layout T} (d : CheckedDecl T.has) {u : Ty} (h : Avail L (T.push d) u)
    (hw : u.within T.has = true) : Avail L T u :=
  fun hs => Layout.Has_pull d (h ((Ty.sorted_push d hw).trans hs))

theorem LayoutFacts.avail_pull {v : ServiceV T} (lf : LayoutFacts v) {L : Layout T} {u : Ty}
    (h : Avail L lf.table u) (hw : u.within T.has = true) : Avail L T u :=
  Avail.pull lf.decl (lf.toPush h) hw

/-- A type of the service's step is available in its layout under the table the layout is built in. -/
theorem avail_layout {v : ServiceV T} (lf : LayoutFacts v) (bnd : BoundsV T Nat v.data) {u : Ty}
    (hu : u ∈ stepTys v ++ reachTys lf.uses v bnd ++ useTys lf (Layout.kindsOf lf)) :
    Avail (Layout.ofService lf bnd) lf.table u :=
  fun hs => ofService_has lf bnd u (List.mem_filter.2 ⟨hu, sortable_of_sorted u hs⟩)

/-- A type of the service's step within the spec's table is available in its layout under that table. -/
theorem avail_ofService {v : ServiceV T} (lf : LayoutFacts v) (bnd : BoundsV T Nat v.data) {u : Ty}
    (hu : u ∈ stepTys v ++ reachTys lf.uses v bnd ++ useTys lf (Layout.kindsOf lf)) (hw : u.within T.has = true) :
    Avail (Layout.ofService lf bnd) T u :=
  lf.avail_pull (avail_layout lf bnd hu) hw

theorem avail_scope {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data} {r : AnyClosure T}
    (hr : r ∈ scopeFuns v bnd) : ∀ u ∈ r.2.Γ ++ r.2.row (T.code.reached tysC), u.within T.has = true →
      Avail (Layout.ofService lf bnd) T u :=
  fun _ hu hw => avail_ofService lf bnd
    (List.mem_append_left _ (List.mem_append_right _ (by unfold reachTys; rw [lf.uses.tys.2]; exact List.mem_flatMap.2 ⟨r, hr, hu⟩))) hw

theorem root_scope {v : ServiceV T} {bnd : BoundsV T Nat v.data} {r : AnyClosure T} (hr : r ∈ rootFuns v) :
    r ∈ scopeFuns v bnd := List.mem_append_left _ hr

def SiteCodeOk (W : NodeRef → Prop) (L : Layout T) (P : List (AnySite T)) (ds : List (String × (ExternalDeclaredV T)))
    (H : List HandleSite)
    (s : AnySite T) : Prop :=
  ∀ {X : TermTable} (gs : GlobalTable L X) (σ : CodesIn L s.1 X), CodesOk W L P ds H s.1 σ.val →
    SoundG W (fun o => CodeOk W L P ds H s.t o.1.val) (siteCode gs s.site σ)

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

theorem covered_ofService (c : CheckedSpec T W) {v : ServiceV T} (lf : LayoutFacts v) (bnd : BoundsV T Nat v.data)
    (hv : v ∈ c.spec.services) (s : AnySite T) {r : AnyClosure T} (hr : r ∈ rootFuns v)
    (hs : ∀ {α : Type} (f : Collect T.toSignatures α), ∀ x ∈ s.site.found.row (T.code.reached f), x ∈ r.2.row (T.code.reached f)) :
    Covers (Layout.ofService lf bnd) (s.site.found.row (T.code.reached sitesC)) v.declared ∧
      CoversEntry (Layout.ofService lf bnd) (s.site.found.row (T.code.reached sitesC)) v.declared
        (s.site.found.row (T.code.reached handlesC)) s.site.found := by
  have hrS : ∀ x ∈ s.site.found.row (T.code.reached sitesC), x ∈ reachSites lf.uses v :=
    fun x hx => by unfold reachSites; rw [lf.uses.sites.2]; exact List.mem_flatMap.2 ⟨r, hr, hs sitesC x hx⟩
  exact ⟨covers_uses (bnd := bnd) c hv lf hrS,
    fun u hu => avail_scope (root_scope hr) u (List.mem_append_right _ (hs tysC u hu)) (entry_within c _ u hu),
    fun _ h => h,
    fun x hx => handleOk_of_named hv hx (c.handles x (T.code.reached_sub handlesC _ x hx)),
    fun x hx => sends_covered (bnd := bnd) (lf := lf) c hv hr (by rw [lf.uses.eq]; exact hs sitesC)
      (by rw [lf.uses.eq]; exact hs handlesC) hrS x (by rw [lf.uses.eq]; exact hs _ x hx)⟩

theorem AnySite.code_ofService (c : CheckedSpec T W) {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services) (s : AnySite T) {r : AnyClosure T} (hr : r ∈ rootFuns v)
    (hs : ∀ {α : Type} (f : Collect T.toSignatures α), ∀ x ∈ s.site.found.row (T.code.reached f), x ∈ r.2.row (T.code.reached f))
    (hfree : s.t.siteAndHandleFree = true) {X : TermTable} (gs : GlobalTable (Layout.ofService lf bnd) X)
        (σ : CodesIn (Layout.ofService lf bnd) s.1 X)
    (hσ : CodesOk W (Layout.ofService lf bnd) (s.site.found.row (T.code.reached sitesC)) v.declared
      (s.site.found.row (T.code.reached handlesC)) s.1 σ.val) :
    SoundG W (fun o => CodeOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) s.t o.1.val)
      (siteCode gs s.site σ) := by
  obtain ⟨hC, hU⟩ := covered_ofService c lf bnd hv s hr hs
  exact soundG_mono (siteCode_sound c.placed hC gs s.site σ hσ hU) fun o ho => (codeOk_free _ hfree o.1.val).1 ho

theorem StructureFreeSite.code_ofService (c : CheckedSpec T W) {v : ServiceV T} {lf : LayoutFacts v}
    {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services) {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t)
    (hr : ∃ r ∈ rootFuns v, s.any ∈ r.2.row (T.code.reached sitesC)) :
    SiteCodeOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) s.any :=
    fun gs σ hσ => by
  obtain ⟨r, hr, hsr⟩ := hr
  exact AnySite.code_ofService c hv s.any hr (fun f => T.code.reached_closed f _ _ hsr)
    (siteAndHandleFree_of_isStructureFree _ s.ht) gs σ ((codesOk_free Γ (siteAndHandleFrees_of_isStructureFree _ s.site.hΓ) σ.val).1 hσ)

theorem _root_.Tazuna.Ir.Closure.body_ofService (c : CheckedSpec T W) {v : ServiceV T} {lf : LayoutFacts v}
    {bnd : BoundsV T Nat v.data} (hv : v ∈ c.spec.services) {t : Ty} (f : Closure T t)
    (hr : f.any ∈ rootFuns v) (hfree : t.siteAndHandleFree = true) {X : TermTable} {gs : GlobalTable (Layout.ofService lf bnd) X} :
    SoundG W (fun o => CodeOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) t o.1.val)
      (f.body gs) := by
  unfold Closure.body
  have hs : ∀ p ∈ (Dens.mapMem f.Γ (Ty.up _ f.site.hΓ f.env) fun t _ z => Ty.sizes t z).flatten, p ∈ reachCaps v :=
    fun p hp => by
      unfold reachCaps; exact List.mem_flatMap.2 ⟨f.any, hr, by rw [Ty.sizes]; exact hp⟩
  exact soundG_bind (envCodes_sound (caps_le_ofService lf bnd) _ _ _ _
      (fun u hu => avail_scope (root_scope hr) u (List.mem_append_left _ hu)
        (Ty.within_tuple.1 f.site.captures.within u hu)) hs) fun _ σ hσ =>
    AnySite.code_ofService c hv f.asSite hr (fun _ _ h => h) hfree _ σ.1 hσ

theorem Fun.body_ofService (c : CheckedSpec T W) {v : ServiceV T} {lf : LayoutFacts v} {bnd : BoundsV T Nat v.data}
    (hv : v ∈ c.spec.services) {t : Ty} (f : Fun T t) (hr : f.any ∈ rootFuns v) {X : TermTable} {gs : GlobalTable (Layout.ofService lf bnd) X} :
    SoundG W (fun o => CodeOk W (Layout.ofService lf bnd) T.sites v.declared (T.code.collect handlesC) t o.1.val)
      (f.body gs) :=
  f.toClosure.body_ofService c hv hr (siteAndHandleFree_of_isStructureFree t f.ht)

end Tazuna.Smt
