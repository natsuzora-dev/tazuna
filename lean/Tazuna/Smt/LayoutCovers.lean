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
    (h : sh ∈ requestShapesAt ds e P) : (⟨sh.answerΓ, _, sh.onAnswer⟩ : AnySite) ∈ P := by
  simp only [requestShapesAt, List.mem_flatMap] at h
  obtain ⟨⟨x, d⟩, -, hd⟩ := h
  cases d with
  | externalCommand n i o j =>
    simp only [List.mem_filterMap] at hd
    obtain ⟨⟨aΓ, a⟩, ha, hs⟩ := hd
    split at hs
    · cases hs; exact mem_sitesOf ha
    · cases hs
  | externalQuery n i o f =>
    dsimp only at hd
    obtain ⟨_, -, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨⟨aΓ, a⟩, ha, hs⟩ := List.mem_filterMap.1 hd
    split at hs
    · cases hs; exact mem_sitesOf ha
    · cases hs
  | command | query | source => simp at hd

theorem mem_eventTys {p : ProgramParts} {v : ServiceV} {Γ : List Ty} {u e : Ty} {s : Site Γ (.fn [u] (.list e))}
    (h : (⟨Γ, _, s⟩ : AnySite) ∈ p.sites) : e ∈ eventTys p v := by
  unfold eventTys
  rw [mem_dedupBy ty_same_iff]
  exact List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, h, rfl⟩)

/-- The kinds of the service's layout have fields that are data with sorts. -/
theorem kindsOf_fields (p : ProgramParts) (v : ServiceV) :
    (∀ k ∈ (Layout.kindsOf p v).effects, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isData = true) ∧
      ∀ k ∈ (Layout.kindsOf p v).owns, Ty.sorteds k.fields = true ∧ (Ty.tuple k.fields).isData = true := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [Layout.kindsOf] at hk
    rw [mem_byName, mem_dedupBy effectKey_same_iff, List.mem_filter, Bool.and_eq_true] at hk
    exact hk.2
  · simp only [Layout.kindsOf] at hk
    rw [mem_byName, mem_dedupBy ownKey_same_iff, List.mem_filter, Bool.and_eq_true] at hk
    exact hk.2

/-- The service's layout keeps its kinds, and its datatypes have sorts. -/
theorem allSorted_ofParts (p : ProgramParts) (v : ServiceV) {bnd : BoundsV v.records} : Layout.AllSorted (Layout.kindsOf p v) (Layout.ofParts p v bnd) :=
  by
  obtain ⟨hK, hO⟩ := kindsOf_fields p v
  exact Layout.allSorted_addTys (stepCount v bnd p.lits) (Layout.kindsOf p v)
    ⟨(fun _ h => nomatch h), rfl, rfl⟩ (fun e fs hfs => by
      simp only [Layout.effectFields, Layout.effectsOf, Layout.ownsOf, List.mem_append, List.mem_map,
        List.mem_filter] at hfs
      rcases hfs with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
      · exact (hK k hk).1
      · exact (hO k hk).1) ((stepTys v ++ p.tys ++ useTys v (Layout.kindsOf p v)).filter Ty.sortable)
      (fun t ht => (List.mem_filter.1 ht).2)

theorem sorted_ofParts (p : ProgramParts) (v : ServiceV) {bnd : BoundsV v.records} : SortedLayout (Layout.ofParts p v bnd) := by
  obtain ⟨hK, hO⟩ := kindsOf_fields p v
  have hS := allSorted_ofParts (bnd := bnd) p v
  exact ⟨hS.1, fun k hk => hK k (hS.2.1 ▸ hk), fun k hk => hO k (hS.2.2 ▸ hk)⟩

/-- The service's layout holds every datatype a step script looks up once, so its step environment is found. -/
theorem stepEnv_ofService {G : List Ty} (defs : Defs G) {T : List TypeDecl} {v : ServiceV} {bnd : BoundsV v.records}
    (hk : Checked defs.sites defs.effectSites T v) :
    ∃ senv, StepEnv.of (Layout.ofService defs v bnd) (shapes v) = .ok senv := by
  have hs := stepTys_has (bnd := bnd) defs hk
  have hoh : (Layout.ofService defs v bnd).Has (Ty.option (.dsl .effect [v.event])) := hs _ (by simp [stepTys])
  have ho := find_of_has_option hoh
  have hp : (Layout.ofService defs v bnd).Has (pendingTable (shapes v)) := hs _ (by simp [stepTys])
  obtain ⟨⟨dE, nE⟩, hE⟩ := Option.isSome_iff_exists.1 ho.1
  obtain ⟨⟨dopt, nopt⟩, hopt⟩ := Option.isSome_iff_exists.1 ho.2
  obtain ⟨⟨dP, nP⟩, hPE⟩ := Option.isSome_iff_exists.1 hp.2.1.2
  replace hPE : (Layout.ofService defs v bnd).find? (pendingEntry (shapes v)) = some (dP, nP) := hPE
  obtain ⟨⟨dT, nT, dtT⟩, hT⟩ := collD_of_has_table hp
  have hee := (stateTysOk_iff.1 hk.stateTysOk).2.2.2.2.1.1
  obtain ⟨dflt, hdflt⟩ := Option.isSome_iff_exists.1 (defaultT_isSome (t := .dsl .effect [v.event])
    (sorted_ofParts defs.parts v) hoh.1.1.1 (by simpa [Ty.sorted] using sorted_of_embeddable _ hee))
  replace hdflt : effectDefault (Layout.ofService defs v bnd) v.event = some dflt := hdflt
  have hps : (pendingTable (shapes v)).sorted = true :=
    sorted_of_embeddable _ (embeddable_pending (stateTysOk_iff.1 hk.stateTysOk).2.2.1)
  obtain ⟨pdflt, hpdflt⟩ := Option.isSome_iff_exists.1 (defaultT_isSome (t := pendingEntry (shapes v))
    (sorted_ofParts defs.parts v) hp.2.1 (by simp only [pendingTable, Ty.sorted, Bool.and_eq_true] at hps; exact hps.2))
  unfold StepEnv.of
  split
  · exact ⟨_, rfl⟩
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

/-- The layout covers any of the program's sites: its request kinds have the request shapes of those sites. -/
theorem covers_uses (p : ProgramParts) (v : ServiceV) {bnd : BoundsV v.records} {S : List AnySite} (hP : ∀ s ∈ S, s ∈ p.sites) :
    Covers (Layout.ofParts p v bnd) S v.declared := by
  have hS' := allSorted_ofParts (bnd := bnd) p v
  have hE : (Layout.ofParts p v bnd).effects = (Layout.kindsOf p v).effects := hS'.2.1
  refine ⟨sorted_ofParts p v, ?_⟩
  intro e sh hsh hs hd
  have hsh := requestShapesAt_mono hP hsh
  rw [hE]
  simp only [Layout.kindsOf]
  rw [mem_byName, mem_dedupBy effectKey_same_iff, List.mem_filter, Bool.and_eq_true]
  exact ⟨List.mem_flatMap.2 ⟨e, mem_eventTys (requestShapesAt_site hsh), List.mem_map_of_mem hsh⟩, hs, hd⟩

/-- Every send one function of the step can run is covered for any of that function's sites and handles that are the
program's: the layout has each own kind it makes there. -/
theorem sends_covered (p : ProgramParts) (v : ServiceV) {bnd : BoundsV v.records} {r : Uses} (hr : r ∈ rootUses v) {S : List AnySite}
    {Hs : List HandleSite} (hS : ∀ s ∈ S, s ∈ r.1) (hH : ∀ h ∈ Hs, h ∈ r.2.1) (hP : ∀ s ∈ S, s ∈ p.sites) :
    ∀ w ∈ rootSends r, w.Covered (Layout.ofParts p v bnd) S Hs := by
  have hW : (Layout.ofParts p v bnd).owns = (Layout.kindsOf p v).owns := (allSorted_ofParts (bnd := bnd) p v).2.2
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
    have hsP : ∀ x ∈ w.sitesIn S, x ∈ p.sites := fun x hx => hP x (sitesIn_sub hx)
    exact List.mem_flatMap.2 ⟨e, mem_eventTys (mem_sitesOf (sitesOf_mono hsP hs)),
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

/-- A site of `D` whose captured types and body's node types are among `T`, whose body's sites are among `S` and
handles among `Hs`. -/
def Inside (D : Defs G) (T : List Ty) (S : List AnySite) (Hs : List HandleSite) (s : AnySite) : Prop :=
  (∀ u ∈ s.1, u ∈ T) ∧ (∀ u ∈ Expr.tys s.2.2.body, u ∈ T) ∧ (∀ x ∈ Expr.sites s.2.2.defs s.2.2.body, x ∈ S) ∧
    (∀ h ∈ Expr.handles s.2.2.body, h ∈ Hs) ∧ s.2.2.G = G ∧ HEq s.2.2.defs D

theorem Inside.mono {D : Defs G} {T T' : List Ty} {S S' : List AnySite} {Hs Hs' : List HandleSite} {s : AnySite}
    (h : Inside D T S Hs s) (hT : ∀ u ∈ T, u ∈ T') (hS : ∀ x ∈ S, x ∈ S') (hH : ∀ x ∈ Hs, x ∈ Hs') :
    Inside D T' S' Hs' s :=
  ⟨fun u hu => hT u (h.1 u hu), fun u hu => hT u (h.2.1 u hu), fun x hx => hS x (h.2.2.1 x hx),
    fun x hx => hH x (h.2.2.2.1 x hx), h.2.2.2.2⟩

theorem Exprs.tys_types : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ u ∈ ts, u ∈ Exprs.tys es
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, u, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [Exprs.tys, Expr.tys_head e]
    · simp [Exprs.tys, Exprs.tys_types es u h]

theorem sites_of_handleAt {Γ ps : List Ty} {r : Ty} (D : Defs G) {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps}
    {h : HandleSite} (hh : handleAt f args = some h) : Expr.sites D f = [] := by
  unfold handleAt at hh
  simp only at hh
  split at hh
  · rfl
  · simp at hh

/-- An effect site of `D` whose captured types and body's node types are among `T`, whose body's sites are among `S`
and handles among `Hs`. -/
def InsideE (D : Defs G) (T : List Ty) (S : List AnySite) (Hs : List HandleSite) (s : AnyEffectSite) : Prop :=
  (∀ u ∈ s.1, u ∈ T) ∧ (∀ u ∈ Expr.tys s.2.2.2.body, u ∈ T) ∧
    (∀ x ∈ Expr.sites s.2.2.2.defs s.2.2.2.body, x ∈ S) ∧ (∀ h ∈ Expr.handles s.2.2.2.body, h ∈ Hs) ∧
    s.2.2.2.G = G ∧ HEq s.2.2.2.defs D

theorem InsideE.mono {D : Defs G} {T T' : List Ty} {S S' : List AnySite} {Hs Hs' : List HandleSite}
    {s : AnyEffectSite} (h : InsideE D T S Hs s) (hT : ∀ u ∈ T, u ∈ T') (hS : ∀ x ∈ S, x ∈ S')
    (hH : ∀ x ∈ Hs, x ∈ Hs') : InsideE D T' S' Hs' s :=
  ⟨fun u hu => hT u (h.1 u hu), fun u hu => hT u (h.2.1 u hu), fun x hx => hS x (h.2.2.1 x hx),
    fun x hx => hH x (h.2.2.2.1 x hx), h.2.2.2.2⟩

theorem effectSites_of_handleAt {Γ ps : List Ty} {r : Ty} (D : Defs G) {f : Expr G Γ (.fn ps r)}
    {args : Exprs G Γ ps} {h : HandleSite} (hh : handleAt f args = some h) : Expr.effectSites D f = [] := by
  unfold handleAt at hh
  simp only at hh
  split at hh
  · rfl
  · simp at hh

variable (D : Defs G)

mutual
theorem Expr.inside : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ s ∈ Expr.sites D e,
    Inside D (Expr.tys e) (Expr.sites D e) (Expr.handles e) s
  | _, _, .int _, _, h | _, _, .str _, _, h | _, _, .var _, _, h | _, _, .global _, _, h | _, _, .prim .., _, h => by
    simp [Expr.sites] at h
  | _, _, .ctor _ es, s, h => (Exprs.inside es s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .tuple es, s, h => (Exprs.inside es s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .field _ _ _ e, s, h => (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .index e _, s, h => (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .not e, s, h => (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .neg e, s, h => (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .lam e, s, h => (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .list items, s, h => (Items.inside items s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .update e p, s, h => by
    simp only [Expr.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Patch.inside p s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .let_ e body, s, h => by
    simp only [Expr.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.inside body s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .bin _ l r, s, h => by
    simp only [Expr.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside l s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.inside r s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .case e cs _, s, h => by
    simp only [Expr.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside e s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Clauses.inside cs s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .call f args, s, h => by
    simp only [Expr.sites, List.mem_append] at h
    cases hha : handleAt f args with
    | some hd =>
      rcases h with h | h
      · rw [sites_of_handleAt D hha] at h; cases h
      · exact (Exprs.inside args s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
          (fun x hx => by simp [Expr.handles, hha, hx])
    | none =>
      rcases h with h | h
      · exact (Expr.inside f s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
          (fun x hx => by simp [Expr.handles, hha, hx])
      · exact (Exprs.inside args s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
          (fun x hx => by simp [Expr.handles, hha, hx])
  | _, _, @Expr.close _ _ Γ' t' site env hΓ ht body, s, h => by
    simp only [Expr.sites, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · exact ⟨fun u hu => by simp [Expr.tys, Exprs.tys_types env u hu], fun u hu => by simp [Expr.tys, hu],
        fun x hx => by simp [Expr.sites, hx], fun x hx => by simp [Expr.handles, hx], rfl, HEq.rfl⟩
    · exact (Exprs.inside env s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.inside body s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .closeEffect _ env _ _ body, s, h => by
    simp only [Expr.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Exprs.inside env s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.inside body s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
theorem Exprs.inside : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ s ∈ Exprs.sites D es,
    Inside D (Exprs.tys es) (Exprs.sites D es) (Exprs.handles es) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp only [Exprs.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside e s h).mono (fun u hu => by simp [Exprs.tys, hu]) (fun x hx => by simp [Exprs.sites, hx])
        (fun x hx => by simp [Exprs.handles, hx])
    · exact (Exprs.inside es s h).mono (fun u hu => by simp [Exprs.tys, hu]) (fun x hx => by simp [Exprs.sites, hx])
        (fun x hx => by simp [Exprs.handles, hx])
theorem Items.inside : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ s ∈ Items.sites D es,
    Inside D (Items.tys es) (Items.sites D es) (Items.handles es) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp only [Items.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside e s h).mono (fun u hu => by simp [Items.tys, hu]) (fun x hx => by simp [Items.sites, hx])
        (fun x hx => by simp [Items.handles, hx])
    · exact (Items.inside es s h).mono (fun u hu => by simp [Items.tys, hu]) (fun x hx => by simp [Items.sites, hx])
        (fun x hx => by simp [Items.handles, hx])
theorem Patch.inside : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ s ∈ Patch.sites D p,
    Inside D (Patch.tys p) (Patch.sites D p) (Patch.handles p) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .keep rest, s, h => (Patch.inside rest s (by simpa [Patch.sites] using h)).mono
      (fun u hu => by simpa [Patch.tys] using hu) (fun x hx => by simpa [Patch.sites] using hx)
      (fun x hx => by simpa [Patch.handles] using hx)
  | _, _, .set e rest, s, h => by
    simp only [Patch.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside e s h).mono (fun u hu => by simp [Patch.tys, hu]) (fun x hx => by simp [Patch.sites, hx])
        (fun x hx => by simp [Patch.handles, hx])
    · exact (Patch.inside rest s h).mono (fun u hu => by simp [Patch.tys, hu]) (fun x hx => by simp [Patch.sites, hx])
        (fun x hx => by simp [Patch.handles, hx])
theorem Clauses.inside : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    ∀ s ∈ Clauses.sites D cs, Inside D (Clauses.tys cs) (Clauses.sites D cs) (Clauses.handles cs) s
  | _, _, _, _, _, .nil, _, h => nomatch h
  | _, _, _, _, _, .cons _ body rest, s, h => by
    simp only [Clauses.sites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.inside body s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
    · exact (Clauses.inside rest s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
  | _, _, _, _, _, .guarded _ g body rest, s, h => by
    simp only [Clauses.sites, List.mem_append] at h
    rcases h with (h | h) | h
    · exact (Expr.inside g s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
    · exact (Expr.inside body s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
    · exact (Clauses.inside rest s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
end

mutual
theorem Expr.insideE : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ s ∈ Expr.effectSites D e,
    InsideE D (Expr.tys e) (Expr.sites D e) (Expr.handles e) s
  | _, _, .int _, _, h | _, _, .str _, _, h | _, _, .var _, _, h | _, _, .global _, _, h | _, _, .prim .., _, h => by
    simp [Expr.effectSites] at h
  | _, _, .ctor _ es, s, h => (Exprs.insideE es s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .tuple es, s, h => (Exprs.insideE es s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .field _ _ _ e, s, h => (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .index e _, s, h => (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .not e, s, h => (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .neg e, s, h => (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .lam e, s, h => (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .list items, s, h => (Items.insideE items s h).mono (fun u hu => by simp [Expr.tys, hu])
      (fun x hx => by simpa [Expr.sites] using hx) (fun x hx => by simpa [Expr.handles] using hx)
  | _, _, .update e p, s, h => by
    simp only [Expr.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Patch.insideE p s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .let_ e body, s, h => by
    simp only [Expr.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.insideE body s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .bin _ l r, s, h => by
    simp only [Expr.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE l s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.insideE r s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .case e cs _, s, h => by
    simp only [Expr.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE e s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Clauses.insideE cs s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, .call f args, s, h => by
    simp only [Expr.effectSites, List.mem_append] at h
    cases hha : handleAt f args with
    | some hd =>
      rcases h with h | h
      · rw [effectSites_of_handleAt D hha] at h; cases h
      · exact (Exprs.insideE args s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
          (fun x hx => by simp [Expr.handles, hha, hx])
    | none =>
      rcases h with h | h
      · exact (Expr.insideE f s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
          (fun x hx => by simp [Expr.handles, hha, hx])
      · exact (Exprs.insideE args s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
          (fun x hx => by simp [Expr.handles, hha, hx])
  | _, _, .close _ env _ _ body, s, h => by
    simp only [Expr.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Exprs.insideE env s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.insideE body s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
  | _, _, @Expr.closeEffect _ _ Γ' ps r site env hΓ hps body, s, h => by
    simp only [Expr.effectSites, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · exact ⟨fun u hu => by simp [Expr.tys, Exprs.tys_types env u hu], fun u hu => by simp [Expr.tys, hu],
        fun x hx => by simp [Expr.sites, hx], fun x hx => by simp [Expr.handles, hx], rfl, HEq.rfl⟩
    · exact (Exprs.insideE env s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
    · exact (Expr.insideE body s h).mono (fun u hu => by simp [Expr.tys, hu]) (fun x hx => by simp [Expr.sites, hx])
        (fun x hx => by simp [Expr.handles, hx])
theorem Exprs.insideE : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ s ∈ Exprs.effectSites D es,
    InsideE D (Exprs.tys es) (Exprs.sites D es) (Exprs.handles es) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp only [Exprs.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE e s h).mono (fun u hu => by simp [Exprs.tys, hu]) (fun x hx => by simp [Exprs.sites, hx])
        (fun x hx => by simp [Exprs.handles, hx])
    · exact (Exprs.insideE es s h).mono (fun u hu => by simp [Exprs.tys, hu]) (fun x hx => by simp [Exprs.sites, hx])
        (fun x hx => by simp [Exprs.handles, hx])
theorem Items.insideE : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ s ∈ Items.effectSites D es,
    InsideE D (Items.tys es) (Items.sites D es) (Items.handles es) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp only [Items.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE e s h).mono (fun u hu => by simp [Items.tys, hu]) (fun x hx => by simp [Items.sites, hx])
        (fun x hx => by simp [Items.handles, hx])
    · exact (Items.insideE es s h).mono (fun u hu => by simp [Items.tys, hu]) (fun x hx => by simp [Items.sites, hx])
        (fun x hx => by simp [Items.handles, hx])
theorem Patch.insideE : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ s ∈ Patch.effectSites D p,
    InsideE D (Patch.tys p) (Patch.sites D p) (Patch.handles p) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .keep rest, s, h => (Patch.insideE rest s (by simpa [Patch.effectSites] using h)).mono
      (fun u hu => by simpa [Patch.tys] using hu) (fun x hx => by simpa [Patch.sites] using hx)
      (fun x hx => by simpa [Patch.handles] using hx)
  | _, _, .set e rest, s, h => by
    simp only [Patch.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE e s h).mono (fun u hu => by simp [Patch.tys, hu]) (fun x hx => by simp [Patch.sites, hx])
        (fun x hx => by simp [Patch.handles, hx])
    · exact (Patch.insideE rest s h).mono (fun u hu => by simp [Patch.tys, hu]) (fun x hx => by simp [Patch.sites, hx])
        (fun x hx => by simp [Patch.handles, hx])
theorem Clauses.insideE : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    ∀ s ∈ Clauses.effectSites D cs, InsideE D (Clauses.tys cs) (Clauses.sites D cs) (Clauses.handles cs) s
  | _, _, _, _, _, .nil, _, h => nomatch h
  | _, _, _, _, _, .cons _ body rest, s, h => by
    simp only [Clauses.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact (Expr.insideE body s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
    · exact (Clauses.insideE rest s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
  | _, _, _, _, _, .guarded _ g body rest, s, h => by
    simp only [Clauses.effectSites, List.mem_append] at h
    rcases h with (h | h) | h
    · exact (Expr.insideE g s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
    · exact (Expr.insideE body s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
    · exact (Clauses.insideE rest s h).mono (fun u hu => by simp [Clauses.tys, hu])
        (fun x hx => by simp [Clauses.sites, hx]) (fun x hx => by simp [Clauses.handles, hx])
end

end

section
variable {G : List Ty} (D : Defs G)

mutual
/-- The globals a site's body reads are among the ones the expression that writes it reads. -/
theorem Expr.globals_inside : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ s ∈ Expr.sites D e,
    ∀ i ∈ Expr.globals s.2.2.body, i ∈ e.globals
  | _, _, .int _, _, h, _, _ | _, _, .str _, _, h, _, _ | _, _, .var _, _, h, _, _ | _, _, .global _, _, h, _, _
  | _, _, .prim .., _, h, _, _ => by simp [Expr.sites] at h
  | _, _, .ctor _ es, s, h, i, hi | _, _, .tuple es, s, h, i, hi => Exprs.globals_inside es s h i hi
  | _, _, .field _ _ _ e, s, h, i, hi | _, _, .index e _, s, h, i, hi | _, _, .not e, s, h, i, hi
  | _, _, .neg e, s, h, i, hi | _, _, .lam e, s, h, i, hi => Expr.globals_inside e s h i hi
  | _, _, .list items, s, h, i, hi => Items.globals_inside items s h i hi
  | _, _, .update e p, s, h, i, hi => by
    simp only [Expr.sites, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside e s h i hi)) (fun h => .inr (Patch.globals_inside p s h i hi))
  | _, _, .call f args, s, h, i, hi => by
    simp only [Expr.sites, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside f s h i hi)) (fun h => .inr (Exprs.globals_inside args s h i hi))
  | _, _, .let_ e body, s, h, i, hi => by
    simp only [Expr.sites, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside e s h i hi)) (fun h => .inr (Expr.globals_inside body s h i hi))
  | _, _, .bin _ l r, s, h, i, hi => by
    simp only [Expr.sites, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside l s h i hi)) (fun h => .inr (Expr.globals_inside r s h i hi))
  | _, _, .case e cs _, s, h, i, hi => by
    simp only [Expr.sites, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside e s h i hi)) (fun h => .inr (Clauses.globals_inside cs s h i hi))
  | _, _, .close _ env _ _ body, s, h, i, hi => by
    simp only [Expr.sites, List.mem_cons, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    rcases h with (rfl | h) | h
    · exact .inr hi
    · exact .inl (Exprs.globals_inside env s h i hi)
    · exact .inr (Expr.globals_inside body s h i hi)
  | _, _, .closeEffect _ env _ _ body, s, h, i, hi => by
    simp only [Expr.sites, List.mem_append] at h; simp only [Expr.globals, List.mem_append]
    exact h.elim (fun h => .inl (Exprs.globals_inside env s h i hi)) (fun h => .inr (Expr.globals_inside body s h i hi))
theorem Exprs.globals_inside : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ s ∈ Exprs.sites D es,
    ∀ i ∈ Expr.globals s.2.2.body, i ∈ Exprs.globals es
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .cons e es, s, h, i, hi => by
    simp only [Exprs.sites, List.mem_append] at h; simp only [Exprs.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside e s h i hi)) (fun h => .inr (Exprs.globals_inside es s h i hi))
theorem Items.globals_inside : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ s ∈ Items.sites D es,
    ∀ i ∈ Expr.globals s.2.2.body, i ∈ Items.globals es
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .cons e es, s, h, i, hi => by
    simp only [Items.sites, List.mem_append] at h; simp only [Items.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside e s h i hi)) (fun h => .inr (Items.globals_inside es s h i hi))
theorem Patch.globals_inside : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ s ∈ Patch.sites D p,
    ∀ i ∈ Expr.globals s.2.2.body, i ∈ Patch.globals p
  | _, _, .nil, _, h, _, _ => nomatch h
  | _, _, .keep rest, s, h, i, hi => Patch.globals_inside rest s h i hi
  | _, _, .set e rest, s, h, i, hi => by
    simp only [Patch.sites, List.mem_append] at h; simp only [Patch.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside e s h i hi)) (fun h => .inr (Patch.globals_inside rest s h i hi))
theorem Clauses.globals_inside : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    ∀ s ∈ Clauses.sites D cs, ∀ i ∈ Expr.globals s.2.2.body, i ∈ Clauses.globals cs
  | _, _, _, _, _, .nil, _, h, _, _ => nomatch h
  | _, _, _, _, _, .cons _ body rest, s, h, i, hi => by
    simp only [Clauses.sites, List.mem_append] at h; simp only [Clauses.globals, List.mem_append]
    exact h.elim (fun h => .inl (Expr.globals_inside body s h i hi)) (fun h => .inr (Clauses.globals_inside rest s h i hi))
  | _, _, _, _, _, .guarded _ g body rest, s, h, i, hi => by
    simp only [Clauses.sites, List.mem_append] at h; simp only [Clauses.globals, List.mem_append]
    rcases h with (h | h) | h
    · exact .inl (.inl (Expr.globals_inside g s h i hi))
    · exact .inl (.inr (Expr.globals_inside body s h i hi))
    · exact .inr (Clauses.globals_inside rest s h i hi)
end

end

/-- What `f` collects of a site's body is among what it collects of the expression that writes it: true of the sites
and of the handles (`Expr.inside`). -/
def Nested {α : Type} (f : Collect α) : Prop :=
  ∀ {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t), ∀ s ∈ Expr.sites D e, ∀ y ∈ f s.2.2.defs s.2.2.body,
    y ∈ f D e

theorem nested_sites : Nested sitesC := fun D e s hs y hy => (Expr.inside D e s hs).2.2.1 y hy

theorem nested_handles : Nested handlesC := fun D e s hs y hy => (Expr.inside D e s hs).2.2.2.1 y hy

theorem inside_defs {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t} {s : AnySite} (hs : s ∈ Expr.sites D e) :
    s.2.2.G = G ∧ HEq s.2.2.defs D := (Expr.inside D e s hs).2.2.2.2

/-- What a site that a global's value holds uses is among what that global uses. -/
theorem Defs.usesAt_closed {α : Type} {f : Collect α} (hf : Nested f) : {G : List Ty} → (D : Defs G) → (i : Nat) →
    ∀ s ∈ D.usesAt sitesC i, ∀ y ∈ s.2.2.body.uses f s.2.2.defs, y ∈ D.usesAt f i
  | [], .nil, _, s, hs, _, _ => by simp [Defs.usesAt, Defs.uses] at hs
  | _ :: _, .snoc defs _ body, 0, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_zero, Expr.usesWith, sitesC, List.mem_append,
      List.mem_flatMap] at hs ⊢
    rcases hs with hs | ⟨j, hj, hs⟩
    · obtain ⟨hG, hD⟩ := inside_defs hs
      obtain ⟨Γ', t', ⟨site, G', D', hΓ', ht', b⟩⟩ := s
      simp only at hG hD hy ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      simp only [Expr.uses, Expr.usesWith, List.mem_append, List.mem_flatMap] at hy
      rcases hy with hy | ⟨k, hk, hy⟩
      · exact .inl (hf D' body _ hs y hy)
      · exact .inr ⟨k, Expr.globals_inside D' body _ hs k hk, hy⟩
    · exact .inr ⟨j, hj, Defs.usesAt_closed hf defs j s hs y hy⟩
  | _ :: _, .snoc defs _ _, i + 1, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_succ] at hs ⊢
    exact Defs.usesAt_closed hf defs i s hs y hy

/-- What a site an expression uses uses is among what the expression uses. -/
theorem Expr.uses_closed {α : Type} {f : Collect α} (hf : Nested f) {G Γ : List Ty} {t : Ty} {D : Defs G}
    {e : Expr G Γ t} {s : AnySite} (hs : s ∈ e.uses sitesC D) : ∀ y ∈ s.2.2.body.uses f s.2.2.defs, y ∈ e.uses f D := by
  intro y hy
  simp only [Expr.uses, Expr.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hs ⊢
  rcases hs with hs | ⟨j, hj, hs⟩
  · obtain ⟨hG, hD⟩ := inside_defs hs
    obtain ⟨Γ', t', ⟨site, G', D', hΓ', ht', b⟩⟩ := s
    simp only at hG hD hy ⊢
    subst hG
    obtain rfl := eq_of_heq hD
    simp only [Expr.uses, Expr.usesWith, List.mem_append, List.mem_flatMap] at hy
    rcases hy with hy | ⟨k, hk, hy⟩
    · exact .inl (hf D' e _ hs y hy)
    · exact .inr ⟨k, Expr.globals_inside D' e _ hs k hk, hy⟩
  · exact .inr ⟨j, hj, Defs.usesAt_closed hf D j s hs y hy⟩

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
theorem codeOk_free : (t : Ty) → t.phFree = true → (c : Code t) → (CodeOk L P ds H t c ↔ CodeOk L P' ds H' t c)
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
theorem codesOk_free : (ts : List Ty) → Ty.phFrees ts = true → (cs : Codes ts) →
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

theorem sound_free {t : Ty} (h : t.phFree = true) {x : Except Refusal (Code t × Term)}
    (hx : Sound (fun p => CodeOk L P ds H t p.1) x) : Sound (fun p => CodeOk L P' ds H' t p.1) x :=
  sound_mono hx fun p hp => (codeOk_free t h p.1).1 hp

end

section
variable {L : Layout} {P : List AnySite} {ds : List (String × ExternalDeclaredV)} {H : List HandleSite}

/-- The definitions are covered: their node types are available, their sites are `P`'s, their handles accepted. -/
def DefsOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) {G : List Ty}
    (D : Defs G) : Prop :=
  (∀ u ∈ D.tys, Avail L u) ∧ (∀ x ∈ D.sites, x ∈ P) ∧ (∀ h ∈ D.handles, HandleOk ds H h)

/-- The site is covered: its captured types and body's node types are available, its body's sites are `P`'s and
handles accepted, and the definitions it sees are covered. -/
def SiteOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) (s : AnySite) :
    Prop :=
  (∀ u ∈ s.1, Avail L u) ∧ (∀ u ∈ Expr.tys s.2.2.body, Avail L u) ∧ (∀ x ∈ Expr.sites s.2.2.defs s.2.2.body, x ∈ P) ∧
    (∀ h ∈ Expr.handles s.2.2.body, HandleOk ds H h) ∧ DefsOk L P ds H s.2.2.defs

/-- Every site of covered definitions is covered. -/
theorem siteOk_of : {G : List Ty} → (defs : Defs G) → DefsOk L P ds H defs → ∀ s ∈ defs.sites, SiteOk L P ds H s
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .snoc defs u0 body, ⟨ht, hs, hh⟩, s, h => by
    have hd : DefsOk L P ds H defs := ⟨fun u hu => ht u (by simp [Defs.tys, hu]),
      fun x hx => hs x (by simp [Defs.sites, hx]), fun x hx => hh x (by simp [Defs.handles, hx])⟩
    simp only [Defs.sites, List.mem_append] at h
    rcases h with h | h
    · exact siteOk_of defs hd s h
    · -- A model's definition gives the layout its kept functions' types (`Expr.siteTys`), any other all its own.
      have hown : ∀ u ∈ s.1 ++ Expr.tys s.2.2.body, Avail L u := by
        obtain ⟨hΓ, hb, -⟩ := Expr.inside defs body s h
        intro u hu
        apply ht u
        cases hm : u0.outsideSteps
        · rcases List.mem_append.1 hu with hu | hu
          · simp [Defs.tys, hm, hΓ u hu]
          · simp [Defs.tys, hm, hb u hu]
        · simp only [Defs.tys, hm, ite_true, Expr.siteTys, List.mem_append, List.mem_flatMap]
          exact .inr (.inl ⟨s, h, List.mem_append.1 hu⟩)
      obtain ⟨hΓ, hb, hbs, hbh, hG, hD⟩ := Expr.inside defs body s h
      obtain ⟨Γ, t, ⟨site, G', D', hΓ', ht', b⟩⟩ := s
      simp only at hG hD hΓ hb hbs hbh hown ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      exact ⟨fun u hu => hown u (List.mem_append_left _ hu), fun u hu => hown u (List.mem_append_right _ hu),
        fun x hx => hs x (by simp [Defs.sites, hbs x hx]), fun x hx => hh x (by simp [Defs.handles, hbh x hx]), hd⟩

/-- The effect site is covered, as `SiteOk` says of a site. -/
def EffectSiteOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite)
    (s : AnyEffectSite) : Prop :=
  (∀ u ∈ s.1, Avail L u) ∧ (∀ u ∈ Expr.tys s.2.2.2.body, Avail L u) ∧
    (∀ x ∈ Expr.sites s.2.2.2.defs s.2.2.2.body, x ∈ P) ∧ (∀ h ∈ Expr.handles s.2.2.2.body, HandleOk ds H h) ∧
    DefsOk L P ds H s.2.2.2.defs

/-- Every effect site of covered definitions is covered. -/
theorem effectSiteOk_of : {G : List Ty} → (defs : Defs G) → DefsOk L P ds H defs → ∀ s ∈ defs.effectSites,
    EffectSiteOk L P ds H s
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .snoc defs u0 body, ⟨ht, hs, hh⟩, s, h => by
    have hd : DefsOk L P ds H defs := ⟨fun u hu => ht u (by simp [Defs.tys, hu]),
      fun x hx => hs x (by simp [Defs.sites, hx]), fun x hx => hh x (by simp [Defs.handles, hx])⟩
    simp only [Defs.effectSites, List.mem_append] at h
    rcases h with h | h
    · exact effectSiteOk_of defs hd s h
    · have hown : ∀ u ∈ s.1 ++ Expr.tys s.2.2.2.body, Avail L u := by
        obtain ⟨hΓ, hb, -⟩ := Expr.insideE defs body s h
        intro u hu
        apply ht u
        cases hm : u0.outsideSteps
        · rcases List.mem_append.1 hu with hu | hu
          · simp [Defs.tys, hm, hΓ u hu]
          · simp [Defs.tys, hm, hb u hu]
        · simp only [Defs.tys, hm, ite_true, Expr.siteTys, List.mem_append, List.mem_flatMap]
          exact .inr (.inr ⟨s, h, List.mem_append.1 hu⟩)
      obtain ⟨hΓ, hb, hbs, hbh, hG, hD⟩ := Expr.insideE defs body s h
      obtain ⟨Γ, ps, r, ⟨site, G', D', hΓ', hps', b⟩⟩ := s
      simp only at hG hD hΓ hb hbs hbh hown ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      exact ⟨fun u hu => hown u (List.mem_append_left _ hu), fun u hu => hown u (List.mem_append_right _ hu),
        fun x hx => hs x (by simp [Defs.sites, hbs x hx]), fun x hx => hh x (by simp [Defs.handles, hbh x hx]), hd⟩

theorem envCodes_ok : (Γ : List Ty) → (ρ : Ty.dens Γ) → (σ : Codes Γ) → envCodes L Γ ρ = some σ →
    (∀ u ∈ Γ, Avail L u) → CodesOk L P ds H Γ σ
  | [], (), (), _, _ => trivial
  | t :: Γ, (x, xs), (c, cs), h, ha => by
    cases hw : embedV L t x with
    | none => simp [envCodes, hw] at h
    | some w =>
      cases hc : Code.ofTerm? t w.term with
      | none => simp [envCodes, hw, hc] at h
      | some c' =>
        cases hcs : envCodes L Γ xs with
        | none => simp [envCodes, hw, hcs] at h
        | some cs' =>
          simp only [envCodes, hw, hc, hcs, Option.bind_some, Option.pure_def, bind] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨codeOk_ofTerm hc (ha t (by simp)), envCodes_ok Γ xs _ hcs fun u hu => ha u (by simp [hu])⟩

/-- A site's code over related captured values has no gap behind it, where its body's node types are available and
what it uses is covered. -/
theorem Site.code_sound (hC : Covers L P ds) {Γ : List Ty} {t : Ty} (s : Site Γ t)
    (hb : ∀ u ∈ Expr.tys s.body, Avail L u) (hu : UsesOk L P ds H s.defs s.body)
    (hw : ∀ x ∈ s.body.uses sendsC s.defs, x.Covered L P H)
    (σ : Codes Γ) (hσ : CodesOk L P ds H Γ σ) : Sound (fun p => CodeOk L P ds H t p.1) (s.code L σ) :=
  encode_sound s.defs (s.defs.encode L) hC s.body σ hσ hb (fun x h => hu.2.1 x (List.mem_append_left _ h))
    (fun h hm => hu.2.2 h (List.mem_append_left _ hm)) (fun x hx => hw x (List.mem_append_left _ hx))
    (globs_of_uses hC hu hw)

/-- A kept function has a code with no gap behind it, where its captured types and body's node types are available
and what it uses is covered. -/
theorem Fun.code_sound (hC : Covers L P ds) {t : Ty} (f : Fun t) (hΓ : ∀ u ∈ f.Γ, Avail L u)
    (hb : ∀ u ∈ Expr.tys f.body, Avail L u) (hu : UsesOk L P ds H f.defs f.body)
    (hw : ∀ x ∈ f.body.uses sendsC f.defs, x.Covered L P H) :
    Sound (fun p => CodeOk L P ds H t p.1) (f.code L) := by
  unfold Fun.code
  refine sound_bind (sound_need fun _ => rfl) fun σ hσ => ?_
  exact encode_sound f.defs (f.defs.encode L) hC f.body σ (envCodes_ok _ _ σ hσ hΓ) hb
    (fun x h => hu.2.1 x (List.mem_append_left _ h)) (fun h hm => hu.2.2 h (List.mem_append_left _ hm))
    (fun x hx => hw x (List.mem_append_left _ hx)) (globs_of_uses hC hu hw)

/-- A kept function that returns effects has a code with no gap behind it, as `Fun.code_sound` says. -/
theorem EffectFun.code_sound (hC : Covers L P ds) {ps : List Ty} {r : Ty} (f : EffectFun ps r)
    (hΓ : ∀ u ∈ f.Γ, Avail L u) (hb : ∀ u ∈ Expr.tys f.body, Avail L u) (hu : UsesOk L P ds H f.defs f.body)
    (hw : ∀ x ∈ f.body.uses sendsC f.defs, x.Covered L P H) :
    Sound (fun p => CodeOk L P ds H (.fn ps r) p.1) (f.code L) := by
  unfold EffectFun.code
  refine sound_bind (sound_need fun _ => rfl) fun σ hσ => ?_
  exact encode_sound f.defs (f.defs.encode L) hC f.body σ (envCodes_ok _ _ σ hσ hΓ) hb
    (fun x h => hu.2.1 x (List.mem_append_left _ h)) (fun h hm => hu.2.2 h (List.mem_append_left _ hm))
    (fun x hx => hw x (List.mem_append_left _ hx)) (globs_of_uses hC hu hw)

/-- What covered definitions' site uses is covered. -/
theorem usesOk_of_defsOk {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t} (hD : DefsOk L P ds H D)
    (hs : ∀ x ∈ Expr.sites D e, x ∈ P) (hh : ∀ h ∈ Expr.handles e, HandleOk ds H h) : UsesOk L P ds H D e := by
  refine ⟨hD.1, fun x hx => ?_, fun h hm => ?_⟩
  · simp only [Expr.uses, Expr.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | ⟨i, -, hx⟩
    · exact hs x hx
    · exact hD.2.1 x (Defs.collect_sites D ▸ Defs.uses_sub sitesC D i x hx)
  · simp only [Expr.uses, Expr.usesWith, handlesC, List.mem_append, List.mem_flatMap] at hm
    rcases hm with hm | ⟨i, -, hm⟩
    · exact hh h hm
    · exact hD.2.2 h (Defs.collect_handles D ▸ Defs.uses_sub handlesC D i h hm)

end

/-- Every site of a checked spec's program is covered in each service's layout, so a kept function at one of them,
and a pending request's `on_answer` and `ensures`, have codes with no layout gap behind them. -/
theorem sites_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services) :
    ∀ s ∈ c.P, SiteOk (Layout.ofService c.program.defs v bnd) c.P v.declared c.program.defs.handles s :=
  siteOk_of c.program.defs ⟨fun u hu hs => ofService_has c.program.defs v bnd u
    (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ hu), sortable_of_sorted u hs⟩), fun _ h => h,
    fun h hm => handleOk_of_named hv hm (c.handles h hm)⟩

/-- A site's code over related captured values has no gap behind it. -/
def SiteCodeOk (L : Layout) (P : List AnySite) (ds : List (String × ExternalDeclaredV)) (H : List HandleSite) (s : AnySite) :
    Prop :=
  ∀ σ : Codes s.1, CodesOk L P ds H s.1 σ → Sound (fun p => CodeOk L P ds H s.2.1 p.1) (s.2.2.code L σ)

/-- What some expression and the globals it reads write. -/
def UsesForm (r : Uses) : Prop :=
  ∃ (G Γ : List Ty) (t : Ty) (D : Defs G) (e : Expr G Γ t), r = (e.uses sitesC D, e.uses handlesC D, e.uses sendsC D)

theorem rootUses_form {v : ServiceV} : ∀ r ∈ rootUses v, UsesForm r := by
  intro r hr
  simp only [rootUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc] at hr
  rcases hr with rfl | rfl | ⟨_, -, rfl | rfl | rfl⟩ | ⟨_, -, rfl | rfl⟩ | ⟨_, -, rfl | rfl | ⟨_, -, rfl⟩ | rfl | rfl⟩ |
    ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl | rfl | rfl⟩ <;> exact ⟨_, _, _, _, _, rfl⟩

section
variable {v : ServiceV}

theorem root_apply : v.apply.uses ∈ rootUses v := by simp [rootUses]

theorem root_invariants : v.invariants.uses ∈ rootUses v := by simp [rootUses]

theorem root_command {x : CommandV v.records v.event v.caller} (hx : x ∈ v.commands) :
    x.accepts.uses ∈ rootUses v ∧ x.decide.uses ∈ rootUses v ∧ x.ensures.uses ∈ rootUses v := by
  simp only [rootUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, or_assoc]
  exact ⟨.inr (.inr (.inl ⟨x, hx, .inl rfl⟩)), .inr (.inr (.inl ⟨x, hx, .inr (.inl rfl)⟩)),
    .inr (.inr (.inl ⟨x, hx, .inr (.inr rfl)⟩))⟩

theorem root_query {q : QueryV v.records v.caller} (hq : q ∈ v.queries) :
    q.accepts.uses ∈ rootUses v ∧ q.resolve.uses ∈ rootUses v := by
  simp only [rootUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, or_assoc]
  exact ⟨.inr (.inr (.inr (.inl ⟨q, hq, .inl rfl⟩))), .inr (.inr (.inr (.inl ⟨q, hq, .inr rfl⟩)))⟩

theorem root_machine {m : MachineV v.records v.event} (hm : m ∈ v.machines) :
    m.instances.uses ∈ rootUses v ∧ m.on.uses ∈ rootUses v ∧ (∀ t ∈ m.timer, t.due.uses ∈ rootUses v) ∧
      m.invariants.uses ∈ rootUses v ∧ m.effect.uses ∈ rootUses v := by
  have hin : ∀ u ∈ [m.instances.uses, m.on.uses] ++ m.timer.toList.map (·.due.uses) ++
      [m.invariants.uses, m.effect.uses], u ∈ rootUses v := fun u hu => by
    unfold rootUses
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2
      (.inr (List.mem_flatMap.2 ⟨m, hm, hu⟩))))))))
  exact ⟨hin _ (by simp), hin _ (by simp),
    fun t ht => hin _ (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2
      ⟨t, by rw [Option.mem_def] at ht; simp [ht], rfl⟩))))), hin _ (by simp), hin _ (by simp)⟩

theorem root_reaction {x : ReactionV v.records v.event} (hx : x ∈ v.reactions) : x.react.uses ∈ rootUses v := by
  simp only [rootUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩)))))

theorem root_subscribe {x : SubscriptionV v.event} (hx : x ∈ v.subscribes) : x.wrap.uses ∈ rootUses v := by
  simp only [rootUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩))))))

theorem root_response {r : ResponseV v.records v.event} (hr : r ∈ v.responses) :
    r.after.uses ∈ rootUses v ∧ r.then_.uses ∈ rootUses v ∧ r.deadline.uses ∈ rootUses v := by
  simp only [rootUses, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inl rfl⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inl rfl)⟩)))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inr rfl)⟩))))))⟩

end

/-- A site of a checked spec's program that a function of the step uses, as a pending request's `on_answer` and
`ensures` and an own command's `on_answer` are, has a code with no layout gap behind it in each service's layout: it
is read against what it uses, which the layout covers, and its type reads none of the program's sites or handles. -/
theorem Site.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services) (s : AnySite) (hs : s ∈ c.P)
    (hr : ∃ r ∈ rootUses v, s ∈ r.1) :
    SiteCodeOk (Layout.ofService c.program.defs v bnd) c.P v.declared c.program.defs.handles s := fun σ hσ => by
  obtain ⟨r, hr, hsr⟩ := hr
  obtain ⟨G, Γ, t, D, e, rfl⟩ := rootUses_form r hr
  have h := sites_ofService (bnd := bnd) c hv _ hs
  have hu := usesOk_of_defsOk h.2.2.2.2 h.2.2.1 h.2.2.2.1
  have hC := covers_uses (bnd := bnd) c.program.defs.parts v hu.2.1
  have hw := sends_covered (bnd := bnd) c.program.defs.parts v hr (Expr.uses_closed nested_sites hsr)
    (Expr.uses_closed nested_handles hsr) hu.2.1
  have hΓ : Ty.isDatas s.1 = true := s.2.2.hΓ
  exact sound_free (phFree_of_data _ s.2.2.ht) (Site.code_sound hC s.2.2 h.2.1
    ⟨hu.1, fun _ h => h, fun x hx => ⟨hx, (hu.2.2 x hx).2⟩⟩
    (fun x hx => hw x (List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hsr, hx⟩)))
    σ ((codesOk_free s.1 (phFrees_of_data _ hΓ) σ).1 hσ))

/-- A function the step runs, at a site of a checked spec's program, has a code with no layout gap behind it in each
service's layout, as `Site.code_ofService` says. -/
theorem Fun.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services) {t : Ty} (f : Fun t)
    (hf : f.asSite ∈ c.P) (hr : f.uses ∈ rootUses v) :
    Sound (fun p => CodeOk (Layout.ofService c.program.defs v bnd) c.P v.declared c.program.defs.handles t p.1)
      (f.code (Layout.ofService c.program.defs v bnd)) := by
  have h := sites_ofService (bnd := bnd) c hv _ hf
  have hu := usesOk_of_defsOk h.2.2.2.2 h.2.2.1 h.2.2.2.1
  have hC := covers_uses (bnd := bnd) c.program.defs.parts v hu.2.1
  have hw := sends_covered (bnd := bnd) c.program.defs.parts v hr (fun _ h => h) (fun _ h => h) hu.2.1
  exact sound_free (phFree_of_data t f.ht) (Fun.code_sound hC f h.1 h.2.1
    ⟨hu.1, fun _ h => h, fun x hx => ⟨hx, (hu.2.2 x hx).2⟩⟩ (fun x hx => hw x (List.mem_append_left _ hx)))

/-- A function returning effects that the step runs, at an effect site of a checked spec's program, has a code with
no layout gap behind it in each service's layout, where its type reads none of the program's sites or handles. -/
theorem EffectFun.code_ofService (c : CheckedSpec) {v : ServiceV} {bnd : BoundsV v.records} (hv : v ∈ c.spec.services) {ps : List Ty} {r : Ty}
    (f : EffectFun ps r) (hf : f.asSite ∈ c.E) (hr : f.uses ∈ rootUses v) (hfree : (Ty.fn ps r).phFree = true) :
    Sound (fun p => CodeOk (Layout.ofService c.program.defs v bnd) c.P v.declared c.program.defs.handles (.fn ps r) p.1)
      (f.code (Layout.ofService c.program.defs v bnd)) := by
  have h := effectSiteOk_of c.program.defs
    ⟨fun u hu hs => ofService_has c.program.defs v bnd u
      (List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ hu), sortable_of_sorted u hs⟩), fun _ h => h,
      fun h hm => handleOk_of_named hv hm (c.handles h hm)⟩ _ hf
  have hu := usesOk_of_defsOk h.2.2.2.2 h.2.2.1 h.2.2.2.1
  have hC := covers_uses (bnd := bnd) c.program.defs.parts v hu.2.1
  have hw := sends_covered (bnd := bnd) c.program.defs.parts v hr (fun _ h => h) (fun _ h => h) hu.2.1
  exact sound_free hfree (EffectFun.code_sound hC f h.1 h.2.1 ⟨hu.1, fun _ h => h, fun x hx => ⟨hx, (hu.2.2 x hx).2⟩⟩
    (fun x hx => hw x (List.mem_append_left _ hx)))

end Tazuna.Smt
