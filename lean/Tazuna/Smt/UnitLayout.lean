import Tazuna.Semantics.Unit
import Tazuna.Smt.FaultSound
import Tazuna.Smt.StepFitsRel

/-! A unit's layout has no kind of own request that the service's lacks. -/

namespace Tazuna.Smt

open Tazuna.Ir Tazuna.Ir.Step

theorem longestCap_le_aux {b : Nat} : (xs : List (Ty × Nat)) → (m : Nat) → m ≤ b → (∀ p ∈ xs, p.2 ≤ b) → xs.foldl (fun m p => max m p.2) m ≤ b
  | [], _, hm, _ => hm
  | p :: xs, _, hm, h => longestCap_le_aux xs _ (Nat.max_le.2 ⟨hm, h p List.mem_cons_self⟩) fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem longestCap_mono {caps caps' : List (Ty × Nat)} (h : ∀ p ∈ caps, p ∈ caps') (t : Ty) : longestCap caps t ≤ longestCap caps' t := by
  unfold longestCap
  split
  · refine longestCap_le_aux _ _ (Nat.zero_le _) fun p hp => ?_
    obtain ⟨hp, hs⟩ := List.mem_filter.1 hp
    exact (longestCap_ge_aux _ 0).2 p (List.mem_filter.2 ⟨h p hp, hs⟩)
  · exact Nat.le_refl _

section
variable {T T' : TypeTable} {D : Dsl → List Ty → Carrier} (hT : T.Le T')

theorem mapMem_go_pull {β : Type} {ts : List Ty} {f : (t : Ty) → t ∈ ts → (Ty.semWith D T' t).1 → β} {f' : (t : Ty) → t ∈ ts → (Ty.semWith D T t).1 → β}
    (hf : ∀ t m (h : t.within T.has = true) y, f t m (Ty.pullV hT h y) = f' t m y) : (us : List Ty) → (m : ∀ t ∈ us, t ∈ ts) →
    (h : (Ty.tuple us).within T.has = true) → (y : (Ty.semsWith D T us).1) →
    Dens.mapMem.go ts f us m (Ty.pullV (t := .tuple us) hT h y) = Dens.mapMem.go ts f' us m y
  | [], _, _, () => rfl
  | u :: us, m, h, y => by
    have h' := Ty.within_tuple.1 h
    have hu := h' u List.mem_cons_self
    have hus : (Ty.tuple us).within T.has = true := Ty.within_tuple.2 fun w hw => h' w (List.mem_cons_of_mem _ hw)
    rw [Ty.pullV_tuple hT h hu hus y]
    exact congr (congrArg List.cons (hf u _ hu y.1)) (mapMem_go_pull hf us _ hus y.2)

theorem altsSizes_pull : {vs : List (Alt Ty)} → (h : ∀ a ∈ vs, ∀ u ∈ a.tys, u.within T.has = true) →
    (∀ a ∈ vs, ∀ t ∈ a.tys, ∀ (hw : t.within T.has = true) (y : (Ty.semWith D T t).1), Ty.sizes t (Ty.pullV hT hw y) = Ty.sizes t y) →
    (y : (Ty.semAltsWith D T vs).1) →
    Dens.mapMem _ (Alts.view (Ty.pullAlts hT h y)).2 (fun t _ z => Ty.sizes t z) = Dens.mapMem _ (Alts.view y).2 (fun t _ z => Ty.sizes t z)
  | [], _, _, y => nomatch y
  | a :: vs, h, hs, y => by
    have ha : (Ty.tuple a.tys).within T.has = true := Ty.within_tuple.2 (h a List.mem_cons_self)
    have hvs := fun b hb => h b (List.mem_cons_of_mem a hb)
    match y with
    | .inl y => rw [Ty.pullAlts_inl hT a vs h ha y]; exact mapMem_go_pull hT (hs a List.mem_cons_self) _ _ ha y
    | .inr y => rw [Ty.pullAlts_inr hT a vs h hvs y]; exact altsSizes_pull hvs (fun b hb => hs b (List.mem_cons_of_mem _ hb)) y

theorem altsSizes_cast {vs vs' : List (Alt Ty)} (e : vs = vs') (x : (Ty.semAltsWith D T vs).1) :
    Dens.mapMem _ (Alts.view (cast (congrArg (fun vs => (Ty.semAltsWith D T vs).1) e) x)).2 (fun t _ z => Ty.sizes t z) =
      Dens.mapMem _ (Alts.view x).2 (fun t _ z => Ty.sizes t z) := by
  subst e; rfl

theorem sizes_list {t : Ty} (xs : (Ty.semWith D T (.list t)).1) :
    Ty.sizes (.list t) xs = (.list t, (show List (Ty.semWith D T t).1 from xs).length) ::
      (show List (Ty.semWith D T t).1 from xs).flatMap (Ty.sizes t) := by rw [Ty.sizes]

theorem sizes_bag {t : Ty} (xs : (Ty.semWith D T (.bag t)).1) :
    Ty.sizes (.bag t) xs = (.bag t, (show List (Ty.semWith D T t).1 from xs).length) ::
      (show List (Ty.semWith D T t).1 from xs).flatMap (Ty.sizes t) := by rw [Ty.sizes]

theorem sizes_pull : (t : Ty) → (h : t.within T.has = true) → (y : (Ty.semWith D T t).1) → Ty.sizes t (Ty.pullV hT h y) = Ty.sizes t y
  | .int, _, _ | .str, _, _ | .bool, _, _ | .fn .., _, _ | .param _, _, _ | .point _, _, _ | .span, _, _ | .id, _, _ | .dsl .., _, _ => by
    simp only [Ty.sizes]
  | .list t, h, y => by
    have ht : t.within T.has = true := by simpa using h
    rw [Ty.pullV_list hT h ht]
    refine (sizes_list _).trans (Eq.trans ?_ (sizes_list y).symm)
    exact congr (congrArg _ (congrArg _ (List.length_map _))) ((List.flatMap_map _ _ _).trans (congrArg (List.flatMap · y) (funext fun z => sizes_pull t ht z)))
  | .bag t, h, y => by
    have ht : t.within T.has = true := by simpa using h
    rw [Ty.pullV_bag hT h ht]
    refine (sizes_bag _).trans (Eq.trans ?_ (sizes_bag y).symm)
    exact congr (congrArg _ (congrArg _ (List.length_map _))) ((List.flatMap_map _ _ _).trans (congrArg (List.flatMap · y) (funext fun z => sizes_pull t ht z)))
  | .table k w, h, y => by
    have hk := (Ty.within_table.1 h).1
    have hw := (Ty.within_table.1 h).2
    simp only [Ty.sizes, Ty.pullV_table hT h hk hw, List.length_map, List.flatMap_map]
    exact congrArg _ (congrArg (List.flatMap · y.1) (funext fun z => congr (congrArg _ (sizes_pull k hk _)) (sizes_pull w hw _)))
  | .tuple ts, h, y => by
    rw [Ty.sizes, Ty.sizes]
    exact congrArg _ (mapMem_go_pull hT (fun t _ ht y => sizes_pull t ht y) _ _ h y)
  | .adt n a, h, y => by
    rw [Ty.sizes, Ty.sizes, Ty.pullV_adt hT h y]
    exact congrArg _ ((altsSizes_cast (TypeDecl.altsAt_le hT (Ty.within_adt.1 h).1 a).symm _).trans
      (altsSizes_pull hT _ (fun _ _ t _ hw z => sizes_pull t hw z) _))
termination_by t => t.size T

theorem sizes_push {t : Ty} (h : t.within T.has = true) (y : (Ty.semWith D T' t).1) : Ty.sizes t (Ty.pushV hT h y) = Ty.sizes t y := by
  rw [← sizes_pull hT t h, Ty.pullV_pushV]

end

inductive OwnKindRel {T T' : Signatures} : (e : Ty) × OwnKind T e → (e : Ty) × OwnKind T' e → Prop
  | mk {e : Ty} {n : HandleName} {i : Ty} {runs : OwnRuns} {s : SiteOf T (Ty.fn [runs.response] (.list e))} {s' : SiteOf T' (Ty.fn [runs.response] (.list e))}
      {h : i.comparable T = true} {h' : i.comparable T' = true} : s.Rel s' → OwnKindRel ⟨e, ⟨n, i, runs, s, h⟩⟩ ⟨e, ⟨n, i, runs, s', h'⟩⟩

theorem siteRel_eq {T T' : Signatures} {a b : AnySite T} {c : AnySite T'} (ha : SiteRel a c) (hb : SiteRel b c) : a = b := by
  cases ha with
  | @mk _ _ s _ h => cases hb with
    | @mk _ _ u _ h' =>
      obtain ⟨n, _⟩ := s
      obtain ⟨m, _⟩ := u
      cases h.trans h'.symm
      rfl

section
variable {T : Program} {K : Closed T}

theorem sitesOf_mem_rel {P : List (AnySite T)} {P' : List (AnySite K.program)} (hP : ∀ x' ∈ P', ∃ x ∈ P, SiteRel x x') {t : Ty} {s' : SiteOf K.program t}
    (hs : s' ∈ sitesOf P' t) : ∃ s ∈ sitesOf P t, s.Rel s' := by
  obtain ⟨x, hx, hr⟩ := hP _ (mem_sitesOf.1 hs)
  obtain ⟨Γ, s'⟩ := s'
  obtain ⟨Δ, u, s⟩ := x
  obtain ⟨rfl, rfl, hn⟩ : Δ = Γ ∧ u = t ∧ s.name = s'.site.name := by cases hr with | mk hn => exact ⟨rfl, rfl, hn⟩
  exact ⟨⟨_, s, (Ty.isStructureFree_eq_le K.le (K.site_within s'.site).2).symm.trans s'.ht⟩, mem_sitesOf.2 hx, .mk hn⟩

theorem handleKinds_rel {es es' : List Ty} (hes : ∀ e ∈ es', e ∈ es) {P : List (AnySite T)} {P' : List (AnySite K.program)}
    (hP : ∀ x' ∈ P', ∃ x ∈ P, SiteRel x x') (h : HandleSite) : ∀ k' ∈ handleKinds es' P' h, k'.2.payload.within K.types.has = true →
      ∃ k ∈ handleKinds es P h, OwnKindRel k k' := by
  intro k' hk hw
  cases h with
  | ownCommand n _ e i j =>
    unfold handleKinds at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · rename_i hc
      obtain ⟨s', hs, rfl⟩ := List.mem_map.1 hk
      rw [dite_eq_left ((Ty.comparable_le K.le hw).symm.trans hc)]
      obtain ⟨s, hs, hr⟩ := sitesOf_mem_rel hP hs
      exact ⟨_, List.mem_map_of_mem hs, .mk hr⟩
    · cases hk
  | ownQuery n _ i o =>
    unfold handleKinds at hk ⊢
    dsimp only at hk ⊢
    split at hk
    · rename_i hc
      obtain ⟨e, he, hk⟩ := List.mem_flatMap.1 hk
      obtain ⟨s', hs, rfl⟩ := List.mem_map.1 hk
      rw [dite_eq_left ((Ty.comparable_le K.le hw).symm.trans hc)]
      obtain ⟨s, hs, hr⟩ := sitesOf_mem_rel hP hs
      exact ⟨_, List.mem_flatMap.2 ⟨e, hes e he, List.mem_map_of_mem hs⟩, .mk hr⟩
    · cases hk
  | _ => cases hk

theorem sendKinds_rel {es es' : List Ty} (hes : ∀ e ∈ es', e ∈ es) {P : List (AnySite T)} {P' : List (AnySite K.program)}
    (hP : ∀ x' ∈ P', ∃ x ∈ P, SiteRel x x') {H H' : List HandleSite} (hH : H = H') {w : SendSite T} {w' : SendSite K.program} (hw : w.Rel w') :
    ∀ k' ∈ w'.kinds es' P' H', k'.2.payload.within K.types.has = true → ∃ k ∈ w.kinds es P H, OwnKindRel k k' := by
  intro k' hk hwk
  obtain ⟨x, hx, hk⟩ := List.mem_flatMap.1 hk
  have hS : ∀ x' ∈ w'.sitesIn P', ∃ x ∈ w.sitesIn P, SiteRel x x' := by
    have hs := hw.site
    unfold SendSite.sitesIn
    revert hs
    generalize w.site = a
    generalize w'.site = a'
    intro hs
    cases hs with
    | none => exact hP
    | some hs =>
      intro x' hx
      dsimp only at hx
      obtain ⟨hm, he⟩ := List.mem_filter.1 hx
      obtain ⟨x, hxP, hr⟩ := hP x' hm
      obtain rfl := beq_iff_eq.1 he
      exact ⟨x, List.mem_filter.2 ⟨hxP, beq_iff_eq.2 (siteRel_eq hr hs)⟩, hr⟩
  obtain ⟨k, hk, hr⟩ := handleKinds_rel hes hS x k' hk hwk
  exact ⟨k, List.mem_flatMap.2 ⟨x, handlesIn_eq hw hH ▸ hx, hk⟩, hr⟩

variable {v : ServiceV T} {k : StepKind v} (h : (v.only k).KeptBy K)

theorem rootFuns_unit : ∀ f' ∈ rootFuns ((v.only k).cut h), ∃ f ∈ rootFuns v, AnyClosure.CutTo K f f' := by
  intro f' hf
  obtain ⟨f, hf, hr⟩ := forall2_mem_right (rootFuns_cut h) f' hf
  exact ⟨f, ServiceV.rootFuns_only k f hf, hr⟩

theorem reachSites_unit (U : ProgramUses T) (U' : ProgramUses K.program) :
    ∀ x' ∈ reachSites U' ((v.only k).cut h), ∃ x ∈ reachSites U v, SiteRel x x' := by
  intro x' hx
  rw [U.eq, reachSites]
  rw [U'.eq, reachSites] at hx
  obtain ⟨f', hf, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨f, hm, hr⟩ := rootFuns_unit h f' hf
  cases hr with
  | mk hk =>
    obtain ⟨x, hx, hr⟩ := forall2_mem_right (Closure.cut_row _ hk) x' hx
    exact ⟨x, List.mem_flatMap.2 ⟨_, hm, hx⟩, hr⟩

theorem reachCaps_unit : ∀ p ∈ reachCaps ((v.only k).cut h), p ∈ reachCaps v := by
  unfold reachCaps
  intro p hp
  obtain ⟨f', hf, hp⟩ := List.mem_flatMap.1 hp
  obtain ⟨f, hm, hr⟩ := rootFuns_unit h f' hf
  cases hr with
  | mk hk => exact List.mem_flatMap.2 ⟨_, hm, sizes_push K.le hk.within.1 _ ▸ hp⟩

/-- The service's slots, for its unit: a state holds what steps of other kinds wrote. -/
def Slots.unit (sl : Slots v) : Slots ((v.only k).cut h) where
  counts := sl.counts
  written := sl.written
  caps t := Nat.le_trans (longestCap_mono (reachCaps_unit h) t) (sl.caps t)
  instances m hm := by
    obtain ⟨m, hm', hk, rfl⟩ := ServiceV.machine_cut h hm
    exact sl.instances m hm'

theorem eventTys_unit (U : ProgramUses T) (U' : ProgramUses K.program) :
    ∀ e ∈ eventTys ((v.only k).cut h) (reachSites U' ((v.only k).cut h)), e ∈ eventTys v (reachSites U v) := by
  intro e he
  rw [mem_dedupBy ty_same_iff] at he ⊢
  rcases List.mem_cons.1 he with rfl | he
  · exact List.mem_cons_self
  · obtain ⟨x', hx, he⟩ := List.mem_filterMap.1 he
    obtain ⟨x, hxv, hr⟩ := reachSites_unit h U U' x' hx
    cases hr with
    | mk =>
      dsimp only at he
      split at he
      · cases he; exact List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, hxv, rfl⟩)
      · cases he

/-- The unit's kinds have sorts where the service's have: each table reads their types as the program's does. -/
theorem sorteds_unit (lf : LayoutFacts v) (lf' : LayoutFacts ((v.only k).cut h)) {ts : List Ty} (hw : ∀ t ∈ ts, t.within K.types.has = true)
    (hs : Ty.sorteds lf'.table ts = true) : Ty.sorteds lf.table ts = true := by
  have hw' : ∀ t ∈ ts, t.within T.has = true := fun t ht => Ty.within_mono (fun _ => K.le.has) t (hw t ht)
  have e : Ty.sorteds lf'.table ts = Ty.sorteds K.types ts := lf'.ofPush (motive := fun S => Ty.sorteds S.toTypeTable ts = _) (Ty.sorteds_le (K.program.toTypeTable.le_push lf'.decl) hw)
  exact lf.sorteds_push hw' ((Ty.sorteds_le K.le hw).trans (e.symm.trans hs))

variable {W : NodeRef → Prop}

theorem ownKinds_unit (c' : CheckedSpec K.program W) (hv' : (v.only k).cut h ∈ c'.spec.services) (lf : LayoutFacts v)
    (lf' : LayoutFacts ((v.only k).cut h)) {e : Ty}
    {k' : OwnKind K.program e} (hk : ⟨e, .own k'⟩ ∈ requestKinds lf') : ∃ k, ⟨e, .own k⟩ ∈ requestKinds lf ∧ OwnKindRel ⟨e, k⟩ ⟨e, k'⟩ := by
  have hwk := requestKinds_within c' hv' lf' _ hk
  unfold requestKinds at hk ⊢
  rcases List.mem_append.1 hk with hk | hk
  · obtain ⟨hk, -⟩ := (RequestKinds.mem_ordered _).1 hk
    obtain ⟨_, -, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨_, -, hk⟩ := List.mem_map.1 hk
    cases hk
  · obtain ⟨hk, hs⟩ := (RequestKinds.mem_ordered _).1 hk
    obtain ⟨⟨_, _⟩, hm, he⟩ := List.mem_map.1 hk
    cases he
    obtain ⟨f', hf, hk⟩ := List.mem_flatMap.1 hm
    obtain ⟨f, hfv, hr⟩ := rootFuns_unit h f' hf
    obtain ⟨w', hw, hk⟩ := List.mem_flatMap.1 hk
    cases hr with
    | mk hc =>
      rw [lf'.uses.eq] at hw hk
      obtain ⟨w, hwv, hwr⟩ := forall2_mem_right (Closure.cut_sends _ hc) w' hw
      obtain ⟨k, hkv, hr⟩ := sendKinds_rel (eventTys_unit h T.uses _) (fun x' hx => forall2_mem_right (Closure.cut_row _ hc) x' hx) (Closure.cut_handles _ hc) hwr _ hk (hwk _ List.mem_cons_self)
      cases hr with
      | @mk _ _ _ _ _ _ hcmp _ hs' =>
        rw [lf.uses.eq]
        refine ⟨_, List.mem_append_right _ ((RequestKinds.mem_ordered _).2 ⟨?_, ?_⟩), .mk (h := hcmp) hs'⟩
        · refine List.mem_map.2 ⟨⟨_, _⟩, List.mem_flatMap.2 ⟨_, hfv, List.mem_flatMap.2 ⟨w, hwv, ?_⟩⟩, rfl⟩
          exact hkv
        cases hs' with
        | mk => exact sorteds_unit h lf lf' hwk hs

theorem commandCodes_rel (S : Ty → Nat) {R : ValRen} {d e : Ty} {s : Side} {x : CommandEntry T d e s} {y : CommandEntry K.program d e s} (hr : x.Rel R y) :
    RuleV.fits S x.validates ∧ (x.decide.fits S).1 ∧ RuleV.fits S x.ensures → RuleV.fits S y.validates ∧ (y.decide.fits S).1 ∧ RuleV.fits S y.ensures := by
  cases hr with
  | mk _ h1 h2 h3 => exact And.imp (RuleV.fits_rel K.rel S h1).1 (And.imp (h2.fits K.rel S).1.1 (RuleV.fits_rel K.rel S h3).1)

theorem queryCodes_rel (S : Ty → Nat) {R : ValRen} {d : Ty} {s : Side} {x : QueryEntry T d s} {y : QueryEntry K.program d s} (hr : x.Rel R y) :
    RuleV.fits S x.validates ∧ (x.resolve.fits S).1 → RuleV.fits S y.validates ∧ (y.resolve.fits S).1 := by
  cases hr with
  | mk _ h1 h2 => exact And.imp (RuleV.fits_rel K.rel S h1).1 (h2.fits K.rel S).1.1

theorem wrapCodes_rel (S : Ty → Nat) {R : ValRen} {e : Ty} {x : SubscriptionDecl T e} {y : SubscriptionDecl K.program e} (hr : x.Rel R y) :
    (x.wrap.fits S).1 → (y.wrap.fits S).1 := by
  cases hr with
  | mk h => exact (h.fits K.rel S).1.1

theorem optionRel_some {α β : Type} {r : α → β → Prop} {a : Option α} {b : Option β} {y : β} (h : Option.Rel r a b) (hb : b = some y) :
    ∃ x, a = some x ∧ r x y := by
  subst hb; cases h with | some h => exact ⟨_, rfl, h⟩

theorem ownCodesFit_unit (S : Ty → Nat) (he : v.Equivariant) {x : OwnKind T v.event} {x' : OwnKind K.program v.event} (hx : OwnKindRel ⟨_, x⟩ ⟨_, x'⟩) :
    ownCodesFit (v := v) S x → ownCodesFit (v := (v.only k).cut h) S x' := by
  have hv := ServiceV.unit_stepRel k h he ValRen.refl
  cases hx with
  | @mk _ n i runs =>
    cases runs with
    | command j =>
      intro hf r' hr'
      obtain ⟨r, hr, hrel⟩ := optionRel_some (ownCommand_ren (R := ⟨ValRen.refl, PartialBijection.refl⟩) (ds := v.declared) hv n i j) hr'
      exact commandCodes_rel S hrel (hf r hr)
    | query o =>
      intro hf r' hr'
      obtain ⟨r, hr, hrel⟩ := optionRel_some (ownQuery_ren (R := ⟨ValRen.refl, PartialBijection.refl⟩) (ds := v.declared) hv n i o) hr'
      exact queryCodes_rel S hrel (hf r hr)

/-- Where the codes of the service's own requests fit the counts, those of the unit's do. -/
theorem sitesFit_unit (c' : CheckedSpec K.program W) (hv' : (v.only k).cut h ∈ c'.spec.services) (he : v.Equivariant) (lf : LayoutFacts v) (lf' : LayoutFacts ((v.only k).cut h)) {sl : Slots v}
    {sl' : Slots ((v.only k).cut h)} (hc : sl'.count = sl.count) : SitesFit (.ofService lf sl) v → SitesFit (.ofService lf' sl') ((v.only k).cut h) := by
  intro hf hl ⟨i, k'⟩ hk
  obtain ⟨x, hx, hr⟩ := ownKinds_unit h c' hv' lf lf' (RequestKinds.mem_ofEvent.1 (List.mem_of_getElem? (RequestKinds.mem_owns.1 hk)))
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (RequestKinds.mem_ofEvent.2 hx)
  have := ownCodesFit_unit h _ he hr (hf hl (j, x) (RequestKinds.mem_owns.2 hj))
  rw [ofService_count, hc, ← ofService_count lf sl]
  exact this

end

end Tazuna.Smt
