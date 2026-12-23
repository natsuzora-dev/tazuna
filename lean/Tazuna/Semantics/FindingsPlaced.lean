import Tazuna.Semantics.Reach

/-! Every finding of check is about a construct the IR writes: a value of the spec names only written constructs
(`UnresolvedSpec.Reach`), and so does each closure and each definition a finding reads. -/

namespace Tazuna.Ir

variable {T : TypeTable} {P : List (AnySite T)} {W : NodeRef → Prop}

theorem mem_of_laterDups {α : Type} {key : α → String} {a : α} : {xs : List α} → a ∈ laterDups key xs → a ∈ xs
  | _ :: _, h => (List.mem_append.1 h).elim (fun h => List.mem_cons_of_mem _ (List.mem_filter.1 h).1) fun h =>
    List.mem_cons_of_mem _ (mem_of_laterDups h)

theorem DeclaredV.Reach.written {d e c : Ty} : {x : DeclaredV T d e c} → x.Reach P W → W x.ref
  | .command _, h => CommandEntry.Reach.ref h
  | .query _, h => QueryEntry.Reach.ref h
  | .ownCommand _, h => CommandEntry.Reach.ref h
  | .ownQuery _, h => QueryEntry.Reach.ref h
  | .externalCommand .., h | .externalQuery .., h | .topic .., h => h

theorem ServiceIn.Reach.lineTypesAt {O N : Type} {v : ServiceIn T O N} (h : v.Reach P W) :
    ∀ x ∈ v.lineTypesAt, W x.ref := by
  have hv := h.ref
  have hc := fun x hx => (h.commands x hx).ref
  have hq := fun x hx => (h.queries x hx).ref
  have hoc := fun x hx => (h.ownCommands x hx).ref
  have hoq := fun x hx => (h.ownQueries x hx).ref
  intro x hx
  simp only [ServiceIn.lineTypesAt, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  grind

theorem ServiceIn.Reach.topicsAt {O N : Type} {v : ServiceIn T O N} (h : v.Reach P W) :
    ∀ x ∈ v.topicsAt, W x.ref := by
  intro x hx
  obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact (h.declarations d hd).written

theorem ServiceIn.Reach.stateTypesAt {O N : Type} {v : ServiceIn T O N} (h : v.Reach P W) :
    ∀ x ∈ v.stateTypesAt, W x.ref := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h.ref
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    exact (h.machines m hm).ref

theorem ServiceIn.Reach.declaredNames {O N : Type} {v : ServiceIn T O N} (h : v.Reach P W) :
    ∀ x ∈ v.declaredNames, W x.2 := by
  have hc := fun x hx => (h.commands x hx).ref
  have hq := fun x hx => (h.queries x hx).ref
  have hoc := fun x hx => (h.ownCommands x hx).ref
  have hoq := fun x hx => (h.ownQueries x hx).ref
  have hm := fun x hx => (h.machines x hx).ref
  have hd := fun x hx => (h.declarations x hx).written
  have hr := fun x hx => (h.reactions x hx).ref
  have hl := fun x hx => (h.deadlines x hx).ref
  intro x hx
  simp only [ServiceIn.declaredNames, ServiceIn.requestNames, List.mem_append, List.mem_map, List.mem_filterMap,
    Option.map_eq_some_iff] at hx
  grind

theorem Least.mem_of_below {rows : List Least} {r : Least} (h : r ∈ Least.below rows) : r ∈ rows := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h <;> cases h
  exact hx

theorem UnresolvedService.leasts_placed {v : UnresolvedService T} (h : v.Reach P W) : ∀ r ∈ v.leasts, W r.ref := by
  intro r hr
  simp only [UnresolvedService.leasts, List.cons_append, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_map] at hr
  rcases hr with rfl | ⟨m, hm, hr⟩ | ⟨x, hx, rfl⟩
  · exact h.ref
  · split at hr <;> cases hr
    rename_i ht
    exact ((h.machines m hm).timers _ ht).lateness
  · exact (h.deadlines x hx).ref

theorem UnresolvedService.findings_placed {v : UnresolvedService T} (h : v.Reach P W) :
    ∀ f ∈ v.findings.all, W f.ref := by
  have hv := h.ref
  have hm := fun x hx => (h.machines x hx).ref
  have hc := fun x hx => (h.commands x hx).ref
  have hoc := fun x hx => (h.ownCommands x hx).ref
  have hs := fun x hx => (h.subscriptions x hx).ref
  have hl := ServiceIn.Reach.lineTypesAt h
  have ht := ServiceIn.Reach.topicsAt h
  have hst := ServiceIn.Reach.stateTypesAt h
  have hn := ServiceIn.Reach.declaredNames h
  have hle := UnresolvedService.leasts_placed h
  intro f hf
  simp only [ServiceFindings.all, ServiceFindings.rules, UnresolvedService.findings, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_map, List.mem_filterMap] at hf
  rcases hf with ⟨m, hx, hf⟩ | hf | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ |
    (⟨x, hx, hf⟩ | ⟨x, hx, hf⟩) | ⟨x, hx, hf⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, hf⟩
  · split at hf <;> cases hf; exact hm m hx
  · split at hf <;> simp only [List.mem_singleton, List.not_mem_nil] at hf; subst hf; exact hv
  · exact hn x (mem_of_laterDups hx)
  · exact hs x (mem_of_laterDups hx)
  · split at hf <;> cases hf; exact hx.elim (hl x) (ht x)
  · split at hf <;> cases hf; exact hst x hx
  · split at hf <;> cases hf; exact hs x hx
  · split at hf <;> cases hf; exact hc x hx
  · split at hf <;> cases hf; exact hoc x hx
  · split at hf <;> cases hf; exact hm x hx
  · exact hle x (Least.mem_of_below hx)
  · split at hf <;> cases hf
    rcases hx with ((hx | hx) | hx) | ⟨m, hx, rfl⟩
    · exact hl x hx
    · exact ht x hx
    · exact hst x hx
    · exact hm m hx

theorem ExternalV.findings_placed {x : ExternalV T} (h : x.Placed W) : ∀ f ∈ x.findings.all, W f.ref := by
  intro f hf
  simp only [ExternalFindings.all, ExternalFindings.rules, ExternalV.findings, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_filter] at hf
  rcases hf with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, hf⟩ | ⟨d, hd, rfl⟩
  · exact h.declarations d (mem_of_laterDups hd)
  · exact h.declarations d hd.1
  · have := h.declarations d hd
    split at hf
    · split at hf <;> cases hf; exact this
    · cases hf
  · exact h.declarations d hd.1

theorem UnresolvedSpec.illegal_placed {s : UnresolvedSpec T} (h : s.Reach P W) (hP : ∀ x ∈ P, x.Placed W)
    {handles : List (NodeRef × HandleSite)} (hh : ∀ x ∈ handles, W x.1)
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} :
    ∀ f ∈ s.illegal handles P sent, W f.ref := by
  intro f hf
  simp only [UnresolvedSpec.illegal, SpecFindings.all, SpecFindings.rules, UnresolvedSpec.findings, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_flatMap] at hf
  rcases hf with ⟨x, hx, rfl⟩ | ⟨⟨x, k⟩, hx, hf⟩ | ⟨v, hv, hf⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ | ⟨v, -, x, -, hf⟩ | ⟨x, hx, hf⟩
  · rcases List.mem_append.1 (mem_of_laterDups hx) with hx | hx <;> obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    · exact (h.services v hv).ref
    · exact (h.externals v hv).ref
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hf
    have hx := List.mem_append.1 (List.fst_mem_of_mem_zipIdx hx)
    simp only [List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨v, hv, d, hd, rfl⟩ | ⟨v, hv, d, hd, rfl⟩
    · exact ((h.services v hv).declarations d hd).written
    · exact (h.externals v hv).declarations d hd
  · exact UnresolvedService.findings_placed (h.services v hv) f hf
  · exact ExternalV.findings_placed (h.externals x hx) f hf
  · split at hf <;> cases hf; exact hh _ x.2
  · split at hf <;> cases hf; exact (h.services v.1 v.2).ref
  · split at hf <;> cases hf
    exact (hP _ (mem_structureFreeSites.1 hx)).ref

theorem ModelV.leasts_placed {m : ModelV T Int} (h : m.Reach P W) : ∀ r ∈ m.leasts, W r.ref := by
  intro r hr
  simp only [ModelV.leasts, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.nil_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | ⟨b, hb, rfl⟩ | ⟨sc, hsc, hr⟩
  · exact h.ref
  · exact h.ref
  · exact h.budgets b hb
  · have hs := h.scopes sc hsc
    have := hs.boundsRef
    have := hs.exploreRef
    have := hs.searchRef
    have := hs.values
    have := fun x hx => (hs.except x hx).ref
    have := fun x hx => (hs.valuesExcept x hx).values
    grind

theorem ModelV.scopeFor_placed {m : ModelV T Int} (h : m.Reach P W) {service : String} {data : Ty} {f : ModelFinding}
    (hf : m.scopeFor service data = .error f) : W f.ref := by
  unfold ModelV.scopeFor at hf
  split at hf
  · cases hf; exact h.ref
  · rename_i sc hs
    split at hf <;> cases hf
    exact (h.scopes sc (List.mem_filter.1 (hs ▸ List.mem_singleton_self sc)).1).ref
  · rename_i a sc rest hs
    cases hf
    exact (h.scopes sc (List.mem_filter.1 (hs ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1).ref

theorem ScopeV.boundsAt_placed {N : Type} {sc : ScopeV T N} {d : Ty} (hd : sc.data = d)
    (h : ∀ x ∈ sc.except, W x.ref) :
    ∀ x ∈ (sc.boundsAt hd).except, W x.ref := by
  obtain ⟨_, data, _, except, _, _, _, _, _, _, _, _, _, _⟩ := sc
  subst hd
  exact h

theorem ModelV.illegal_placed {spec : UnresolvedSpec T} {m : ModelV T Int} (h : m.Reach P W) :
    ∀ f ∈ m.illegal spec, W f.ref := by
  intro f hf
  simp only [ModelV.illegal, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hf
  rcases hf with (⟨r, hr, rfl⟩ | ⟨sc, hsc, rfl⟩) | ⟨v, -, hf⟩
  · exact ModelV.leasts_placed h r (Least.mem_of_below hr)
  · exact (h.scopes sc hsc.1).ref
  · split at hf
    · rename_i hs
      cases List.mem_singleton.1 hf
      exact ModelV.scopeFor_placed h hs
    · rename_i sc hd hs
      have hs := h.scopes sc (ModelV.scopeFor_mem hs)
      have hb := ScopeV.boundsAt_placed hd fun x hx => (hs.except x hx).ref
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_filterMap] at hf
      rcases hf with (⟨vs, hvs, rfl⟩ | ⟨vs, hvs, rfl⟩) | (⟨⟨n, pl⟩, hx, rfl⟩ | ⟨⟨c, n⟩, hx, hf⟩) | ⟨pl, hx, rfl⟩
      · exact (hs.valuesExcept vs hvs.1).ref
      · exact (hs.valuesExcept vs (mem_of_laterDups hvs)).ref
      · obtain ⟨⟨c, n⟩, hc, hn⟩ := List.mem_filterMap.1 (mem_of_laterDups hx)
        obtain ⟨_, -, hn⟩ := Option.map_eq_some_iff.1 hn
        obtain ⟨-, rfl⟩ := Prod.mk.inj hn
        exact hb _ (List.of_mem_zip hc).1
      · have := hb c (List.of_mem_zip hx).1
        dsimp only at hf
        split at hf <;> cases hf
        split <;> exact this
      · exact hs.notCollections pl hx

theorem UnresolvedService.ruleNameRules_placed {v : UnresolvedService T} (h : v.Reach P W) :
    ∀ f ∈ v.ruleNameRules, W f.ref := by
  have hr {t : Ty} {rs : List (RuleV T t)} (hrs : ∀ r ∈ rs, r.Reach P W) :
      ∀ f ∈ (laterDups (·.name.1) rs).map fun r => Finding.mk r.ref (.duplicateName .ruleList r.name.1), W f.ref := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact (hrs r (mem_of_laterDups hr)).ref
  intro f hf
  simp only [UnresolvedService.ruleNameRules, List.mem_append, List.mem_flatMap] at hf
  rcases hf with (((((hf | ⟨m, hm, hf⟩) | ⟨c, hc, hf | hf⟩) | ⟨q, hq, hf⟩) | ⟨c, hc, hf | hf⟩) | ⟨q, hq, hf⟩)
  · exact hr h.invariants f hf
  · exact hr (h.machines m hm).invariants f hf
  · exact hr (h.commands c hc).validates f hf
  · exact hr (h.commands c hc).ensures f hf
  · exact hr (h.queries q hq).validates f hf
  · exact hr (h.ownCommands c hc).validates f hf
  · exact hr (h.ownCommands c hc).ensures f hf
  · exact hr (h.ownQueries q hq).validates f hf

theorem caseNameRules_placed {declared : List (Declaration × NodeRef)} (h : ∀ x ∈ declared, W x.2) :
    ∀ f ∈ caseNameRules declared, W f.ref := by
  intro f hf
  obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hf
  exact h x hx

theorem nameCharacterRules_placed {names : List (String × NodeRef)} (h : ∀ x ∈ names, W x.2) :
    ∀ f ∈ nameCharacterRules names, W f.ref := by
  intro f hf
  obtain ⟨x, hx, hf⟩ := List.mem_filterMap.1 hf
  dsimp only at hf
  split at hf <;> cases hf
  exact h _ hx

theorem UnresolvedSpec.givenNames_placed {s : UnresolvedSpec T} (h : s.Reach P W) : ∀ x ∈ s.givenNames, W x.2 := by
  have hr {t : Ty} {rs : List (RuleV T t)} (hrs : ∀ r ∈ rs, r.Reach P W) :
      ∀ x ∈ rs.map fun r => (r.name.1, r.ref), W x.2 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact (hrs r hr).ref
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
    have h := h.services v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap] at hx
    rcases hx with rfl | (((((hx | hx) | hx) | hx) | ⟨m, hm, hx⟩) | ⟨c, hc, hx | hx⟩) | ⟨q, hq, hx⟩
    · exact h.ref
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact (h.machines m hm).ref
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact (h.reactions m hm).ref
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact (h.deadlines m hm).ref
    · exact hr h.invariants x hx
    · exact hr (h.machines m hm).invariants x hx
    · exact hr (h.commands c hc).validates x hx
    · exact hr (h.commands c hc).ensures x hx
    · exact hr (h.queries q hq).validates x hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (h.externals e he).ref

section
variable {G : List Ty} {tbl : GlobalTable Arg G} {want : Prim → Bool}

theorem ExprAt.placed_primUses {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) :
    e.Placed W → ∀ u ∈ e.primUses tbl want, W u.ref := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.Placed W → ∀ a ∈ e.primUses tbl want, W a.ref)
    (motive_2 := fun _ _ es => es.Placed W → ∀ a ∈ es.primUses tbl want, W a.ref)
    (motive_3 := fun _ _ es => es.Placed W → ∀ a ∈ es.primUses tbl want, W a.ref)
    (motive_4 := fun _ _ p => p.Placed W → ∀ a ∈ p.primUses tbl want, W a.ref)
    (motive_5 := fun _ _ _ _ _ cs => cs.Placed W → ∀ a ∈ cs.primUses tbl want, W a.ref)
  case call =>
    intro _ _ _ f args hf ha h u hu
    simp only [ExprAt.Placed] at h
    simp only [ExprAt.primUses] at hu
    split at hu
    · rename_i u' hu'
      rcases List.mem_cons.1 hu with rfl | hu
      · unfold primUseAt at hu'
        split at hu'
        · split at hu' <;> cases hu'
          exact h.1
        · cases hu'
      · exact ha h.2 u hu
    · exact (List.mem_append.1 hu).elim (hf h.1 u) (ha h.2 u)
  case prim =>
    intro _ p args hp pl h u hu
    simp only [ExprAt.primUses] at hu
    split at hu
    · cases List.mem_singleton.1 hu; exact h
    · cases hu
  all_goals intros
  all_goals rename_i h a ha
  all_goals simp only [ExprAt.Placed, ExprsAt.Placed, ItemsAt.Placed, PatchAt.Placed, ClausesAt.Placed] at h
  all_goals simp only [ExprAt.primUses, ExprsAt.primUses, ItemsAt.primUses, PatchAt.primUses, ClausesAt.primUses,
    List.mem_append, List.not_mem_nil] at ha
  all_goals grind
end

theorem Closure.placed_uses {α : Type} {c : Collect T α} {Q : α → Prop}
    (hc : ∀ {G Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t), D.Placed W → e.Placed W → ∀ x ∈ c D e, Q x)
    {t : Ty}
    (f : Closure T t) (h : f.asSite.Placed W) : ∀ x ∈ f.uses c, Q x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hc _ _ h.defs h.body x hx
  · obtain ⟨w, -, hx⟩ := List.mem_flatMap.1 hx
    exact Defs.placed_collect hc _ h.defs x (Defs.uses_sub c _ w.2 x hx)

theorem Defs.placed_stepPrimUses {want : Prim → Bool} : {G : List Ty} → {D : Defs T G} → D.Placed W →
    ∀ u ∈ D.stepPrimUses want, W u.ref
  | [], .nil, _, _, hu => nomatch hu
  | _ :: _, .snoc _ t _, h, u, hu => by
    rcases List.mem_append.1 hu with hu | hu
    · exact Defs.placed_stepPrimUses h.1 u hu
    · split at hu
      · cases hu
      · exact ExprAt.placed_primUses _ h.2 u hu

theorem Defs.placed_primUsesAll {want : Prim → Bool} : {G : List Ty} → {D : Defs T G} → D.Placed W →
    ∀ u ∈ D.primUsesAll want, W u.ref
  | [], .nil, _, _, hu => nomatch hu
  | _ :: _, .snoc _ _ _, h, u, hu =>
    (List.mem_append.1 hu).elim (Defs.placed_primUsesAll h.1 u) (ExprAt.placed_primUses _ h.2 u)

theorem Defs.outsideNameRules_placed {G : List Ty} {D : Defs T G} (h : D.Placed W) :
    ∀ f ∈ D.outsideNameRules, W f.ref := by
  intro f hf
  obtain ⟨u, hu, hf⟩ := List.mem_filterMap.1 hf
  have := Defs.placed_stepPrimUses h u hu
  split at hf <;> cases hf
  exact this

theorem Defs.freshNameRules_placed {G : List Ty} {D : Defs T G} (h : D.Placed W) :
    ∀ f ∈ D.freshNameRules, W f.ref := by
  intro f hf
  obtain ⟨u, hu, hf⟩ := List.mem_filterMap.1 hf
  have := Defs.placed_primUsesAll h u hu
  split at hf <;> cases hf
  exact this

theorem Defs.freshLabels_placed {G : List Ty} {D : Defs T G} (h : D.Placed W) : ∀ x ∈ D.freshLabels, W x.2 := by
  intro x hx
  obtain ⟨u, hu, hx⟩ := List.mem_filterMap.1 hx
  have := Defs.placed_primUsesAll h u hu
  split at hx <;> cases hx
  exact this

end Tazuna.Ir
