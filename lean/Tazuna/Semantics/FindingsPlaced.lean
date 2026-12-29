import Tazuna.Semantics.Reach
import Tazuna.Semantics.Bounded

namespace Tazuna.Ir

variable {T : Program} {W : NodeRef → Prop}

theorem mem_of_laterDups {α : Type} {key : α → String} {a : α} : {xs : List α} → a ∈ laterDups key xs → a ∈ xs
  | _ :: _, h => (List.mem_append.1 h).elim (fun h => List.mem_cons_of_mem _ (List.mem_filter.1 h).1) fun h =>
    List.mem_cons_of_mem _ (mem_of_laterDups h)

theorem DeclaredV.Placed.written {d e c : Ty} : {x : DeclaredV T d e c} → x.Placed W → W x.ref
  | .command _, h => CommandEntry.Placed.ref h
  | .query _, h => QueryEntry.Placed.ref h
  | .ownCommand _, h => CommandEntry.Placed.ref h
  | .ownQuery _, h => QueryEntry.Placed.ref h
  | .externalCommand .., h | .externalQuery .., h | .topic .., h => h

theorem ServiceIn.Placed.pastBounds {O N : Type} {v : ServiceIn T O N} (h : v.Placed W) {b : BoundsV T Nat v.data} :
    ∀ x ∈ v.pastBounds b, W x.ref := by
  obtain ⟨⟨⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 hy with hy | hy
  · rcases List.mem_cons.1 hy with rfl | hy
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact h.ref
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact (h.machines m hm).ref
  · obtain ⟨d, hd, hy⟩ := List.mem_flatMap.1 hy
    have hr := (h.declarations d hd).written
    cases d <;> first
      | exact absurd hy List.not_mem_nil
      | (obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
         obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
         exact hr)

theorem UnresolvedService.Placed.lineTypesAt {v : UnresolvedService T} (h : v.Placed W) :
    ∀ x ∈ v.lineTypesAt, W x.ref := by
  have hv := h.ref
  have hc := fun x hx => (h.commands x hx).ref
  have hq := fun x hx => (h.queries x hx).ref
  have hoc := fun x hx => (h.ownCommands x hx).ref
  have hoq := fun x hx => (h.ownQueries x hx).ref
  intro x hx
  simp only [ServiceIn.lineTypesAt, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  grind

theorem UnresolvedService.Placed.topicsAt {v : UnresolvedService T} (h : v.Placed W) :
    ∀ x ∈ v.topicsAt, W x.ref := by
  intro x hx
  obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact (h.declarations d hd).written

theorem UnresolvedService.Placed.stateTypesAt {v : UnresolvedService T} (h : v.Placed W) :
    ∀ x ∈ v.stateTypesAt, W x.ref := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h.ref
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    exact (h.machines m hm).ref

theorem UnresolvedService.Placed.declaredNames {v : UnresolvedService T} (h : v.Placed W) :
    ∀ x ∈ v.declaredNames, W x.2 := by
  have hc := fun x hx => (h.commands x hx).ref
  have hq := fun x hx => (h.queries x hx).ref
  have hoc := fun x hx => (h.ownCommands x hx).ref
  have hoq := fun x hx => (h.ownQueries x hx).ref
  have hm := fun x hx => (h.machines x hx).ref
  have hd := fun x hx => (h.declarations x hx).written
  have hr := fun x hx => h.reactions x hx
  have hl := fun x hx => h.deadlines x hx
  intro x hx
  simp only [ServiceIn.declaredNames, ServiceIn.requestNames, List.mem_append, List.mem_map, List.mem_filterMap,
    Option.map_eq_some_iff] at hx
  grind

theorem FlooredNumber.mem_of_below {rows : List FlooredNumber} {r : FlooredNumber} (h : r ∈ FlooredNumber.below rows) : r ∈ rows := by
  obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 h
  split at h <;> cases h
  exact hx

theorem UnresolvedService.leasts_placed {v : UnresolvedService T} (h : v.Placed W) : ∀ r ∈ v.leasts, W r.ref := by
  intro r hr
  simp only [UnresolvedService.leasts, List.cons_append, List.mem_cons, List.mem_append, List.mem_filterMap, List.mem_map] at hr
  rcases hr with rfl | ⟨m, hm, hr⟩ | ⟨x, hx, rfl⟩
  · exact h.ref
  · split at hr <;> cases hr
    rename_i ht
    exact (h.machines m hm).timers _ ht
  · exact h.deadlines x hx

theorem UnresolvedService.findings_placed {v : UnresolvedService T} (h : v.Placed W) :
    ∀ f ∈ v.findings.all, W f.ref := by
  have hv := h.ref
  have hm := fun x hx => (h.machines x hx).ref
  have hc := fun x hx => (h.commands x hx).ref
  have hoc := fun x hx => (h.ownCommands x hx).ref
  have hs := fun x hx => h.subscriptions x hx
  have hl := UnresolvedService.Placed.lineTypesAt h
  have ht := UnresolvedService.Placed.topicsAt h
  have hst := UnresolvedService.Placed.stateTypesAt h
  have hn := UnresolvedService.Placed.declaredNames h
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
  · exact hle x (FlooredNumber.mem_of_below hx)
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

theorem UnresolvedSpec.illegal_placed {s : UnresolvedSpec T} (h : s.Placed W) (hP : T.code.Placed W)
    {handles : List (NodeRef × HandleSite)} (hh : ∀ x ∈ handles, W x.1)
    {sent : UnresolvedService T → List HandleSite} :
    ∀ f ∈ s.illegal handles sent, W f.ref := by
  intro f hf
  simp only [UnresolvedSpec.illegal, SpecFindings.all, SpecFindings.rules, UnresolvedSpec.findings, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map, List.mem_filterMap, List.mem_flatMap] at hf
  rcases hf with ⟨x, hx, rfl⟩ | ⟨⟨x, k⟩, hx, hf⟩ | ⟨v, hv, hf⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ | ⟨v, hv, x, -, hf⟩ | ⟨x, hx, hf⟩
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
  · split at hf <;> cases hf; exact (h.services v hv).ref
  · split at hf <;> cases hf
    exact (hP.2 _).1

theorem ModelV.leasts_placed {m : ModelV T Int} (h : m.Placed W) : ∀ r ∈ m.leasts, W r.ref := by
  intro r hr
  simp only [ModelV.leasts, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
    List.nil_append] at hr
  rcases hr with rfl | rfl | ⟨sc, hsc, hr⟩
  · exact h.ref
  · exact h.ref
  · have hs := h.scopes sc hsc
    have := hs.boundsRef
    have := hs.exploreRef
    have := hs.values
    have := fun x hx => hs.except x hx
    have := fun x hx => (hs.valuesExcept x hx).values
    grind

theorem ModelV.scopeFor_placed {m : ModelV T Int} (h : m.Placed W) {service : String} {data : Ty} {f : ModelFinding}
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
  obtain ⟨_, data, _, except, _, _, _, _, _, _, _, _⟩ := sc
  subst hd
  exact h

theorem ModelV.illegal_placed {spec : UnresolvedSpec T} {m : ModelV T Int} (h : m.Placed W) :
    ∀ f ∈ m.illegal spec, W f.ref := by
  intro f hf
  simp only [ModelV.illegal, List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hf
  rcases hf with (⟨r, hr, rfl⟩ | ⟨sc, hsc, rfl⟩) | ⟨v, -, hf⟩
  · exact ModelV.leasts_placed h r (FlooredNumber.mem_of_below hr)
  · exact (h.scopes sc hsc.1).ref
  · split at hf
    · rename_i hs
      cases List.mem_singleton.1 hf
      exact ModelV.scopeFor_placed h hs
    · rename_i sc hd hs
      have hs := h.scopes sc (ModelV.scopeFor_mem hs)
      have hb := ScopeV.boundsAt_placed hd fun x hx => hs.except x hx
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

theorem UnresolvedService.ruleNameRules_placed {v : UnresolvedService T} (h : v.Placed W) :
    ∀ f ∈ v.ruleNameRules, W f.ref := by
  have hr {t : Ty} {rs : List (RuleV T t)} (hrs : ∀ r ∈ rs, W r.ref) :
      ∀ f ∈ (laterDups (·.name.1) rs).map fun r => Finding.mk r.ref (.duplicateName .ruleList r.name.1), W f.ref := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact hrs r (mem_of_laterDups hr)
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

theorem UnresolvedSpec.givenNames_placed {s : UnresolvedSpec T} (h : s.Placed W) : ∀ x ∈ s.givenNames, W x.2 := by
  have hr {t : Ty} {rs : List (RuleV T t)} (hrs : ∀ r ∈ rs, W r.ref) :
      ∀ x ∈ rs.map fun r => (r.name.1, r.ref), W x.2 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact hrs r hr
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨v, hv, hx⟩ := List.mem_flatMap.1 hx
    have h := h.services v hv
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap] at hx
    rcases hx with rfl | (((((hx | hx) | hx) | hx) | ⟨m, hm, hx⟩) | ⟨c, hc, hx | hx⟩) | ⟨q, hq, hx⟩
    · exact h.ref
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact (h.machines m hm).ref
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact h.reactions m hm
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx; exact h.deadlines m hm
    · exact hr h.invariants x hx
    · exact hr (h.machines m hm).invariants x hx
    · exact hr (h.commands c hc).validates x hx
    · exact hr (h.commands c hc).ensures x hx
    · exact hr (h.queries q hq).validates x hx
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact (h.externals e he).ref

section
variable {k : Nat} {look : {t : Ty} → T.GlobalBelow k t → Arg} {want : Prim → Bool}

theorem ExprAt.placed_primUses {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) :
    e.Placed W → ∀ u ∈ e.primUses look want, W u.ref := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.Placed W → ∀ a ∈ e.primUses look want, W a.ref)
    (motive_2 := fun _ _ es => es.Placed W → ∀ a ∈ es.primUses look want, W a.ref)
    (motive_3 := fun _ _ es => es.Placed W → ∀ a ∈ es.primUses look want, W a.ref)
    (motive_4 := fun _ _ p => p.Placed W → ∀ a ∈ p.primUses look want, W a.ref)
    (motive_5 := fun _ _ _ _ _ cs => cs.Placed W → ∀ a ∈ cs.primUses look want, W a.ref)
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

theorem PrimUse.freshLabel?_ref {u : PrimUse} {x : String × NodeRef} (h : u.freshLabel? = some x) : x.2 = u.ref := by
  unfold PrimUse.freshLabel? at h
  split at h <;> cases h
  rfl

section
variable (h : T.code.Placed W)
include h

theorem Program.placed_primUses {want : Prim → Bool} {among : Fin T.size → Bool} : ∀ u ∈ T.primUses want among, W u.ref := by
  intro u hu
  obtain ⟨k, -, hu⟩ := List.mem_flatMap.1 hu
  split at hu
  · exact ExprAt.placed_primUses _ (Code.placed_body h k k.2) u hu
  · cases hu

theorem Program.outsideNameRules_placed (spec : T.Global (.fn [] Ty.spec)) : ∀ f ∈ T.outsideNameRules spec, W f.ref := by
  intro f hf
  obtain ⟨u, hu, hf⟩ := List.mem_filterMap.1 hf
  have := Program.placed_primUses h u hu
  split at hf <;> cases hf
  exact this

theorem Program.freshNameRules_placed : ∀ f ∈ T.freshNameRules, W f.ref := by
  intro f hf
  obtain ⟨u, hu, hf⟩ := List.mem_filterMap.1 hf
  have := Program.placed_primUses h u hu
  split at hf <;> cases hf
  exact this

theorem Program.freshLabels_placed : ∀ x ∈ T.freshLabels, W x.2 := by
  intro x hx
  obtain ⟨u, hu, hx⟩ := List.mem_filterMap.1 hx
  rw [PrimUse.freshLabel?_ref hx]
  exact Program.placed_primUses h u hu

theorem reachedLabels_placed {t : Ty} (f : Closure T t) : ∀ x ∈ f.row T.reachedLabels, W x.2 := by
  intro x hx
  refine Code.placed_collect (Q := fun x : String × NodeRef => W x.2) (fun e he x hx => ?_) h x (T.code.reached_sub _ f.site.found x hx)
  obtain ⟨u, hu, hx⟩ := List.mem_filterMap.1 hx
  rw [PrimUse.freshLabel?_ref hx]
  exact ExprAt.placed_primUses e he u hu

theorem freshLabelRules_placed {s : UnresolvedSpec T} : ∀ f ∈ freshLabelRules s, W f.ref := by
  intro f hf
  obtain ⟨v, -, hf⟩ := List.mem_flatMap.1 hf
  rcases List.mem_append.1 hf with hf | hf <;>
  · obtain ⟨x, -, hf⟩ := List.mem_flatMap.1 hf
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hf
    obtain ⟨g, -, hy⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 (mem_of_laterDups hy))
    exact reachedLabels_placed h g.2 y hy

end

end Tazuna.Ir
