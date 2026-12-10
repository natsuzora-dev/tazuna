import Tazuna.Semantics.TysWithin

/-! The types check's findings name are within the type table where the program's are (`Program.TysWithin`): so a
finding names each type by its declared name. -/

namespace Tazuna.Ir

section
variable {G : List Ty} {α β : Type} (V : Visit G α) (W : Visit G β)
  (hW : ∀ {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps), W.head f args = true)
include hW
set_option linter.unusedSectionVars false

macro "collect_simp" "at" h:ident : tactic => `(tactic| simp only [ExprAt.collect_int, ExprAt.collect_str, ExprAt.collect_bool, ExprAt.collect_var, ExprAt.collect_global,
    ExprAt.collect_prim, ExprAt.collect_ctor, ExprAt.collect_tuple, ExprAt.collect_field, ExprAt.collect_index,
    ExprAt.collect_not, ExprAt.collect_neg, ExprAt.collect_lam, ExprAt.collect_update, ExprAt.collect_call,
    ExprAt.collect_let, ExprAt.collect_bin, ExprAt.collect_case, ExprAt.collect_list, ExprAt.collect_close,
    ExprAt.collect_closeEffect, ExprsAt.collect_cons, ItemsAt.collect_cons, PatchAt.collect_keep, PatchAt.collect_set,
    ClausesAt.collect_cons, ClausesAt.collect_guarded, List.mem_append] at $h:ident)

macro "collect_simp" : tactic => `(tactic| simp only [ExprAt.collect_int, ExprAt.collect_str, ExprAt.collect_bool, ExprAt.collect_var, ExprAt.collect_global,
    ExprAt.collect_prim, ExprAt.collect_ctor, ExprAt.collect_tuple, ExprAt.collect_field, ExprAt.collect_index,
    ExprAt.collect_not, ExprAt.collect_neg, ExprAt.collect_lam, ExprAt.collect_update, ExprAt.collect_call,
    ExprAt.collect_let, ExprAt.collect_bin, ExprAt.collect_case, ExprAt.collect_list, ExprAt.collect_close,
    ExprAt.collect_closeEffect, ExprsAt.collect_cons, ItemsAt.collect_cons, PatchAt.collect_keep, PatchAt.collect_set,
    ClausesAt.collect_cons, ClausesAt.collect_guarded, List.mem_append])

/-- `x` is an own item of a node whose `W` items `ys` holds. -/
def OwnAt (x : α) (ys : List β) : Prop :=
  ∃ (Γ' : List Ty) (t' : Ty) (e' : Expr G Γ' t'), x ∈ V.own e' ∧ ∀ y ∈ e'.collect W, y ∈ ys

omit hW in
theorem OwnAt.mono {x : α} {ys zs : List β} (h : OwnAt V W x ys) (hs : ∀ y ∈ ys, y ∈ zs) : OwnAt V W x zs := by
  obtain ⟨Γ', t', e', hx, hy⟩ := h
  exact ⟨Γ', t', e', hx, fun y h => hs y (hy y h)⟩

mutual
/-- Each item a visit collects is an own item of a node, and a visit `W` that enters every call's head collects at that
node only what it collects at the whole. -/
theorem ExprAt.collect_node : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ x ∈ e.collect V, OwnAt V W x (e.collect W)
  | _, _, .int _ | _, _, .str _ | _, _, .bool _ | _, _, .var _ | _, _, .global _ | _, _, .prim .. => by
    intro x hx; collect_simp at hx; exact ⟨_, _, _, hx, fun y hy => hy⟩
  | _, _, .ctor _ es | _, _, .tuple es => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ExprsAt.collect_node es x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .list es => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ItemsAt.collect_node es x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .field _ _ _ e | _, _, .index e _ | _, _, .not e | _, _, .neg e | _, _, .lam e => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .update e p => by
    intro x hx; collect_simp at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inl (.inr hy)
    · exact (PatchAt.collect_node p x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .call f args => by
    intro x hx; collect_simp at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · split at hx
      · exact (ExprAt.collect_node f x hx).mono _ _ fun y hy => by collect_simp; simp only [hW, ite_true]; exact .inl (.inr hy)
      · cases hx
    · exact (ExprsAt.collect_node args x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .let_ e body | _, _, .bin _ e body => by
    intro x hx; collect_simp at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inl (.inr hy)
    · exact (ExprAt.collect_node body x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .case e cs _ => by
    intro x hx; collect_simp at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inl (.inr hy)
    · exact (ClausesAt.collect_node cs x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, .close _ env _ _ _ body | _, _, .closeEffect _ env _ _ _ _ body => by
    intro x hx; collect_simp at hx
    rcases hx with (hx | hx) | hx
    · exact ⟨_, _, _, hx, fun y hy => hy⟩
    · exact (ExprsAt.collect_node env x hx).mono _ _ fun y hy => by collect_simp; exact .inl (.inr hy)
    · exact (ExprAt.collect_node body x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
theorem ExprsAt.collect_node : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ x ∈ es.collect V, OwnAt V W x (es.collect W)
  | _, _, .nil => fun _ hx => by cases hx
  | _, _, .cons e es => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inl hy
    · exact (ExprsAt.collect_node es x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
theorem ItemsAt.collect_node : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ x ∈ es.collect V,
    OwnAt V W x (es.collect W)
  | _, _, .nil => fun _ hx => by cases hx
  | _, _, .cons e es => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inl hy
    · exact (ItemsAt.collect_node es x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
theorem PatchAt.collect_node : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ x ∈ p.collect V, OwnAt V W x (p.collect W)
  | _, _, .nil => fun _ hx => by cases hx
  | _, _, .keep rest => by
    intro x hx; collect_simp at hx
    exact (PatchAt.collect_node rest x hx).mono _ _ fun y hy => by collect_simp; exact hy
  | _, _, .set e rest => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact (ExprAt.collect_node e x hx).mono _ _ fun y hy => by collect_simp; exact .inl hy
    · exact (PatchAt.collect_node rest x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
theorem ClausesAt.collect_node : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} →
    (cs : Clauses G Γ t r sh ne) → ∀ x ∈ cs.collect V, OwnAt V W x (cs.collect W)
  | _, _, _, _, _, .nil => fun _ hx => by cases hx
  | _, _, _, _, _, .cons _ body rest => by
    intro x hx; collect_simp at hx
    rcases hx with hx | hx
    · exact (ExprAt.collect_node body x hx).mono _ _ fun y hy => by collect_simp; exact .inl hy
    · exact (ClausesAt.collect_node rest x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
  | _, _, _, _, _, .guarded _ g body rest => by
    intro x hx; collect_simp at hx
    rcases hx with (hx | hx) | hx
    · exact (ExprAt.collect_node g x hx).mono _ _ fun y hy => by collect_simp; exact .inl (.inl hy)
    · exact (ExprAt.collect_node body x hx).mono _ _ fun y hy => by collect_simp; exact .inl (.inr hy)
    · exact (ClausesAt.collect_node rest x hx).mono _ _ fun y hy => by collect_simp; exact .inr hy
end

end

/-- What `f` finds through a function of `D`, and through the globals the function names, `f` finds in `D`'s bodies. -/
theorem Defs.siteUses_collect {α : Type} {f : Collect α} (hf : Nested f) : {G : List Ty} → (D : Defs G) →
    ∀ s ∈ D.sites, ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ D.collect f
  | [], .nil, _, h, _, _ => nomatch h
  | _ :: _, .snoc defs _ body, s, h, y, hy => by
    simp only [Defs.sites, Defs.collect, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (Defs.siteUses_collect hf defs s h y hy)
    · obtain ⟨hG, hD⟩ := inside_defs h
      have hn := hf defs body s h
      obtain ⟨Γ, t, ⟨_, G', D', _, _, b⟩⟩ := s
      simp only at hG hD hn hy ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
      rcases hy with hy | ⟨w, -, hy⟩
      · exact .inr (hn y hy)
      · exact .inl (Defs.uses_sub f _ w.2 y hy)

/-- A function of `D` is defined over a prefix of `D`: what `f` finds in that prefix's bodies, it finds in `D`'s. -/
theorem Defs.siteDefs_collect {α : Type} (f : Collect α) : {G : List Ty} → (D : Defs G) →
    ∀ s ∈ D.sites, ∀ y ∈ s.source.defs.collect f, y ∈ D.collect f
  | [], .nil, _, h, _, _ => nomatch h
  | _ :: _, .snoc defs _ body, s, h, y, hy => by
    simp only [Defs.sites, Defs.collect, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (Defs.siteDefs_collect f defs s h y hy)
    · obtain ⟨hG, hD⟩ := inside_defs h
      obtain ⟨Γ, t, ⟨_, G', D', _, _, b⟩⟩ := s
      simp only at hG hD hy
      subst hG
      obtain rfl := eq_of_heq hD
      exact .inl hy

/-- Each send a body names lists only handles its globals make. -/
theorem sends_handles {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t) :
    ∀ w ∈ e.sends D, ∀ hs ∈ w.handles, ∀ h ∈ hs, h ∈ D.collect handlesC := by
  intro w hw0
  obtain ⟨_, _, e, hw, -⟩ := ExprAt.collect_node (sendsV D) primArgsV (fun _ _ => rfl) e w hw0
  intro hs hhs h hh
  cases e
  case prim p _ _ =>
    simp only [List.mem_ite_nil_right, List.mem_singleton] at hw
    obtain ⟨-, rfl⟩ := hw
    cases hhs
  case call as g =>
    change w ∈ (sendAt D g as).toList at hw
    unfold sendAt at hw
    by_cases hp : sendPrim g = true
    · simp only [hp, ite_true, Option.toList, List.mem_singleton] at hw
      subst hw
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hhs
      exact Defs.uses_sub handlesC D x.2 h hh
    · simp [hp] at hw
  all_goals cases hw

theorem Defs.collectSends_handles : {G : List Ty} → (D : Defs G) →
    ∀ w ∈ D.collect sendsC, ∀ hs ∈ w.handles, ∀ h ∈ hs, h ∈ D.collect handlesC
  | [], .nil, _, hw, _, _, _, _ => by simp [Defs.collect] at hw
  | _ :: _, .snoc defs _ body, w, hw, hs, hhs, h, hh => by
    simp only [Defs.collect, List.mem_append] at hw ⊢
    rcases hw with hw | hw
    · exact .inl (Defs.collectSends_handles defs w hw hs hhs h hh)
    · exact .inl (sends_handles defs body w hw hs hhs h hh)

/-- The service's functions are among the sites it reaches. -/
theorem rootFuns_reach {P : List AnySite} {v : ServiceV} (hr : v.Reach P) : ∀ r ∈ rootFuns v, r.2.asSite ∈ P := by
  intro r hrm
  simp only [rootFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc] at hrm
  rcases hrm with rfl | ⟨ru, hru, rfl⟩ | ⟨x, hx, ⟨ru, hru, rfl⟩ | rfl | ⟨ru, hru, rfl⟩⟩ | ⟨q, hq, ⟨ru, hru, rfl⟩ | rfl⟩ |
    ⟨m, hm, rfl | rfl | ⟨t, ht, rfl⟩ | ⟨ru, hru, rfl⟩ | rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl | rfl | rfl⟩
  · exact hr.apply
  · exact (hr.invariants ru hru)
  · exact ((hr.commands x hx).accepts ru hru)
  · exact (hr.commands x hx).decide
  · exact ((hr.commands x hx).ensures ru hru)
  · exact ((hr.queries q hq).accepts ru hru)
  · exact (hr.queries q hq).resolve
  · exact (hr.machines m hm).instances
  · exact (hr.machines m hm).on
  · exact ((hr.machines m hm).timer t (Option.mem_toList.1 ht))
  · exact ((hr.machines m hm).invariants ru hru)
  · exact (hr.machines m hm).effect.site
  · exact (hr.reactions x hx).site
  · exact (hr.subscriptions x hx)
  · exact (hr.responses x hx).after
  · exact (hr.responses x hx).then_
  · exact (hr.responses x hx).deadline

/-- Every handle a service sends is one its program's bodies make, where its functions are the program's. -/
theorem sentHandles_sub {G : List Ty} {D : Defs G} {v : ServiceV} (hv : ∀ r ∈ rootFuns v, r.2.asSite ∈ D.sites) :
    ∀ h ∈ v.sentHandles, h ∈ D.collect handlesC := by
  intro h hh
  simp only [ServiceV.sentHandles, List.mem_flatMap] at hh
  obtain ⟨r, hr, w, hw, hh⟩ := hh
  have hsite := hv r hr
  have huses : ∀ s ∈ D.sites, ∀ w ∈ s.source.body.uses sendsC s.source.defs, ∀ hs ∈ w.handles, ∀ h ∈ hs,
      h ∈ D.collect handlesC := by
    intro s hs w hw hs' hhs h hh
    simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hw
    rcases hw with hw | ⟨x, -, hw⟩
    · exact Defs.siteDefs_collect handlesC D s hs h (sends_handles _ _ w hw hs' hhs h hh)
    · exact Defs.siteDefs_collect handlesC D s hs h (Defs.collectSends_handles _ w (Defs.uses_sub sendsC _ x.2 w hw) hs' hhs h hh)
  simp only [SendSite.handlesIn] at hh
  split at hh
  · rename_i hs hws
    simp only [rootSends, List.mem_append, List.mem_flatMap] at hw
    rcases hw with hw | ⟨s, hsm, hw⟩
    · exact huses _ hsite w hw hs hws h hh
    · have hsD : s.2.2.any ∈ D.sites :=
        Defs.siteUses_collect nested_sites D _ hsite _ (mem_dataSites.1 hsm)
      exact huses _ hsD w hw hs hws h hh
  · exact Defs.siteUses_collect nested_handles D _ hsite h hh

section
variable {n : Nat}

/-- What a visit collects in a body holds a property where each node's own items do once the node's primitives' type
arguments are within `n`. -/
theorem ExprAt.collect_within {G : List Ty} {β : Type} (V : Visit G β) (Q : β → Prop)
    (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr G Γ t), ArgsWithin n (e.collect primArgsV) → ∀ x ∈ V.own e, Q x)
    {Γ : List Ty} {t : Ty} (e : Expr G Γ t) (ha : ArgsWithin n (e.collect primArgsV)) : ∀ x ∈ e.collect V, Q x := by
  intro x hx
  obtain ⟨_, _, e', hx', hsub⟩ := ExprAt.collect_node V primArgsV (fun _ _ => rfl) e x hx
  exact hown e' (fun u hu => ha u (hsub u hu)) x hx'

theorem Defs.collect_within {β : Type} {C : Collect β} (Q : β → Prop)
    (hC : ∀ {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t), ArgsWithin n (e.collect primArgsV) → ∀ x ∈ C D e, Q x) :
    {G : List Ty} → (D : Defs G) → ArgsWithin n (D.collect primArgsC) → ∀ x ∈ D.collect C, Q x
  | [], .nil, _, _, hx => by simp [Defs.collect] at hx
  | _ :: _, .snoc defs _ body, ha, x, hx => by
    simp only [Defs.collect, List.mem_append] at hx ha
    rcases hx with hx | hx
    · exact Defs.collect_within Q hC defs (fun u hu => ha u (List.mem_append_left _ hu)) x hx
    · exact hC defs body (fun u hu => ha u (List.mem_append_right _ hu)) x hx

theorem prim_args_within {G Γ : List Ty} {p : Prim} {ts : List Ty} {h : p.ok ts = true} {pl : SpecPlace}
    (ha : ArgsWithin n ((ExprAt.prim (G := G) (Γ := Γ) p ts h pl).collect primArgsV)) : ∀ u ∈ ts, u.within n = true :=
  fun u hu => ha u (by simp [hu])

theorem call_prim_within {G Γ ps : List Ty} {r : Ty} {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps}
    (ha : ArgsWithin n ((ExprAt.call f args).collect primArgsV)) : ArgsWithin n (f.collect primArgsV) :=
  fun u hu => ha u (by simp [hu])

theorem handleOf_within {p : Prim} {ts : List Ty} {name : Option String} {h : HandleSite} (hs : handleOf p ts name = some h)
    (ha : ∀ u ∈ ts, u.within n = true) : ∀ t ∈ h.types, t.within n = true := by
  unfold handleOf at hs
  split at hs <;> cases hs <;> simp_all [HandleSite.types]

theorem ownerSiteOf_within {p : Prim} {ts : List Ty} {name : Option String} {h : OwnerSite}
    (hs : ownerSiteOf p ts name = some h) (ha : ∀ u ∈ ts, u.within n = true) : h.Within n := by
  unfold ownerSiteOf at hs
  split at hs <;> cases hs <;> simp_all [OwnerSite.Within]

theorem handleAt_within {G Γ ps : List Ty} {r : Ty} {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps} {h : HandleSite}
    (hs : handleAt f args = some h) (ha : ArgsWithin n (f.collect primArgsV)) : ∀ t ∈ h.types, t.within n = true := by
  unfold handleAt at hs
  simp only at hs
  revert ha
  split at hs
  · intro ha; exact handleOf_within hs (prim_args_within ha)
  · simp at hs

theorem ownerSiteAt_within {G Γ ps : List Ty} {r : Ty} {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps} {h : OwnerSite}
    (hs : ownerSiteAt f args = some h) (ha : ArgsWithin n (f.collect primArgsV)) : h.Within n := by
  unfold ownerSiteAt at hs
  simp only at hs
  revert ha
  split at hs
  · intro ha; exact ownerSiteOf_within hs (prim_args_within ha)
  · simp at hs

/-- Each handle the program makes has types within `n` where every primitive's type arguments are. -/
theorem Defs.handles_within {G : List Ty} (D : Defs G) (ha : ArgsWithin n (D.collect primArgsC)) :
    ∀ h ∈ D.handles, ∀ t ∈ h.types, t.within n = true := by
  refine Defs.collect_within (fun h : HandleSite => ∀ t ∈ h.types, t.within n = true) ?_ D ha
  intro G Γ t D e he
  refine ExprAt.collect_within handlesV _ (fun e ha x hx => ?_) e he
  cases e
  case prim p ts _ _ =>
    cases hh : handleOf p ts none <;> simp only [hh, Option.toList, List.mem_singleton, List.not_mem_nil] at hx
    subst hx; exact handleOf_within hh (prim_args_within ha)
  case call as g =>
    cases hh : handleAt g as <;> simp only [hh, Option.toList, List.mem_singleton, List.not_mem_nil] at hx
    subst hx; exact handleAt_within hh (call_prim_within ha)
  all_goals cases hx

/-- Each owner site the program makes names types within `n` where every primitive's type arguments are. -/
theorem Defs.owners_within {G : List Ty} (D : Defs G) (ha : ArgsWithin n (D.collect primArgsC)) :
    ∀ h ∈ D.collect ownersC, h.Within n := by
  refine Defs.collect_within (fun h : OwnerSite => h.Within n) ?_ D ha
  intro G Γ t D e he
  refine ExprAt.collect_within ownersV _ (fun e ha x hx => ?_) e he
  cases e
  case prim p ts _ _ =>
    cases hh : ownerSiteOf p ts none <;> simp only [hh, Option.toList, List.mem_singleton, List.not_mem_nil] at hx
    subst hx; exact ownerSiteOf_within hh (prim_args_within ha)
  case call as g =>
    cases hh : ownerSiteAt g as <;> simp only [hh, Option.toList, List.mem_singleton, List.not_mem_nil] at hx
    subst hx; exact ownerSiteAt_within hh (call_prim_within ha)
  all_goals cases hx

theorem DeclaredV.TysWithin.types {r e c : Ty} {d : DeclaredV r e c} (h : d.TysWithin (·.within n = true)) (hr : r.within n = true)
    (he : e.within n = true) (hc : c.within n = true) : ∀ t ∈ d.key.types, t.within n = true := by
  cases d <;> simp_all [DeclaredV.key, DeclaredV.types, DeclaredV.TysWithin]

/-- check's findings name only types within the table where the spec's structure and the program's primitives do. -/
theorem SpecV.named {T : List TypeDecl} {s : SpecV} {handles : List (String × HandleSite)} {sent : ServiceV → List HandleSite}
    (hs : s.TysWithin (·.within T.length = true)) (hh : ∀ g ∈ handles, ∀ t ∈ g.2.types, t.within T.length = true)
    (hsent : ∀ v ∈ s.services, ∀ h ∈ sent v, ∀ t ∈ h.types, t.within T.length = true) : s.Named T handles sent := by
  refine ⟨fun v hv => ?_, fun x hx => ?_, hh, hsent⟩
  · have h := (hs.services v hv).decl
    exact ⟨h.records, fun d hd => (h.declarations d hd).types h.records h.event h.caller⟩
  · exact ⟨(hs.externals x hx).1, fun d hd => ((hs.externals x hx).2 d hd).types rfl rfl rfl⟩

end

end Tazuna.Ir
