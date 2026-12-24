import Tazuna.Semantics.Cut
import Tazuna.Semantics.UsesRel

/-! The request shapes of a cut service are the service's, in order. -/

namespace Tazuna.Ir

variable {T : Program} {K : Closed T}

inductive SiteOf.Rel {T T' : Signatures} {t : Ty} : SiteOf T t → SiteOf T' t → Prop
  | mk {Γ : List Ty} {s : StructureFreeSite T Γ t} {s' : StructureFreeSite T' Γ t} : s.site.name = s'.site.name → SiteOf.Rel ⟨Γ, s⟩ ⟨Γ, s'⟩

inductive Ensures.SitesRel {T T' : Signatures} {i o : Ty} : {j : Option Ty} → Ensures (SiteOf T) i o j → Ensures (SiteOf T') i o j → Prop
  | command {rejection : Ty} : Ensures.SitesRel (.command (rejection := rejection)) .command
  | query {s : SiteOf T (Ty.fn [i, o] .bool)} {s' : SiteOf T' (Ty.fn [i, o] .bool)} : SiteOf.Rel s s' → Ensures.SitesRel (.query s) (.query s')

inductive ExternalKind.Rel {T T' : Signatures} {e : Ty} : ExternalKind T e → ExternalKind T' e → Prop
  | mk {handle : HandleName} {i o : Ty} {j : Option Ty} {ens : Ensures (SiteOf T) i o j} {ens' : Ensures (SiteOf T') i o j}
      {s : SiteOf T (Ty.fn [responseTy o j] (.list e))} {s' : SiteOf T' (Ty.fn [responseTy o j] (.list e))}
      {h : i.isStructureFree T = true} {h' : i.isStructureFree T' = true} :
      Ensures.SitesRel ens ens' → SiteOf.Rel s s' → ExternalKind.Rel ⟨handle, i, o, j, ens, s, h⟩ ⟨handle, i, o, j, ens', s', h'⟩

inductive RequesterShape.Rel {T T' : Signatures} : RequesterShape T → RequesterShape T' → Prop
  | machine {name : String} {key : Ty} {h : key.isStructureFree T = true} {h' : key.isStructureFree T' = true} :
      RequesterShape.Rel (.machine name key h) (.machine name key h')
  | reaction {name : String} : RequesterShape.Rel (.reaction name) (.reaction name)

structure PendingShape.Rel {T T' : Signatures} {ds : List (String × ExternalHandle)} {e : Ty} (sh : PendingShape T ds e)
    (sh' : PendingShape T' ds e) : Prop where
  requester : sh.requester.Rel sh'.requester
  external : sh.external = sh'.external
  kind : sh.toExternalKind.Rel sh'.toExternalKind

section Unique
variable {T T' : Signatures}

theorem SiteOf.Rel.eq_iff {t : Ty} {a b : SiteOf T t} {a' b' : SiteOf T' t} (ha : a.Rel a') (hb : b.Rel b') : a = b ↔ a' = b' := by
  cases ha with
  | @mk Γ s s' h => cases hb with
    | @mk Δ u u' h' =>
      constructor
      · intro e
        cases e
        obtain ⟨⟨n, _⟩, _⟩ := s'
        obtain ⟨⟨n', _⟩, _⟩ := u'
        cases h.symm.trans h'
        rfl
      · intro e
        cases e
        obtain ⟨⟨n, _⟩, _⟩ := s
        obtain ⟨⟨n', _⟩, _⟩ := u
        cases h.trans h'.symm
        rfl

theorem ExternalKind.Rel.eq_iff {e : Ty} {a b : ExternalKind T e} {a' b' : ExternalKind T' e} (ha : a.Rel a') (hb : b.Rel b') :
    a = b ↔ a' = b' := by
  cases ha with
  | mk h1 h2 => cases hb with
    | mk h1' h2' =>
      constructor <;> intro e <;> simp only [ExternalKind.mk.injEq] at e ⊢ <;> obtain ⟨rfl, rfl, rfl, rfl, e1, e2⟩ := e <;>
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · cases h1 with
        | command => cases h1'; rfl
        | query h => cases h1' with | query h' => cases e1; exact heq_of_eq (congrArg _ ((h.eq_iff h').1 rfl))
      · exact heq_of_eq ((h2.eq_iff h2').1 (eq_of_heq e2))
      · cases h1 with
        | command => cases h1'; rfl
        | query h => cases h1' with | query h' => cases e1; exact heq_of_eq (congrArg _ ((h.eq_iff h').2 rfl))
      · exact heq_of_eq ((h2.eq_iff h2').2 (eq_of_heq e2))

theorem RequesterShape.Rel.eq_iff {a b : RequesterShape T} {a' b' : RequesterShape T'} (ha : a.Rel a') (hb : b.Rel b') :
    a = b ↔ a' = b' := by
  cases ha <;> cases hb <;> simp

theorem PendingShape.ext_iff {T : Signatures} {ds : List (String × ExternalHandle)} {e : Ty} {a b : PendingShape T ds e} :
    a = b ↔ a.requester = b.requester ∧ a.toExternalKind = b.toExternalKind := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨k, x, h⟩, r⟩ := a
    obtain ⟨⟨k', x', h'⟩, r'⟩ := b
    rintro ⟨rfl, hk⟩
    obtain rfl : k = k' := hk
    cases h.symm.trans h'
    rfl

theorem PendingShape.Rel.eq_iff {ds : List (String × ExternalHandle)} {e : Ty} {a b : PendingShape T ds e} {a' b' : PendingShape T' ds e}
    (ha : a.Rel a') (hb : b.Rel b') : a = b ↔ a' = b' := by
  rw [PendingShape.ext_iff, PendingShape.ext_iff, ha.requester.eq_iff hb.requester, ha.kind.eq_iff hb.kind]

end Unique

theorem sitesOf_rel {xs : List (AnySite T)} {ys : List (AnySite K.program)} (h : Forall2 SiteRel xs ys) (t : Ty) :
    Forall2 SiteOf.Rel (sitesOf xs t) (sitesOf ys t) := by
  refine forall2_mergeSort (forall2_filterMap (r := fun x y => SiteRel x.2.2.any y.2.2.any) ?_ (forall2_filterMap ?_ h)) ?_
  · rintro ⟨Γ, u, s⟩ ⟨Γ', u', s'⟩ h
    cases h with
    | mk h =>
      dsimp only
      cases Ty.same u t with
      | none => exact .none
      | some e => obtain ⟨rfl⟩ := e; exact .some (.mk h)
  · rintro ⟨Γ, t, s⟩ ⟨Γ', t', s'⟩ h
    cases h with
    | @mk _ _ _ s' h =>
      dsimp only
      have e : t.isStructureFree K.program = t.isStructureFree T := Ty.isStructureFree_eq_le K.le (K.site_within s').2
      by_cases ht : t.isStructureFree T = true
      · rw [dite_eq_left ht, dite_eq_left (e.trans ht)]; exact .some (.mk h)
      · rw [dite_eq_right ht, dite_eq_right fun h => ht (e.symm.trans h)]; exact .none
  · intro a b a' b' ha hb
    cases ha with
    | mk ha => cases hb with
      | mk hb => simp only [ha, hb, ← K.siteName]

theorem externalKindsAt_rel (ds : List (String × ExternalHandle)) (e : Ty) {xs : List (AnySite T)} {ys : List (AnySite K.program)}
    (hd : ∀ x ∈ ds, ∀ t ∈ x.2.types, t.within K.types.has = true) (h : Forall2 SiteRel xs ys) : Forall2 ExternalKind.Rel (externalKindsAt ds e xs) (externalKindsAt ds e ys) := by
  refine forall2_flatMap_same _ fun ⟨x, d⟩ hx => ?_
  have hmk (name : HandleName) (i o : Ty) (j : Option Ty) {ens : Ensures (SiteOf T) i o j} {ens' : Ensures (SiteOf K.program) i o j}
      (hw : i.within K.types.has = true) (he : ens.SitesRel ens') :
      Forall2 ExternalKind.Rel
        (if h : i.isStructureFree T = true then
          (sitesOf xs (Ty.fn [responseTy o j] (.list e))).map fun s => ⟨name, i, o, j, ens, s, h⟩ else [])
        (if h : i.isStructureFree K.program = true then
          (sitesOf ys (Ty.fn [responseTy o j] (.list e))).map fun s => ⟨name, i, o, j, ens', s, h⟩ else []) := by
    have e : i.isStructureFree K.program = i.isStructureFree T := Ty.isStructureFree_eq_le K.le hw
    by_cases hi : i.isStructureFree T = true
    · rw [dite_eq_left hi, dite_eq_left (e.trans hi)]
      exact forall2_map2 (fun _ _ hs => .mk he hs) (sitesOf_rel h _)
    · rw [dite_eq_right hi, dite_eq_right fun h => hi (e.symm.trans h)]; trivial
  obtain ⟨n, i, o, _ | j⟩ := d
  · exact forall2_flatMap_mem (fun s _ s' hs => hmk n i o none (hd _ hx _ List.mem_cons_self) (.query hs)) (sitesOf_rel h _)
  · exact hmk n i o (some j) (hd _ hx _ List.mem_cons_self) .command

/-- What a kept function reaches is alike in both programs. -/
theorem Closure.cut_row {t : Ty} (f : Closure T t) (h : K.Keeps f.any) :
    Forall2 SiteRel (f.row (T.code.reached sitesC)) ((f.cut h).row (K.program.code.reached sitesC)) :=
  K.rel.reached (fun h => h.sitesC) _ _

theorem ExternalKind.Rel.asks {T T' : Signatures} {e : Ty} {k : ExternalKind T e} {k' : ExternalKind T' e} (h : k.Rel k') :
    k.asks = k'.asks := by cases h; rfl

section
variable {v : ServiceV T} (h : v.KeptBy K)

theorem requesterShapes_cut : Forall2 (fun x y => x.1.Rel y.1 ∧ Forall2 SiteRel x.2 y.2) (requesterShapes v) (requesterShapes (v.cut h)) := by
  unfold requesterShapes
  refine forall2_append ?_ ?_
  · exact forall2_map2 (r := fun m m' => ∃ hm : m ∈ v.machines, m' = m.cut (h.machine hm))
      (by rintro m _ ⟨hm, rfl⟩; exact ⟨.machine, m.entry.toClosure.cut_row (h.machine hm).entry⟩)
      (forall2_pmap (fun _ => h.machine) fun m hm _ => ⟨hm, rfl⟩)
  · exact forall2_map2 (r := fun x x' => ∃ hx : x ∈ v.reactions, x' = x.cut (h.funs _ (root_reaction hx)))
      (by rintro x _ ⟨hx, rfl⟩; exact ⟨.reaction, x.react.toClosure.cut_row (h.funs _ (root_reaction hx))⟩)
      (forall2_pmap (fun _ hx => h.funs _ (root_reaction hx)) fun x hx _ => ⟨hx, rfl⟩)

theorem shapes_cut : Forall2 PendingShape.Rel (shapes v) (shapes (v.cut h)) := by
  refine forall2_dedupBy (fun a b a' b' ha hb => Bool.eq_iff_iff.2 (beq_iff_eq.trans ((ha.eq_iff hb).trans
    (beq_iff_eq (α := PendingShape K.program (v.cut h).declared (v.cut h).event)).symm))) ?_
  refine forall2_flatMap_mem ?_ (requesterShapes_cut h)
  rintro ⟨r, S⟩ - ⟨r', S'⟩ ⟨hr, hS⟩
  refine forall2_filterMap (r := ExternalKind.Rel) ?_ (externalKindsAt_rel _ _ h.tys.declared hS)
  intro k k' hk
  have ho : k.owner v.declared = k'.owner (v.cut h).declared := by
    show Step.requestOwner _ _ = Step.requestOwner _ _
    rw [hk.asks]; rfl
  split <;> split
  · rename_i _ h1 _ h2
    exact .some ⟨hr, Option.some.inj (h1.symm.trans (ho.trans h2)), hk⟩
  · rename_i _ h1 h2; cases h1.symm.trans (ho.trans h2)
  · rename_i h1 _ h2; cases h1.symm.trans (ho.trans h2)
  · exact .none

end

end Tazuna.Ir
