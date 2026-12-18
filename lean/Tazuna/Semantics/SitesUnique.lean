import Tazuna.Semantics.Reach
import Tazuna.Ir.SiteList

/-! The sites a program lists are its bodies' sites, in order, so `SitesUnique` reads off the loader's naming: each
body's sites are named by its owner and distinct ranks, and no two bodies share an owner. -/

namespace Tazuna.Ir

variable {T : TypeTable}

theorem ExprAt.sites_site {G : List Ty} (D : Defs T G) {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) :
    (e.sites D).map (·.source.site) = e.siteList := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => (e.sites D).map (·.source.site) = e.siteList)
    (motive_2 := fun _ _ es => (es.sites D).map (·.source.site) = es.siteList)
    (motive_3 := fun _ _ es => (es.sites D).map (·.source.site) = es.siteList)
    (motive_4 := fun _ _ p => (p.sites D).map (·.source.site) = p.siteList)
    (motive_5 := fun _ _ _ _ _ cs => (cs.sites D).map (·.source.site) = cs.siteList)
  all_goals walk_eq ExprAt.sites ExprsAt.sites ItemsAt.sites PatchAt.sites ClausesAt.sites ExprAt.siteList
    ExprsAt.siteList ItemsAt.siteList PatchAt.siteList ClausesAt.siteList

theorem Defs.sites_names : {G : List Ty} → (D : Defs T G) → D.sites.map (·.source.site.toSiteName) = D.siteNames
  | _, .nil => rfl
  | _, .snoc defs _ body => by
    have h := congrArg (List.map SiteId.toSiteName) (ExprAt.sites_site defs body)
    simp only [List.map_map] at h
    simp only [Defs.sites, Defs.collect, Defs.siteNames, List.map_append] at *
    rw [Defs.sites_names defs]
    simpa [sitesC, Function.comp_def] using h

theorem Program.sitesUnique {r : Ty} (p : Program T r) : SitesUnique p.defs.sites := by
  have h := p.sites
  rw [← Defs.sites_names] at h
  unfold SitesUnique
  have : p.defs.sites.map (fun a => (a.source.site.global, a.source.site.ordinal)) =
      (p.defs.sites.map (·.source.site.toSiteName)).map fun s => (s.global, s.ordinal) := by
    simp [Function.comp_def]
  rw [this]
  unfold List.Nodup at h ⊢
  rw [List.pairwise_map]
  exact h.imp fun hne heq => hne (by
    rename_i a b
    cases a; cases b; simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq; rfl)

end Tazuna.Ir
