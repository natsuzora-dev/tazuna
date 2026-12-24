import Tazuna.Ir.ExprImage

/-! An expression over a table that has its types, its names renamed to those written the same, is written the same. -/

namespace Tazuna.Ir

open Tazuna.Trace CanonicalWire

section
variable {T T' : TypeTable} (hT : T'.Le T)

theorem Pat.image_ctorOf {i : TypeName} {args Δ : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (v : Fin vs.length) (ps : Pats T (vs.get v).tys Δ) : (Pat.ctorOf h v ps).image = node 6 (Image.image v.val :: ps.image) := by
  subst h; rfl

mutual
theorem Pat.image_retable : {t : Ty} → {Δ : List Ty} → (p : Pat T t Δ) → (h : t.within T'.has = true) → (p.retable hT h).image = p.image
  | _, _, .wild, _ | _, _, .bind, _ | _, _, .int _, _ | _, _, .str _, _ | _, _, .bool _, _ => by simp only [Pat.retable, Pat.image]
  | _, _, .tuple ps, _ => by simp only [Pat.retable, Pat.image, Pats.image_retable ps]
  | _, _, .ctor v ps, _ => by simp only [Pat.retable, Pat.image_ctorOf, Pat.image, Pats.image_retable ps]
  | _, _, .as p, h => by simp only [Pat.retable, Pat.image, Pat.image_retable p h]
theorem Pats.image_retable : {ts : List Ty} → {Δ : List Ty} → (ps : Pats T ts Δ) → (h : ∀ t ∈ ts, t.within T'.has = true) →
    (ps.retable hT h).image = ps.image
  | _, _, .nil, _ => by simp only [Pats.retable, Pats.image]
  | _, _, .cons p ps, _ => by simp only [Pats.retable, Pats.image, Pat.image_retable p, Pats.image_retable ps]
end

theorem BinOp.image_retable {a b c : Ty} (h : a.within T'.has = true) (op : BinOp T a b c) : (op.retable hT h).image = op.image := by
  cases op <;> rfl

variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} (N : NameImage Gl S R)

theorem ExprAt.image_ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length)
    (es : ExprsAt T Gl S R Γ (vs.get v).tys) (r : R) :
    (ExprAt.ctorOf h v es r).image N = node 5 (N.ref r :: (Ty.adt i args).image :: Image.image v.val :: es.image N) := by
  subst h; rfl

mutual
theorem ExprAt.image_retable {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (h : e.Within T'.has) → (e.retable hT h).image N = e.image N
  | .int _, _ | .str _, _ | .bool _, _ | .var _, _ | .global _, _ | .prim .., _ => by simp only [ExprAt.retable, ExprAt.image]
  | .ctor _ es _, h => by simp only [ExprAt.retable, ExprAt.image_ctorOf, ExprAt.image, ExprsAt.image_retable es h.2]
  | .tuple es _, h | .close _ es _, h | .closeRequest _ es _ _, h => by simp only [ExprAt.retable, ExprAt.image, ExprsAt.image_retable es h.2]
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h => by simp only [ExprAt.retable, ExprAt.image, ExprAt.image_retable e h.2]
  | .update _ e p _, h => by simp only [ExprAt.retable, ExprAt.image, ExprAt.image_retable e h.2.1, PatchAt.image_retable p h.2.2]
  | .call g args, h => by simp only [ExprAt.retable, ExprAt.image, ExprAt.image_retable g h.2.1, ExprsAt.image_retable args h.2.2]
  | .let_ e b, h => by simp only [ExprAt.retable, ExprAt.image, ExprAt.image_retable e h.2.1, ExprAt.image_retable b h.2.2]
  | .bin op e b _, h => by simp only [ExprAt.retable, ExprAt.image, BinOp.image_retable, ExprAt.image_retable e h.2.1, ExprAt.image_retable b h.2.2]
  | .case e cs _ _, h => by simp only [ExprAt.retable, ExprAt.image, ExprAt.image_retable e h.2.1, ClausesAt.image_retable cs h.2.1.1 h.2.2]
  | .list items _, h => by simp only [ExprAt.retable, ExprAt.image, ItemsAt.image_retable items h.2]
theorem ExprsAt.image_retable {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (h : es.All (·.within T'.has = true)) →
    (es.retable hT h).image N = es.image N
  | .nil, _ => by simp only [ExprsAt.retable, ExprsAt.image]
  | .cons e es, h => by simp only [ExprsAt.retable, ExprsAt.image, ExprAt.image_retable e h.1, ExprsAt.image_retable es h.2]
theorem ItemsAt.image_retable {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (h : es.All (·.within T'.has = true)) →
    (es.retable hT h).image N = es.image N
  | .nil, _ => by simp only [ItemsAt.retable, ItemsAt.image]
  | .cons e es, h => by simp only [ItemsAt.retable, ItemsAt.image, ExprAt.image_retable e h.1, ItemsAt.image_retable es h.2]
theorem PatchAt.image_retable {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (h : p.All (·.within T'.has = true)) →
    (p.retable hT h).image N = p.image N
  | .nil, _ => by simp only [PatchAt.retable, PatchAt.image]
  | .keep rest, h => by simp only [PatchAt.retable, PatchAt.image, PatchAt.image_retable rest h]
  | .set e rest, h => by simp only [PatchAt.retable, PatchAt.image, ExprAt.image_retable e h.1, PatchAt.image_retable rest h.2]
theorem ClausesAt.image_retable {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (ht : t.within T'.has = true) → (h : cs.All (·.within T'.has = true)) → (cs.retable hT ht h).image N = cs.image N
  | .nil, _, _ => by simp only [ClausesAt.retable, ClausesAt.image]
  | .cons p body rest, ht, h => by
    simp only [ClausesAt.retable]
    refine ClausesAt.cons_cast (motive := fun cs => cs.image N = _) (Pat.shape_retable hT p ht) _ ?_
    simp only [ClausesAt.image, Pat.image_retable, ExprAt.image_retable body h.1, ClausesAt.image_retable rest ht h.2]
  | .guarded p g body rest, ht, h => by
    simp only [ClausesAt.retable, ClausesAt.image, Pat.image_retable, ExprAt.image_retable g h.1, ExprAt.image_retable body h.2.1,
      ClausesAt.image_retable rest ht h.2.2]
end

end

section
variable {T : TypeTable} {Gl Gl' : Ty → Type} {S S' : List Ty → Ty → Type} {R R' : Type}
  {pg : (t : Ty) → Gl t → Prop} {ps : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}

/-- The renaming keeps what is written of each name and reference. -/
structure NameImage.Renames (N : NameImage Gl S R) (N' : NameImage Gl' S' R') (fg : {t : Ty} → (g : Gl t) → pg t g → Gl' t)
    (fs : {Γ : List Ty} → {t : Ty} → (s : S Γ t) → ps Γ t s → S' Γ t) (fr : R → R') : Prop where
  global : ∀ {t : Ty} (g : Gl t) (h : pg t g), N'.global t (fg g h) = N.global t g
  site : ∀ {Γ : List Ty} {t : Ty} (s : S Γ t) (h : ps Γ t s), N'.site Γ t (fs s h) = N.site Γ t s
  ref : ∀ r, N'.ref (fr r) = N.ref r

variable {fg : {t : Ty} → (g : Gl t) → pg t g → Gl' t} {fs : {Γ : List Ty} → {t : Ty} → (s : S Γ t) → ps Γ t s → S' Γ t} {fr : R → R'}
  {N : NameImage Gl S R} {N' : NameImage Gl' S' R'}

mutual
theorem ExprAt.image_map (H : N.Renames N' fg fs fr) {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (h : e.Refs pg ps) → (e.map pg ps fg fs fr h).image N' = e.image N
  | .int _, _ | .str _, _ | .bool _, _ | .var _, _ => by simp only [ExprAt.map, ExprAt.image]
  | .global g, h => by simp only [ExprAt.map, ExprAt.image, H.global g h]
  | .prim .., _ => by simp only [ExprAt.map, ExprAt.image, H.ref]
  | .ctor _ es _, h | .tuple es _, h => by simp only [ExprAt.map, ExprAt.image, H.ref, ExprsAt.image_map H es h]
  | .close _ es _, h | .closeRequest _ es _ _, h => by simp only [ExprAt.map, ExprAt.image, H.site, ExprsAt.image_map H es h.2]
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h => by simp only [ExprAt.map, ExprAt.image, H.ref, ExprAt.image_map H e h]
  | .update _ e p _, h => by simp only [ExprAt.map, ExprAt.image, H.ref, ExprAt.image_map H e h.1, PatchAt.image_map H p h.2]
  | .call g args, h => by simp only [ExprAt.map, ExprAt.image, ExprAt.image_map H g h.1, ExprsAt.image_map H args h.2]
  | .let_ e b, h | .bin _ e b _, h => by simp only [ExprAt.map, ExprAt.image, H.ref, ExprAt.image_map H e h.1, ExprAt.image_map H b h.2]
  | .case e cs _ _, h => by simp only [ExprAt.map, ExprAt.image, H.ref, ExprAt.image_map H e h.1, ClausesAt.image_map H cs h.2]
  | .list items _, h => by simp only [ExprAt.map, ExprAt.image, H.ref, ItemsAt.image_map H items h]
theorem ExprsAt.image_map (H : N.Renames N' fg fs fr) {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (h : es.Refs pg ps) → (es.map pg ps fg fs fr h).image N' = es.image N
  | .nil, _ => by simp only [ExprsAt.map, ExprsAt.image]
  | .cons e es, h => by simp only [ExprsAt.map, ExprsAt.image, ExprAt.image_map H e h.1, ExprsAt.image_map H es h.2]
theorem ItemsAt.image_map (H : N.Renames N' fg fs fr) {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (h : es.Refs pg ps) → (es.map pg ps fg fs fr h).image N' = es.image N
  | .nil, _ => by simp only [ItemsAt.map, ItemsAt.image]
  | .cons e es, h => by simp only [ItemsAt.map, ItemsAt.image, ExprAt.image_map H e h.1, ItemsAt.image_map H es h.2]
theorem PatchAt.image_map (H : N.Renames N' fg fs fr) {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (h : p.Refs pg ps) → (p.map pg ps fg fs fr h).image N' = p.image N
  | .nil, _ => by simp only [PatchAt.map, PatchAt.image]
  | .keep rest, h => by simp only [PatchAt.map, PatchAt.image, PatchAt.image_map H rest h]
  | .set e rest, h => by simp only [PatchAt.map, PatchAt.image, ExprAt.image_map H e h.1, PatchAt.image_map H rest h.2]
theorem ClausesAt.image_map (H : N.Renames N' fg fs fr) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) → (h : cs.Refs pg ps) →
    (cs.map pg ps fg fs fr h).image N' = cs.image N
  | .nil, _ => by simp only [ClausesAt.map, ClausesAt.image]
  | .cons p body rest, h => by simp only [ClausesAt.map, ClausesAt.image, ExprAt.image_map H body h.1, ClausesAt.image_map H rest h.2]
  | .guarded p g body rest, h => by
    simp only [ClausesAt.map, ClausesAt.image, ExprAt.image_map H g h.1, ExprAt.image_map H body h.2.1, ClausesAt.image_map H rest h.2.2]
end

end

end Tazuna.Ir
