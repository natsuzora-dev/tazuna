import Tazuna.Ir.ExprRel

/-! An expression read over a table that has the declarations of the types it names. -/

namespace Tazuna.Ir

section
variable {T T' : TypeTable} (hT : T'.Le T)
include hT

theorem Ty.comparable_le {t : Ty} (h : t.within T'.has = true) : t.comparable T' = t.comparable T := (TyAlg.foldBy_le hT _ _ h).symm

theorem Ty.isStructureFree_eq_le {t : Ty} (h : t.within T'.has = true) : t.isStructureFree T' = t.isStructureFree T :=
  (TyAlg.foldBy_le hT _ _ h).symm

theorem Prim.ok_le {p : Prim} {args : List Ty} (h : ∀ a ∈ args, a.within T'.has = true) (hp : p.ok T args = true) : p.ok T' args = true := by
  obtain ⟨hl, h1, h2⟩ := Prim.ok_iff.1 hp
  exact Prim.ok_iff.2 ⟨hl, fun k hk => (Ty.comparable_le hT (h _ (List.getElem_mem _))).trans (h1 k hk),
    fun hd t ht => (Ty.isStructureFree_eq_le hT (h t ht)).trans (h2 hd t ht)⟩

theorem Ty.holdsFn_le {t : Ty} (h : t.within T'.has = true) : t.holdsFn T' = t.holdsFn T := (TyAlg.foldBy_le hT _ _ h).symm

theorem Captured.le {Γ : List Ty} (h : ∀ t ∈ Γ, t.within T'.has = true) (hc : Captured T Γ) : Captured T' Γ where
  within := Ty.within_tuple.2 h
  structureFree := (Ty.isStructureFree_eq_le hT (Ty.within_tuple.2 h)).trans hc.structureFree
  noFn := (Ty.holdsFn_le hT (Ty.within_tuple.2 h)).trans hc.noFn

theorem TypeTable.Le.decl_eq {n : TypeName} (h : n.within T'.has = true) : T'.decl n = T.decl n := by
  cases n with
  | prelude => rfl
  | declared n => exact (hT.lookup n h).symm

theorem Ty.declOk_le : (t : Ty) → t.within T'.has = true → t.declOk T.decl = true → t.declOk T'.decl = true
  | .int, _, _ | .str, _, _ | .bool, _, _ | .param _, _, _ | .point _, _, _ | .span, _, _ | .id, _, _ => rfl
  | .list t, w, h | .bag t, w, h => by simp only [declOk] at h ⊢; exact Ty.declOk_le t (by simpa using w) h
  | .tuple ts, w, h | .dsl _ ts, w, h => by
    simp only [declOk, declOks_iff] at h ⊢
    exact fun t ht => Ty.declOk_le t (by simp at w; exact w t ht) (h t ht)
  | .fn ps r, w, h => by
    simp only [declOk, Bool.and_eq_true, declOks_iff] at h ⊢
    exact ⟨fun t ht => Ty.declOk_le t ((Ty.within_fn.1 w).1 t ht) (h.1 t ht), Ty.declOk_le r (Ty.within_fn.1 w).2 h.2⟩
  | .table k v, w, h => by
    simp only [declOk, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.declOk_le k (Ty.within_table.1 w).1 h.1, Ty.declOk_le v (Ty.within_table.1 w).2 h.2⟩
  | .adt n ts, w, h => by
    have h := Ty.declOk_adt.1 h
    exact Ty.declOk_adt.2 ⟨TypeTable.Le.decl_eq hT (Ty.within_adt.1 w).1 ▸ h.1, fun t ht => Ty.declOk_le t ((Ty.within_adt.1 w).2 t ht) (h.2 t ht)⟩

theorem Ty.Ok.le {g : Bool} {t : Ty} (w : t.within T'.has = true) (h : Ty.Ok T g t) : Ty.Ok T' g t :=
  ⟨h.requests, Ty.declOk_le hT t w h.decl, h.below⟩

theorem TableOk.le (h : TableOk T) : TableOk T' where
  declared d hd v hv f hf := by
    have hl := TypeTable.lookup_of_mem hd
    have ⟨h1, h2, h3⟩ := h.declared _ (TypeTable.mem_of_lookup ((hT.lookup _ (TypeTable.has_of_lookup hl)).trans hl)) v hv f hf
    exact ⟨h1, Ty.declOk_le hT _ (TypeDecl.within_iff.1 (Declaration.within_of_ordered T'.ordered d hd) v hv f hf) h2, h3⟩
  noPending := by
    cases e : T'.has .pending with
    | false => rfl
    | true =>
      have := hT.lookup _ e
      rw [← TypeTable.lookup_isSome, ← this, TypeTable.lookup_isSome, h.noPending] at e
      cases e

theorem TypeDecl.altsAt_of_le {n : TypeName} {args : List Ty} (h : (Ty.adt n args).within T'.has = true) :
    TypeDecl.altsAt T' n args = TypeDecl.altsAt T n args := (TypeDecl.altsAt_le hT (Ty.within_adt.1 h).1 args).symm

theorem TypeDecl.altsAt_within_le {n : TypeName} {args : List Ty} (h : (Ty.adt n args).within T'.has = true) :
    ∀ a ∈ TypeDecl.altsAt T n args, ∀ t ∈ a.tys, t.within T'.has = true :=
  TypeDecl.altsAt_of_le hT h ▸ TypeDecl.altsAt_within (Ty.within_adt.1 h).2

theorem Shape.covers_le : (n : Nat) → (rows : List (List Shape)) → (ts : List Ty) → (∀ t ∈ ts, t.within T'.has = true) →
    Shape.covers T' n rows ts = Shape.covers T n rows ts
  | 0, _, [], _ | _ + 1, _, [], _ => by simp only [covers]
  | 0, _, _ :: _, _ => by simp only [covers]
  | n + 1, rows, t :: ts, h => by
    have hts : ∀ t ∈ ts, t.within T'.has = true := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    cases t with
    | adt i args =>
      simp only [covers]
      rw [TypeDecl.altsAt_of_le hT ht]
      exact eachVariant_congr 0 _ fun a ha r => covers_le n r _ (List.forall_mem_append.2 ⟨TypeDecl.altsAt_within_le hT ht a ha, hts⟩)
    | bool => simp only [covers]; exact eachVariant_congr 0 _ fun a ha r => covers_le n r _ (List.forall_mem_append.2 ⟨by revert a; simp [Ty.boolAlts, Alt.tys], hts⟩)
    | tuple us => simp only [covers]; exact covers_le n _ _ fun t hu => (List.mem_append.1 hu).elim (Ty.within_tuple.1 ht t) (hts t)
    | _ => simp only [covers]; exact covers_le n _ _ hts

theorem Exhaustive.le {t : Ty} (h : t.within T'.has = true) {sh : List Shape} : Exhaustive T t sh → Exhaustive T' t sh
  | ⟨n, hn⟩ => ⟨n, (Shape.covers_le hT n _ _ fun _ hu => List.mem_singleton.1 hu ▸ h).trans hn⟩

end

theorem Pat.shape_ctorOf {T : TypeTable} {i : TypeName} {args Δ : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (v : Fin vs.length) (ps : Pats T (vs.get v).tys Δ) : (Pat.ctorOf h v ps).shape = .ctor v.val ps.shapes := by
  subst h; rfl

section
variable {T T' : TypeTable} (hT : T'.Le T)

mutual
def Pat.retable : {t : Ty} → {Δ : List Ty} → (p : Pat T t Δ) → t.within T'.has = true → Pat T' t Δ
  | _, _, .wild, _ => .wild
  | _, _, .bind, _ => .bind
  | _, _, .int n, _ => .int n
  | _, _, .str s, _ => .str s
  | _, _, .bool b, _ => .bool b
  | _, _, .tuple ps, h => .tuple (Pats.retable ps (Ty.within_tuple.1 h))
  | _, _, .ctor v ps, h =>
    .ctorOf (TypeDecl.altsAt_of_le hT h) v (Pats.retable ps (TypeDecl.altsAt_within_le hT h _ (List.get_mem _ _)))
  | _, _, .as p, h => .as (Pat.retable p h)
def Pats.retable : {ts : List Ty} → {Δ : List Ty} → (ps : Pats T ts Δ) → (∀ t ∈ ts, t.within T'.has = true) → Pats T' ts Δ
  | _, _, .nil, _ => .nil
  | _, _, .cons p ps, h => .cons (Pat.retable p (h _ List.mem_cons_self)) (Pats.retable ps fun t ht => h t (List.mem_cons_of_mem _ ht))
end

mutual
theorem Pat.shape_retable : {t : Ty} → {Δ : List Ty} → (p : Pat T t Δ) → (h : t.within T'.has = true) → (p.retable hT h).shape = p.shape
  | _, _, .wild, _ | _, _, .bind, _ | _, _, .int _, _ | _, _, .str _, _ | _, _, .bool _, _ => by simp only [Pat.retable, Pat.shape]
  | _, _, .tuple ps, _ => by simp only [Pat.retable, Pat.shape, Pats.shapes_retable ps]
  | _, _, .ctor v ps, _ => by simp only [Pat.retable, Pat.shape_ctorOf, Pat.shape, Pats.shapes_retable ps]
  | _, _, .as p, h => by simp only [Pat.retable, Pat.shape, Pat.shape_retable p h]
theorem Pats.shapes_retable : {ts : List Ty} → {Δ : List Ty} → (ps : Pats T ts Δ) → (h : ∀ t ∈ ts, t.within T'.has = true) →
    (ps.retable hT h).shapes = ps.shapes
  | _, _, .nil, _ => by simp only [Pats.retable, Pats.shapes]
  | _, _, .cons p ps, _ => by simp only [Pats.retable, Pats.shapes, Pat.shape_retable p, Pats.shapes_retable ps]
end

mutual
theorem Pat.retable_rel : {t : Ty} → {Δ : List Ty} → (p : Pat T t Δ) → (h : t.within T'.has = true) → Pat.Rel p (p.retable hT h)
  | _, _, .wild, _ => by rw [Pat.retable]; exact .wild
  | _, _, .bind, _ => by rw [Pat.retable]; exact .bind
  | _, _, .int n, _ => by rw [Pat.retable]; exact .int n
  | _, _, .str s, _ => by rw [Pat.retable]; exact .str s
  | _, _, .bool b, _ => by rw [Pat.retable]; exact .bool b
  | _, _, .tuple ps, h => by rw [Pat.retable]; exact .tuple (Pats.retable_rel ps _)
  | _, _, .ctor v ps, h => by rw [Pat.retable]; exact .ctor rfl _ v (Pats.retable_rel ps _)
  | _, _, .as p, h => by rw [Pat.retable]; exact .as (Pat.retable_rel p h)
theorem Pats.retable_rel : {ts : List Ty} → {Δ : List Ty} → (ps : Pats T ts Δ) → (h : ∀ t ∈ ts, t.within T'.has = true) →
    Pats.Rel ps (ps.retable hT h)
  | _, _, .nil, _ => by rw [Pats.retable]; exact .nil
  | _, _, .cons p ps, h => by rw [Pats.retable]; exact .cons (Pat.retable_rel p _) (Pats.retable_rel ps _)
end

def BinOp.retable {a b c : Ty} (h : a.within T'.has = true) : BinOp T a b c → BinOp T' a b c
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .and => .and
  | .or => .or
  | .concat => .concat
  | .eq hc => .eq ((Ty.comparable_le hT h).trans hc)
  | .ne hc => .ne ((Ty.comparable_le hT h).trans hc)

theorem BinOp.retable_rel {a b c : Ty} (h : a.within T'.has = true) (op : BinOp T a b c) : BinOp.Rel op (op.retable hT h) := by
  cases op <;> constructor

variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type}

mutual
def ExprAt.retable {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → e.Within T'.has → ExprAt T' Gl S R Γ t
  | .int n, _ => .int n
  | .str s, _ => .str s
  | .bool b, _ => .bool b
  | .var v, _ => .var v
  | .global g, _ => .global g
  | .prim p args ok m, h => .prim p args (Prim.ok_le hT h.2 ok) m
  | .ctor v es r, h => .ctorOf (TypeDecl.altsAt_of_le hT h.1) v (ExprsAt.retable es h.2) r
  | .tuple es r, h => .tuple (ExprsAt.retable es h.2) r
  | .field l k hk e r, h => .field l k (by rw [TypeDecl.altsAt_of_le hT h.2.1]; exact hk) (ExprAt.retable e h.2) r
  | .index e k r, h => .index (ExprAt.retable e h.2) k r
  | .lam e, h => .lam (ExprAt.retable e h.2)
  | .not e, h => .not (ExprAt.retable e h.2)
  | .neg e, h => .neg (ExprAt.retable e h.2)
  | .update hfs e p r, h => .update ((TypeDecl.altsAt_of_le hT h.1).trans hfs) (ExprAt.retable e h.2.1) (PatchAt.retable p h.2.2) r
  | .call g args, h => .call (ExprAt.retable g h.2.1) (ExprsAt.retable args h.2.2)
  | .let_ e b, h => .let_ (ExprAt.retable e h.2.1) (ExprAt.retable b h.2.2)
  | .bin op e b r, h => .bin (op.retable hT h.2.1.1) (ExprAt.retable e h.2.1) (ExprAt.retable b h.2.2) r
  | .case e cs hc r, h => .case (ExprAt.retable e h.2.1) (ClausesAt.retable cs h.2.1.1 h.2.2) (hc.le hT h.2.1.1) r
  | .list items r, h => .list (ItemsAt.retable items h.2) r
  | .close s env ht, h => .close s (ExprsAt.retable env h.2) ((Ty.isStructureFree_eq_le hT (Ty.within_dsl.1 h.1 _ List.mem_cons_self)).trans ht)
  | .closeRequest s env hps hr, h =>
    have hw := Ty.within_fn.1 (Ty.within_dsl.1 h.1 _ List.mem_cons_self)
    .closeRequest s (ExprsAt.retable env h.2) ((Ty.isStructureFree_eq_le hT (Ty.within_tuple.2 hw.1)).trans hps)
      ((Ty.isStructureFree_eq_le hT hw.2).trans hr)
def ExprsAt.retable {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → es.All (·.within T'.has = true) → ExprsAt T' Gl S R Γ ts
  | .nil, _ => .nil
  | .cons e es, h => .cons (ExprAt.retable e h.1) (ExprsAt.retable es h.2)
def ItemsAt.retable {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → es.All (·.within T'.has = true) → ItemsAt T' Gl S R Γ t
  | .nil, _ => .nil
  | .cons e es, h => .cons (ExprAt.retable e h.1) (ItemsAt.retable es h.2)
def PatchAt.retable {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → p.All (·.within T'.has = true) → PatchAt T' Gl S R Γ ts
  | .nil, _ => .nil
  | .keep rest, h => .keep (PatchAt.retable rest h)
  | .set e rest, h => .set (ExprAt.retable e h.1) (PatchAt.retable rest h.2)
def ClausesAt.retable {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    t.within T'.has = true → cs.All (·.within T'.has = true) → ClausesAt T' Gl S R Γ t r sh ne
  | .nil, _, _ => .nil
  | .cons p body rest, ht, h =>
    cast (by rw [Pat.shape_retable]) (ClausesAt.cons (p.retable hT ht) (ExprAt.retable body h.1) (ClausesAt.retable rest ht h.2))
  | .guarded p g body rest, ht, h =>
    .guarded (p.retable hT ht) (ExprAt.retable g h.1) (ExprAt.retable body h.2.1) (ClausesAt.retable rest ht h.2.2)
end

theorem ExprAt.tys_ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length)
    (es : ExprsAt T Gl S R Γ (vs.get v).tys) (r : R) : (ExprAt.ctorOf h v es r).partTys = es.tys := by
  subst h; rfl

theorem ClausesAt.cons_cast {Γ : List Ty} {t r : Ty} {sh : List Shape} {a b : Shape}
    {motive : {sh : List Shape} → ClausesAt T Gl S R Γ t r sh true → Prop} (e : a = b) (cs : ClausesAt T Gl S R Γ t r (a :: sh) true)
    (h : motive cs) : motive (cast (congrArg (fun a => ClausesAt T Gl S R Γ t r (a :: sh) true) e) cs) := by
  subst e; exact h

mutual
theorem ExprAt.tys_retable {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (h : e.Within T'.has) → (e.retable hT h).partTys = e.partTys
  | .int _, _ | .str _, _ | .bool _, _ | .var _, _ | .global _, _ | .prim .., _ => by simp only [ExprAt.retable, ExprAt.partTys]
  | .ctor _ es _, h => by simp only [ExprAt.retable, ExprAt.tys_ctorOf, ExprAt.partTys, ExprsAt.tys_retable es h.2]
  | .tuple es _, h | .close _ es _, h | .closeRequest _ es _ _, h => by simp only [ExprAt.retable, ExprAt.partTys, ExprsAt.tys_retable es h.2]
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h => by simp only [ExprAt.retable, ExprAt.partTys, ExprAt.tys_retable e h.2]
  | .update _ e p _, h => by simp only [ExprAt.retable, ExprAt.partTys, ExprAt.tys_retable e h.2.1, PatchAt.tys_retable p h.2.2]
  | .call g args, h => by simp only [ExprAt.retable, ExprAt.partTys, ExprAt.tys_retable g h.2.1, ExprsAt.tys_retable args h.2.2]
  | .let_ e b, h | .bin _ e b _, h => by simp only [ExprAt.retable, ExprAt.partTys, ExprAt.tys_retable e h.2.1, ExprAt.tys_retable b h.2.2]
  | .case e cs _ _, h => by simp only [ExprAt.retable, ExprAt.partTys, ExprAt.tys_retable e h.2.1, ClausesAt.tys_retable cs h.2.1.1 h.2.2]
  | .list items _, h => by simp only [ExprAt.retable, ExprAt.partTys, ItemsAt.tys_retable items h.2]
theorem ExprsAt.tys_retable {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (h : es.All (·.within T'.has = true)) → (es.retable hT h).tys = es.tys
  | .nil, _ => by simp only [ExprsAt.retable, ExprsAt.tys]
  | .cons e es, h => by simp only [ExprsAt.retable, ExprsAt.tys, ExprAt.tys_retable e h.1, ExprsAt.tys_retable es h.2]
theorem ItemsAt.tys_retable {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (h : es.All (·.within T'.has = true)) → (es.retable hT h).tys = es.tys
  | .nil, _ => by simp only [ItemsAt.retable, ItemsAt.tys]
  | .cons e es, h => by simp only [ItemsAt.retable, ItemsAt.tys, ExprAt.tys_retable e h.1, ItemsAt.tys_retable es h.2]
theorem PatchAt.tys_retable {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (h : p.All (·.within T'.has = true)) → (p.retable hT h).tys = p.tys
  | .nil, _ => by simp only [PatchAt.retable, PatchAt.tys]
  | .keep rest, h => by simp only [PatchAt.retable, PatchAt.tys, PatchAt.tys_retable rest h]
  | .set e rest, h => by simp only [PatchAt.retable, PatchAt.tys, ExprAt.tys_retable e h.1, PatchAt.tys_retable rest h.2]
theorem ClausesAt.tys_retable {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (ht : t.within T'.has = true) → (h : cs.All (·.within T'.has = true)) → (cs.retable hT ht h).tys = cs.tys
  | .nil, _, _ => by simp only [ClausesAt.retable, ClausesAt.tys]
  | .cons p body rest, ht, h => by
    rw [ClausesAt.retable]
    refine ClausesAt.cons_cast (motive := fun cs => cs.tys = _) (Pat.shape_retable hT p ht) _ ?_
    simp only [ClausesAt.tys, ExprAt.tys_retable body h.1, ClausesAt.tys_retable rest ht h.2]
  | .guarded _ g body rest, ht, h => by
    simp only [ClausesAt.retable, ClausesAt.tys, ExprAt.tys_retable g h.1, ExprAt.tys_retable body h.2.1, ClausesAt.tys_retable rest ht h.2.2]
end

/-- What every type of the expression has over the one table, given it is within the other, it has over the other. -/
theorem ExprAt.all_retable {P Q : Ty → Prop} (hPQ : ∀ t, t.within T'.has = true → P t → Q t) {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t)
    (h : e.Within T'.has) (hP : e.All P) : (e.retable hT h).All Q := by
  rw [ExprAt.all_iff, ExprAt.tys, ExprAt.tys_retable, ← ExprAt.tys]
  exact fun u hu => hPQ u (e.all_iff.1 h u hu) (e.all_iff.1 hP u hu)

end

end Tazuna.Ir
