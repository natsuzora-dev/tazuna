import Tazuna.Ir.Core

/-! What keeps `ExprAt.Within`: relabelling sites, and casts of the context. -/

namespace Tazuna.Ir

section
variable {n : Nat}

theorem Defs.Within.globals : {G : List Ty} → {D : Defs G} → D.Within n → ∀ t ∈ G, t.within n = true
  | [], .nil, _, _, ht => by cases ht
  | _ :: _, .snoc _ _ _, h, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.2.1
    · exact Defs.Within.globals h.1 t ht

end

theorem Var.mem : {Γ : List Ty} → {t : Ty} → Var Γ t → t ∈ Γ
  | _, _, .here => List.mem_cons_self
  | _, _, .there v => List.mem_cons_of_mem _ v.mem

section
variable {L : Type} {G : List Ty} {n : Nat}

theorem ExprsAt.Within.tys : {Γ ts : List Ty} → {es : ExprsAt L G Γ ts} → es.Within n → ∀ u ∈ ts, u.within n = true
  | _, [], .nil, _, _, hu => by cases hu
  | _, _ :: _, .cons _ es, h, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1.1
    · exact ExprsAt.Within.tys (es := es) h.2 u hu

theorem ExprAt.within_cast {Γ Γ' : List Ty} {t : Ty} (h : Γ = Γ') (e : ExprAt L G Γ t) :
    (h ▸ e : ExprAt L G Γ' t).Within n ↔ e.Within n := by
  subst h; rfl

theorem ExprsAt.within_cast {Γ ts ts' : List Ty} (h : ts = ts') (es : ExprsAt L G Γ ts) :
    (h ▸ es : ExprsAt L G Γ ts').Within n ↔ es.Within n := by
  subst h; rfl

end

section
variable {L L' : Type} {G : List Ty} {n : Nat} (f : Nat → L')

mutual
theorem ExprAt.parts_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) :
    (e : ExprAt L G Γ t) → e.Parts n → (e.relabelFrom f k).Parts n
  | .int _, h | .str _, h | .bool _, h | .var _, h | .global _, h | .prim .., h => h
  | .ctor _ es, h | .tuple es, h => ExprsAt.within_relabelFrom k es h
  | .field _ _ _ e, h | .index e _, h | .lam e, h | .not e, h | .neg e, h =>
    ⟨h.1, ExprAt.parts_relabelFrom k e h.2⟩
  | .update e p, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, PatchAt.within_relabelFrom _ p h.2⟩
  | .call g args, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k g h.1.2⟩, ExprsAt.within_relabelFrom _ args h.2⟩
  | .let_ e b, h | .bin _ e b, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ⟨h.2.1, ExprAt.parts_relabelFrom _ b h.2.2⟩⟩
  | .case e cs _, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ClausesAt.within_relabelFrom _ cs h.2⟩
  | .list items, h => ItemsAt.within_relabelFrom k items h
  | .close _ env _ _ _ b, h | .closeEffect _ env _ _ _ _ b, h =>
    ⟨h.1, ExprsAt.within_relabelFrom _ env h.2.1, ⟨h.2.2.1, ExprAt.parts_relabelFrom _ b h.2.2.2⟩⟩
theorem ExprsAt.within_relabelFrom {Γ ts : List Ty} (k : Nat) :
    (es : ExprsAt L G Γ ts) → es.Within n → (es.relabelFrom f k).Within n
  | .nil, h => h
  | .cons e es, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ExprsAt.within_relabelFrom _ es h.2⟩
theorem ItemsAt.within_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) :
    (es : ItemsAt L G Γ t) → es.Within n → (es.relabelFrom f k).Within n
  | .nil, h => h
  | .cons e es, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ItemsAt.within_relabelFrom _ es h.2⟩
theorem PatchAt.within_relabelFrom {Γ ts : List Ty} (k : Nat) :
    (p : PatchAt L G Γ ts) → p.Within n → (p.relabelFrom f k).Within n
  | .nil, h => h
  | .keep rest, h => PatchAt.within_relabelFrom k rest h
  | .set e rest, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, PatchAt.within_relabelFrom _ rest h.2⟩
theorem ClausesAt.within_relabelFrom {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (k : Nat) :
    (cs : ClausesAt L G Γ t r sh ne) → cs.Within n → (cs.relabelFrom f k).Within n
  | .nil, h => h
  | .cons _ body rest, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k body h.1.2⟩, ClausesAt.within_relabelFrom _ rest h.2⟩
  | .guarded _ g body rest, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k g h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_relabelFrom _ body h.2.1.2⟩,
      ClausesAt.within_relabelFrom _ rest h.2.2⟩
end

theorem ExprAt.within_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) (e : ExprAt L G Γ t) (h : e.Within n) :
    (e.relabelFrom f k).Within n :=
  ⟨h.1, ExprAt.parts_relabelFrom f k e h.2⟩

end

section
variable {L L' : Type} {G : List Ty} {n : Nat}

mutual
theorem ExprAt.parts_mapSitesIn {Γ : List Ty} {t : Ty} :
    (e : ExprAt L G Γ t) → (f : (s : L) → s ∈ e.siteList → L') → e.Parts n → (e.mapSitesIn f).Parts n
  | .int _, _, h | .str _, _, h | .bool _, _, h | .var _, _, h | .global _, _, h | .prim .., _, h => h
  | .ctor _ es, _, h | .tuple es, _, h => ExprsAt.within_mapSitesIn es _ h
  | .field _ _ _ e, _, h | .index e _, _, h | .lam e, _, h | .not e, _, h | .neg e, _, h =>
    ⟨h.1, ExprAt.parts_mapSitesIn e _ h.2⟩
  | .update e p, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, PatchAt.within_mapSitesIn p _ h.2⟩
  | .call g args, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn g _ h.1.2⟩, ExprsAt.within_mapSitesIn args _ h.2⟩
  | .let_ e b, _, h | .bin _ e b, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ⟨h.2.1, ExprAt.parts_mapSitesIn b _ h.2.2⟩⟩
  | .case e cs _, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ClausesAt.within_mapSitesIn cs _ h.2⟩
  | .list items, _, h => ItemsAt.within_mapSitesIn items _ h
  | .close _ env _ _ _ b, _, h | .closeEffect _ env _ _ _ _ b, _, h =>
    ⟨h.1, ExprsAt.within_mapSitesIn env _ h.2.1, ⟨h.2.2.1, ExprAt.parts_mapSitesIn b _ h.2.2.2⟩⟩
theorem ExprsAt.within_mapSitesIn {Γ ts : List Ty} :
    (es : ExprsAt L G Γ ts) → (f : (s : L) → s ∈ es.siteList → L') → es.Within n → (es.mapSitesIn f).Within n
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ExprsAt.within_mapSitesIn es _ h.2⟩
theorem ItemsAt.within_mapSitesIn {Γ : List Ty} {t : Ty} :
    (es : ItemsAt L G Γ t) → (f : (s : L) → s ∈ es.siteList → L') → es.Within n → (es.mapSitesIn f).Within n
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ItemsAt.within_mapSitesIn es _ h.2⟩
theorem PatchAt.within_mapSitesIn {Γ ts : List Ty} :
    (p : PatchAt L G Γ ts) → (f : (s : L) → s ∈ p.siteList → L') → p.Within n → (p.mapSitesIn f).Within n
  | .nil, _, h => h
  | .keep rest, _, h => PatchAt.within_mapSitesIn rest _ h
  | .set e rest, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, PatchAt.within_mapSitesIn rest _ h.2⟩
theorem ClausesAt.within_mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt L G Γ t r sh ne) → (f : (s : L) → s ∈ cs.siteList → L') → cs.Within n →
    (cs.mapSitesIn f).Within n
  | .nil, _, h => h
  | .cons _ body rest, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn body _ h.1.2⟩, ClausesAt.within_mapSitesIn rest _ h.2⟩
  | .guarded _ g body rest, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn g _ h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_mapSitesIn body _ h.2.1.2⟩,
      ClausesAt.within_mapSitesIn rest _ h.2.2⟩
end

theorem ExprAt.within_mapSitesIn {Γ : List Ty} {t : Ty} (e : ExprAt L G Γ t) (f : (s : L) → s ∈ e.siteList → L')
    (h : e.Within n) : (e.mapSitesIn f).Within n :=
  ⟨h.1, ExprAt.parts_mapSitesIn e f h.2⟩

end

end Tazuna.Ir
