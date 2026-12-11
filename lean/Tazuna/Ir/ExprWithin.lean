import Tazuna.Ir.Core

/-! What keeps `ExprAt.All`: relabelling sites, casts of the context, and a weaker property. -/

namespace Tazuna.Ir

section
variable {P : Ty → Prop}

theorem Defs.All.globals : {G : List Ty} → {D : Defs G} → D.All P → ∀ t ∈ G, P t
  | [], .nil, _, _, ht => by cases ht
  | _ :: _, .snoc _ _ _, h, t, ht => by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.2.1
    · exact Defs.All.globals h.1 t ht

end

theorem Var.mem : {Γ : List Ty} → {t : Ty} → Var Γ t → t ∈ Γ
  | _, _, .here => List.mem_cons_self
  | _, _, .there v => List.mem_cons_of_mem _ v.mem

section
variable {L : Type} {G : List Ty} {P : Ty → Prop}

theorem ExprsAt.All.tys : {Γ ts : List Ty} → {es : ExprsAt L G Γ ts} → es.All P → ∀ u ∈ ts, P u
  | _, [], .nil, _, _, hu => by cases hu
  | _, _ :: _, .cons _ es, h, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1.1
    · exact ExprsAt.All.tys (es := es) h.2 u hu

theorem ExprAt.all_cast {Γ Γ' : List Ty} {t : Ty} (h : Γ = Γ') (e : ExprAt L G Γ t) :
    (h ▸ e : ExprAt L G Γ' t).All P ↔ e.All P := by
  subst h; rfl

/-- The expression at a type proved equal to its own. -/
def ExprAt.castTy {Γ : List Ty} {t t' : Ty} (h : t = t') (e : ExprAt L G Γ t) : ExprAt L G Γ t' := h ▸ e

theorem ExprAt.all_castTy {Γ : List Ty} {t t' : Ty} (h : t = t') (e : ExprAt L G Γ t) :
    (e.castTy h).All P ↔ e.All P := by
  subst h; rfl

theorem ExprsAt.all_cast {Γ ts ts' : List Ty} (h : ts = ts') (es : ExprsAt L G Γ ts) :
    (h ▸ es : ExprsAt L G Γ ts').All P ↔ es.All P := by
  subst h; rfl

end

section
variable {L L' : Type} {G : List Ty} {P : Ty → Prop} (f : Nat → L')

mutual
theorem ExprAt.parts_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) :
    (e : ExprAt L G Γ t) → e.Parts P → (e.relabelFrom f k).Parts P
  | .int _, h | .str _, h | .bool _, h | .var _, h | .global _, h | .prim .., h => h
  | .ctor _ es _, h | .tuple es _, h => ExprsAt.all_relabelFrom k es h
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h =>
    ⟨h.1, ExprAt.parts_relabelFrom k e h.2⟩
  | .update e p _, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, PatchAt.all_relabelFrom _ p h.2⟩
  | .call g args, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k g h.1.2⟩, ExprsAt.all_relabelFrom _ args h.2⟩
  | .let_ e b, h | .bin _ e b _, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ⟨h.2.1, ExprAt.parts_relabelFrom _ b h.2.2⟩⟩
  | .case e cs _ _, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ClausesAt.all_relabelFrom _ cs h.2⟩
  | .list items _, h => ItemsAt.all_relabelFrom k items h
  | .close _ env _ _ _ b, h | .closeRequest _ env _ _ _ _ b, h =>
    ⟨h.1, ExprsAt.all_relabelFrom _ env h.2.1, ⟨h.2.2.1, ExprAt.parts_relabelFrom _ b h.2.2.2⟩⟩
theorem ExprsAt.all_relabelFrom {Γ ts : List Ty} (k : Nat) :
    (es : ExprsAt L G Γ ts) → es.All P → (es.relabelFrom f k).All P
  | .nil, h => h
  | .cons e es, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ExprsAt.all_relabelFrom _ es h.2⟩
theorem ItemsAt.all_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) :
    (es : ItemsAt L G Γ t) → es.All P → (es.relabelFrom f k).All P
  | .nil, h => h
  | .cons e es, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ItemsAt.all_relabelFrom _ es h.2⟩
theorem PatchAt.all_relabelFrom {Γ ts : List Ty} (k : Nat) :
    (p : PatchAt L G Γ ts) → p.All P → (p.relabelFrom f k).All P
  | .nil, h => h
  | .keep rest, h => PatchAt.all_relabelFrom k rest h
  | .set e rest, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, PatchAt.all_relabelFrom _ rest h.2⟩
theorem ClausesAt.all_relabelFrom {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (k : Nat) :
    (cs : ClausesAt L G Γ t r sh ne) → cs.All P → (cs.relabelFrom f k).All P
  | .nil, h => h
  | .cons _ body rest, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k body h.1.2⟩, ClausesAt.all_relabelFrom _ rest h.2⟩
  | .guarded _ g body rest, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k g h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_relabelFrom _ body h.2.1.2⟩,
      ClausesAt.all_relabelFrom _ rest h.2.2⟩
end

theorem ExprAt.all_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) (e : ExprAt L G Γ t) (h : e.All P) :
    (e.relabelFrom f k).All P :=
  ⟨h.1, ExprAt.parts_relabelFrom f k e h.2⟩

end

section
variable {L L' : Type} {G : List Ty} {P : Ty → Prop}

mutual
theorem ExprAt.parts_mapSitesIn {Γ : List Ty} {t : Ty} :
    (e : ExprAt L G Γ t) → (f : (s : L) → s ∈ e.siteList → L') → e.Parts P → (e.mapSitesIn f).Parts P
  | .int _, _, h | .str _, _, h | .bool _, _, h | .var _, _, h | .global _, _, h | .prim .., _, h => h
  | .ctor _ es _, _, h | .tuple es _, _, h => ExprsAt.all_mapSitesIn es _ h
  | .field _ _ _ e _, _, h | .index e _ _, _, h | .lam e, _, h | .not e, _, h | .neg e, _, h =>
    ⟨h.1, ExprAt.parts_mapSitesIn e _ h.2⟩
  | .update e p _, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, PatchAt.all_mapSitesIn p _ h.2⟩
  | .call g args, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn g _ h.1.2⟩, ExprsAt.all_mapSitesIn args _ h.2⟩
  | .let_ e b, _, h | .bin _ e b _, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ⟨h.2.1, ExprAt.parts_mapSitesIn b _ h.2.2⟩⟩
  | .case e cs _ _, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ClausesAt.all_mapSitesIn cs _ h.2⟩
  | .list items _, _, h => ItemsAt.all_mapSitesIn items _ h
  | .close _ env _ _ _ b, _, h | .closeRequest _ env _ _ _ _ b, _, h =>
    ⟨h.1, ExprsAt.all_mapSitesIn env _ h.2.1, ⟨h.2.2.1, ExprAt.parts_mapSitesIn b _ h.2.2.2⟩⟩
theorem ExprsAt.all_mapSitesIn {Γ ts : List Ty} :
    (es : ExprsAt L G Γ ts) → (f : (s : L) → s ∈ es.siteList → L') → es.All P → (es.mapSitesIn f).All P
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ExprsAt.all_mapSitesIn es _ h.2⟩
theorem ItemsAt.all_mapSitesIn {Γ : List Ty} {t : Ty} :
    (es : ItemsAt L G Γ t) → (f : (s : L) → s ∈ es.siteList → L') → es.All P → (es.mapSitesIn f).All P
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ItemsAt.all_mapSitesIn es _ h.2⟩
theorem PatchAt.all_mapSitesIn {Γ ts : List Ty} :
    (p : PatchAt L G Γ ts) → (f : (s : L) → s ∈ p.siteList → L') → p.All P → (p.mapSitesIn f).All P
  | .nil, _, h => h
  | .keep rest, _, h => PatchAt.all_mapSitesIn rest _ h
  | .set e rest, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, PatchAt.all_mapSitesIn rest _ h.2⟩
theorem ClausesAt.all_mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt L G Γ t r sh ne) → (f : (s : L) → s ∈ cs.siteList → L') → cs.All P →
    (cs.mapSitesIn f).All P
  | .nil, _, h => h
  | .cons _ body rest, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn body _ h.1.2⟩, ClausesAt.all_mapSitesIn rest _ h.2⟩
  | .guarded _ g body rest, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn g _ h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_mapSitesIn body _ h.2.1.2⟩,
      ClausesAt.all_mapSitesIn rest _ h.2.2⟩
end

theorem ExprAt.all_mapSitesIn {Γ : List Ty} {t : Ty} (e : ExprAt L G Γ t) (f : (s : L) → s ∈ e.siteList → L')
    (h : e.All P) : (e.mapSitesIn f).All P :=
  ⟨h.1, ExprAt.parts_mapSitesIn e f h.2⟩

end

section
variable {L : Type} {G : List Ty} {P Q : Ty → Prop} (hPQ : ∀ t, P t → Q t)
include hPQ

mutual
theorem ExprAt.parts_mono {Γ : List Ty} {t : Ty} : (e : ExprAt L G Γ t) → e.Parts P → e.Parts Q
  | .int _, h | .str _, h | .bool _, h | .var _, h | .global _, h => h
  | .prim .., h => fun a ha => hPQ a (h a ha)
  | .ctor _ es _, h | .tuple es _, h => ExprsAt.all_mono es h
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h => ⟨hPQ _ h.1, ExprAt.parts_mono e h.2⟩
  | .update e p _, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, PatchAt.all_mono p h.2⟩
  | .call g args, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono g h.1.2⟩, ExprsAt.all_mono args h.2⟩
  | .let_ e b, h | .bin _ e b _, h =>
    ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ⟨hPQ _ h.2.1, ExprAt.parts_mono b h.2.2⟩⟩
  | .case e cs _ _, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ClausesAt.all_mono cs h.2⟩
  | .list items _, h => ItemsAt.all_mono items h
  | .close _ env _ _ _ b, h | .closeRequest _ env _ _ _ _ b, h =>
    ⟨hPQ _ h.1, ExprsAt.all_mono env h.2.1, ⟨hPQ _ h.2.2.1, ExprAt.parts_mono b h.2.2.2⟩⟩
theorem ExprsAt.all_mono {Γ ts : List Ty} : (es : ExprsAt L G Γ ts) → es.All P → es.All Q
  | .nil, h => h
  | .cons e es, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ExprsAt.all_mono es h.2⟩
theorem ItemsAt.all_mono {Γ : List Ty} {t : Ty} : (es : ItemsAt L G Γ t) → es.All P → es.All Q
  | .nil, h => h
  | .cons e es, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ItemsAt.all_mono es h.2⟩
theorem PatchAt.all_mono {Γ ts : List Ty} : (p : PatchAt L G Γ ts) → p.All P → p.All Q
  | .nil, h => h
  | .keep rest, h => PatchAt.all_mono rest h
  | .set e rest, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, PatchAt.all_mono rest h.2⟩
theorem ClausesAt.all_mono {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt L G Γ t r sh ne) → cs.All P → cs.All Q
  | .nil, h => h
  | .cons _ body rest, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono body h.1.2⟩, ClausesAt.all_mono rest h.2⟩
  | .guarded _ g body rest, h =>
    ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono g h.1.2⟩, ⟨hPQ _ h.2.1.1, ExprAt.parts_mono body h.2.1.2⟩,
      ClausesAt.all_mono rest h.2.2⟩
end

theorem Defs.all_mono : {G : List Ty} → (D : Defs G) → D.All P → D.All Q
  | [], .nil, h => h
  | _ :: _, .snoc defs _ body, h => ⟨Defs.all_mono defs h.1, hPQ _ h.2.1, ExprAt.parts_mono hPQ body h.2.2⟩

end

/-- Every type the bodies name is within the type table. -/
theorem Program.within {r : Ty} (p : Program r) : p.defs.Within p.types.length := Defs.all_mono (fun _ h => h.1) _ p.ok

end Tazuna.Ir
