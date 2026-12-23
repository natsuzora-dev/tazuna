import Tazuna.Ir.Core

namespace Tazuna.Ir

variable {T : TypeTable}

section
variable {P : Ty → Prop}

theorem Defs.All.globals : {G : List Ty} → {D : Defs T G} → D.All P → ∀ t ∈ G, P t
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
variable {L R : Type} {G : List Ty} {P : Ty → Prop}

theorem ExprsAt.All.tys : {Γ ts : List Ty} → {es : ExprsAt T L R G Γ ts} → es.All P → ∀ u ∈ ts, P u
  | _, [], .nil, _, _, hu => by cases hu
  | _, _ :: _, .cons _ es, h, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1.1
    · exact ExprsAt.All.tys (es := es) h.2 u hu

theorem ExprAt.all_cast {Γ Γ' : List Ty} {t : Ty} (h : Γ = Γ') (e : ExprAt T L R G Γ t) :
    (h ▸ e : ExprAt T L R G Γ' t).All P ↔ e.All P := by
  subst h; rfl

def ExprAt.castTy {Γ : List Ty} {t t' : Ty} (h : t = t') (e : ExprAt T L R G Γ t) : ExprAt T L R G Γ t' := h ▸ e

theorem ExprAt.all_castTy {Γ : List Ty} {t t' : Ty} (h : t = t') (e : ExprAt T L R G Γ t) :
    (e.castTy h).All P ↔ e.All P := by
  subst h; rfl

theorem ExprsAt.all_cast {Γ ts ts' : List Ty} (h : ts = ts') (es : ExprsAt T L R G Γ ts) :
    (h ▸ es : ExprsAt T L R G Γ ts').All P ↔ es.All P := by
  subst h; rfl

end

section
variable {L L' R : Type} {G : List Ty} {P : Ty → Prop} (f : Nat → L')

mutual
theorem ExprAt.parts_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) :
    (e : ExprAt T L R G Γ t) → e.Parts P → (e.relabelFrom f k).Parts P
  | .int _, h | .str _, h | .bool _, h | .var _, h | .global _, h | .prim .., h => h
  | .ctor _ es _, h | .tuple es _, h => ExprsAt.all_relabelFrom k es h
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h =>
    ⟨h.1, ExprAt.parts_relabelFrom k e h.2⟩
  | .update _ e p _, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, PatchAt.all_relabelFrom _ p h.2⟩
  | .call g args, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k g h.1.2⟩, ExprsAt.all_relabelFrom _ args h.2⟩
  | .let_ e b, h | .bin _ e b _, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ⟨h.2.1, ExprAt.parts_relabelFrom _ b h.2.2⟩⟩
  | .case e cs _ _, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ClausesAt.all_relabelFrom _ cs h.2⟩
  | .list items _, h => ItemsAt.all_relabelFrom k items h
  | .close _ env _ _ _ b, h | .closeRequest _ env _ _ _ _ b, h =>
    ⟨h.1, ExprsAt.all_relabelFrom _ env h.2.1, ⟨h.2.2.1, ExprAt.parts_relabelFrom _ b h.2.2.2⟩⟩
theorem ExprsAt.all_relabelFrom {Γ ts : List Ty} (k : Nat) :
    (es : ExprsAt T L R G Γ ts) → es.All P → (es.relabelFrom f k).All P
  | .nil, h => h
  | .cons e es, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ExprsAt.all_relabelFrom _ es h.2⟩
theorem ItemsAt.all_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) :
    (es : ItemsAt T L R G Γ t) → es.All P → (es.relabelFrom f k).All P
  | .nil, h => h
  | .cons e es, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, ItemsAt.all_relabelFrom _ es h.2⟩
theorem PatchAt.all_relabelFrom {Γ ts : List Ty} (k : Nat) :
    (p : PatchAt T L R G Γ ts) → p.All P → (p.relabelFrom f k).All P
  | .nil, h => h
  | .keep rest, h => PatchAt.all_relabelFrom k rest h
  | .set e rest, h => ⟨⟨h.1.1, ExprAt.parts_relabelFrom k e h.1.2⟩, PatchAt.all_relabelFrom _ rest h.2⟩
theorem ClausesAt.all_relabelFrom {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (k : Nat) :
    (cs : ClausesAt T L R G Γ t r sh ne) → cs.All P → (cs.relabelFrom f k).All P
  | .nil, h => h
  | .cons _ body rest, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k body h.1.2⟩, ClausesAt.all_relabelFrom _ rest h.2⟩
  | .guarded _ g body rest, h =>
    ⟨⟨h.1.1, ExprAt.parts_relabelFrom k g h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_relabelFrom _ body h.2.1.2⟩,
      ClausesAt.all_relabelFrom _ rest h.2.2⟩
end

theorem ExprAt.all_relabelFrom {Γ : List Ty} {t : Ty} (k : Nat) (e : ExprAt T L R G Γ t) (h : e.All P) :
    (e.relabelFrom f k).All P :=
  ⟨h.1, ExprAt.parts_relabelFrom f k e h.2⟩

end

section
variable {L L' R R' : Type} {G : List Ty} {P : Ty → Prop} (g : R → R')

mutual
theorem ExprAt.parts_mapSitesIn {Γ : List Ty} {t : Ty} :
    (e : ExprAt T L R G Γ t) → (f : (s : L) → s ∈ e.siteList → L') → e.Parts P → (e.mapSitesIn g f).Parts P
  | .int _, _, h | .str _, _, h | .bool _, _, h | .var _, _, h | .global _, _, h | .prim .., _, h => h
  | .ctor _ es _, _, h | .tuple es _, _, h => ExprsAt.all_mapSitesIn es _ h
  | .field _ _ _ e _, _, h | .index e _ _, _, h | .lam e, _, h | .not e, _, h | .neg e, _, h =>
    ⟨h.1, ExprAt.parts_mapSitesIn e _ h.2⟩
  | .update _ e p _, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, PatchAt.all_mapSitesIn p _ h.2⟩
  | .call g args, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn g _ h.1.2⟩, ExprsAt.all_mapSitesIn args _ h.2⟩
  | .let_ e b, _, h | .bin _ e b _, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ⟨h.2.1, ExprAt.parts_mapSitesIn b _ h.2.2⟩⟩
  | .case e cs _ _, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ClausesAt.all_mapSitesIn cs _ h.2⟩
  | .list items _, _, h => ItemsAt.all_mapSitesIn items _ h
  | .close _ env _ _ _ b, _, h | .closeRequest _ env _ _ _ _ b, _, h =>
    ⟨h.1, ExprsAt.all_mapSitesIn env _ h.2.1, ⟨h.2.2.1, ExprAt.parts_mapSitesIn b _ h.2.2.2⟩⟩
theorem ExprsAt.all_mapSitesIn {Γ ts : List Ty} :
    (es : ExprsAt T L R G Γ ts) → (f : (s : L) → s ∈ es.siteList → L') → es.All P → (es.mapSitesIn g f).All P
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ExprsAt.all_mapSitesIn es _ h.2⟩
theorem ItemsAt.all_mapSitesIn {Γ : List Ty} {t : Ty} :
    (es : ItemsAt T L R G Γ t) → (f : (s : L) → s ∈ es.siteList → L') → es.All P → (es.mapSitesIn g f).All P
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, ItemsAt.all_mapSitesIn es _ h.2⟩
theorem PatchAt.all_mapSitesIn {Γ ts : List Ty} :
    (p : PatchAt T L R G Γ ts) → (f : (s : L) → s ∈ p.siteList → L') → p.All P → (p.mapSitesIn g f).All P
  | .nil, _, h => h
  | .keep rest, _, h => PatchAt.all_mapSitesIn rest _ h
  | .set e rest, _, h => ⟨⟨h.1.1, ExprAt.parts_mapSitesIn e _ h.1.2⟩, PatchAt.all_mapSitesIn rest _ h.2⟩
theorem ClausesAt.all_mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T L R G Γ t r sh ne) → (f : (s : L) → s ∈ cs.siteList → L') → cs.All P →
    (cs.mapSitesIn g f).All P
  | .nil, _, h => h
  | .cons _ body rest, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn body _ h.1.2⟩, ClausesAt.all_mapSitesIn rest _ h.2⟩
  | .guarded _ g body rest, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_mapSitesIn g _ h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_mapSitesIn body _ h.2.1.2⟩,
      ClausesAt.all_mapSitesIn rest _ h.2.2⟩
end

theorem ExprAt.all_mapSitesIn {Γ : List Ty} {t : Ty} (e : ExprAt T L R G Γ t) (f : (s : L) → s ∈ e.siteList → L')
    (h : e.All P) : (e.mapSitesIn g f).All P :=
  ⟨h.1, ExprAt.parts_mapSitesIn g e f h.2⟩

section
variable {W : NodeRef → Prop} {g : R → NodeRef}

mutual
theorem ExprAt.placed_mapSitesIn (hg : ∀ r, W (g r)) {Γ : List Ty} {t : Ty} : (e : ExprAt T L R G Γ t) →
    (f : (s : L) → s ∈ e.siteList → SiteId) → (∀ s h, W (f s h).place) → (e.mapSitesIn g f).Placed W
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ | .var _, _, _ | .global _, _, _ => trivial
  | .prim .., _, _ => hg _
  | .ctor _ es _, _, hf | .tuple es _, _, hf => ⟨hg _, ExprsAt.placed_mapSitesIn hg es _ fun _ _ => hf _ _⟩
  | .field _ _ _ e _, _, hf | .index e _ _, _, hf => ⟨hg _, ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _⟩
  | .lam e, _, hf | .not e, _, hf | .neg e, _, hf => ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _
  | .update _ e p _, _, hf => ⟨hg _, ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      PatchAt.placed_mapSitesIn hg p _ fun _ _ => hf _ _⟩
  | .call a args, _, hf => ⟨ExprAt.placed_mapSitesIn hg a _ fun _ _ => hf _ _,
      ExprsAt.placed_mapSitesIn hg args _ fun _ _ => hf _ _⟩
  | .let_ e b, _, hf => ⟨ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      ExprAt.placed_mapSitesIn hg b _ fun _ _ => hf _ _⟩
  | .bin _ e b _, _, hf => ⟨hg _, ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      ExprAt.placed_mapSitesIn hg b _ fun _ _ => hf _ _⟩
  | .case e cs _ _, _, hf => ⟨hg _, ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      ClausesAt.placed_mapSitesIn hg cs _ fun _ _ => hf _ _⟩
  | .list items _, _, hf => ⟨hg _, ItemsAt.placed_mapSitesIn hg items _ fun _ _ => hf _ _⟩
  | .close _ env _ _ _ b, _, hf | .closeRequest _ env _ _ _ _ b, _, hf =>
    ⟨hf _ _, ExprsAt.placed_mapSitesIn hg env _ fun _ _ => hf _ _, ExprAt.placed_mapSitesIn hg b _ fun _ _ => hf _ _⟩
theorem ExprsAt.placed_mapSitesIn (hg : ∀ r, W (g r)) {Γ ts : List Ty} : (es : ExprsAt T L R G Γ ts) →
    (f : (s : L) → s ∈ es.siteList → SiteId) → (∀ s h, W (f s h).place) → (es.mapSitesIn g f).Placed W
  | .nil, _, _ => trivial
  | .cons e es, _, hf => ⟨ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      ExprsAt.placed_mapSitesIn hg es _ fun _ _ => hf _ _⟩
theorem ItemsAt.placed_mapSitesIn (hg : ∀ r, W (g r)) {Γ : List Ty} {t : Ty} : (es : ItemsAt T L R G Γ t) →
    (f : (s : L) → s ∈ es.siteList → SiteId) → (∀ s h, W (f s h).place) → (es.mapSitesIn g f).Placed W
  | .nil, _, _ => trivial
  | .cons e es, _, hf => ⟨ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      ItemsAt.placed_mapSitesIn hg es _ fun _ _ => hf _ _⟩
theorem PatchAt.placed_mapSitesIn (hg : ∀ r, W (g r)) {Γ ts : List Ty} : (p : PatchAt T L R G Γ ts) →
    (f : (s : L) → s ∈ p.siteList → SiteId) → (∀ s h, W (f s h).place) → (p.mapSitesIn g f).Placed W
  | .nil, _, _ => trivial
  | .keep rest, _, hf => PatchAt.placed_mapSitesIn hg rest _ fun _ _ => hf _ _
  | .set e rest, _, hf => ⟨ExprAt.placed_mapSitesIn hg e _ fun _ _ => hf _ _,
      PatchAt.placed_mapSitesIn hg rest _ fun _ _ => hf _ _⟩
theorem ClausesAt.placed_mapSitesIn (hg : ∀ r, W (g r)) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T L R G Γ t r sh ne) → (f : (s : L) → s ∈ cs.siteList → SiteId) → (∀ s h, W (f s h).place) →
    (cs.mapSitesIn g f).Placed W
  | .nil, _, _ => trivial
  | .cons _ body rest, _, hf => ⟨ExprAt.placed_mapSitesIn hg body _ fun _ _ => hf _ _,
      ClausesAt.placed_mapSitesIn hg rest _ fun _ _ => hf _ _⟩
  | .guarded _ a body rest, _, hf => ⟨ExprAt.placed_mapSitesIn hg a _ fun _ _ => hf _ _,
      ExprAt.placed_mapSitesIn hg body _ fun _ _ => hf _ _, ClausesAt.placed_mapSitesIn hg rest _ fun _ _ => hf _ _⟩
end

end

end

section
variable {L R : Type} {G : List Ty} {P Q : Ty → Prop} (hPQ : ∀ t, P t → Q t)
include hPQ

mutual
theorem ExprAt.parts_mono {Γ : List Ty} {t : Ty} : (e : ExprAt T L R G Γ t) → e.Parts P → e.Parts Q
  | .int _, h | .str _, h | .bool _, h | .var _, h | .global _, h => h
  | .prim .., h => fun a ha => hPQ a (h a ha)
  | .ctor _ es _, h | .tuple es _, h => ExprsAt.all_mono es h
  | .field _ _ _ e _, h | .index e _ _, h | .lam e, h | .not e, h | .neg e, h => ⟨hPQ _ h.1, ExprAt.parts_mono e h.2⟩
  | .update _ e p _, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, PatchAt.all_mono p h.2⟩
  | .call g args, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono g h.1.2⟩, ExprsAt.all_mono args h.2⟩
  | .let_ e b, h | .bin _ e b _, h =>
    ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ⟨hPQ _ h.2.1, ExprAt.parts_mono b h.2.2⟩⟩
  | .case e cs _ _, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ClausesAt.all_mono cs h.2⟩
  | .list items _, h => ItemsAt.all_mono items h
  | .close _ env _ _ _ b, h | .closeRequest _ env _ _ _ _ b, h =>
    ⟨hPQ _ h.1, ExprsAt.all_mono env h.2.1, ⟨hPQ _ h.2.2.1, ExprAt.parts_mono b h.2.2.2⟩⟩
theorem ExprsAt.all_mono {Γ ts : List Ty} : (es : ExprsAt T L R G Γ ts) → es.All P → es.All Q
  | .nil, h => h
  | .cons e es, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ExprsAt.all_mono es h.2⟩
theorem ItemsAt.all_mono {Γ : List Ty} {t : Ty} : (es : ItemsAt T L R G Γ t) → es.All P → es.All Q
  | .nil, h => h
  | .cons e es, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ItemsAt.all_mono es h.2⟩
theorem PatchAt.all_mono {Γ ts : List Ty} : (p : PatchAt T L R G Γ ts) → p.All P → p.All Q
  | .nil, h => h
  | .keep rest, h => PatchAt.all_mono rest h
  | .set e rest, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, PatchAt.all_mono rest h.2⟩
theorem ClausesAt.all_mono {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T L R G Γ t r sh ne) → cs.All P → cs.All Q
  | .nil, h => h
  | .cons _ body rest, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono body h.1.2⟩, ClausesAt.all_mono rest h.2⟩
  | .guarded _ g body rest, h =>
    ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono g h.1.2⟩, ⟨hPQ _ h.2.1.1, ExprAt.parts_mono body h.2.1.2⟩,
      ClausesAt.all_mono rest h.2.2⟩
end

theorem Defs.all_mono : {G : List Ty} → (D : Defs T G) → D.All P → D.All Q
  | [], .nil, h => h
  | _ :: _, .snoc defs _ body, h => ⟨Defs.all_mono defs h.1, hPQ _ h.2.1, ExprAt.parts_mono hPQ body h.2.2⟩

end

end Tazuna.Ir
