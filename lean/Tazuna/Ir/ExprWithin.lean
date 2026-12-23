import Tazuna.Ir.Core

namespace Tazuna.Ir

variable {T : TypeTable}

theorem uses_append {α β : Type} {as bs : List α} {cs ds : List β} {A B : Prop} {p : α → Prop} {q : β → Prop}
    (ha : A ↔ (∀ a ∈ as, p a) ∧ ∀ c ∈ cs, q c) (hb : B ↔ (∀ b ∈ bs, p b) ∧ ∀ d ∈ ds, q d) :
    A ∧ B ↔ (∀ x ∈ as ++ bs, p x) ∧ ∀ y ∈ cs ++ ds, q y := by
  rw [ha, hb, List.forall_mem_append, List.forall_mem_append]; exact and_and_and_comm

theorem Var.mem : {Γ : List Ty} → {t : Ty} → Var Γ t → t ∈ Γ
  | _, _, .here => List.mem_cons_self
  | _, _, .there v => List.mem_cons_of_mem _ v.mem

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} {P : Ty → Prop}

theorem ExprsAt.All.tys : {Γ ts : List Ty} → {es : ExprsAt T Gl S R Γ ts} → es.All P → ∀ u ∈ ts, P u
  | _, [], .nil, _, _, hu => by cases hu
  | _, _ :: _, .cons _ es, h, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h.1.1
    · exact ExprsAt.All.tys (es := es) h.2 u hu

theorem ExprAt.all_cast {Γ Γ' : List Ty} {t : Ty} (h : Γ = Γ') (e : ExprAt T Gl S R Γ t) :
    (h ▸ e : ExprAt T Gl S R Γ' t).All P ↔ e.All P := by
  subst h; rfl

def ExprAt.castTy {Γ : List Ty} {t t' : Ty} (h : t = t') (e : ExprAt T Gl S R Γ t) : ExprAt T Gl S R Γ t' := h ▸ e

theorem ExprAt.all_castTy {Γ : List Ty} {t t' : Ty} (h : t = t') (e : ExprAt T Gl S R Γ t) :
    (e.castTy h).All P ↔ e.All P := by
  subst h; rfl

theorem ExprsAt.all_cast {Γ ts ts' : List Ty} (h : ts = ts') (es : ExprsAt T Gl S R Γ ts) :
    (h ▸ es : ExprsAt T Gl S R Γ ts').All P ↔ es.All P := by
  subst h; rfl

end

section
variable {Gl Gl' : Ty → Type} {S S' : List Ty → Ty → Type} {R R' : Type} {P : Ty → Prop}
  {pg : (t : Ty) → Gl t → Prop} {ps : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}
  {fg : {t : Ty} → (g : Gl t) → pg t g → Gl' t} {fs : {Γ : List Ty} → {t : Ty} → (s : S Γ t) → ps Γ t s → S' Γ t}
  {fr : R → R'}

mutual
theorem ExprAt.parts_map {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (u : e.Uses pg ps) → e.Parts P →
    (e.map pg ps fg fs fr u).Parts P
  | .int _, _, h | .str _, _, h | .bool _, _, h | .var _, _, h | .global _, _, h | .prim .., _, h => h
  | .ctor _ es _, u, h | .tuple es _, u, h => ExprsAt.all_map es u h
  | .field _ _ _ e _, u, h | .index e _ _, u, h | .lam e, u, h | .not e, u, h | .neg e, u, h =>
    ⟨h.1, ExprAt.parts_map e u h.2⟩
  | .update _ e p _, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, PatchAt.all_map p u.2 h.2⟩
  | .call g args, u, h => ⟨⟨h.1.1, ExprAt.parts_map g u.1 h.1.2⟩, ExprsAt.all_map args u.2 h.2⟩
  | .let_ e b, u, h | .bin _ e b _, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, ⟨h.2.1, ExprAt.parts_map b u.2 h.2.2⟩⟩
  | .case e cs _ _, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, ClausesAt.all_map cs u.2 h.2⟩
  | .list items _, u, h => ItemsAt.all_map items u h
  | .close _ env _, u, h | .closeRequest _ env _ _, u, h => ExprsAt.all_map env u.2 h
theorem ExprsAt.all_map {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (u : es.Uses pg ps) → es.All P →
    (es.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .cons e es, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, ExprsAt.all_map es u.2 h.2⟩
theorem ItemsAt.all_map {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (u : es.Uses pg ps) → es.All P →
    (es.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .cons e es, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, ItemsAt.all_map es u.2 h.2⟩
theorem PatchAt.all_map {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (u : p.Uses pg ps) → p.All P →
    (p.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .keep rest, u, h => PatchAt.all_map rest u h
  | .set e rest, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, PatchAt.all_map rest u.2 h.2⟩
theorem ClausesAt.all_map {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (u : cs.Uses pg ps) → cs.All P → (cs.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .cons _ body rest, u, h => ⟨⟨h.1.1, ExprAt.parts_map body u.1 h.1.2⟩, ClausesAt.all_map rest u.2 h.2⟩
  | .guarded _ g body rest, u, h =>
    ⟨⟨h.1.1, ExprAt.parts_map g u.1 h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_map body u.2.1 h.2.1.2⟩, ClausesAt.all_map rest u.2.2 h.2.2⟩
end

theorem ExprAt.all_map {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) (u : e.Uses pg ps) (h : e.All P) :
    (e.map pg ps fg fs fr u).All P := ⟨h.1, ExprAt.parts_map e u h.2⟩

section
variable {W : NodeRef → Prop} {fr : R → NodeRef}

mutual
theorem ExprAt.placed_map (hr : ∀ r, W (fr r)) {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (u : e.Uses pg ps) →
    (e.map pg ps fg fs fr u).Placed W
  | .int _, _ | .str _, _ | .bool _, _ | .var _, _ | .global _, _ => trivial
  | .prim .., _ => hr _
  | .ctor _ es _, u | .tuple es _, u => ⟨hr _, ExprsAt.placed_map hr es u⟩
  | .field _ _ _ e _, u | .index e _ _, u => ⟨hr _, ExprAt.placed_map hr e u⟩
  | .lam e, u | .not e, u | .neg e, u => ExprAt.placed_map hr e u
  | .update _ e p _, u => ⟨hr _, ExprAt.placed_map hr e u.1, PatchAt.placed_map hr p u.2⟩
  | .call g args, u => ⟨ExprAt.placed_map hr g u.1, ExprsAt.placed_map hr args u.2⟩
  | .let_ e b, u => ⟨ExprAt.placed_map hr e u.1, ExprAt.placed_map hr b u.2⟩
  | .bin _ e b _, u => ⟨hr _, ExprAt.placed_map hr e u.1, ExprAt.placed_map hr b u.2⟩
  | .case e cs _ _, u => ⟨hr _, ExprAt.placed_map hr e u.1, ClausesAt.placed_map hr cs u.2⟩
  | .list items _, u => ⟨hr _, ItemsAt.placed_map hr items u⟩
  | .close _ env _, u | .closeRequest _ env _ _, u => ExprsAt.placed_map hr env u.2
theorem ExprsAt.placed_map (hr : ∀ r, W (fr r)) {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (u : es.Uses pg ps) →
    (es.map pg ps fg fs fr u).Placed W
  | .nil, _ => trivial
  | .cons e es, u => ⟨ExprAt.placed_map hr e u.1, ExprsAt.placed_map hr es u.2⟩
theorem ItemsAt.placed_map (hr : ∀ r, W (fr r)) {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (u : es.Uses pg ps) →
    (es.map pg ps fg fs fr u).Placed W
  | .nil, _ => trivial
  | .cons e es, u => ⟨ExprAt.placed_map hr e u.1, ItemsAt.placed_map hr es u.2⟩
theorem PatchAt.placed_map (hr : ∀ r, W (fr r)) {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (u : p.Uses pg ps) →
    (p.map pg ps fg fs fr u).Placed W
  | .nil, _ => trivial
  | .keep rest, u => PatchAt.placed_map hr rest u
  | .set e rest, u => ⟨ExprAt.placed_map hr e u.1, PatchAt.placed_map hr rest u.2⟩
theorem ClausesAt.placed_map (hr : ∀ r, W (fr r)) {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T Gl S R Γ t r sh ne) → (u : cs.Uses pg ps) → (cs.map pg ps fg fs fr u).Placed W
  | .nil, _ => trivial
  | .cons _ body rest, u => ⟨ExprAt.placed_map hr body u.1, ClausesAt.placed_map hr rest u.2⟩
  | .guarded _ g body rest, u => ⟨ExprAt.placed_map hr g u.1, ExprAt.placed_map hr body u.2.1, ClausesAt.placed_map hr rest u.2.2⟩
end

end

end

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} {P Q : Ty → Prop} (hPQ : ∀ t, P t → Q t)
include hPQ

mutual
theorem ExprAt.parts_mono {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → e.Parts P → e.Parts Q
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
  | .close _ env _, h | .closeRequest _ env _ _, h => ExprsAt.all_mono env h
theorem ExprsAt.all_mono {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → es.All P → es.All Q
  | .nil, h => h
  | .cons e es, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ExprsAt.all_mono es h.2⟩
theorem ItemsAt.all_mono {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → es.All P → es.All Q
  | .nil, h => h
  | .cons e es, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, ItemsAt.all_mono es h.2⟩
theorem PatchAt.all_mono {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → p.All P → p.All Q
  | .nil, h => h
  | .keep rest, h => PatchAt.all_mono rest h
  | .set e rest, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono e h.1.2⟩, PatchAt.all_mono rest h.2⟩
theorem ClausesAt.all_mono {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T Gl S R Γ t r sh ne) → cs.All P → cs.All Q
  | .nil, h => h
  | .cons _ body rest, h => ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono body h.1.2⟩, ClausesAt.all_mono rest h.2⟩
  | .guarded _ g body rest, h =>
    ⟨⟨hPQ _ h.1.1, ExprAt.parts_mono g h.1.2⟩, ⟨hPQ _ h.2.1.1, ExprAt.parts_mono body h.2.1.2⟩,
      ClausesAt.all_mono rest h.2.2⟩
end

theorem Code.all_mono {T : Signatures} {D : Code T} (h : D.All P) : D.All Q :=
  ⟨fun g => ⟨hPQ _ (h.1 g).1, ExprAt.parts_mono hPQ _ (h.1 g).2⟩, fun s =>
      ⟨hPQ _ (h.2 s).1, hPQ _ (h.2 s).2.1, ExprAt.parts_mono hPQ _ (h.2 s).2.2⟩⟩

end

section
variable {Gl Gl' : Ty → Type} {S S' : List Ty → Ty → Type} {R R' : Type}

section
variable {pg : (t : Ty) → Gl t → Prop} {ps : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}

mutual
theorem ExprAt.uses_iff {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) →
    (e.Uses pg ps ↔ (∀ g ∈ e.globals, pg g.1 g.2) ∧ ∀ s ∈ e.sites, ps s.1 s.2.1 s.2.2)
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => by simp [ExprAt.Uses, ExprAt.globals, ExprAt.sites]
  | .global _ => by simp [ExprAt.Uses, ExprAt.globals, ExprAt.sites]
  | .ctor _ es _ | .tuple es _ => ExprsAt.uses_iff es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.uses_iff e
  | .update _ e p _ => uses_append (ExprAt.uses_iff e) (PatchAt.uses_iff p)
  | .call g args => uses_append (ExprAt.uses_iff g) (ExprsAt.uses_iff args)
  | .let_ e b | .bin _ e b _ => uses_append (ExprAt.uses_iff e) (ExprAt.uses_iff b)
  | .case e cs _ _ => uses_append (ExprAt.uses_iff e) (ClausesAt.uses_iff cs)
  | .list items _ => ItemsAt.uses_iff items
  | .close s env _ | .closeRequest s env _ _ => by
    simp only [ExprAt.Uses, ExprAt.globals, ExprAt.sites, ExprsAt.uses_iff env, List.mem_cons, forall_eq_or_imp]
    exact and_left_comm
theorem ExprsAt.uses_iff {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) →
    (es.Uses pg ps ↔ (∀ g ∈ es.globals, pg g.1 g.2) ∧ ∀ s ∈ es.sites, ps s.1 s.2.1 s.2.2)
  | .nil => by simp [ExprsAt.Uses, ExprsAt.globals, ExprsAt.sites]
  | .cons e es => uses_append (ExprAt.uses_iff e) (ExprsAt.uses_iff es)
theorem ItemsAt.uses_iff {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) →
    (es.Uses pg ps ↔ (∀ g ∈ es.globals, pg g.1 g.2) ∧ ∀ s ∈ es.sites, ps s.1 s.2.1 s.2.2)
  | .nil => by simp [ItemsAt.Uses, ItemsAt.globals, ItemsAt.sites]
  | .cons e es => uses_append (ExprAt.uses_iff e) (ItemsAt.uses_iff es)
theorem PatchAt.uses_iff {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) →
    (p.Uses pg ps ↔ (∀ g ∈ p.globals, pg g.1 g.2) ∧ ∀ s ∈ p.sites, ps s.1 s.2.1 s.2.2)
  | .nil => by simp [PatchAt.Uses, PatchAt.globals, PatchAt.sites]
  | .keep rest => PatchAt.uses_iff rest
  | .set e rest => uses_append (ExprAt.uses_iff e) (PatchAt.uses_iff rest)
theorem ClausesAt.uses_iff {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (cs.Uses pg ps ↔ (∀ g ∈ cs.globals, pg g.1 g.2) ∧ ∀ s ∈ cs.sites, ps s.1 s.2.1 s.2.2)
  | .nil => by simp [ClausesAt.Uses, ClausesAt.globals, ClausesAt.sites]
  | .cons _ body rest => uses_append (ExprAt.uses_iff body) (ClausesAt.uses_iff rest)
  | .guarded _ g body rest => by
    have h := uses_append (uses_append (ExprAt.uses_iff g) (ExprAt.uses_iff body)) (ClausesAt.uses_iff rest)
    exact and_assoc.symm.trans h
end

end

section
variable {pg : (t : Ty) → Gl t → Prop} {ps : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}
  {qg : (t : Ty) → Gl t → Prop} {qs : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}

theorem ExprAt.uses_mono (hg : ∀ t g, pg t g → qg t g) (hs : ∀ Γ t s, ps Γ t s → qs Γ t s) {Γ : List Ty} {t : Ty}
    (e : ExprAt T Gl S R Γ t) (h : e.Uses pg ps) : e.Uses qg qs :=
  have ⟨h1, h2⟩ := e.uses_iff.1 h
  e.uses_iff.2 ⟨fun g hm => hg _ _ (h1 g hm), fun s hm => hs _ _ _ (h2 s hm)⟩

variable {fg : {t : Ty} → (g : Gl t) → pg t g → Gl' t} {fs : {Γ : List Ty} → {t : Ty} → (s : S Γ t) → ps Γ t s → S' Γ t}
  {fr : R → R'} {pg' : (t : Ty) → Gl' t → Prop} {ps' : (Γ : List Ty) → (t : Ty) → S' Γ t → Prop}

mutual
theorem ExprAt.uses_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (u : e.Uses pg ps) → e.Uses qg qs →
    (e.map pg ps fg fs fr u).Uses pg' ps'
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ | .var _, _, _ | .prim .., _, _ => trivial
  | .global g, u, h => hg _ g u h
  | .ctor _ es _, u, h | .tuple es _, u, h => ExprsAt.uses_map hg hs es u h
  | .field _ _ _ e _, u, h | .index e _ _, u, h | .lam e, u, h | .not e, u, h | .neg e, u, h => ExprAt.uses_map hg hs e u h
  | .update _ e p _, u, h => ⟨ExprAt.uses_map hg hs e u.1 h.1, PatchAt.uses_map hg hs p u.2 h.2⟩
  | .call g args, u, h => ⟨ExprAt.uses_map hg hs g u.1 h.1, ExprsAt.uses_map hg hs args u.2 h.2⟩
  | .let_ e b, u, h | .bin _ e b _, u, h => ⟨ExprAt.uses_map hg hs e u.1 h.1, ExprAt.uses_map hg hs b u.2 h.2⟩
  | .case e cs _ _, u, h => ⟨ExprAt.uses_map hg hs e u.1 h.1, ClausesAt.uses_map hg hs cs u.2 h.2⟩
  | .list items _, u, h => ItemsAt.uses_map hg hs items u h
  | .close s env _, u, h | .closeRequest s env _ _, u, h => ⟨hs _ _ s u.1 h.1, ExprsAt.uses_map hg hs env u.2 h.2⟩
theorem ExprsAt.uses_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (u : es.Uses pg ps) → es.Uses qg qs →
    (es.map pg ps fg fs fr u).Uses pg' ps'
  | .nil, _, _ => trivial
  | .cons e es, u, h => ⟨ExprAt.uses_map hg hs e u.1 h.1, ExprsAt.uses_map hg hs es u.2 h.2⟩
theorem ItemsAt.uses_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (u : es.Uses pg ps) → es.Uses qg qs →
    (es.map pg ps fg fs fr u).Uses pg' ps'
  | .nil, _, _ => trivial
  | .cons e es, u, h => ⟨ExprAt.uses_map hg hs e u.1 h.1, ItemsAt.uses_map hg hs es u.2 h.2⟩
theorem PatchAt.uses_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (u : p.Uses pg ps) → p.Uses qg qs →
    (p.map pg ps fg fs fr u).Uses pg' ps'
  | .nil, _, _ => trivial
  | .keep rest, u, h => PatchAt.uses_map hg hs rest u h
  | .set e rest, u, h => ⟨ExprAt.uses_map hg hs e u.1 h.1, PatchAt.uses_map hg hs rest u.2 h.2⟩
theorem ClausesAt.uses_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (u : cs.Uses pg ps) → cs.Uses qg qs → (cs.map pg ps fg fs fr u).Uses pg' ps'
  | .nil, _, _ => trivial
  | .cons _ body rest, u, h => ⟨ExprAt.uses_map hg hs body u.1 h.1, ClausesAt.uses_map hg hs rest u.2 h.2⟩
  | .guarded _ g body rest, u, h =>
    ⟨ExprAt.uses_map hg hs g u.1 h.1, ExprAt.uses_map hg hs body u.2.1 h.2.1, ClausesAt.uses_map hg hs rest u.2.2 h.2.2⟩
end

end

end

end Tazuna.Ir
