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
theorem ExprAt.parts_map {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (u : e.Refs pg ps) → e.Parts P →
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
theorem ExprsAt.all_map {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (u : es.Refs pg ps) → es.All P →
    (es.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .cons e es, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, ExprsAt.all_map es u.2 h.2⟩
theorem ItemsAt.all_map {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (u : es.Refs pg ps) → es.All P →
    (es.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .cons e es, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, ItemsAt.all_map es u.2 h.2⟩
theorem PatchAt.all_map {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (u : p.Refs pg ps) → p.All P →
    (p.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .keep rest, u, h => PatchAt.all_map rest u h
  | .set e rest, u, h => ⟨⟨h.1.1, ExprAt.parts_map e u.1 h.1.2⟩, PatchAt.all_map rest u.2 h.2⟩
theorem ClausesAt.all_map {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (u : cs.Refs pg ps) → cs.All P → (cs.map pg ps fg fs fr u).All P
  | .nil, _, h => h
  | .cons _ body rest, u, h => ⟨⟨h.1.1, ExprAt.parts_map body u.1 h.1.2⟩, ClausesAt.all_map rest u.2 h.2⟩
  | .guarded _ g body rest, u, h =>
    ⟨⟨h.1.1, ExprAt.parts_map g u.1 h.1.2⟩, ⟨h.2.1.1, ExprAt.parts_map body u.2.1 h.2.1.2⟩, ClausesAt.all_map rest u.2.2 h.2.2⟩
end

theorem ExprAt.all_map {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) (u : e.Refs pg ps) (h : e.All P) :
    (e.map pg ps fg fs fr u).All P := ⟨h.1, ExprAt.parts_map e u h.2⟩

section
variable {W : NodeRef → Prop} {fr : R → NodeRef}

mutual
theorem ExprAt.placed_map {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (u : e.Refs pg ps) →
    e.Placed (fun r => W (fr r)) → (e.map pg ps fg fs fr u).Placed W
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ | .var _, _, _ | .global _, _, _ => trivial
  | .prim .., _, h => h
  | .ctor _ es _, u, h | .tuple es _, u, h => ⟨h.1, ExprsAt.placed_map es u h.2⟩
  | .field _ _ _ e _, u, h | .index e _ _, u, h => ⟨h.1, ExprAt.placed_map e u h.2⟩
  | .lam e, u, h | .not e, u, h | .neg e, u, h => ExprAt.placed_map e u h
  | .update _ e p _, u, h => ⟨h.1, ExprAt.placed_map e u.1 h.2.1, PatchAt.placed_map p u.2 h.2.2⟩
  | .call g args, u, h => ⟨ExprAt.placed_map g u.1 h.1, ExprsAt.placed_map args u.2 h.2⟩
  | .let_ e b, u, h => ⟨ExprAt.placed_map e u.1 h.1, ExprAt.placed_map b u.2 h.2⟩
  | .bin _ e b _, u, h => ⟨h.1, ExprAt.placed_map e u.1 h.2.1, ExprAt.placed_map b u.2 h.2.2⟩
  | .case e cs _ _, u, h => ⟨h.1, ExprAt.placed_map e u.1 h.2.1, ClausesAt.placed_map cs u.2 h.2.2⟩
  | .list items _, u, h => ⟨h.1, ItemsAt.placed_map items u h.2⟩
  | .close _ env _, u, h | .closeRequest _ env _ _, u, h => ExprsAt.placed_map env u.2 h
theorem ExprsAt.placed_map {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (u : es.Refs pg ps) →
    es.Placed (fun r => W (fr r)) → (es.map pg ps fg fs fr u).Placed W
  | .nil, _, _ => trivial
  | .cons e es, u, h => ⟨ExprAt.placed_map e u.1 h.1, ExprsAt.placed_map es u.2 h.2⟩
theorem ItemsAt.placed_map {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (u : es.Refs pg ps) →
    es.Placed (fun r => W (fr r)) → (es.map pg ps fg fs fr u).Placed W
  | .nil, _, _ => trivial
  | .cons e es, u, h => ⟨ExprAt.placed_map e u.1 h.1, ItemsAt.placed_map es u.2 h.2⟩
theorem PatchAt.placed_map {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (u : p.Refs pg ps) →
    p.Placed (fun r => W (fr r)) → (p.map pg ps fg fs fr u).Placed W
  | .nil, _, _ => trivial
  | .keep rest, u, h => PatchAt.placed_map rest u h
  | .set e rest, u, h => ⟨ExprAt.placed_map e u.1 h.1, PatchAt.placed_map rest u.2 h.2⟩
theorem ClausesAt.placed_map {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T Gl S R Γ t r sh ne) → (u : cs.Refs pg ps) → cs.Placed (fun r => W (fr r)) → (cs.map pg ps fg fs fr u).Placed W
  | .nil, _, _ => trivial
  | .cons _ body rest, u, h => ⟨ExprAt.placed_map body u.1 h.1, ClausesAt.placed_map rest u.2 h.2⟩
  | .guarded _ g body rest, u, h =>
    ⟨ExprAt.placed_map g u.1 h.1, ExprAt.placed_map body u.2.1 h.2.1, ClausesAt.placed_map rest u.2.2 h.2.2⟩
end

/-- Where every place has the property, every expression's do. -/
theorem ExprAt.placed_of_all {V : R → Prop} (h : ∀ r, V r) {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) : e.Placed V := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.Placed V) (motive_2 := fun _ _ es => es.Placed V)
    (motive_3 := fun _ _ es => es.Placed V) (motive_4 := fun _ _ p => p.Placed V) (motive_5 := fun _ _ _ _ _ cs => cs.Placed V)
  all_goals intros
  all_goals simp_all [ExprAt.Placed, ExprsAt.Placed, ItemsAt.Placed, PatchAt.Placed, ClausesAt.Placed]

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
theorem ExprAt.refs_iff {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) →
    (e.Refs pg ps ↔ (∀ g ∈ e.globals, pg g.1 g.2) ∧ ∀ s ∈ e.sites, ps s.Γ s.t s.site)
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => by simp [ExprAt.Refs, ExprAt.globals, ExprAt.sites]
  | .global _ => by simp [ExprAt.Refs, ExprAt.globals, ExprAt.sites]
  | .ctor _ es _ | .tuple es _ => ExprsAt.refs_iff es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.refs_iff e
  | .update _ e p _ => uses_append (ExprAt.refs_iff e) (PatchAt.refs_iff p)
  | .call g args => uses_append (ExprAt.refs_iff g) (ExprsAt.refs_iff args)
  | .let_ e b | .bin _ e b _ => uses_append (ExprAt.refs_iff e) (ExprAt.refs_iff b)
  | .case e cs _ _ => uses_append (ExprAt.refs_iff e) (ClausesAt.refs_iff cs)
  | .list items _ => ItemsAt.refs_iff items
  | .close s env _ | .closeRequest s env _ _ => by
    simp only [ExprAt.Refs, ExprAt.globals, ExprAt.sites, ExprsAt.refs_iff env, List.mem_cons, forall_eq_or_imp]
    exact and_left_comm
theorem ExprsAt.refs_iff {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) →
    (es.Refs pg ps ↔ (∀ g ∈ es.globals, pg g.1 g.2) ∧ ∀ s ∈ es.sites, ps s.Γ s.t s.site)
  | .nil => by simp [ExprsAt.Refs, ExprsAt.globals, ExprsAt.sites]
  | .cons e es => uses_append (ExprAt.refs_iff e) (ExprsAt.refs_iff es)
theorem ItemsAt.refs_iff {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) →
    (es.Refs pg ps ↔ (∀ g ∈ es.globals, pg g.1 g.2) ∧ ∀ s ∈ es.sites, ps s.Γ s.t s.site)
  | .nil => by simp [ItemsAt.Refs, ItemsAt.globals, ItemsAt.sites]
  | .cons e es => uses_append (ExprAt.refs_iff e) (ItemsAt.refs_iff es)
theorem PatchAt.refs_iff {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) →
    (p.Refs pg ps ↔ (∀ g ∈ p.globals, pg g.1 g.2) ∧ ∀ s ∈ p.sites, ps s.Γ s.t s.site)
  | .nil => by simp [PatchAt.Refs, PatchAt.globals, PatchAt.sites]
  | .keep rest => PatchAt.refs_iff rest
  | .set e rest => uses_append (ExprAt.refs_iff e) (PatchAt.refs_iff rest)
theorem ClausesAt.refs_iff {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (cs.Refs pg ps ↔ (∀ g ∈ cs.globals, pg g.1 g.2) ∧ ∀ s ∈ cs.sites, ps s.Γ s.t s.site)
  | .nil => by simp [ClausesAt.Refs, ClausesAt.globals, ClausesAt.sites]
  | .cons _ body rest => uses_append (ExprAt.refs_iff body) (ClausesAt.refs_iff rest)
  | .guarded _ g body rest => by
    have h := uses_append (uses_append (ExprAt.refs_iff g) (ExprAt.refs_iff body)) (ClausesAt.refs_iff rest)
    exact and_assoc.symm.trans h
end

end

section
variable {pg : (t : Ty) → Gl t → Prop} {ps : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}
  {qg : (t : Ty) → Gl t → Prop} {qs : (Γ : List Ty) → (t : Ty) → S Γ t → Prop}

theorem ExprAt.refs_mono (hg : ∀ t g, pg t g → qg t g) (hs : ∀ Γ t s, ps Γ t s → qs Γ t s) {Γ : List Ty} {t : Ty}
    (e : ExprAt T Gl S R Γ t) (h : e.Refs pg ps) : e.Refs qg qs :=
  have ⟨h1, h2⟩ := e.refs_iff.1 h
  e.refs_iff.2 ⟨fun g hm => hg _ _ (h1 g hm), fun s hm => hs _ _ _ (h2 s hm)⟩

variable {fg : {t : Ty} → (g : Gl t) → pg t g → Gl' t} {fs : {Γ : List Ty} → {t : Ty} → (s : S Γ t) → ps Γ t s → S' Γ t}
  {fr : R → R'} {pg' : (t : Ty) → Gl' t → Prop} {ps' : (Γ : List Ty) → (t : Ty) → S' Γ t → Prop}

mutual
theorem ExprAt.refs_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (u : e.Refs pg ps) → e.Refs qg qs →
    (e.map pg ps fg fs fr u).Refs pg' ps'
  | .int _, _, _ | .str _, _, _ | .bool _, _, _ | .var _, _, _ | .prim .., _, _ => trivial
  | .global g, u, h => hg _ g u h
  | .ctor _ es _, u, h | .tuple es _, u, h => ExprsAt.refs_map hg hs es u h
  | .field _ _ _ e _, u, h | .index e _ _, u, h | .lam e, u, h | .not e, u, h | .neg e, u, h => ExprAt.refs_map hg hs e u h
  | .update _ e p _, u, h => ⟨ExprAt.refs_map hg hs e u.1 h.1, PatchAt.refs_map hg hs p u.2 h.2⟩
  | .call g args, u, h => ⟨ExprAt.refs_map hg hs g u.1 h.1, ExprsAt.refs_map hg hs args u.2 h.2⟩
  | .let_ e b, u, h | .bin _ e b _, u, h => ⟨ExprAt.refs_map hg hs e u.1 h.1, ExprAt.refs_map hg hs b u.2 h.2⟩
  | .case e cs _ _, u, h => ⟨ExprAt.refs_map hg hs e u.1 h.1, ClausesAt.refs_map hg hs cs u.2 h.2⟩
  | .list items _, u, h => ItemsAt.refs_map hg hs items u h
  | .close s env _, u, h | .closeRequest s env _ _, u, h => ⟨hs _ _ s u.1 h.1, ExprsAt.refs_map hg hs env u.2 h.2⟩
theorem ExprsAt.refs_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (u : es.Refs pg ps) → es.Refs qg qs →
    (es.map pg ps fg fs fr u).Refs pg' ps'
  | .nil, _, _ => trivial
  | .cons e es, u, h => ⟨ExprAt.refs_map hg hs e u.1 h.1, ExprsAt.refs_map hg hs es u.2 h.2⟩
theorem ItemsAt.refs_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (u : es.Refs pg ps) → es.Refs qg qs →
    (es.map pg ps fg fs fr u).Refs pg' ps'
  | .nil, _, _ => trivial
  | .cons e es, u, h => ⟨ExprAt.refs_map hg hs e u.1 h.1, ItemsAt.refs_map hg hs es u.2 h.2⟩
theorem PatchAt.refs_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (u : p.Refs pg ps) → p.Refs qg qs →
    (p.map pg ps fg fs fr u).Refs pg' ps'
  | .nil, _, _ => trivial
  | .keep rest, u, h => PatchAt.refs_map hg hs rest u h
  | .set e rest, u, h => ⟨ExprAt.refs_map hg hs e u.1 h.1, PatchAt.refs_map hg hs rest u.2 h.2⟩
theorem ClausesAt.refs_map (hg : ∀ t g h, qg t g → pg' t (fg g h)) (hs : ∀ Γ t s h, qs Γ t s → ps' Γ t (fs s h))
    {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (u : cs.Refs pg ps) → cs.Refs qg qs → (cs.map pg ps fg fs fr u).Refs pg' ps'
  | .nil, _, _ => trivial
  | .cons _ body rest, u, h => ⟨ExprAt.refs_map hg hs body u.1 h.1, ClausesAt.refs_map hg hs rest u.2 h.2⟩
  | .guarded _ g body rest, u, h =>
    ⟨ExprAt.refs_map hg hs g u.1 h.1, ExprAt.refs_map hg hs body u.2.1 h.2.1, ClausesAt.refs_map hg hs rest u.2.2 h.2.2⟩
end

end

end

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type}

mutual
/-- The types an expression's parts have, its own first (`ExprAt.all_iff`). -/
def ExprAt.tys {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) : List Ty := t :: ExprAt.partTys e
def ExprAt.partTys {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → List Ty
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim _ args _ _ => args
  | .ctor _ es _ | .tuple es _ => ExprsAt.tys es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => e.ty :: ExprAt.partTys e
  | .update _ e p _ => e.ty :: ExprAt.partTys e ++ PatchAt.tys p
  | .call g args => g.ty :: ExprAt.partTys g ++ ExprsAt.tys args
  | .let_ e b | .bin _ e b _ => e.ty :: ExprAt.partTys e ++ b.ty :: ExprAt.partTys b
  | .case e cs _ _ => e.ty :: ExprAt.partTys e ++ ClausesAt.tys cs
  | .list items _ => ItemsAt.tys items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.tys env
def ExprsAt.tys {Γ ts : List Ty} : ExprsAt T Gl S R Γ ts → List Ty
  | .nil => []
  | .cons e es => e.ty :: ExprAt.partTys e ++ ExprsAt.tys es
def ItemsAt.tys {Γ : List Ty} {t : Ty} : ItemsAt T Gl S R Γ t → List Ty
  | .nil => []
  | .cons e es => e.ty :: ExprAt.partTys e ++ ItemsAt.tys es
def PatchAt.tys {Γ ts : List Ty} : PatchAt T Gl S R Γ ts → List Ty
  | .nil => []
  | .keep rest => PatchAt.tys rest
  | .set e rest => e.ty :: ExprAt.partTys e ++ PatchAt.tys rest
def ClausesAt.tys {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S R Γ t r sh ne → List Ty
  | .nil => []
  | .cons _ body rest => body.ty :: ExprAt.partTys body ++ ClausesAt.tys rest
  | .guarded _ g body rest => g.ty :: ExprAt.partTys g ++ body.ty :: ExprAt.partTys body ++ ClausesAt.tys rest
end

variable {P : Ty → Prop}

mutual
theorem ExprAt.parts_iff {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → (e.Parts P ↔ ∀ u ∈ e.partTys, P u)
  | .int _ | .str _ | .bool _ | .var _ | .global _ => by simp [ExprAt.Parts, ExprAt.partTys]
  | .prim .. => Iff.rfl
  | .ctor _ es _ | .tuple es _ => ExprsAt.all_iff es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => by simp [ExprAt.Parts, ExprAt.partTys, ExprAt.parts_iff e]
  | .update _ e p _ => by simp [ExprAt.Parts, ExprAt.partTys, ExprAt.parts_iff e, PatchAt.all_iff p, or_imp, forall_and, and_assoc]
  | .call g args => by simp [ExprAt.Parts, ExprAt.partTys, ExprAt.parts_iff g, ExprsAt.all_iff args, or_imp, forall_and, and_assoc]
  | .let_ e b | .bin _ e b _ => by simp [ExprAt.Parts, ExprAt.partTys, ExprAt.parts_iff e, ExprAt.parts_iff b, or_imp, forall_and, and_assoc]
  | .case e cs _ _ => by simp [ExprAt.Parts, ExprAt.partTys, ExprAt.parts_iff e, ClausesAt.all_iff cs, or_imp, forall_and, and_assoc]
  | .list items _ => ItemsAt.all_iff items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.all_iff env
theorem ExprsAt.all_iff {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → (es.All P ↔ ∀ u ∈ es.tys, P u)
  | .nil => by simp [ExprsAt.All, ExprsAt.tys]
  | .cons e es => by simp [ExprsAt.All, ExprsAt.tys, ExprAt.parts_iff e, ExprsAt.all_iff es, or_imp, forall_and, and_assoc]
theorem ItemsAt.all_iff {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → (es.All P ↔ ∀ u ∈ es.tys, P u)
  | .nil => by simp [ItemsAt.All, ItemsAt.tys]
  | .cons e es => by simp [ItemsAt.All, ItemsAt.tys, ExprAt.parts_iff e, ItemsAt.all_iff es, or_imp, forall_and, and_assoc]
theorem PatchAt.all_iff {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → (p.All P ↔ ∀ u ∈ p.tys, P u)
  | .nil => by simp [PatchAt.All, PatchAt.tys]
  | .keep rest => PatchAt.all_iff rest
  | .set e rest => by simp [PatchAt.All, PatchAt.tys, ExprAt.parts_iff e, PatchAt.all_iff rest, or_imp, forall_and, and_assoc]
theorem ClausesAt.all_iff {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : ClausesAt T Gl S R Γ t r sh ne) →
    (cs.All P ↔ ∀ u ∈ cs.tys, P u)
  | .nil => by simp [ClausesAt.All, ClausesAt.tys]
  | .cons _ body rest => by simp [ClausesAt.All, ClausesAt.tys, ExprAt.parts_iff body, ClausesAt.all_iff rest, or_imp, forall_and, and_assoc]
  | .guarded _ g body rest => by
    simp [ClausesAt.All, ClausesAt.tys, ExprAt.parts_iff g, ExprAt.parts_iff body, ClausesAt.all_iff rest, or_imp, forall_and, and_assoc]
end

theorem ExprAt.all_iff {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) : e.All P ↔ ∀ u ∈ e.tys, P u := by
  simp [ExprAt.tys, ExprAt.All, ExprAt.parts_iff e]

end

end Tazuna.Ir
