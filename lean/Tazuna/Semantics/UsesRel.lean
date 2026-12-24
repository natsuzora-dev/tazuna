import Tazuna.Ir.ExprRel
import Tazuna.Semantics.Uses
import Tazuna.Semantics.Lists

/-! Programs that define alike what both name (`Program.Rel`) collect alike over what they define: a `Visit` that reads
nothing but what `Expr.Rel` keeps gives related lists, over one body and over all that a definition reaches. -/

namespace Tazuna.Ir

theorem forall2_eq {α : Type} : {xs ys : List α} → Forall2 Eq xs ys → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => h ▸ forall2_eq hs ▸ rfl

/-- One name at one type. -/
inductive GlobalRel {T T' : Signatures} {k k' : Nat} : (t : Ty) × T.GlobalBelow k t → (t : Ty) × T'.GlobalBelow k' t → Prop
  | mk {t : Ty} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t} : g.name = g'.name → GlobalRel ⟨t, g⟩ ⟨t, g'⟩

inductive SiteRel {T T' : Signatures} {k k' : Nat} : SomeSite (T.SiteBelow k) → SomeSite (T'.SiteBelow k') → Prop
  | mk {Γ : List Ty} {t : Ty} {s : T.SiteBelow k Γ t} {s' : T'.SiteBelow k' Γ t} : s.name = s'.name → SiteRel ⟨Γ, t, s⟩ ⟨Γ, t, s'⟩

section
variable {T T' : Signatures} {k k' : Nat}

theorem ExprAt.globals_ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) :
    (ExprAt.ctorOf h v es r : Expr T k Γ (.adt i args)).globals = es.globals := by
  subst h; simp only [ExprAt.ctorOf, ExprAt.globals]

theorem ExprAt.sites_ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) :
    (ExprAt.ctorOf h v es r : Expr T k Γ (.adt i args)).sites = es.sites := by
  subst h; simp only [ExprAt.ctorOf, ExprAt.sites]

mutual
theorem Expr.Rel.globals {Γ : List Ty} {t : Ty} : {e : Expr T k Γ t} → {e' : Expr T' k' Γ t} → Expr.Rel e e' →
    Forall2 GlobalRel e.globals e'.globals
  | _, _, .int _ | _, _, .str _ | _, _, .bool _ | _, _, .var _ | _, _, .prim .. => trivial
  | _, _, .global h => ⟨.mk h, trivial⟩
  | _, _, .ctor _ _ _ h => by rw [ExprAt.globals_ctorOf, ExprAt.globals_ctorOf]; exact h.globals
  | _, _, .tuple h | _, _, .close _ _ _ h | _, _, .closeRequest _ _ _ _ _ h => h.globals
  | _, _, .field _ _ _ _ h | _, _, .index _ h | _, _, .lam h | _, _, .not h | _, _, .neg h => h.globals
  | _, _, .update _ _ h h' => forall2_append h.globals h'.globals
  | _, _, .call h h' => forall2_append h.globals h'.globals
  | _, _, .let_ h h' | _, _, .bin _ h h' => forall2_append h.globals h'.globals
  | _, _, .case h h' => forall2_append h.globals h'.globals
  | _, _, .list h => h.globals
theorem Exprs.Rel.globals {Γ ts : List Ty} : {es : Exprs T k Γ ts} → {es' : Exprs T' k' Γ ts} → Exprs.Rel es es' →
    Forall2 GlobalRel es.globals es'.globals
  | _, _, .nil => trivial
  | _, _, .cons h h' => forall2_append h.globals h'.globals
theorem Items.Rel.globals {Γ : List Ty} {t : Ty} : {es : Items T k Γ t} → {es' : Items T' k' Γ t} → Items.Rel es es' →
    Forall2 GlobalRel es.globals es'.globals
  | _, _, .nil => trivial
  | _, _, .cons h h' => forall2_append h.globals h'.globals
theorem Patch.Rel.globals {Γ ts : List Ty} : {p : Patch T k Γ ts} → {p' : Patch T' k' Γ ts} → Patch.Rel p p' →
    Forall2 GlobalRel p.globals p'.globals
  | _, _, .nil => trivial
  | _, _, .keep h => h.globals
  | _, _, .set h h' => forall2_append h.globals h'.globals
theorem Clauses.Rel.globals {Γ : List Ty} {t r : Ty} {sh sh' : List Shape} {ne ne' : Bool} : {cs : Clauses T k Γ t r sh ne} →
    {cs' : Clauses T' k' Γ t r sh' ne'} → Clauses.Rel cs cs' → Forall2 GlobalRel cs.globals cs'.globals
  | _, _, .nil => trivial
  | _, _, .cons _ h h' => forall2_append h.globals h'.globals
  | _, _, .guarded _ hg h h' => forall2_append (forall2_append hg.globals h.globals) h'.globals
end

mutual
theorem Expr.Rel.sites {Γ : List Ty} {t : Ty} : {e : Expr T k Γ t} → {e' : Expr T' k' Γ t} → Expr.Rel e e' →
    Forall2 SiteRel e.sites e'.sites
  | _, _, .int _ | _, _, .str _ | _, _, .bool _ | _, _, .var _ | _, _, .prim .. | _, _, .global _ => trivial
  | _, _, .ctor _ _ _ h => by rw [ExprAt.sites_ctorOf, ExprAt.sites_ctorOf]; exact h.sites
  | _, _, .tuple h => h.sites
  | _, _, .close _ _ hs h | _, _, .closeRequest _ _ _ _ hs h => ⟨.mk hs, h.sites⟩
  | _, _, .field _ _ _ _ h | _, _, .index _ h | _, _, .lam h | _, _, .not h | _, _, .neg h => h.sites
  | _, _, .update _ _ h h' => forall2_append h.sites h'.sites
  | _, _, .call h h' => forall2_append h.sites h'.sites
  | _, _, .let_ h h' | _, _, .bin _ h h' => forall2_append h.sites h'.sites
  | _, _, .case h h' => forall2_append h.sites h'.sites
  | _, _, .list h => h.sites
theorem Exprs.Rel.sites {Γ ts : List Ty} : {es : Exprs T k Γ ts} → {es' : Exprs T' k' Γ ts} → Exprs.Rel es es' →
    Forall2 SiteRel es.sites es'.sites
  | _, _, .nil => trivial
  | _, _, .cons h h' => forall2_append h.sites h'.sites
theorem Items.Rel.sites {Γ : List Ty} {t : Ty} : {es : Items T k Γ t} → {es' : Items T' k' Γ t} → Items.Rel es es' →
    Forall2 SiteRel es.sites es'.sites
  | _, _, .nil => trivial
  | _, _, .cons h h' => forall2_append h.sites h'.sites
theorem Patch.Rel.sites {Γ ts : List Ty} : {p : Patch T k Γ ts} → {p' : Patch T' k' Γ ts} → Patch.Rel p p' →
    Forall2 SiteRel p.sites p'.sites
  | _, _, .nil => trivial
  | _, _, .keep h => h.sites
  | _, _, .set h h' => forall2_append h.sites h'.sites
theorem Clauses.Rel.sites {Γ : List Ty} {t r : Ty} {sh sh' : List Shape} {ne ne' : Bool} : {cs : Clauses T k Γ t r sh ne} →
    {cs' : Clauses T' k' Γ t r sh' ne'} → Clauses.Rel cs cs' → Forall2 SiteRel cs.sites cs'.sites
  | _, _, .nil => trivial
  | _, _, .cons _ h h' => forall2_append h.sites h'.sites
  | _, _, .guarded _ hg h h' => forall2_append (forall2_append hg.sites h.sites) h'.sites
end

/-- Visits that take related lists from related expressions, and enter the same calls. -/
structure Visit.Rel {α β : Type} (r : α → β → Prop) (v : Visit T k α) (v' : Visit T' k' β) : Prop where
  own : ∀ {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t}, Expr.Rel e e' → Forall2 r (v.own e) (v'.own e')
  head : ∀ {Γ ps : List Ty} {u : Ty} {f : Expr T k Γ (.fn ps u)} {f' : Expr T' k' Γ (.fn ps u)} {args : Exprs T k Γ ps}
    {args' : Exprs T' k' Γ ps}, Expr.Rel f f' → Exprs.Rel args args' → v.head f args = v'.head f' args'

variable {α β : Type} {r : α → β → Prop} {v : Visit T k α} {v' : Visit T' k' β} (hv : Visit.Rel r v v')

theorem ExprAt.parts_ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs)
    (j : Fin vs.length) (es : Exprs T k Γ (vs.get j).tys) (pl : NodeRef) :
    (ExprAt.ctorOf h j es pl : Expr T k Γ (.adt i args)).parts v = es.collect v := by
  subst h; simp only [ExprAt.ctorOf, ExprAt.parts]

include hv

mutual
theorem Expr.Rel.parts {Γ : List Ty} {t : Ty} : {e : Expr T k Γ t} → {e' : Expr T' k' Γ t} → Expr.Rel e e' →
    Forall2 r (e.parts v) (e'.parts v')
  | _, _, .int _ | _, _, .str _ | _, _, .bool _ | _, _, .var _ | _, _, .prim .. | _, _, .global _ => trivial
  | _, _, .ctor _ _ _ h => by rw [ExprAt.parts_ctorOf, ExprAt.parts_ctorOf]; exact h.collect
  | _, _, .tuple h | _, _, .close _ _ _ h | _, _, .closeRequest _ _ _ _ _ h => h.collect
  | _, _, .field _ _ _ _ h | _, _, .index _ h | _, _, .lam h | _, _, .not h | _, _, .neg h => forall2_append (hv.own h) h.parts
  | _, _, .update _ _ h h' => forall2_append (forall2_append (hv.own h) h.parts) h'.collect
  | _, _, .call (f := f) (f' := f') (args := args) (args' := args') h h' => by
    simp only [ExprAt.parts]
    refine forall2_append ?_ h'.collect
    rw [hv.head h h']
    split
    · exact forall2_append (hv.own h) h.parts
    · trivial
  | _, _, .let_ h h' | _, _, .bin _ h h' => forall2_append (forall2_append (hv.own h) h.parts) (forall2_append (hv.own h') h'.parts)
  | _, _, .case h h' => forall2_append (forall2_append (hv.own h) h.parts) h'.collect
  | _, _, .list h => h.collect
theorem Exprs.Rel.collect {Γ ts : List Ty} : {es : Exprs T k Γ ts} → {es' : Exprs T' k' Γ ts} → Exprs.Rel es es' →
    Forall2 r (es.collect v) (es'.collect v')
  | _, _, .nil => trivial
  | _, _, .cons h h' => forall2_append (forall2_append (hv.own h) h.parts) h'.collect
theorem Items.Rel.collect {Γ : List Ty} {t : Ty} : {es : Items T k Γ t} → {es' : Items T' k' Γ t} → Items.Rel es es' →
    Forall2 r (es.collect v) (es'.collect v')
  | _, _, .nil => trivial
  | _, _, .cons h h' => forall2_append (forall2_append (hv.own h) h.parts) h'.collect
theorem Patch.Rel.collect {Γ ts : List Ty} : {p : Patch T k Γ ts} → {p' : Patch T' k' Γ ts} → Patch.Rel p p' →
    Forall2 r (p.collect v) (p'.collect v')
  | _, _, .nil => trivial
  | _, _, .keep h => h.collect
  | _, _, .set h h' => forall2_append (forall2_append (hv.own h) h.parts) h'.collect
theorem Clauses.Rel.collect {Γ : List Ty} {t u : Ty} {sh sh' : List Shape} {ne ne' : Bool} : {cs : Clauses T k Γ t u sh ne} →
    {cs' : Clauses T' k' Γ t u sh' ne'} → Clauses.Rel cs cs' → Forall2 r (cs.collect v) (cs'.collect v')
  | _, _, .nil => trivial
  | _, _, .cons _ h h' => forall2_append (forall2_append (hv.own h) h.parts) h'.collect
  | _, _, .guarded _ hg h h' => forall2_append (forall2_append (forall2_append (hv.own hg) hg.parts)
      (forall2_append (hv.own h) h.parts)) h'.collect
end

theorem Expr.Rel.collect {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    Forall2 r (e.collect v) (e'.collect v') :=
  forall2_append (hv.own h) (h.parts hv)

end

section Reached
variable {T T' : Program}

theorem Program.Rel.body (hT : Program.Rel T T') {n n' : Nat} {s : Signature} (h : T.At n s) (h' : T'.At n' s) :
    Expr.Rel (T.code.definition h.place s h.getElem?_place).body (T'.code.definition h'.place s h'.getElem?_place).body := by
  cases s with
  | global m t => exact hT.global ⟨m, h.lt_size⟩ ⟨m, h'.lt_size⟩ rfl
  | site m Γ t => exact hT.site ⟨m, h.lt_size⟩ ⟨m, h'.lt_size⟩ rfl

variable {α β : Type} {r : α → β → Prop} {f : Collect T α} {f' : Collect T' β}

/-- What a definition both programs have reaches is alike in both. -/
theorem Program.Rel.reached (hT : Program.Rel T T')
    (hf : ∀ {k k' : Nat} {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t}, Expr.Rel e e' → Forall2 r (f e) (f' e'))
    {n n' : Nat} {s : Signature} (h : T.At n s) (h' : T'.At n' s) :
    Forall2 r (h.row (T.code.reached f)) (h'.row (T'.code.reached f')) := by
  have hb := hT.body h h'
  rw [Code.reached_row, Code.reached_row]
  refine forall2_append (forall2_append (hf hb) ?_) ?_
  · refine forall2_flatMap_mem ?_ hb.globals
    rintro ⟨t, g⟩ - ⟨t', g'⟩ hr
    have := g.found.place_lt
    obtain ⟨m, hm⟩ := g
    cases hr with
    | mk e => cases e; exact Program.Rel.reached hT hf hm _
  · refine forall2_flatMap_mem ?_ hb.sites
    rintro ⟨Γ, t, g⟩ - ⟨Γ', t', g'⟩ hr
    have := g.found.place_lt
    obtain ⟨m, hm⟩ := g
    cases hr with
    | mk e => cases e; exact Program.Rel.reached hT hf hm _
termination_by h.place

theorem Expr.Rel.sitesC {k k' : Nat} {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    Forall2 SiteRel (Tazuna.Ir.sitesC e) (Tazuna.Ir.sitesC e') :=
  forall2_map2 (fun _ _ h => by cases h with | mk e => exact .mk e) h.sites

/-- The primitive an expression names, at its literals. -/
def ExprAt.prim? {T : Signatures} {k : Nat} {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option ((p : Prim) × List Ty × p.Lit)
  | .prim p ts _ pl => some ⟨p, ts, pl.lit⟩
  | _ => none

theorem ExprAt.prim?_ctorOf {T : Signatures} {k : Nat} {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)}
    (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) :
    (ExprAt.ctorOf h v es r : Expr T k Γ (.adt i args)).prim? = none := by
  subst h; rfl

theorem Expr.Rel.prim? {k k' : Nat} {Γ : List Ty} {t : Ty} {f : Expr T k Γ t} {f' : Expr T' k' Γ t} (h : Expr.Rel f f') :
    f.prim? = f'.prim? := by
  cases h with
  | ctor => rw [ExprAt.prim?_ctorOf, ExprAt.prim?_ctorOf]
  | prim _ _ _ _ e => simp only [ExprAt.prim?, e]
  | _ => rfl

theorem handleAt_eq {T : Signatures} {k : Nat} {Γ ps : List Ty} {u : Ty} (f : Expr T k Γ (.fn ps u)) :
    handleAt f = f.prim?.bind fun p => handleOf p.1 p.2.1 p.2.2 := by
  unfold handleAt ExprAt.prim?
  split
  · rfl
  · split
    · rename_i hn _ _ p _ _ _ e1 e2
      have e := Ty.fn.inj (e1.trans (show _ = Ty.fn (Ty.insts _ _) (Ty.inst _ p.sig.ret) by rw [Prim.ty, Ty.inst]))
      exact absurd e2 (hn _ _ _ _ e.2 e.1)
    · rfl

theorem handleAt_rel {k k' : Nat} {Γ ps : List Ty} {u : Ty} {f : Expr T k Γ (.fn ps u)} {f' : Expr T' k' Γ (.fn ps u)}
    (h : Expr.Rel f f') : handleAt f = handleAt f' := by
  rw [handleAt_eq, handleAt_eq, h.prim?]

theorem handlesV_own_ctorOf {T : Signatures} {k : Nat} {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)}
    (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) :
    (handlesV (T := T) (k := k)).own (ExprAt.ctorOf h v es r) = [] := by
  subst h; rfl

theorem Expr.Rel.handlesC {k k' : Nat} {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    Forall2 Eq (Tazuna.Ir.handlesC e) (Tazuna.Ir.handlesC e') := by
  refine h.collect ⟨fun h => ?_, fun h _ => by simp only [handleAt_rel h]⟩
  cases h with
  | ctor => rw [handlesV_own_ctorOf, handlesV_own_ctorOf]; trivial
  | prim _ _ _ _ e => simp only [e]; exact forall2_refl_of fun _ _ => rfl
  | call h => simp only [handleAt_rel h]; exact forall2_refl_of fun _ _ => rfl
  | _ => trivial

/-- What a program sends, but for its sites' place in it. -/
structure SendSite.Rel (w : SendSite T) (w' : SendSite T') : Prop where
  handles : w.handles = w'.handles
  site : Option.Rel SiteRel w.site w'.site

theorem sendPrim_eq {T : Signatures} {k : Nat} {Γ ps : List Ty} {u : Ty} (f : Expr T k Γ (.fn ps u)) :
    sendPrim f = f.prim?.any (·.1.sends) := by
  unfold sendPrim ExprAt.prim?
  split
  · rfl
  · split
    · rename_i hn _ _ p _ _ _ e1 e2
      have e := Ty.fn.inj (e1.trans (show _ = Ty.fn (Ty.insts _ _) (Ty.inst _ p.sig.ret) by rw [Prim.ty, Ty.inst]))
      exact absurd e2 (hn _ _ _ _ e.2 e.1)
    · rfl

theorem sendPrim_rel {k k' : Nat} {Γ ps : List Ty} {u : Ty} {f : Expr T k Γ (.fn ps u)} {f' : Expr T' k' Γ (.fn ps u)}
    (h : Expr.Rel f f') : sendPrim f = sendPrim f' := by
  rw [sendPrim_eq, sendPrim_eq, h.prim?]

theorem ExprAt.globalCall?_ctorOf {T : Signatures} {k : Nat} {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)}
    (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) :
    (ExprAt.ctorOf h v es r : Expr T k Γ (.adt i args)).globalCall? = none := by
  subst h; rfl

theorem ExprAt.ctorOf_ne_global {T : Signatures} {k : Nat} {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)}
    (h : TypeDecl.altsAt T i args = vs) {v : Fin vs.length} {es : Exprs T k Γ (vs.get v).tys} {r : NodeRef}
    (g : T.GlobalBelow k (.adt i args)) : ExprAt.ctorOf h v es r ≠ .global g := by
  subst h; nofun

theorem Expr.Rel.global_or {k k' : Nat} {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    (∃ g g', e = .global g ∧ e' = .global g' ∧ g.name = g'.name) ∨ (∀ g, e ≠ .global g) ∧ ∀ g, e' ≠ .global g := by
  cases h with
  | global e => exact .inl ⟨_, _, rfl, rfl, e⟩
  | ctor => exact .inr ⟨ExprAt.ctorOf_ne_global _, ExprAt.ctorOf_ne_global _⟩
  | _ => exact .inr ⟨nofun, nofun⟩

theorem ExprAt.globalCall?_none {T : Signatures} {k : Nat} {Γ ps : List Ty} {u : Ty} {f : Expr T k Γ (.fn ps u)}
    (h : ∀ g, f ≠ .global g) (args : Exprs T k Γ ps) : (ExprAt.call f args).globalCall? = none := by
  unfold ExprAt.globalCall?
  split
  · rename_i e; cases e; exact absurd rfl (h _)
  · rfl

theorem Expr.Rel.globalCall? {k k' : Nat} {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    Option.Rel GlobalRel e.globalCall? e'.globalCall? := by
  cases h with
  | ctor => rw [ExprAt.globalCall?_ctorOf, ExprAt.globalCall?_ctorOf]; exact .none
  | call h h' =>
    rcases h.global_or with ⟨g, g', rfl, rfl, e⟩ | ⟨hn, hn'⟩
    · cases h' with
      | nil => exact .some (.mk e)
      | cons => exact .none
    · rw [ExprAt.globalCall?_none hn, ExprAt.globalCall?_none hn']; exact .none
  | _ => exact .none

theorem ExprAt.closeSite?_ctorOf {T : Signatures} {k : Nat} {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)}
    (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length) (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) :
    (ExprAt.ctorOf h v es r : Expr T k Γ (.adt i args)).closeSite? = none := by
  subst h; rfl

theorem Expr.Rel.closeSite? {k k' : Nat} {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    Option.Rel SiteRel e.closeSite? e'.closeSite? := by
  cases h with
  | ctor => rw [ExprAt.closeSite?_ctorOf, ExprAt.closeSite?_ctorOf]; exact .none
  | close _ _ e => exact .some (.mk e)
  | _ => exact .none

theorem Exprs.Rel.globalCallAt? {k k' : Nat} {Γ : List Ty} : {ts : List Ty} → {es : Exprs T k Γ ts} → {es' : Exprs T' k' Γ ts} →
    Exprs.Rel es es' → (j : Nat) → Option.Rel GlobalRel (es.globalCallAt? j) (es'.globalCallAt? j)
  | _, _, _, .nil, _ => .none
  | _, _, _, .cons h _, 0 => h.globalCall?
  | _, _, _, .cons _ h, j + 1 => h.globalCallAt? j

theorem Exprs.Rel.closeSiteAt? {k k' : Nat} {Γ : List Ty} : {ts : List Ty} → {es : Exprs T k Γ ts} → {es' : Exprs T' k' Γ ts} →
    Exprs.Rel es es' → (j : Nat) → Option.Rel SiteRel (es.closeSiteAt? j) (es'.closeSiteAt? j)
  | _, _, _, .nil, _ => .none
  | _, _, _, .cons h _, 0 => h.closeSite?
  | _, _, _, .cons _ h, j + 1 => h.closeSiteAt? j

theorem sendsV_own_ctorOf {T : Signatures} {D : Code T} {H : D.ReachedOf handlesC} {k : Nat} {Γ : List Ty} {i : TypeName}
    {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length)
    (es : Exprs T k Γ (vs.get v).tys) (r : NodeRef) : (sendsV H (k := k)).own (ExprAt.ctorOf h v es r) = [] := by
  subst h; rfl

theorem Program.Rel.sendAt (hT : Program.Rel T T') {H : T.code.ReachedOf handlesC} {H' : T'.code.ReachedOf handlesC} {k k' : Nat}
    {Γ ps : List Ty} {u : Ty} {f : Expr T k Γ (.fn ps u)} {f' : Expr T' k' Γ (.fn ps u)} {args : Exprs T k Γ ps}
    {args' : Exprs T' k' Γ ps} (hf : Expr.Rel f f') (ha : Exprs.Rel args args') :
    Option.Rel SendSite.Rel (Tazuna.Ir.sendAt H f args) (Tazuna.Ir.sendAt H' f' args') := by
  obtain ⟨_, rfl⟩ := H
  obtain ⟨_, rfl⟩ := H'
  simp only [Tazuna.Ir.sendAt, sendPrim_rel hf]
  split
  · refine .some ⟨?_, ha.closeSiteAt? 2⟩
    have hg := ha.globalCallAt? 0
    revert hg
    generalize args.globalCallAt? 0 = a
    generalize args'.globalCallAt? 0 = b
    intro hg
    cases hg with
    | none => rfl
    | @some x y h =>
      obtain ⟨t, n, hn⟩ := x
      obtain ⟨t', n', hn'⟩ := y
      cases h with
      | mk e => cases e; exact congrArg some (forall2_eq (hT.reached (r := Eq) (fun h => h.handlesC) hn hn'))
  · exact .none

theorem Program.Rel.sendsC (hT : Program.Rel T T') {H : T.code.ReachedOf handlesC} {H' : T'.code.ReachedOf handlesC} {k k' : Nat}
    {Γ : List Ty} {t : Ty} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} (h : Expr.Rel e e') :
    Forall2 SendSite.Rel (Tazuna.Ir.sendsC H e) (Tazuna.Ir.sendsC H' e') := by
  refine h.collect ⟨fun h => ?_, fun h _ => by simp only [sendPrim_rel h]⟩
  cases h with
  | ctor => rw [sendsV_own_ctorOf, sendsV_own_ctorOf]; trivial
  | prim p => dsimp only; split <;> first | exact ⟨⟨rfl, .none⟩, trivial⟩ | trivial
  | call h h' =>
    have := hT.sendAt (H := H) (H' := H') h h'
    dsimp only
    revert this
    generalize Tazuna.Ir.sendAt H _ _ = a
    generalize Tazuna.Ir.sendAt H' _ _ = b
    intro h
    cases h with
    | none => trivial
    | some h => exact ⟨h, trivial⟩
  | _ => trivial

end Reached

end Tazuna.Ir
