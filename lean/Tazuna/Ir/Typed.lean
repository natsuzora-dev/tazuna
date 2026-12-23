import Tazuna.Ir.Place
import Tazuna.Ir.Surface

/-! A function body as inference leaves it: every type Gleam would infer is Lean's own, and Gleam's surface forms are
gone. Arguments sit in parameter order, a pipe and a `use` are calls, a capture and a constructor used as a value are
lambdas, and a labelled argument or pattern without a value is the variable named by the label. `τ` is the type a node
carries: inference variables while inference runs, the types it settled on after. `γ` is what a node names a global or
built-in by. -/

namespace Tazuna.Ir.Typed

mutual
inductive Pat (α : Type) where
  | mk (pos : α) (node : PatNode α)
inductive PatNode (α : Type) where
  | discard
  | var (name : String)
  | int (text : String)
  | str (text : String)
  | tuple (items : List (Pat α))
  /-- One pattern per field of the variant, in the order the type declares them. -/
  | ctor (type variant : String) (args : List (Pat α))
  | as (pattern : Pat α) (name : String)
end

mutual
inductive Expr (α γ τ : Type) where
  | mk (pos : α) (node : Node α γ τ)
inductive Node (α γ τ : Type) where
  | int (text : String)
  | str (text : String)
  | var (name : String)
  /-- A global or built-in function or constant, at its type variables' types in the order its signature names them. -/
  | global (ref : γ) (targs : List τ)
  /-- One argument per field, in the order the type declares them; `ty` is the type the value has. -/
  | ctor (type variant : String) (ty : τ) (args : List (Expr α γ τ))
  | field (record : Expr α γ τ) (label : String)
  | index (tuple : Expr α γ τ) (k : Nat)
  /-- One entry per field in declared order: the new value, or `none` for a field the update keeps. -/
  | update (type variant : String) (record : Expr α γ τ) (fields : List (Option (Expr α γ τ)))
  | call (fn : Expr α γ τ) (args : List (Expr α γ τ))
  | lam (params : List (String × τ)) (body : Expr α γ τ)
  | block (stmts : List (Stmt α γ τ))
  | case (subjects : List (Expr α γ τ)) (ty : τ) (clauses : List (Clause α γ τ))
  | list (item : τ) (items : List (Expr α γ τ))
  | tuple (items : List (Expr α γ τ))
  | bin (op : Surface.Op2) (left right : Expr α γ τ)
  | un (op : Surface.Op1) (arg : Expr α γ τ)
inductive Stmt (α γ τ : Type) where
  | let_ (pos : α) (pattern : Pat α) (value : Expr α γ τ)
  | expr (value : Expr α γ τ)
inductive Clause (α γ τ : Type) where
  | mk (alternatives : List (List (Pat α))) (guard : Option (Expr α γ τ)) (body : Expr α γ τ)
end

def Expr.pos {α γ τ : Type} : Expr α γ τ → α | .mk a _ => a

section
variable {α γ τ σ : Type} (f : τ → σ)

mutual
def Expr.map : Expr α γ τ → Expr α γ σ
  | .mk pos node => .mk pos (Node.map node)
def Node.map : Node α γ τ → Node α γ σ
  | .int t => .int t
  | .str t => .str t
  | .var n => .var n
  | .global n targs => .global n (targs.map f)
  | .ctor type variant ty args => .ctor type variant (f ty) (Expr.maps args)
  | .field r l => .field (Expr.map r) l
  | .index t k => .index (Expr.map t) k
  | .update type variant r fs => .update type variant (Expr.map r) (Expr.mapOpts fs)
  | .call fn args => .call (Expr.map fn) (Expr.maps args)
  | .lam ps body => .lam (ps.map fun (n, t) => (n, f t)) (Expr.map body)
  | .block stmts => .block (Stmt.maps stmts)
  | .case ss ty cs => .case (Expr.maps ss) (f ty) (Clause.maps cs)
  | .list t items => .list (f t) (Expr.maps items)
  | .tuple items => .tuple (Expr.maps items)
  | .bin op l r => .bin op (Expr.map l) (Expr.map r)
  | .un op a => .un op (Expr.map a)
def Expr.maps : List (Expr α γ τ) → List (Expr α γ σ)
  | [] => []
  | e :: es => Expr.map e :: Expr.maps es
def Expr.mapOpts : List (Option (Expr α γ τ)) → List (Option (Expr α γ σ))
  | [] => []
  | none :: es => none :: Expr.mapOpts es
  | some e :: es => some (Expr.map e) :: Expr.mapOpts es
def Stmt.maps : List (Stmt α γ τ) → List (Stmt α γ σ)
  | [] => []
  | .let_ pos p v :: ss => .let_ pos p (Expr.map v) :: Stmt.maps ss
  | .expr v :: ss => .expr (Expr.map v) :: Stmt.maps ss
def Clause.maps : List (Clause α γ τ) → List (Clause α γ σ)
  | [] => []
  | .mk alts none body :: cs => .mk alts none (Expr.map body) :: Clause.maps cs
  | .mk alts (some g) body :: cs => .mk alts (some (Expr.map g)) (Expr.map body) :: Clause.maps cs
end

end

section
variable {α γ τ : Type} (Q : τ → Prop)

mutual
def Expr.AllTys : Expr α γ τ → Prop
  | .mk _ node => Node.AllTys node
def Node.AllTys : Node α γ τ → Prop
  | .int _ | .str _ | .var _ => True
  | .global _ targs => ∀ t ∈ targs, Q t
  | .ctor _ _ ty args => Q ty ∧ Expr.AllTyss args
  | .field r _ | .index r _ | .un _ r => Expr.AllTys r
  | .update _ _ r fs => Expr.AllTys r ∧ Expr.AllTysOpts fs
  | .call f args => Expr.AllTys f ∧ Expr.AllTyss args
  | .lam ps body => (∀ p ∈ ps, Q p.2) ∧ Expr.AllTys body
  | .block stmts => Stmt.AllTyss stmts
  | .case ss ty cs => Expr.AllTyss ss ∧ Q ty ∧ Clause.AllTyss cs
  | .list t items => Q t ∧ Expr.AllTyss items
  | .tuple items => Expr.AllTyss items
  | .bin _ l r => Expr.AllTys l ∧ Expr.AllTys r
def Expr.AllTyss : List (Expr α γ τ) → Prop
  | [] => True
  | e :: es => Expr.AllTys e ∧ Expr.AllTyss es
def Expr.AllTysOpts : List (Option (Expr α γ τ)) → Prop
  | [] => True
  | none :: es => Expr.AllTysOpts es
  | some e :: es => Expr.AllTys e ∧ Expr.AllTysOpts es
def Stmt.AllTyss : List (Stmt α γ τ) → Prop
  | [] => True
  | .let_ _ _ v :: ss | .expr v :: ss => Expr.AllTys v ∧ Stmt.AllTyss ss
def Clause.AllTyss : List (Clause α γ τ) → Prop
  | [] => True
  | .mk _ none b :: cs => Expr.AllTys b ∧ Clause.AllTyss cs
  | .mk _ (some g) b :: cs => Expr.AllTys g ∧ Expr.AllTys b ∧ Clause.AllTyss cs
end

end

section
variable {α γ τ σ : Type} {Q : τ → Prop} {R : σ → Prop} {f : τ → σ}

mutual
theorem Expr.allTys_map (hf : ∀ t, Q t → R (f t)) : (e : Expr α γ τ) → e.AllTys Q → (e.map f).AllTys R
  | .mk _ node, h => Node.allTys_map hf node h
theorem Node.allTys_map (hf : ∀ t, Q t → R (f t)) : (n : Node α γ τ) → n.AllTys Q → (n.map f).AllTys R
  | .int _, _ | .str _, _ | .var _, _ => trivial
  | .global _ targs, h => fun t ht => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact hf u (h u hu)
  | .ctor _ _ _ args, ⟨ht, ha⟩ => ⟨hf _ ht, Expr.allTyss_map hf args ha⟩
  | .field r _, h | .index r _, h | .un _ r, h => Expr.allTys_map hf r h
  | .update _ _ r fs, ⟨hr, hfs⟩ => ⟨Expr.allTys_map hf r hr, Expr.allTysOpts_map hf fs hfs⟩
  | .call g args, ⟨hg, ha⟩ => ⟨Expr.allTys_map hf g hg, Expr.allTyss_map hf args ha⟩
  | .lam ps b, ⟨hp, hb⟩ => ⟨fun p hm => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm; exact hf _ (hp q hq), Expr.allTys_map hf b hb⟩
  | .block stmts, h => Stmt.allTyss_map hf stmts h
  | .case ss _ cs, ⟨hs, ht, hc⟩ => ⟨Expr.allTyss_map hf ss hs, hf _ ht, Clause.allTyss_map hf cs hc⟩
  | .list _ items, ⟨ht, hi⟩ => ⟨hf _ ht, Expr.allTyss_map hf items hi⟩
  | .tuple items, h => Expr.allTyss_map hf items h
  | .bin _ l r, ⟨hl, hr⟩ => ⟨Expr.allTys_map hf l hl, Expr.allTys_map hf r hr⟩
theorem Expr.allTyss_map (hf : ∀ t, Q t → R (f t)) : (es : List (Expr α γ τ)) → Expr.AllTyss Q es → Expr.AllTyss R
    (Expr.maps f es)
  | [], _ => trivial
  | e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_map hf e he, Expr.allTyss_map hf es hs⟩
theorem Expr.allTysOpts_map (hf : ∀ t, Q t → R (f t)) : (es : List (Option (Expr α γ τ))) → Expr.AllTysOpts Q es →
    Expr.AllTysOpts R (Expr.mapOpts f es)
  | [], _ => trivial
  | none :: es, h => Expr.allTysOpts_map hf es h
  | some e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_map hf e he, Expr.allTysOpts_map hf es hs⟩
theorem Stmt.allTyss_map (hf : ∀ t, Q t → R (f t)) : (ss : List (Stmt α γ τ)) → Stmt.AllTyss Q ss → Stmt.AllTyss R
    (Stmt.maps f ss)
  | [], _ => trivial
  | .let_ _ _ v :: ss, ⟨hv, hs⟩ | .expr v :: ss, ⟨hv, hs⟩ => ⟨Expr.allTys_map hf v hv, Stmt.allTyss_map hf ss hs⟩
theorem Clause.allTyss_map (hf : ∀ t, Q t → R (f t)) :
    (cs : List (Clause α γ τ)) → Clause.AllTyss Q cs → Clause.AllTyss R (Clause.maps f cs)
  | [], _ => trivial
  | .mk _ none b :: cs, ⟨hb, hc⟩ => ⟨Expr.allTys_map hf b hb, Clause.allTyss_map hf cs hc⟩
  | .mk _ (some g) b :: cs, ⟨hg, hb, hc⟩ => ⟨Expr.allTys_map hf g hg, Expr.allTys_map hf b hb, Clause.allTyss_map hf cs hc⟩
end

end

section
variable {α γ τ : Type} {Q : τ → Prop} {pos : α}

theorem Expr.AllTys.global {r : γ} {targs : List τ} (h : (Expr.mk pos (.global r targs)).AllTys Q) :
    ∀ t ∈ targs, Q t := h
theorem Expr.AllTys.ctor {type variant : String} {ty : τ} {args : List (Expr α γ τ)}
    (h : (Expr.mk pos (.ctor type variant ty args)).AllTys Q) : Q ty ∧ Expr.AllTyss Q args := h
theorem Expr.AllTys.field {r : Expr α γ τ} {l : String} (h : (Expr.mk pos (.field r l)).AllTys Q) : r.AllTys Q := h
theorem Expr.AllTys.index {e : Expr α γ τ} {k : Nat} (h : (Expr.mk pos (.index e k)).AllTys Q) : e.AllTys Q := h
theorem Expr.AllTys.update {type variant : String} {r : Expr α γ τ} {fs : List (Option (Expr α γ τ))}
    (h : (Expr.mk pos (.update type variant r fs)).AllTys Q) : r.AllTys Q ∧ Expr.AllTysOpts Q fs := h
theorem Expr.AllTys.call {f : Expr α γ τ} {args : List (Expr α γ τ)} (h : (Expr.mk pos (.call f args)).AllTys Q) :
    f.AllTys Q ∧ Expr.AllTyss Q args := h
theorem Expr.AllTys.lam {ps : List (String × τ)} {b : Expr α γ τ} (h : (Expr.mk pos (.lam ps b)).AllTys Q) :
    (∀ p ∈ ps, Q p.2) ∧ b.AllTys Q := h
theorem Expr.AllTys.block {ss : List (Stmt α γ τ)} (h : (Expr.mk pos (.block ss)).AllTys Q) : Stmt.AllTyss Q ss := h
theorem Expr.AllTys.case {ss : List (Expr α γ τ)} {ty : τ} {cs : List (Clause α γ τ)}
    (h : (Expr.mk pos (.case ss ty cs)).AllTys Q) : Expr.AllTyss Q ss ∧ Q ty ∧ Clause.AllTyss Q cs := h
theorem Expr.AllTys.list {t : τ} {items : List (Expr α γ τ)} (h : (Expr.mk pos (.list t items)).AllTys Q) :
    Q t ∧ Expr.AllTyss Q items := h
theorem Expr.AllTys.tuple {items : List (Expr α γ τ)} (h : (Expr.mk pos (.tuple items)).AllTys Q) :
    Expr.AllTyss Q items := h
theorem Expr.AllTys.bin {op : Surface.Op2} {l r : Expr α γ τ} (h : (Expr.mk pos (.bin op l r)).AllTys Q) :
    l.AllTys Q ∧ r.AllTys Q := h
theorem Expr.AllTys.un {op : Surface.Op1} {e : Expr α γ τ} (h : (Expr.mk pos (.un op e)).AllTys Q) : e.AllTys Q := h
theorem Expr.AllTyss.cons {e : Expr α γ τ} {es : List (Expr α γ τ)} (h : Expr.AllTyss Q (e :: es)) :
    e.AllTys Q ∧ Expr.AllTyss Q es := h
theorem Expr.AllTysOpts.none {es : List (Option (Expr α γ τ))} (h : Expr.AllTysOpts Q (none :: es)) :
    Expr.AllTysOpts Q es := h
theorem Expr.AllTysOpts.some {e : Expr α γ τ} {es : List (Option (Expr α γ τ))} (h : Expr.AllTysOpts Q (some e :: es)) :
    e.AllTys Q ∧ Expr.AllTysOpts Q es := h
theorem Stmt.AllTyss.let_ {p : α} {pat : Pat α} {v : Expr α γ τ} {ss : List (Stmt α γ τ)}
    (h : Stmt.AllTyss Q (.let_ p pat v :: ss)) : v.AllTys Q ∧ Stmt.AllTyss Q ss := h
theorem Stmt.AllTyss.expr {v : Expr α γ τ} {ss : List (Stmt α γ τ)} (h : Stmt.AllTyss Q (.expr v :: ss)) :
    v.AllTys Q ∧ Stmt.AllTyss Q ss := h
theorem Clause.AllTyss.cons {alts : List (List (Pat α))} {guard : Option (Expr α γ τ)} {body : Expr α γ τ}
    {cs : List (Clause α γ τ)} (h : Clause.AllTyss Q (.mk alts guard body :: cs)) :
    body.AllTys Q ∧ (∀ g, guard = some g → g.AllTys Q) ∧ Clause.AllTyss Q cs := by
  cases guard with
  | none => exact ⟨h.1, (fun _ h => nomatch h), h.2⟩
  | some g => exact ⟨h.2.1, fun _ e => by cases e; exact h.1, h.2.2⟩

end

section
variable {α γ τ : Type} {Q R : τ → Prop}

mutual
theorem Expr.allTys_mono (hQ : ∀ t, Q t → R t) : (e : Expr α γ τ) → e.AllTys Q → e.AllTys R
  | .mk _ node, h => Node.allTys_mono hQ node h
theorem Node.allTys_mono (hQ : ∀ t, Q t → R t) : (n : Node α γ τ) → n.AllTys Q → n.AllTys R
  | .int _, _ | .str _, _ | .var _, _ => trivial
  | .global _ _, h => fun t ht => hQ t (h t ht)
  | .ctor _ _ _ args, ⟨ht, ha⟩ => ⟨hQ _ ht, Expr.allTyss_mono hQ args ha⟩
  | .field r _, h | .index r _, h | .un _ r, h => Expr.allTys_mono hQ r h
  | .update _ _ r fs, ⟨hr, hfs⟩ => ⟨Expr.allTys_mono hQ r hr, Expr.allTysOpts_mono hQ fs hfs⟩
  | .call g args, ⟨hg, ha⟩ => ⟨Expr.allTys_mono hQ g hg, Expr.allTyss_mono hQ args ha⟩
  | .lam _ b, ⟨hp, hb⟩ => ⟨fun p hm => hQ _ (hp p hm), Expr.allTys_mono hQ b hb⟩
  | .block stmts, h => Stmt.allTyss_mono hQ stmts h
  | .case ss _ cs, ⟨hs, ht, hc⟩ => ⟨Expr.allTyss_mono hQ ss hs, hQ _ ht, Clause.allTyss_mono hQ cs hc⟩
  | .list _ items, ⟨ht, hi⟩ => ⟨hQ _ ht, Expr.allTyss_mono hQ items hi⟩
  | .tuple items, h => Expr.allTyss_mono hQ items h
  | .bin _ l r, ⟨hl, hr⟩ => ⟨Expr.allTys_mono hQ l hl, Expr.allTys_mono hQ r hr⟩
theorem Expr.allTyss_mono (hQ : ∀ t, Q t → R t) : (es : List (Expr α γ τ)) → Expr.AllTyss Q es → Expr.AllTyss R es
  | [], _ => trivial
  | e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_mono hQ e he, Expr.allTyss_mono hQ es hs⟩
theorem Expr.allTysOpts_mono (hQ : ∀ t, Q t → R t) : (es : List (Option (Expr α γ τ))) → Expr.AllTysOpts Q es →
    Expr.AllTysOpts R es
  | [], _ => trivial
  | none :: es, h => Expr.allTysOpts_mono hQ es h
  | some e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_mono hQ e he, Expr.allTysOpts_mono hQ es hs⟩
theorem Stmt.allTyss_mono (hQ : ∀ t, Q t → R t) : (ss : List (Stmt α γ τ)) → Stmt.AllTyss Q ss → Stmt.AllTyss R ss
  | [], _ => trivial
  | .let_ _ _ v :: ss, ⟨hv, hs⟩ | .expr v :: ss, ⟨hv, hs⟩ => ⟨Expr.allTys_mono hQ v hv, Stmt.allTyss_mono hQ ss hs⟩
theorem Clause.allTyss_mono (hQ : ∀ t, Q t → R t) : (cs : List (Clause α γ τ)) → Clause.AllTyss Q cs →
    Clause.AllTyss R cs
  | [], _ => trivial
  | .mk _ none b :: cs, ⟨hb, hc⟩ => ⟨Expr.allTys_mono hQ b hb, Clause.allTyss_mono hQ cs hc⟩
  | .mk _ (some g) b :: cs, ⟨hg, hb, hc⟩ =>
    ⟨Expr.allTys_mono hQ g hg, Expr.allTys_mono hQ b hb, Clause.allTyss_mono hQ cs hc⟩
end

end

end Tazuna.Ir.Typed
