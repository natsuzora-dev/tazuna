import Tazuna.Ir.Surface

/-! A function body as inference leaves it: every type Gleam would infer is Lean's own, and Gleam's surface forms are
gone. Arguments sit in parameter order, a pipe and a `use` are calls, a capture and a constructor used as a value are
lambdas, and a labelled argument or pattern without a value is the variable named by the label. `τ` is the type a node
carries: inference variables while inference runs, the types it settled on after. `γ` is what a node names a global or
built-in by. -/

namespace Tazuna.Ir.Typed

open Surface (At)

mutual
inductive Pat where
  | mk (pos : At) (node : PatNode)
inductive PatNode where
  | discard
  | var (name : String)
  | int (text : String)
  | str (text : String)
  | tuple (items : List Pat)
  /-- One pattern per field of the variant, in the order the type declares them. -/
  | ctor (type variant : String) (args : List Pat)
  | as (pattern : Pat) (name : String)
end

mutual
inductive Expr (γ τ : Type) where
  | mk (pos : At) (node : Node γ τ)
inductive Node (γ τ : Type) where
  | int (text : String)
  | str (text : String)
  | var (name : String)
  /-- A global or built-in function or constant, at its type variables' types in the order its signature names them. -/
  | global (ref : γ) (targs : List τ)
  /-- One argument per field, in the order the type declares them; `ty` is the type the value has. -/
  | ctor (type variant : String) (ty : τ) (args : List (Expr γ τ))
  | field (record : Expr γ τ) (label : String)
  | index (tuple : Expr γ τ) (k : Nat)
  /-- One entry per field in declared order: the new value, or `none` for a field the update keeps. -/
  | update (type variant : String) (record : Expr γ τ) (fields : List (Option (Expr γ τ)))
  | call (fn : Expr γ τ) (args : List (Expr γ τ))
  | lam (params : List (String × τ)) (body : Expr γ τ)
  | block (stmts : List (Stmt γ τ))
  | case (subjects : List (Expr γ τ)) (ty : τ) (clauses : List (Clause γ τ))
  | list (item : τ) (items : List (Expr γ τ))
  | tuple (items : List (Expr γ τ))
  | bin (op : Surface.Op2) (left right : Expr γ τ)
  | un (op : Surface.Op1) (arg : Expr γ τ)
inductive Stmt (γ τ : Type) where
  | let_ (pos : At) (pattern : Pat) (value : Expr γ τ)
  | expr (value : Expr γ τ)
inductive Clause (γ τ : Type) where
  | mk (alternatives : List (List Pat)) (guard : Option (Expr γ τ)) (body : Expr γ τ)
end

def Expr.pos {γ τ : Type} : Expr γ τ → At | .mk a _ => a

section
variable {γ τ σ : Type} (f : τ → σ)

mutual
def Expr.map : Expr γ τ → Expr γ σ
  | .mk pos node => .mk pos (Node.map node)
def Node.map : Node γ τ → Node γ σ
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
def Expr.maps : List (Expr γ τ) → List (Expr γ σ)
  | [] => []
  | e :: es => Expr.map e :: Expr.maps es
def Expr.mapOpts : List (Option (Expr γ τ)) → List (Option (Expr γ σ))
  | [] => []
  | none :: es => none :: Expr.mapOpts es
  | some e :: es => some (Expr.map e) :: Expr.mapOpts es
def Stmt.maps : List (Stmt γ τ) → List (Stmt γ σ)
  | [] => []
  | .let_ pos p v :: ss => .let_ pos p (Expr.map v) :: Stmt.maps ss
  | .expr v :: ss => .expr (Expr.map v) :: Stmt.maps ss
def Clause.maps : List (Clause γ τ) → List (Clause γ σ)
  | [] => []
  | .mk alts none body :: cs => .mk alts none (Expr.map body) :: Clause.maps cs
  | .mk alts (some g) body :: cs => .mk alts (some (Expr.map g)) (Expr.map body) :: Clause.maps cs
end

end

section
variable {γ δ τ : Type} (f : γ → δ)

mutual
/-- The expression naming by `f` of what it names. -/
def Expr.mapRefs : Expr γ τ → Expr δ τ
  | .mk pos node => .mk pos (Node.mapRefs node)
def Node.mapRefs : Node γ τ → Node δ τ
  | .int t => .int t
  | .str t => .str t
  | .var n => .var n
  | .global r targs => .global (f r) targs
  | .ctor type variant ty args => .ctor type variant ty (Expr.mapRefss args)
  | .field r l => .field (Expr.mapRefs r) l
  | .index t k => .index (Expr.mapRefs t) k
  | .update type variant r fs => .update type variant (Expr.mapRefs r) (Expr.mapRefOpts fs)
  | .call fn args => .call (Expr.mapRefs fn) (Expr.mapRefss args)
  | .lam ps body => .lam ps (Expr.mapRefs body)
  | .block stmts => .block (Stmt.mapRefss stmts)
  | .case ss ty cs => .case (Expr.mapRefss ss) ty (Clause.mapRefss cs)
  | .list t items => .list t (Expr.mapRefss items)
  | .tuple items => .tuple (Expr.mapRefss items)
  | .bin op l r => .bin op (Expr.mapRefs l) (Expr.mapRefs r)
  | .un op a => .un op (Expr.mapRefs a)
def Expr.mapRefss : List (Expr γ τ) → List (Expr δ τ)
  | [] => []
  | e :: es => Expr.mapRefs e :: Expr.mapRefss es
def Expr.mapRefOpts : List (Option (Expr γ τ)) → List (Option (Expr δ τ))
  | [] => []
  | none :: es => none :: Expr.mapRefOpts es
  | some e :: es => some (Expr.mapRefs e) :: Expr.mapRefOpts es
def Stmt.mapRefss : List (Stmt γ τ) → List (Stmt δ τ)
  | [] => []
  | .let_ pos p v :: ss => .let_ pos p (Expr.mapRefs v) :: Stmt.mapRefss ss
  | .expr v :: ss => .expr (Expr.mapRefs v) :: Stmt.mapRefss ss
def Clause.mapRefss : List (Clause γ τ) → List (Clause δ τ)
  | [] => []
  | .mk alts none body :: cs => .mk alts none (Expr.mapRefs body) :: Clause.mapRefss cs
  | .mk alts (some g) body :: cs => .mk alts (some (Expr.mapRefs g)) (Expr.mapRefs body) :: Clause.mapRefss cs
end

end

mutual
/-- Each global the expression names, with the types it is named at. -/
def Expr.globals {γ τ : Type} : Expr γ τ → List (γ × At × List τ)
  | .mk pos node => Node.globals pos node
def Node.globals {γ τ : Type} (pos : At) : Node γ τ → List (γ × At × List τ)
  | .int _ | .str _ | .var _ => []
  | .global n targs => [(n, pos, targs)]
  | .ctor _ _ _ args | .tuple args | .list _ args => Expr.globalss args
  | .call f args => Expr.globals f ++ Expr.globalss args
  | .field e _ | .index e _ | .un _ e | .lam _ e => Expr.globals e
  | .update _ _ r fs => Expr.globals r ++ Expr.globalsOpts fs
  | .block stmts => Stmt.globalss stmts
  | .case ss _ cs => Expr.globalss ss ++ Clause.globalss cs
  | .bin _ l r => Expr.globals l ++ Expr.globals r
def Expr.globalss {γ τ : Type} : List (Expr γ τ) → List (γ × At × List τ)
  | [] => []
  | e :: es => Expr.globals e ++ Expr.globalss es
def Expr.globalsOpts {γ τ : Type} : List (Option (Expr γ τ)) → List (γ × At × List τ)
  | [] => []
  | none :: es => Expr.globalsOpts es
  | some e :: es => Expr.globals e ++ Expr.globalsOpts es
def Stmt.globalss {γ τ : Type} : List (Stmt γ τ) → List (γ × At × List τ)
  | [] => []
  | .let_ _ _ v :: ss | .expr v :: ss => Expr.globals v ++ Stmt.globalss ss
def Clause.globalss {γ τ : Type} : List (Clause γ τ) → List (γ × At × List τ)
  | [] => []
  | .mk _ none b :: cs => Expr.globals b ++ Clause.globalss cs
  | .mk _ (some g) b :: cs => Expr.globals g ++ Expr.globals b ++ Clause.globalss cs
end

section
variable {γ δ ε τ : Type} (f : γ → δ) (h : δ → ε)

mutual
theorem Expr.mapRefs_mapRefs : (e : Expr γ τ) → (e.mapRefs f).mapRefs h = e.mapRefs (h ∘ f)
  | .mk _ node => by simp only [Expr.mapRefs]; rw [Node.mapRefs_mapRefs node]
theorem Node.mapRefs_mapRefs : (n : Node γ τ) → (n.mapRefs f).mapRefs h = n.mapRefs (h ∘ f)
  | .int _ | .str _ | .var _ | .global .. => rfl
  | .ctor _ _ _ args => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss args]
  | .tuple args => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss args]
  | .list _ args => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss args]
  | .call g args => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs g, Expr.mapRefss_mapRefss args]
  | .field e _ => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .index e _ => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .un _ e => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .lam _ e => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .update _ _ r fs => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs r, Expr.mapRefOpts_mapRefOpts fs]
  | .block stmts => by simp only [Node.mapRefs]; rw [Stmt.mapRefss_mapRefss stmts]
  | .case ss _ cs => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss ss, Clause.mapRefss_mapRefss cs]
  | .bin _ l r => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs l, Expr.mapRefs_mapRefs r]
theorem Expr.mapRefss_mapRefss : (es : List (Expr γ τ)) →
    Expr.mapRefss h (Expr.mapRefss f es) = Expr.mapRefss (h ∘ f) es
  | [] => rfl
  | e :: es => by simp only [Expr.mapRefss]; rw [Expr.mapRefs_mapRefs e, Expr.mapRefss_mapRefss es]
theorem Expr.mapRefOpts_mapRefOpts : (es : List (Option (Expr γ τ))) →
    Expr.mapRefOpts h (Expr.mapRefOpts f es) = Expr.mapRefOpts (h ∘ f) es
  | [] => rfl
  | none :: es => by simp only [Expr.mapRefOpts]; rw [Expr.mapRefOpts_mapRefOpts es]
  | some e :: es => by simp only [Expr.mapRefOpts]; rw [Expr.mapRefs_mapRefs e, Expr.mapRefOpts_mapRefOpts es]
theorem Stmt.mapRefss_mapRefss : (ss : List (Stmt γ τ)) →
    Stmt.mapRefss h (Stmt.mapRefss f ss) = Stmt.mapRefss (h ∘ f) ss
  | [] => rfl
  | .let_ _ _ v :: ss => by simp only [Stmt.mapRefss]; rw [Expr.mapRefs_mapRefs v, Stmt.mapRefss_mapRefss ss]
  | .expr v :: ss => by simp only [Stmt.mapRefss]; rw [Expr.mapRefs_mapRefs v, Stmt.mapRefss_mapRefss ss]
theorem Clause.mapRefss_mapRefss : (cs : List (Clause γ τ)) →
    Clause.mapRefss h (Clause.mapRefss f cs) = Clause.mapRefss (h ∘ f) cs
  | [] => rfl
  | .mk _ none b :: cs => by simp only [Clause.mapRefss]; rw [Expr.mapRefs_mapRefs b, Clause.mapRefss_mapRefss cs]
  | .mk _ (some g) b :: cs => by
    simp only [Clause.mapRefss]; rw [Expr.mapRefs_mapRefs g, Expr.mapRefs_mapRefs b, Clause.mapRefss_mapRefss cs]
end

end

section
variable {γ τ : Type} (Q : τ → Prop)

mutual
/-- `Q` holds of every type a node of the expression carries. -/
def Expr.AllTys : Expr γ τ → Prop
  | .mk _ node => Node.AllTys node
def Node.AllTys : Node γ τ → Prop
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
def Expr.AllTyss : List (Expr γ τ) → Prop
  | [] => True
  | e :: es => Expr.AllTys e ∧ Expr.AllTyss es
def Expr.AllTysOpts : List (Option (Expr γ τ)) → Prop
  | [] => True
  | none :: es => Expr.AllTysOpts es
  | some e :: es => Expr.AllTys e ∧ Expr.AllTysOpts es
def Stmt.AllTyss : List (Stmt γ τ) → Prop
  | [] => True
  | .let_ _ _ v :: ss | .expr v :: ss => Expr.AllTys v ∧ Stmt.AllTyss ss
def Clause.AllTyss : List (Clause γ τ) → Prop
  | [] => True
  | .mk _ none b :: cs => Expr.AllTys b ∧ Clause.AllTyss cs
  | .mk _ (some g) b :: cs => Expr.AllTys g ∧ Expr.AllTys b ∧ Clause.AllTyss cs
end

end

section
variable {γ τ σ : Type} {Q : τ → Prop} {R : σ → Prop} {f : τ → σ}

mutual
theorem Expr.allTys_map (hf : ∀ t, Q t → R (f t)) : (e : Expr γ τ) → e.AllTys Q → (e.map f).AllTys R
  | .mk _ node, h => Node.allTys_map hf node h
theorem Node.allTys_map (hf : ∀ t, Q t → R (f t)) : (n : Node γ τ) → n.AllTys Q → (n.map f).AllTys R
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
theorem Expr.allTyss_map (hf : ∀ t, Q t → R (f t)) : (es : List (Expr γ τ)) → Expr.AllTyss Q es → Expr.AllTyss R (Expr.maps f es)
  | [], _ => trivial
  | e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_map hf e he, Expr.allTyss_map hf es hs⟩
theorem Expr.allTysOpts_map (hf : ∀ t, Q t → R (f t)) : (es : List (Option (Expr γ τ))) → Expr.AllTysOpts Q es →
    Expr.AllTysOpts R (Expr.mapOpts f es)
  | [], _ => trivial
  | none :: es, h => Expr.allTysOpts_map hf es h
  | some e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_map hf e he, Expr.allTysOpts_map hf es hs⟩
theorem Stmt.allTyss_map (hf : ∀ t, Q t → R (f t)) : (ss : List (Stmt γ τ)) → Stmt.AllTyss Q ss → Stmt.AllTyss R (Stmt.maps f ss)
  | [], _ => trivial
  | .let_ _ _ v :: ss, ⟨hv, hs⟩ | .expr v :: ss, ⟨hv, hs⟩ => ⟨Expr.allTys_map hf v hv, Stmt.allTyss_map hf ss hs⟩
theorem Clause.allTyss_map (hf : ∀ t, Q t → R (f t)) : (cs : List (Clause γ τ)) → Clause.AllTyss Q cs → Clause.AllTyss R (Clause.maps f cs)
  | [], _ => trivial
  | .mk _ none b :: cs, ⟨hb, hc⟩ => ⟨Expr.allTys_map hf b hb, Clause.allTyss_map hf cs hc⟩
  | .mk _ (some g) b :: cs, ⟨hg, hb, hc⟩ => ⟨Expr.allTys_map hf g hg, Expr.allTys_map hf b hb, Clause.allTyss_map hf cs hc⟩
end

end

section
variable {γ δ τ : Type} {Q : τ → Prop} (f : γ → δ)

mutual
theorem Expr.allTys_mapRefs : (e : Expr γ τ) → (e.mapRefs f).AllTys Q = e.AllTys Q
  | .mk _ node => Node.allTys_mapRefs node
theorem Node.allTys_mapRefs : (n : Node γ τ) → (n.mapRefs f).AllTys Q = n.AllTys Q
  | .int _ | .str _ | .var _ | .global .. => rfl
  | .ctor _ _ _ args => by simp only [Node.mapRefs, Node.AllTys, Expr.allTyss_mapRefs args]
  | .field r _ => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs r]
  | .index r _ => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs r]
  | .un _ r => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs r]
  | .update _ _ r fs => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs r, Expr.allTysOpts_mapRefs fs]
  | .call g args => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs g, Expr.allTyss_mapRefs args]
  | .lam _ b => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs b]
  | .block stmts => by simp only [Node.mapRefs, Node.AllTys, Stmt.allTyss_mapRefs stmts]
  | .case ss _ cs => by simp only [Node.mapRefs, Node.AllTys, Expr.allTyss_mapRefs ss, Clause.allTyss_mapRefs cs]
  | .list _ items => by simp only [Node.mapRefs, Node.AllTys, Expr.allTyss_mapRefs items]
  | .tuple items => by simp only [Node.mapRefs, Node.AllTys, Expr.allTyss_mapRefs items]
  | .bin _ l r => by simp only [Node.mapRefs, Node.AllTys, Expr.allTys_mapRefs l, Expr.allTys_mapRefs r]
theorem Expr.allTyss_mapRefs : (es : List (Expr γ τ)) → Expr.AllTyss Q (Expr.mapRefss f es) = Expr.AllTyss Q es
  | [] => rfl
  | e :: es => by simp only [Expr.mapRefss, Expr.AllTyss, Expr.allTys_mapRefs e, Expr.allTyss_mapRefs es]
theorem Expr.allTysOpts_mapRefs : (es : List (Option (Expr γ τ))) →
    Expr.AllTysOpts Q (Expr.mapRefOpts f es) = Expr.AllTysOpts Q es
  | [] => rfl
  | none :: es => by simp only [Expr.mapRefOpts, Expr.AllTysOpts, Expr.allTysOpts_mapRefs es]
  | some e :: es => by
    simp only [Expr.mapRefOpts, Expr.AllTysOpts, Expr.allTys_mapRefs e, Expr.allTysOpts_mapRefs es]
theorem Stmt.allTyss_mapRefs : (ss : List (Stmt γ τ)) → Stmt.AllTyss Q (Stmt.mapRefss f ss) = Stmt.AllTyss Q ss
  | [] => rfl
  | .let_ _ _ v :: ss => by simp only [Stmt.mapRefss, Stmt.AllTyss, Expr.allTys_mapRefs v, Stmt.allTyss_mapRefs ss]
  | .expr v :: ss => by simp only [Stmt.mapRefss, Stmt.AllTyss, Expr.allTys_mapRefs v, Stmt.allTyss_mapRefs ss]
theorem Clause.allTyss_mapRefs : (cs : List (Clause γ τ)) →
    Clause.AllTyss Q (Clause.mapRefss f cs) = Clause.AllTyss Q cs
  | [] => rfl
  | .mk _ none b :: cs => by
    simp only [Clause.mapRefss, Clause.AllTyss, Expr.allTys_mapRefs b, Clause.allTyss_mapRefs cs]
  | .mk _ (some g) b :: cs => by
    simp only [Clause.mapRefss, Clause.AllTyss, Expr.allTys_mapRefs g, Expr.allTys_mapRefs b,
      Clause.allTyss_mapRefs cs]
end

end

section
variable {γ τ : Type} {Q : τ → Prop}

mutual
/-- The type arguments each global is named at are types of the expression's nodes. -/
theorem Expr.allTys_globals : (e : Expr γ τ) → e.AllTys Q → ∀ x ∈ e.globals, ∀ t ∈ x.2.2, Q t
  | .mk pos node, h => Node.allTys_globals pos node h
theorem Node.allTys_globals (pos : At) : (n : Node γ τ) → n.AllTys Q → ∀ x ∈ Node.globals pos n, ∀ t ∈ x.2.2, Q t
  | .int _, _ | .str _, _ | .var _, _ => fun _ h => nomatch h
  | .global _ _, h => fun x hx => by simp only [Node.globals, List.mem_singleton] at hx; subst hx; exact h
  | .ctor _ _ _ args, ⟨_, ha⟩ | .tuple args, ha | .list _ args, ⟨_, ha⟩ => Expr.allTyss_globals args ha
  | .call g args, ⟨hg, ha⟩ => fun x hx => (List.mem_append.1 hx).elim (Expr.allTys_globals g hg x)
      (Expr.allTyss_globals args ha x)
  | .field e _, h | .index e _, h | .un _ e, h => Expr.allTys_globals e h
  | .lam _ e, ⟨_, h⟩ => Expr.allTys_globals e h
  | .update _ _ r fs, ⟨hr, hfs⟩ => fun x hx => (List.mem_append.1 hx).elim (Expr.allTys_globals r hr x)
      (Expr.allTysOpts_globals fs hfs x)
  | .block stmts, h => Stmt.allTyss_globals stmts h
  | .case ss _ cs, ⟨hs, _, hc⟩ => fun x hx => (List.mem_append.1 hx).elim (Expr.allTyss_globals ss hs x)
      (Clause.allTyss_globals cs hc x)
  | .bin _ l r, ⟨hl, hr⟩ => fun x hx => (List.mem_append.1 hx).elim (Expr.allTys_globals l hl x)
      (Expr.allTys_globals r hr x)
theorem Expr.allTyss_globals : (es : List (Expr γ τ)) → Expr.AllTyss Q es → ∀ x ∈ Expr.globalss es, ∀ t ∈ x.2.2, Q t
  | [], _ => fun _ h => nomatch h
  | e :: es, ⟨he, hs⟩ => fun x hx => (List.mem_append.1 hx).elim (Expr.allTys_globals e he x)
      (Expr.allTyss_globals es hs x)
theorem Expr.allTysOpts_globals : (es : List (Option (Expr γ τ))) → Expr.AllTysOpts Q es →
    ∀ x ∈ Expr.globalsOpts es, ∀ t ∈ x.2.2, Q t
  | [], _ => fun _ h => nomatch h
  | none :: es, h => Expr.allTysOpts_globals es h
  | some e :: es, ⟨he, hs⟩ => fun x hx => (List.mem_append.1 hx).elim (Expr.allTys_globals e he x)
      (Expr.allTysOpts_globals es hs x)
theorem Stmt.allTyss_globals : (ss : List (Stmt γ τ)) → Stmt.AllTyss Q ss → ∀ x ∈ Stmt.globalss ss, ∀ t ∈ x.2.2, Q t
  | [], _ => fun _ h => nomatch h
  | .let_ _ _ v :: ss, ⟨hv, hs⟩ | .expr v :: ss, ⟨hv, hs⟩ => fun x hx =>
    (List.mem_append.1 hx).elim (Expr.allTys_globals v hv x) (Stmt.allTyss_globals ss hs x)
theorem Clause.allTyss_globals : (cs : List (Clause γ τ)) → Clause.AllTyss Q cs →
    ∀ x ∈ Clause.globalss cs, ∀ t ∈ x.2.2, Q t
  | [], _ => fun _ h => nomatch h
  | .mk _ none b :: cs, ⟨hb, hc⟩ => fun x hx =>
    (List.mem_append.1 hx).elim (Expr.allTys_globals b hb x) (Clause.allTyss_globals cs hc x)
  | .mk _ (some g) b :: cs, ⟨hg, hb, hc⟩ => fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Expr.allTys_globals g hg x hx
      · exact Expr.allTys_globals b hb x hx
    · exact Clause.allTyss_globals cs hc x hx
end

end

section
variable {γ τ : Type} {Q : τ → Prop} {pos : At}

/-! What `AllTys` says of each node, read off without unfolding it. -/

theorem Expr.AllTys.global {r : γ} {targs : List τ} (h : (Expr.mk pos (.global r targs)).AllTys Q) :
    ∀ t ∈ targs, Q t := h
theorem Expr.AllTys.ctor {type variant : String} {ty : τ} {args : List (Expr γ τ)}
    (h : (Expr.mk pos (.ctor type variant ty args)).AllTys Q) : Q ty ∧ Expr.AllTyss Q args := h
theorem Expr.AllTys.field {r : Expr γ τ} {l : String} (h : (Expr.mk pos (.field r l)).AllTys Q) : r.AllTys Q := h
theorem Expr.AllTys.index {e : Expr γ τ} {k : Nat} (h : (Expr.mk pos (.index e k)).AllTys Q) : e.AllTys Q := h
theorem Expr.AllTys.update {type variant : String} {r : Expr γ τ} {fs : List (Option (Expr γ τ))}
    (h : (Expr.mk pos (.update type variant r fs)).AllTys Q) : r.AllTys Q ∧ Expr.AllTysOpts Q fs := h
theorem Expr.AllTys.call {f : Expr γ τ} {args : List (Expr γ τ)} (h : (Expr.mk pos (.call f args)).AllTys Q) :
    f.AllTys Q ∧ Expr.AllTyss Q args := h
theorem Expr.AllTys.lam {ps : List (String × τ)} {b : Expr γ τ} (h : (Expr.mk pos (.lam ps b)).AllTys Q) :
    (∀ p ∈ ps, Q p.2) ∧ b.AllTys Q := h
theorem Expr.AllTys.block {ss : List (Stmt γ τ)} (h : (Expr.mk pos (.block ss)).AllTys Q) : Stmt.AllTyss Q ss := h
theorem Expr.AllTys.case {ss : List (Expr γ τ)} {ty : τ} {cs : List (Clause γ τ)}
    (h : (Expr.mk pos (.case ss ty cs)).AllTys Q) : Expr.AllTyss Q ss ∧ Q ty ∧ Clause.AllTyss Q cs := h
theorem Expr.AllTys.list {t : τ} {items : List (Expr γ τ)} (h : (Expr.mk pos (.list t items)).AllTys Q) :
    Q t ∧ Expr.AllTyss Q items := h
theorem Expr.AllTys.tuple {items : List (Expr γ τ)} (h : (Expr.mk pos (.tuple items)).AllTys Q) :
    Expr.AllTyss Q items := h
theorem Expr.AllTys.bin {op : Surface.Op2} {l r : Expr γ τ} (h : (Expr.mk pos (.bin op l r)).AllTys Q) :
    l.AllTys Q ∧ r.AllTys Q := h
theorem Expr.AllTys.un {op : Surface.Op1} {e : Expr γ τ} (h : (Expr.mk pos (.un op e)).AllTys Q) : e.AllTys Q := h
theorem Expr.AllTyss.cons {e : Expr γ τ} {es : List (Expr γ τ)} (h : Expr.AllTyss Q (e :: es)) :
    e.AllTys Q ∧ Expr.AllTyss Q es := h
theorem Expr.AllTysOpts.none {es : List (Option (Expr γ τ))} (h : Expr.AllTysOpts Q (none :: es)) :
    Expr.AllTysOpts Q es := h
theorem Expr.AllTysOpts.some {e : Expr γ τ} {es : List (Option (Expr γ τ))} (h : Expr.AllTysOpts Q (some e :: es)) :
    e.AllTys Q ∧ Expr.AllTysOpts Q es := h
theorem Stmt.AllTyss.let_ {p : At} {pat : Pat} {v : Expr γ τ} {ss : List (Stmt γ τ)}
    (h : Stmt.AllTyss Q (.let_ p pat v :: ss)) : v.AllTys Q ∧ Stmt.AllTyss Q ss := h
theorem Stmt.AllTyss.expr {v : Expr γ τ} {ss : List (Stmt γ τ)} (h : Stmt.AllTyss Q (.expr v :: ss)) :
    v.AllTys Q ∧ Stmt.AllTyss Q ss := h
/-- A clause's body and guard, and the clauses after it. -/
theorem Clause.AllTyss.cons {alts : List (List Pat)} {guard : Option (Expr γ τ)} {body : Expr γ τ}
    {cs : List (Clause γ τ)} (h : Clause.AllTyss Q (.mk alts guard body :: cs)) :
    body.AllTys Q ∧ (∀ g, guard = some g → g.AllTys Q) ∧ Clause.AllTyss Q cs := by
  cases guard with
  | none => exact ⟨h.1, (fun _ h => nomatch h), h.2⟩
  | some g => exact ⟨h.2.1, fun _ e => by cases e; exact h.1, h.2.2⟩

end

section
variable {γ τ : Type} {Q R : τ → Prop}

mutual
theorem Expr.allTys_mono (hQ : ∀ t, Q t → R t) : (e : Expr γ τ) → e.AllTys Q → e.AllTys R
  | .mk _ node, h => Node.allTys_mono hQ node h
theorem Node.allTys_mono (hQ : ∀ t, Q t → R t) : (n : Node γ τ) → n.AllTys Q → n.AllTys R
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
theorem Expr.allTyss_mono (hQ : ∀ t, Q t → R t) : (es : List (Expr γ τ)) → Expr.AllTyss Q es → Expr.AllTyss R es
  | [], _ => trivial
  | e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_mono hQ e he, Expr.allTyss_mono hQ es hs⟩
theorem Expr.allTysOpts_mono (hQ : ∀ t, Q t → R t) : (es : List (Option (Expr γ τ))) → Expr.AllTysOpts Q es →
    Expr.AllTysOpts R es
  | [], _ => trivial
  | none :: es, h => Expr.allTysOpts_mono hQ es h
  | some e :: es, ⟨he, hs⟩ => ⟨Expr.allTys_mono hQ e he, Expr.allTysOpts_mono hQ es hs⟩
theorem Stmt.allTyss_mono (hQ : ∀ t, Q t → R t) : (ss : List (Stmt γ τ)) → Stmt.AllTyss Q ss → Stmt.AllTyss R ss
  | [], _ => trivial
  | .let_ _ _ v :: ss, ⟨hv, hs⟩ | .expr v :: ss, ⟨hv, hs⟩ => ⟨Expr.allTys_mono hQ v hv, Stmt.allTyss_mono hQ ss hs⟩
theorem Clause.allTyss_mono (hQ : ∀ t, Q t → R t) : (cs : List (Clause γ τ)) → Clause.AllTyss Q cs →
    Clause.AllTyss R cs
  | [], _ => trivial
  | .mk _ none b :: cs, ⟨hb, hc⟩ => ⟨Expr.allTys_mono hQ b hb, Clause.allTyss_mono hQ cs hc⟩
  | .mk _ (some g) b :: cs, ⟨hg, hb, hc⟩ =>
    ⟨Expr.allTys_mono hQ g hg, Expr.allTys_mono hQ b hb, Clause.allTyss_mono hQ cs hc⟩
end

end

end Tazuna.Ir.Typed
