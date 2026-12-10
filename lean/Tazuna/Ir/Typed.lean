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

theorem Expr.length_mapOpts {γ τ σ : Type} (f : τ → σ) :
    (es : List (Option (Expr γ τ))) → (Expr.mapOpts f es).length = es.length
  | [] => rfl
  | none :: es => by simp [Expr.mapOpts, Expr.length_mapOpts f es]
  | some _ :: es => by simp [Expr.mapOpts, Expr.length_mapOpts f es]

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

end Tazuna.Ir.Typed
