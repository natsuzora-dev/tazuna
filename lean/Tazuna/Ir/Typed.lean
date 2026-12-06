import Tazuna.Ir.Surface

/-! A function body as inference leaves it: every type Gleam would infer is Lean's own, and Gleam's surface forms are
gone. Arguments sit in parameter order, a pipe and a `use` are calls, a capture and a constructor used as a value are
lambdas, and a labelled argument or pattern without a value is the variable named by the label. `τ` is the type a node
carries: inference variables while inference runs, the types it settled on after. -/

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
inductive Expr (τ : Type) where
  | mk (pos : At) (node : Node τ)
inductive Node (τ : Type) where
  | int (text : String)
  | str (text : String)
  | var (name : String)
  /-- A global or built-in function or constant, at its type variables' types in the order its signature names them. -/
  | global (name : String) (targs : List τ)
  /-- One argument per field, in the order the type declares them; `ty` is the type the value has. -/
  | ctor (type variant : String) (ty : τ) (args : List (Expr τ))
  | field (record : Expr τ) (label : String)
  | index (tuple : Expr τ) (k : Nat)
  /-- One entry per field in declared order: the new value, or `none` for a field the update keeps. -/
  | update (type variant : String) (record : Expr τ) (fields : List (Option (Expr τ)))
  | call (fn : Expr τ) (args : List (Expr τ))
  | lam (params : List (String × τ)) (body : Expr τ)
  | block (stmts : List (Stmt τ))
  | case (subjects : List (Expr τ)) (ty : τ) (clauses : List (Clause τ))
  | list (item : τ) (items : List (Expr τ))
  | tuple (items : List (Expr τ))
  | bin (op : String) (left right : Expr τ)
  | un (op : String) (arg : Expr τ)
inductive Stmt (τ : Type) where
  | let_ (pos : At) (pattern : Pat) (value : Expr τ)
  | expr (value : Expr τ)
inductive Clause (τ : Type) where
  | mk (alternatives : List (List Pat)) (guard : Option (Expr τ)) (body : Expr τ)
end

def Expr.pos {τ : Type} : Expr τ → At | .mk a _ => a

section
variable {τ σ : Type} (f : τ → σ)

mutual
def Expr.map : Expr τ → Expr σ
  | .mk pos node => .mk pos (Node.map node)
def Node.map : Node τ → Node σ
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
def Expr.maps : List (Expr τ) → List (Expr σ)
  | [] => []
  | e :: es => Expr.map e :: Expr.maps es
def Expr.mapOpts : List (Option (Expr τ)) → List (Option (Expr σ))
  | [] => []
  | none :: es => none :: Expr.mapOpts es
  | some e :: es => some (Expr.map e) :: Expr.mapOpts es
def Stmt.maps : List (Stmt τ) → List (Stmt σ)
  | [] => []
  | .let_ pos p v :: ss => .let_ pos p (Expr.map v) :: Stmt.maps ss
  | .expr v :: ss => .expr (Expr.map v) :: Stmt.maps ss
def Clause.maps : List (Clause τ) → List (Clause σ)
  | [] => []
  | .mk alts none body :: cs => .mk alts none (Expr.map body) :: Clause.maps cs
  | .mk alts (some g) body :: cs => .mk alts (some (Expr.map g)) (Expr.map body) :: Clause.maps cs
end

end

mutual
/-- Each global the expression names, with the types it is named at. -/
def Expr.globals {τ : Type} : Expr τ → List (String × At × List τ)
  | .mk pos node => Node.globals pos node
def Node.globals {τ : Type} (pos : At) : Node τ → List (String × At × List τ)
  | .int _ | .str _ | .var _ => []
  | .global n targs => [(n, pos, targs)]
  | .ctor _ _ _ args | .tuple args | .list _ args => Expr.globalss args
  | .call f args => Expr.globals f ++ Expr.globalss args
  | .field e _ | .index e _ | .un _ e | .lam _ e => Expr.globals e
  | .update _ _ r fs => Expr.globals r ++ Expr.globalsOpts fs
  | .block stmts => Stmt.globalss stmts
  | .case ss _ cs => Expr.globalss ss ++ Clause.globalss cs
  | .bin _ l r => Expr.globals l ++ Expr.globals r
def Expr.globalss {τ : Type} : List (Expr τ) → List (String × At × List τ)
  | [] => []
  | e :: es => Expr.globals e ++ Expr.globalss es
def Expr.globalsOpts {τ : Type} : List (Option (Expr τ)) → List (String × At × List τ)
  | [] => []
  | none :: es => Expr.globalsOpts es
  | some e :: es => Expr.globals e ++ Expr.globalsOpts es
def Stmt.globalss {τ : Type} : List (Stmt τ) → List (String × At × List τ)
  | [] => []
  | .let_ _ _ v :: ss | .expr v :: ss => Expr.globals v ++ Stmt.globalss ss
def Clause.globalss {τ : Type} : List (Clause τ) → List (String × At × List τ)
  | [] => []
  | .mk _ none b :: cs => Expr.globals b ++ Clause.globalss cs
  | .mk _ (some g) b :: cs => Expr.globals g ++ Expr.globals b ++ Clause.globalss cs
end

end Tazuna.Ir.Typed
