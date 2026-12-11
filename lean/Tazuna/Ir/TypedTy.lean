import Tazuna.Ir.Table
import Tazuna.Ir.Typed

/-! The typing inference proves of the body it settles, in the settled types themselves: what each node's type is
given its parts' types, its variables' types and what its references name. The elaborator reads it to build each node
from its parts without checking that their types fit. -/

namespace Tazuna.Ir

mutual
/-- Whether the source type has no hole. -/
def Surface.SurfaceTy.holeFree : Surface.SurfaceTy → Bool
  | .hole _ => false
  | .var _ => true
  | .con _ args => Surface.SurfaceTy.holeFrees args
  | .fn ps r => Surface.SurfaceTy.holeFrees ps && Surface.SurfaceTy.holeFree r
  | .tuple ts => Surface.SurfaceTy.holeFrees ts
def Surface.SurfaceTy.holeFrees : List Surface.SurfaceTy → Bool
  | [] => true
  | t :: ts => Surface.SurfaceTy.holeFree t && Surface.SurfaceTy.holeFrees ts
end

namespace Typed

open Surface (SurfaceTy)

mutual
/-- A type of the table as inference writes it, its parameters replaced by `args`: a kept function is its function.
`none` when it names a parameter `args` lacks or a declaration `T` lacks. -/
def surfOf? (T : List TypeDecl) (args : List SurfaceTy) : Ty → Option SurfaceTy
  | .int => some (.con "Int" [])
  | .str => some (.con "String" [])
  | .bool => some (.con "Bool" [])
  | .list t => return .con "List" [← surfOf? T args t]
  | .adt i as _ => do
    let d ← T[i]?
    return .con d.name (← surfOfs? T args as)
  | .dsl .closure [u] => surfOf? T args u
  | .dsl .effectClosure [u] => surfOf? T args u
  | .dsl k as => return .con (DslModule.tazuna.name ++ "." ++ k.name) (← surfOfs? T args as)
  | .bag a => return .con Opaque.bag.type.qualified [← surfOf? T args a]
  | .table k v => return .con Opaque.table.type.qualified [← surfOf? T args k, ← surfOf? T args v]
  | .point .day => some (.con Opaque.date.type.qualified [])
  | .point .ms => some (.con Opaque.instant.type.qualified [])
  | .span => some (.con Opaque.duration.type.qualified [])
  | .id => some (.con Opaque.id.type.qualified [])
  | .tuple ts => return .tuple (← surfOfs? T args ts)
  | .fn ps r => return .fn (← surfOfs? T args ps) (← surfOf? T args r)
  | .param k => args[k]?
def surfOfs? (T : List TypeDecl) (args : List SurfaceTy) : List Ty → Option (List SurfaceTy)
  | [] => some []
  | t :: ts => return (← surfOf? T args t) :: (← surfOfs? T args ts)
end

abbrev Sc := List (String × SurfaceTy)

mutual
/-- `t` is a signature's type `s` with its type variables replaced by `by_`, a variable `by_` lacks kept, and each hole
any type. -/
def InstOf (by_ : List (String × SurfaceTy)) : SurfaceTy → SurfaceTy → Prop
  | .hole _, _ => True
  | .var n, t => t = (match by_.lookup n with
    | some u => u
    | none => .var n)
  | .con n args, t => ∃ us, t = .con n us ∧ InstOfs by_ args us
  | .fn ps r, t => ∃ us u, t = .fn us u ∧ InstOfs by_ ps us ∧ InstOf by_ r u
  | .tuple ts, t => ∃ us, t = .tuple us ∧ InstOfs by_ ts us
def InstOfs (by_ : List (String × SurfaceTy)) : List SurfaceTy → List SurfaceTy → Prop
  | [], [] => True
  | a :: as, u :: us => InstOf by_ a u ∧ InstOfs by_ as us
  | [], _ :: _ | _ :: _, [] => False
end

section
variable (T : List TypeDecl)

/-- The declaration a constructor names: `Bool`, which the table does not hold, or the table's by name. -/
def Found (type : String) (d : TypeDecl) : Prop :=
  (type = Elab.boolDecl.name ∧ d = Elab.boolDecl) ∨ (type ≠ Elab.boolDecl.name ∧ T.find? (·.name == type) = some d)

/-- The variant `variant` of the declaration `type` at `targs`: the type it builds and its fields' types. -/
def VariantOf (type variant : String) (targs : List SurfaceTy) (t : SurfaceTy) (fields : List SurfaceTy) : Prop :=
  ∃ d v, Found T type d ∧ d.variants.find? (·.name == variant) = some v ∧ targs.length = d.params.length ∧
    t = .con d.name targs ∧ surfOfs? T targs v.tys = some fields

/-- The one variant of the declaration `type` at `targs`, as a record update reads it. -/
def RecordOf (type variant : String) (targs : List SurfaceTy) (t : SurfaceTy) (fields : List SurfaceTy) : Prop :=
  ∃ d v, Found T type d ∧ d.variants = [v] ∧ v.name = variant ∧ targs.length = d.params.length ∧
    t = .con d.name targs ∧ surfOfs? T targs v.tys = some fields

mutual
/-- The pattern matches values of `t` and binds `Δ`, in the order inference binds them. -/
def PatTy : SurfaceTy → Pat → Sc → Prop
  | t, .mk _ node, Δ => PatNodeTy t node Δ
def PatNodeTy : SurfaceTy → PatNode → Sc → Prop
  | _, .discard, Δ => Δ = []
  | t, .var n, Δ => Δ = [(n, t)]
  | t, .int _, Δ => t = .con "Int" [] ∧ Δ = []
  | t, .str _, Δ => t = .con "String" [] ∧ Δ = []
  | t, .tuple items, Δ => ∃ ts, t = .tuple ts ∧ PatsTy ts items Δ
  | t, .ctor type variant args, Δ => ∃ targs fs, VariantOf T type variant targs t fs ∧ PatsTy fs args Δ
  | t, .as p n, Δ => ∃ Δ0, PatTy t p Δ0 ∧ Δ = Δ0 ++ [(n, t)]
def PatsTy : List SurfaceTy → List Pat → Sc → Prop
  | [], [], Δ => Δ = []
  | t :: ts, p :: ps, Δ => ∃ Δ1 Δ2, PatTy t p Δ1 ∧ PatsTy ts ps Δ2 ∧ Δ = Δ1 ++ Δ2
  | [], _ :: _, _ | _ :: _, [], _ => False
end

/-- The type each operator takes its operands at, and the type it gives: `==` and `!=` take both at any one type. -/
def BinTy (op : Surface.Op2) (a t : SurfaceTy) : Prop :=
  match op with
  | .and | .or => a = .con "Bool" [] ∧ t = .con "Bool" []
  | .lt | .le | .gt | .ge => a = .con "Int" [] ∧ t = .con "Bool" []
  | .add | .sub | .mul | .div | .mod => a = .con "Int" [] ∧ t = .con "Int" []
  | .concat => a = .con "String" [] ∧ t = .con "String" []
  | .eq | .ne => t = .con "Bool" []

/-- The type each unary operator takes its operand at and gives. -/
def UnTy (op : Surface.Op1) (t : SurfaceTy) : Prop :=
  match op with
  | .not => t = .con "Bool" []
  | .neg => t = .con "Int" []

/-- The type a reference has at its type arguments: a built-in's, or the signature `sigAt` gives the global with its
type variables replaced. -/
def refO {k : Nat} (sigAt : Fin k → Option Elab.Sig) : Elab.Ref k → List SurfaceTy → SurfaceTy → Prop
  | .prim p, targs, t => targs.length = p.sig.tvars.length ∧ surfOf? T targs p.surfaceTy = some t
  | .global i, targs, t => ∃ sig, sigAt i = some sig ∧ targs.length = sig.tvars.length ∧
    InstOf (sig.tvars.zip targs) sig.ty t

/-- Each alternative's patterns match the subjects; the body sees what the first binds, as inference reads it. -/
def AltsTy (ts : List SurfaceTy) : List (List Pat) → Sc → Prop
  | [], Δ => Δ = []
  | alt :: alts, Δ => PatsTy T ts alt Δ ∧ ∀ alt' ∈ alts, ∃ Δ', PatsTy T ts alt' Δ'

variable {γ : Type} (refTy : γ → List SurfaceTy → SurfaceTy → Prop)

mutual
/-- The expression has the type `t` where the scope binds its variables, each reference having the type `refTy` gives
it at its type arguments. -/
def HasTy : Sc → Expr γ SurfaceTy → SurfaceTy → Prop
  | sc, .mk _ node, t => NodeTy sc node t
def NodeTy : Sc → Node γ SurfaceTy → SurfaceTy → Prop
  | _, .int _, t => t = .con "Int" []
  | _, .str _, t => t = .con "String" []
  | sc, .var n, t => sc.lookup n = some t
  | _, .global r targs, t => refTy r targs t
  | sc, .ctor type variant ty args, t => t = ty ∧ ∃ targs fs, VariantOf T type variant targs ty fs ∧ HasTys sc args fs
  | sc, .field r label, t => ∃ n targs d k ft, HasTy sc r (.con n targs) ∧ T.find? (·.name == n) = some d ∧
      d.accessor label = some (k, ft) ∧ targs.length = d.params.length ∧ surfOf? T targs ft = some t
  | sc, .index e k, t => ∃ ts, HasTy sc e (.tuple ts) ∧ ts[k]? = some t
  | sc, .update type variant r fs, t =>
    (∃ targs fields, RecordOf T type variant targs t fields ∧ OptsTy sc fs fields) ∧ HasTy sc r t
  | sc, .call f args, t => ∃ ps, HasTy sc f (.fn ps t) ∧ HasTys sc args ps
  | sc, .lam ps b, t => ∃ r, t = .fn (ps.map (·.2)) r ∧ HasTy (ps ++ sc) b r
  | sc, .block stmts, t => StmtsTy sc stmts t
  | sc, .case ss ty cs, t => t = ty ∧ ∃ ts, HasTys sc ss ts ∧ ClausesTy sc ts ty cs
  | sc, .list item items, t => t = .con "List" [item] ∧ EachTy sc items item
  | sc, .tuple items, t => ∃ ts, t = .tuple ts ∧ HasTys sc items ts
  | sc, .bin op l r, t => ∃ a, HasTy sc l a ∧ HasTy sc r a ∧ BinTy op a t
  | sc, .un op e, t => HasTy sc e t ∧ UnTy op t
def HasTys : Sc → List (Expr γ SurfaceTy) → List SurfaceTy → Prop
  | _, [], [] => True
  | sc, e :: es, t :: ts => HasTy sc e t ∧ HasTys sc es ts
  | _, [], _ :: _ | _, _ :: _, [] => False
def EachTy : Sc → List (Expr γ SurfaceTy) → SurfaceTy → Prop
  | _, [], _ => True
  | sc, e :: es, t => HasTy sc e t ∧ EachTy sc es t
/-- Each field a record update sets has its field's type. -/
def OptsTy : Sc → List (Option (Expr γ SurfaceTy)) → List SurfaceTy → Prop
  | _, [], [] => True
  | sc, none :: es, _ :: ts => OptsTy sc es ts
  | sc, some e :: es, t :: ts => HasTy sc e t ∧ OptsTy sc es ts
  | _, [], _ :: _ | _, _ :: _, [] => False
def StmtsTy : Sc → List (Stmt γ SurfaceTy) → SurfaceTy → Prop
  | _, [], _ => False
  | sc, [.expr e], t => HasTy sc e t
  | sc, [.let_ _ p v], t => ∃ Δ, HasTy sc v t ∧ PatTy T t p Δ
  | sc, .expr e :: s :: ss, t => ∃ u, HasTy sc e u ∧ StmtsTy (("", u) :: sc) (s :: ss) t
  | sc, .let_ _ p v :: s :: ss, t => ∃ u Δ, HasTy sc v u ∧ PatTy T u p Δ ∧ StmtsTy (Δ ++ sc) (s :: ss) t
def ClausesTy : Sc → List SurfaceTy → SurfaceTy → List (Clause γ SurfaceTy) → Prop
  | _, _, _, [] => True
  | sc, ts, r, .mk alts none b :: cs => ∃ Δ, AltsTy T ts alts Δ ∧ HasTy (Δ ++ sc) b r ∧ ClausesTy sc ts r cs
  | sc, ts, r, .mk alts (some g) b :: cs => ∃ Δ, AltsTy T ts alts Δ ∧
      HasTy (Δ ++ sc) g (.con "Bool" []) ∧ HasTy (Δ ++ sc) b r ∧ ClausesTy sc ts r cs
end

end

section Refs
variable {T : List TypeDecl} {γ δ : Type} (f : γ → δ)

mutual
/-- Each global of the expression named by `f`, at the same type arguments. -/
theorem Expr.globals_mapRefs : (e : Expr γ SurfaceTy) → (e.mapRefs f).globals = e.globals.map fun x => (f x.1, x.2)
  | .mk pos node => Node.globals_mapRefs pos node
theorem Node.globals_mapRefs (pos : Surface.At) : (n : Node γ SurfaceTy) →
    Node.globals pos (n.mapRefs f) = (Node.globals pos n).map fun x => (f x.1, x.2)
  | .int _ | .str _ | .var _ | .global .. => rfl
  | .ctor _ _ _ args | .tuple args | .list _ args => Expr.globalss_mapRefs args
  | .call g args => by
    simp only [Node.mapRefs, Node.globals, List.map_append, Expr.globals_mapRefs g, Expr.globalss_mapRefs args]
  | .field e _ | .index e _ | .un _ e | .lam _ e => Expr.globals_mapRefs e
  | .update _ _ r fs => by
    simp only [Node.mapRefs, Node.globals, List.map_append, Expr.globals_mapRefs r, Expr.globalsOpts_mapRefs fs]
  | .block stmts => Stmt.globalss_mapRefs stmts
  | .case ss _ cs => by
    simp only [Node.mapRefs, Node.globals, List.map_append, Expr.globalss_mapRefs ss, Clause.globalss_mapRefs cs]
  | .bin _ l r => by
    simp only [Node.mapRefs, Node.globals, List.map_append, Expr.globals_mapRefs l, Expr.globals_mapRefs r]
theorem Expr.globalss_mapRefs : (es : List (Expr γ SurfaceTy)) →
    Expr.globalss (Expr.mapRefss f es) = (Expr.globalss es).map fun x => (f x.1, x.2)
  | [] => rfl
  | e :: es => by
    simp only [Expr.mapRefss, Expr.globalss, List.map_append, Expr.globals_mapRefs e, Expr.globalss_mapRefs es]
theorem Expr.globalsOpts_mapRefs : (es : List (Option (Expr γ SurfaceTy))) →
    Expr.globalsOpts (Expr.mapRefOpts f es) = (Expr.globalsOpts es).map fun x => (f x.1, x.2)
  | [] => rfl
  | none :: es => Expr.globalsOpts_mapRefs es
  | some e :: es => by
    simp only [Expr.mapRefOpts, Expr.globalsOpts, List.map_append, Expr.globals_mapRefs e,
      Expr.globalsOpts_mapRefs es]
theorem Stmt.globalss_mapRefs : (ss : List (Stmt γ SurfaceTy)) →
    Stmt.globalss (Stmt.mapRefss f ss) = (Stmt.globalss ss).map fun x => (f x.1, x.2)
  | [] => rfl
  | .let_ _ _ v :: ss | .expr v :: ss => by
    simp only [Stmt.mapRefss, Stmt.globalss, List.map_append, Expr.globals_mapRefs v, Stmt.globalss_mapRefs ss]
theorem Clause.globalss_mapRefs : (cs : List (Clause γ SurfaceTy)) →
    Clause.globalss (Clause.mapRefss f cs) = (Clause.globalss cs).map fun x => (f x.1, x.2)
  | [] => rfl
  | .mk _ none b :: cs => by
    simp only [Clause.mapRefss, Clause.globalss, List.map_append, Expr.globals_mapRefs b, Clause.globalss_mapRefs cs]
  | .mk _ (some g) b :: cs => by
    simp only [Clause.mapRefss, Clause.globalss, List.map_append, Expr.globals_mapRefs g, Expr.globals_mapRefs b,
      Clause.globalss_mapRefs cs]
end

variable (refTy : δ → List SurfaceTy → SurfaceTy → Prop)

mutual
/-- The typing of an expression naming by `f` is the typing of the expression, each reference typed as `f` of it. -/
theorem HasTy.mapRefs : (sc : Sc) → (e : Expr γ SurfaceTy) → (t : SurfaceTy) →
    HasTy T refTy sc (e.mapRefs f) t ↔ HasTy T (fun r => refTy (f r)) sc e t
  | sc, .mk _ node, t => NodeTy.mapRefs sc node t
theorem NodeTy.mapRefs : (sc : Sc) → (n : Node γ SurfaceTy) → (t : SurfaceTy) →
    NodeTy T refTy sc (n.mapRefs f) t ↔ NodeTy T (fun r => refTy (f r)) sc n t
  | _, .int _, _ | _, .str _, _ | _, .var _, _ | _, .global .., _ => Iff.rfl
  | sc, .ctor _ _ _ args, t => by
    simp only [Node.mapRefs, NodeTy]
    exact and_congr Iff.rfl (exists_congr fun _ => exists_congr fun fs => and_congr Iff.rfl (HasTys.mapRefs sc args fs))
  | sc, .field r _, t => by simp only [Node.mapRefs, NodeTy, HasTy.mapRefs sc r]
  | sc, .index e _, t => by simp only [Node.mapRefs, NodeTy, HasTy.mapRefs sc e]
  | sc, .update _ _ r fs, t => by
    simp only [Node.mapRefs, NodeTy]
    exact and_congr (exists_congr fun _ => exists_congr fun fields => and_congr Iff.rfl (OptsTy.mapRefs sc fs fields))
      (HasTy.mapRefs sc r t)
  | sc, .call g args, t => by
    simp only [Node.mapRefs, NodeTy]
    exact exists_congr fun ps => and_congr (HasTy.mapRefs sc g _) (HasTys.mapRefs sc args ps)
  | sc, .lam ps b, t => by simp only [Node.mapRefs, NodeTy, HasTy.mapRefs (ps ++ sc) b]
  | sc, .block stmts, t => StmtsTy.mapRefs sc stmts t
  | sc, .case ss _ cs, t => by
    simp only [Node.mapRefs, NodeTy, HasTys.mapRefs sc ss, ClausesTy.mapRefs sc _ _ cs]
  | sc, .list item items, t => by simp only [Node.mapRefs, NodeTy, EachTy.mapRefs sc items item]
  | sc, .tuple items, t => by simp only [Node.mapRefs, NodeTy, HasTys.mapRefs sc items]
  | sc, .bin _ l r, t => exists_congr fun a => and_congr (HasTy.mapRefs sc l a) (and_congr (HasTy.mapRefs sc r a) Iff.rfl)
  | sc, .un _ e, t => and_congr (HasTy.mapRefs sc e t) Iff.rfl
theorem HasTys.mapRefs : (sc : Sc) → (es : List (Expr γ SurfaceTy)) → (ts : List SurfaceTy) →
    HasTys T refTy sc (Expr.mapRefss f es) ts ↔ HasTys T (fun r => refTy (f r)) sc es ts
  | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => Iff.rfl
  | sc, e :: es, t :: ts => and_congr (HasTy.mapRefs sc e t) (HasTys.mapRefs sc es ts)
theorem EachTy.mapRefs : (sc : Sc) → (es : List (Expr γ SurfaceTy)) → (t : SurfaceTy) →
    EachTy T refTy sc (Expr.mapRefss f es) t ↔ EachTy T (fun r => refTy (f r)) sc es t
  | _, [], _ => Iff.rfl
  | sc, e :: es, t => and_congr (HasTy.mapRefs sc e t) (EachTy.mapRefs sc es t)
theorem OptsTy.mapRefs : (sc : Sc) → (es : List (Option (Expr γ SurfaceTy))) → (ts : List SurfaceTy) →
    OptsTy T refTy sc (Expr.mapRefOpts f es) ts ↔ OptsTy T (fun r => refTy (f r)) sc es ts
  | _, [], [] | _, [], _ :: _ | _, none :: _, [] | _, some _ :: _, [] => Iff.rfl
  | sc, none :: es, _ :: ts => OptsTy.mapRefs sc es ts
  | sc, some e :: es, t :: ts => and_congr (HasTy.mapRefs sc e t) (OptsTy.mapRefs sc es ts)
theorem StmtsTy.mapRefs : (sc : Sc) → (ss : List (Stmt γ SurfaceTy)) → (t : SurfaceTy) →
    StmtsTy T refTy sc (Stmt.mapRefss f ss) t ↔ StmtsTy T (fun r => refTy (f r)) sc ss t
  | _, [], _ => Iff.rfl
  | sc, [.expr e], t => HasTy.mapRefs sc e t
  | sc, [.let_ _ _ v], t => by simp only [Stmt.mapRefss, StmtsTy, HasTy.mapRefs sc v]
  | sc, .expr e :: .expr e' :: ss, t => by
    simp only [Stmt.mapRefss, StmtsTy]
    exact exists_congr fun u => and_congr (HasTy.mapRefs sc e u) (StmtsTy.mapRefs _ (.expr e' :: ss) t)
  | sc, .expr e :: .let_ q p e' :: ss, t => by
    simp only [Stmt.mapRefss, StmtsTy]
    exact exists_congr fun u => and_congr (HasTy.mapRefs sc e u) (StmtsTy.mapRefs _ (.let_ q p e' :: ss) t)
  | sc, .let_ _ _ v :: .expr e' :: ss, t => by
    simp only [Stmt.mapRefss, StmtsTy]
    exact exists_congr fun u => exists_congr fun Δ => and_congr (HasTy.mapRefs sc v u)
      (and_congr Iff.rfl (StmtsTy.mapRefs _ (.expr e' :: ss) t))
  | sc, .let_ _ _ v :: .let_ q p e' :: ss, t => by
    simp only [Stmt.mapRefss, StmtsTy]
    exact exists_congr fun u => exists_congr fun Δ => and_congr (HasTy.mapRefs sc v u)
      (and_congr Iff.rfl (StmtsTy.mapRefs _ (.let_ q p e' :: ss) t))
theorem ClausesTy.mapRefs : (sc : Sc) → (ts : List SurfaceTy) → (r : SurfaceTy) → (cs : List (Clause γ SurfaceTy)) →
    ClausesTy T refTy sc ts r (Clause.mapRefss f cs) ↔ ClausesTy T (fun r => refTy (f r)) sc ts r cs
  | _, _, _, [] => Iff.rfl
  | sc, ts, r, .mk _ none b :: cs => exists_congr fun Δ =>
    and_congr Iff.rfl (and_congr (HasTy.mapRefs (Δ ++ sc) b r) (ClausesTy.mapRefs sc ts r cs))
  | sc, ts, r, .mk _ (some g) b :: cs => exists_congr fun Δ =>
    and_congr Iff.rfl (and_congr (HasTy.mapRefs (Δ ++ sc) g _)
      (and_congr (HasTy.mapRefs (Δ ++ sc) b r) (ClausesTy.mapRefs sc ts r cs)))
end

/-- Each reference of `gs` that `refTy` types at a type `refTy'` types at it too. -/
def RefsMono {ε : Type} (refTy refTy' : ε → List SurfaceTy → SurfaceTy → Prop) (gs : List (ε × Surface.At × List SurfaceTy)) :
    Prop :=
  ∀ x ∈ gs, ∀ s, refTy x.1 x.2.2 s → refTy' x.1 x.2.2 s

section Mono
variable {refTy refTy' : γ → List SurfaceTy → SurfaceTy → Prop}

theorem RefsMono.left {a b : List (γ × Surface.At × List SurfaceTy)} (h : RefsMono refTy refTy' (a ++ b)) :
    RefsMono refTy refTy' a := fun x hx => h x (List.mem_append_left _ hx)

theorem RefsMono.right {a b : List (γ × Surface.At × List SurfaceTy)} (h : RefsMono refTy refTy' (a ++ b)) :
    RefsMono refTy refTy' b := fun x hx => h x (List.mem_append_right _ hx)

mutual
/-- An expression keeps its typing when each reference it names keeps its type. -/
theorem HasTy.mono : (sc : Sc) → (e : Expr γ SurfaceTy) → (t : SurfaceTy) → RefsMono refTy refTy' e.globals →
    HasTy T refTy sc e t → HasTy T refTy' sc e t
  | sc, .mk pos node, t, hg, h => NodeTy.mono sc pos node t hg h
theorem NodeTy.mono : (sc : Sc) → (pos : Surface.At) → (n : Node γ SurfaceTy) → (t : SurfaceTy) →
    RefsMono refTy refTy' (Node.globals pos n) → NodeTy T refTy sc n t → NodeTy T refTy' sc n t
  | _, _, .int _, _, _, h | _, _, .str _, _, _, h | _, _, .var _, _, _, h => h
  | _, pos, .global r targs, t, hg, h => hg (r, pos, targs) (by simp [Node.globals]) t h
  | sc, _, .ctor _ _ _ args, _, hg, ⟨ht, targs, fs, hv, ha⟩ => ⟨ht, targs, fs, hv, HasTys.mono sc args fs hg ha⟩
  | sc, _, .field r _, _, hg, ⟨n, targs, d, k, ft, hr, rest⟩ => ⟨n, targs, d, k, ft, HasTy.mono sc r _ hg hr, rest⟩
  | sc, _, .index e _, _, hg, ⟨ts, he, hk⟩ => ⟨ts, HasTy.mono sc e _ hg he, hk⟩
  | sc, _, .update _ _ r fs, t, hg, ⟨⟨targs, fields, hro, ho⟩, hr⟩ =>
    ⟨⟨targs, fields, hro, OptsTy.mono sc fs fields (RefsMono.right hg) ho⟩, HasTy.mono sc r t (RefsMono.left hg) hr⟩
  | sc, _, .call g args, t, hg, ⟨ps, hf, ha⟩ =>
    ⟨ps, HasTy.mono sc g _ (RefsMono.left hg) hf, HasTys.mono sc args ps (RefsMono.right hg) ha⟩
  | sc, _, .lam ps b, _, hg, ⟨r, ht, hb⟩ => ⟨r, ht, HasTy.mono (ps ++ sc) b r hg hb⟩
  | sc, _, .block stmts, t, hg, h => StmtsTy.mono sc stmts t hg h
  | sc, _, .case ss _ cs, _, hg, ⟨ht, ts, hss, hcs⟩ =>
    ⟨ht, ts, HasTys.mono sc ss ts (RefsMono.left hg) hss, ClausesTy.mono sc ts _ cs (RefsMono.right hg) hcs⟩
  | sc, _, .list item items, _, hg, ⟨ht, hi⟩ => ⟨ht, EachTy.mono sc items item hg hi⟩
  | sc, _, .tuple items, _, hg, ⟨ts, ht, hi⟩ => ⟨ts, ht, HasTys.mono sc items ts hg hi⟩
  | sc, _, .bin _ l r, _, hg, ⟨a, hl, hr, ho⟩ =>
    ⟨a, HasTy.mono sc l a (RefsMono.left hg) hl, HasTy.mono sc r a (RefsMono.right hg) hr, ho⟩
  | sc, _, .un _ e, t, hg, ⟨ha, ho⟩ => ⟨HasTy.mono sc e t hg ha, ho⟩
theorem HasTys.mono : (sc : Sc) → (es : List (Expr γ SurfaceTy)) → (ts : List SurfaceTy) →
    RefsMono refTy refTy' (Expr.globalss es) → HasTys T refTy sc es ts → HasTys T refTy' sc es ts
  | _, [], [], _, h => h
  | sc, e :: es, t :: ts, hg, h => ⟨HasTy.mono sc e t (RefsMono.left hg) h.1, HasTys.mono sc es ts (RefsMono.right hg) h.2⟩
theorem EachTy.mono : (sc : Sc) → (es : List (Expr γ SurfaceTy)) → (t : SurfaceTy) →
    RefsMono refTy refTy' (Expr.globalss es) → EachTy T refTy sc es t → EachTy T refTy' sc es t
  | _, [], _, _, h => h
  | sc, e :: es, t, hg, ⟨hu, h⟩ => ⟨HasTy.mono sc e t (RefsMono.left hg) hu, EachTy.mono sc es t (RefsMono.right hg) h⟩
theorem OptsTy.mono : (sc : Sc) → (es : List (Option (Expr γ SurfaceTy))) → (ts : List SurfaceTy) →
    RefsMono refTy refTy' (Expr.globalsOpts es) → OptsTy T refTy sc es ts → OptsTy T refTy' sc es ts
  | _, [], [], _, h => h
  | sc, none :: es, _ :: ts, hg, h => OptsTy.mono sc es ts hg h
  | sc, some e :: es, t :: ts, hg, ⟨hu, h⟩ =>
    ⟨HasTy.mono sc e t (RefsMono.left hg) hu, OptsTy.mono sc es ts (RefsMono.right hg) h⟩
theorem StmtsTy.mono : (sc : Sc) → (ss : List (Stmt γ SurfaceTy)) → (t : SurfaceTy) →
    RefsMono refTy refTy' (Stmt.globalss ss) → StmtsTy T refTy sc ss t → StmtsTy T refTy' sc ss t
  | _, [], _, _, h => h
  | sc, [.expr e], t, hg, h => HasTy.mono sc e t (RefsMono.left hg) h
  | sc, [.let_ _ _ v], t, hg, ⟨Δ, hv, hp⟩ => ⟨Δ, HasTy.mono sc v t (RefsMono.left hg) hv, hp⟩
  | sc, .expr e :: s :: ss, t, hg, ⟨u, he, hr⟩ =>
    ⟨u, HasTy.mono sc e u (RefsMono.left hg) he, StmtsTy.mono _ (s :: ss) t (RefsMono.right hg) hr⟩
  | sc, .let_ _ _ v :: s :: ss, t, hg, ⟨u, Δ, hv, hp, hr⟩ =>
    ⟨u, Δ, HasTy.mono sc v u (RefsMono.left hg) hv, hp, StmtsTy.mono _ (s :: ss) t (RefsMono.right hg) hr⟩
theorem ClausesTy.mono : (sc : Sc) → (ts : List SurfaceTy) → (r : SurfaceTy) → (cs : List (Clause γ SurfaceTy)) →
    RefsMono refTy refTy' (Clause.globalss cs) → ClausesTy T refTy sc ts r cs → ClausesTy T refTy' sc ts r cs
  | _, _, _, [], _, h => h
  | sc, ts, r, .mk _ none b :: cs, hg, ⟨Δ, ha, hb, hcs⟩ =>
    ⟨Δ, ha, HasTy.mono (Δ ++ sc) b r (RefsMono.left hg) hb, ClausesTy.mono sc ts r cs (RefsMono.right hg) hcs⟩
  | sc, ts, r, .mk _ (some g) b :: cs, hg, ⟨Δ, ha, hgd, hb, hcs⟩ =>
    ⟨Δ, ha, HasTy.mono (Δ ++ sc) g _ (RefsMono.left (RefsMono.left hg)) hgd,
      HasTy.mono (Δ ++ sc) b r (RefsMono.right (RefsMono.left hg)) hb, ClausesTy.mono sc ts r cs (RefsMono.right hg) hcs⟩
end

end Mono

end Refs

section Refs
variable {T : List TypeDecl} {γ : Type} {refTy : γ → List SurfaceTy → SurfaceTy → Prop}

/-- Each reference of `gs` has a type at its type arguments. -/
def RefsTyped (refTy : γ → List SurfaceTy → SurfaceTy → Prop) (gs : List (γ × Surface.At × List SurfaceTy)) : Prop :=
  ∀ x ∈ gs, ∃ s, refTy x.1 x.2.2 s

theorem RefsTyped.append {a b : List (γ × Surface.At × List SurfaceTy)} (ha : RefsTyped refTy a)
    (hb : RefsTyped refTy b) : RefsTyped refTy (a ++ b) := fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)

mutual
/-- Each reference of a typed expression has a type at its type arguments. -/
theorem HasTy.refs : (sc : Sc) → (e : Expr γ SurfaceTy) → (t : SurfaceTy) → HasTy T refTy sc e t →
    RefsTyped refTy e.globals
  | sc, .mk pos node, t, h => NodeTy.refs sc pos node t h
theorem NodeTy.refs : (sc : Sc) → (pos : Surface.At) → (n : Node γ SurfaceTy) → (t : SurfaceTy) →
    NodeTy T refTy sc n t → RefsTyped refTy (Node.globals pos n)
  | _, _, .int _, _, _ | _, _, .str _, _, _ | _, _, .var _, _, _ => fun _ h => nomatch h
  | _, _, .global _ _, t, h => fun x hx => by
    simp only [Node.globals, List.mem_singleton] at hx; subst hx; exact ⟨t, h⟩
  | sc, _, .ctor _ _ _ args, _, ⟨_, _, fs, _, ha⟩ => HasTys.refs sc args fs ha
  | sc, _, .field r _, _, ⟨_, _, _, _, _, hr, _⟩ => HasTy.refs sc r _ hr
  | sc, _, .index e _, _, ⟨_, he, _⟩ => HasTy.refs sc e _ he
  | sc, _, .update _ _ r fs, t, ⟨⟨_, fields, _, ho⟩, hr⟩ => (HasTy.refs sc r t hr).append (OptsTy.refs sc fs fields ho)
  | sc, _, .call g args, _, ⟨ps, hf, ha⟩ => (HasTy.refs sc g _ hf).append (HasTys.refs sc args ps ha)
  | sc, _, .lam ps b, _, ⟨r, _, hb⟩ => HasTy.refs (ps ++ sc) b r hb
  | sc, _, .block stmts, t, h => StmtsTy.refs sc stmts t h
  | sc, _, .case ss ty cs, _, ⟨_, ts, hss, hcs⟩ => (HasTys.refs sc ss ts hss).append (ClausesTy.refs sc ts ty cs hcs)
  | sc, _, .list item items, _, ⟨_, hi⟩ => EachTy.refs sc items item hi
  | sc, _, .tuple items, _, ⟨ts, _, hi⟩ => HasTys.refs sc items ts hi
  | sc, _, .bin _ l r, _, ⟨a, hl, hr, _⟩ => (HasTy.refs sc l a hl).append (HasTy.refs sc r a hr)
  | sc, _, .un _ e, t, ⟨ha, _⟩ => HasTy.refs sc e t ha
theorem HasTys.refs : (sc : Sc) → (es : List (Expr γ SurfaceTy)) → (ts : List SurfaceTy) →
    HasTys T refTy sc es ts → RefsTyped refTy (Expr.globalss es)
  | _, [], _, _ => fun _ h => nomatch h
  | sc, e :: es, t :: ts, h => (HasTy.refs sc e t h.1).append (HasTys.refs sc es ts h.2)
theorem EachTy.refs : (sc : Sc) → (es : List (Expr γ SurfaceTy)) → (t : SurfaceTy) →
    EachTy T refTy sc es t → RefsTyped refTy (Expr.globalss es)
  | _, [], _, _ => fun _ h => nomatch h
  | sc, e :: es, t, ⟨hu, h⟩ => (HasTy.refs sc e t hu).append (EachTy.refs sc es t h)
theorem OptsTy.refs : (sc : Sc) → (es : List (Option (Expr γ SurfaceTy))) → (ts : List SurfaceTy) →
    OptsTy T refTy sc es ts → RefsTyped refTy (Expr.globalsOpts es)
  | _, [], _, _ => fun _ h => nomatch h
  | sc, none :: es, _ :: ts, h => OptsTy.refs sc es ts h
  | sc, some e :: es, t :: ts, ⟨hu, h⟩ => (HasTy.refs sc e t hu).append (OptsTy.refs sc es ts h)
theorem StmtsTy.refs : (sc : Sc) → (ss : List (Stmt γ SurfaceTy)) → (t : SurfaceTy) →
    StmtsTy T refTy sc ss t → RefsTyped refTy (Stmt.globalss ss)
  | _, [], _, h => h.elim
  | sc, [.expr e], t, h => by simpa [Stmt.globalss] using HasTy.refs sc e t h
  | sc, [.let_ _ _ v], t, ⟨_, hv, _⟩ => by simpa [Stmt.globalss] using HasTy.refs sc v t hv
  | sc, .expr e :: s :: ss, t, ⟨u, he, hr⟩ => (HasTy.refs sc e u he).append (StmtsTy.refs _ (s :: ss) t hr)
  | sc, .let_ _ _ v :: s :: ss, t, ⟨u, _, hv, _, hr⟩ => (HasTy.refs sc v u hv).append (StmtsTy.refs _ (s :: ss) t hr)
theorem ClausesTy.refs : (sc : Sc) → (ts : List SurfaceTy) → (r : SurfaceTy) → (cs : List (Clause γ SurfaceTy)) →
    ClausesTy T refTy sc ts r cs → RefsTyped refTy (Clause.globalss cs)
  | _, _, _, [], _ => fun _ h => nomatch h
  | sc, ts, r, .mk _ none b :: cs, ⟨Δ, _, hb, hcs⟩ => (HasTy.refs (Δ ++ sc) b r hb).append (ClausesTy.refs sc ts r cs hcs)
  | sc, ts, r, .mk _ (some g) b :: cs, ⟨Δ, _, hgd, hb, hcs⟩ =>
    ((HasTy.refs (Δ ++ sc) g _ hgd).append (HasTy.refs (Δ ++ sc) b r hb)).append (ClausesTy.refs sc ts r cs hcs)
end

end Refs

end Typed

end Tazuna.Ir
