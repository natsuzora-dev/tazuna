import Tazuna.Ir.Table
import Tazuna.Ir.Typed

/-! The typing inference proves of the body it settles, in the settled types themselves: what each node's type is
given its parts' types, its variables' types and what its references name. The elaborator reads it to build each node
from its parts without checking that their types fit. -/

namespace Tazuna.Ir

mutual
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
`none` when it names a parameter `args` lacks. -/
def surfOf? (args : List SurfaceTy) : Ty → Option SurfaceTy
  | .int => some (.con "Int" [])
  | .str => some (.con "String" [])
  | .bool => some (.con "Bool" [])
  | .list t => return .con "List" [← surfOf? args t]
  | .adt i as => do
    return .con i.text (← surfOfs? args as)
  | .dsl .closure [u] => surfOf? args u
  | .dsl .requestClosure [u] => surfOf? args u
  | .dsl k as => return .con (DslModule.tazuna.name ++ "." ++ k.name) (← surfOfs? args as)
  | .bag a => return .con Opaque.bag.type.qualified [← surfOf? args a]
  | .table k v => return .con Opaque.table.type.qualified [← surfOf? args k, ← surfOf? args v]
  | .point .day => some (.con Opaque.date.type.qualified [])
  | .point .ms => some (.con Opaque.instant.type.qualified [])
  | .span => some (.con Opaque.duration.type.qualified [])
  | .id => some (.con Opaque.id.type.qualified [])
  | .tuple ts => return .tuple (← surfOfs? args ts)
  | .fn ps r => return .fn (← surfOfs? args ps) (← surfOf? args r)
  | .param k => args[k]?
def surfOfs? (args : List SurfaceTy) : List Ty → Option (List SurfaceTy)
  | [] => some []
  | t :: ts => return (← surfOf? args t) :: (← surfOfs? args ts)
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
variable {α : Type} (T : TypeTable)

/-- The declaration a constructor names: `Bool`, which the table does not hold, or the table's by name. -/
def Found (type : String) (d : TypeDecl) : Prop :=
  (type = Elab.boolName ∧ d = Elab.boolDecl) ∨ ∃ n : TypeName, n.text = type ∧ T.decl n = some d

def VariantOf (type variant : String) (targs : List SurfaceTy) (t : SurfaceTy) (fields : List SurfaceTy) : Prop :=
  ∃ d v, Found T type d ∧ d.variants.find? (·.name == variant) = some v ∧ targs.length = d.params.length ∧
    t = .con type targs ∧ surfOfs? targs v.tys = some fields

def RecordOf (type variant : String) (targs : List SurfaceTy) (t : SurfaceTy) (fields : List SurfaceTy) : Prop :=
  ∃ d v, Found T type d ∧ d.variants = [v] ∧ v.name = variant ∧ targs.length = d.params.length ∧
    t = .con type targs ∧ surfOfs? targs v.tys = some fields

mutual
/-- The pattern matches values of `t` and binds `Δ`, in the order inference binds them. -/
def PatTy : SurfaceTy → Pat α → Sc → Prop
  | t, .mk _ node, Δ => PatNodeTy t node Δ
def PatNodeTy : SurfaceTy → PatNode α → Sc → Prop
  | _, .discard, Δ => Δ = []
  | t, .var n, Δ => Δ = [(n, t)]
  | t, .int _, Δ => t = .con "Int" [] ∧ Δ = []
  | t, .str _, Δ => t = .con "String" [] ∧ Δ = []
  | t, .tuple items, Δ => ∃ ts, t = .tuple ts ∧ PatsTy ts items Δ
  | t, .ctor type variant args, Δ => ∃ targs fs, VariantOf T type variant targs t fs ∧ PatsTy fs args Δ
  | t, .as p n, Δ => ∃ Δ0, PatTy t p Δ0 ∧ Δ = Δ0 ++ [(n, t)]
def PatsTy : List SurfaceTy → List (Pat α) → Sc → Prop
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

def UnTy (op : Surface.Op1) (t : SurfaceTy) : Prop :=
  match op with
  | .not => t = .con "Bool" []
  | .neg => t = .con "Int" []

def refO {k : Nat} (sigAt : Fin k → Option Elab.Sig) : Elab.Ref k → List SurfaceTy → SurfaceTy → Prop
  | .prim p, targs, t => targs.length = p.sig.tvars.length ∧ surfOf? targs p.ty = some t
  | .global i, targs, t => ∃ sig, sigAt i = some sig ∧ targs.length = sig.tvars.length ∧
    InstOf (sig.tvars.zip targs) sig.ty t

/-- Each alternative's patterns match the subjects; the body sees what the first binds, as inference reads it. -/
def AltsTy (ts : List SurfaceTy) : List (List (Pat α)) → Sc → Prop
  | [], Δ => Δ = []
  | alt :: alts, Δ => PatsTy T ts alt Δ ∧ ∀ alt' ∈ alts, ∃ Δ', PatsTy T ts alt' Δ'

variable {γ : Type} (refTy : γ → List SurfaceTy → SurfaceTy → Prop)

mutual
def HasTy : Sc → Expr α γ SurfaceTy → SurfaceTy → Prop
  | sc, .mk _ node, t => NodeTy sc node t
def NodeTy : Sc → Node α γ SurfaceTy → SurfaceTy → Prop
  | _, .int _, t => t = .con "Int" []
  | _, .str _, t => t = .con "String" []
  | sc, .var n, t => sc.lookup n = some t
  | _, .global r targs, t => refTy r targs t
  | sc, .ctor type variant ty args, t => t = ty ∧ ∃ targs fs, VariantOf T type variant targs ty fs ∧ HasTys sc args fs
  | sc, .field r label, t => ∃ (n : TypeName) (targs : List SurfaceTy) (d : TypeDecl) (k : Nat) (ft : Ty), HasTy sc r (.con n.text targs) ∧ T.decl n = some d ∧
      d.accessor label = some (k, ft) ∧ targs.length = d.params.length ∧ surfOf? targs ft = some t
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
def HasTys : Sc → List (Expr α γ SurfaceTy) → List SurfaceTy → Prop
  | _, [], [] => True
  | sc, e :: es, t :: ts => HasTy sc e t ∧ HasTys sc es ts
  | _, [], _ :: _ | _, _ :: _, [] => False
def EachTy : Sc → List (Expr α γ SurfaceTy) → SurfaceTy → Prop
  | _, [], _ => True
  | sc, e :: es, t => HasTy sc e t ∧ EachTy sc es t
def OptsTy : Sc → List (Option (Expr α γ SurfaceTy)) → List SurfaceTy → Prop
  | _, [], [] => True
  | sc, none :: es, _ :: ts => OptsTy sc es ts
  | sc, some e :: es, t :: ts => HasTy sc e t ∧ OptsTy sc es ts
  | _, [], _ :: _ | _, _ :: _, [] => False
def StmtsTy : Sc → List (Stmt α γ SurfaceTy) → SurfaceTy → Prop
  | _, [], _ => False
  | sc, [.expr e], t => HasTy sc e t
  | sc, [.let_ _ p v], t => ∃ Δ, HasTy sc v t ∧ PatTy T t p Δ
  | sc, .expr e :: s :: ss, t => ∃ u, HasTy sc e u ∧ StmtsTy (("", u) :: sc) (s :: ss) t
  | sc, .let_ _ p v :: s :: ss, t => ∃ u Δ, HasTy sc v u ∧ PatTy T u p Δ ∧ StmtsTy (Δ ++ sc) (s :: ss) t
def ClausesTy : Sc → List SurfaceTy → SurfaceTy → List (Clause α γ SurfaceTy) → Prop
  | _, _, _, [] => True
  | sc, ts, r, .mk alts none b :: cs => ∃ Δ, AltsTy T ts alts Δ ∧ HasTy (Δ ++ sc) b r ∧ ClausesTy sc ts r cs
  | sc, ts, r, .mk alts (some g) b :: cs => ∃ Δ, AltsTy T ts alts Δ ∧
      HasTy (Δ ++ sc) g (.con "Bool" []) ∧ HasTy (Δ ++ sc) b r ∧ ClausesTy sc ts r cs
end

end

end Typed

end Tazuna.Ir
