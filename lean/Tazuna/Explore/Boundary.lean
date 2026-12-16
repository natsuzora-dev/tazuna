import Tazuna.Explore.Inputs
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Semantics.Rules

namespace Tazuna.Explore

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

inductive Cmp where
  | lt | le | gt | ge | eq | ne
deriving DecidableEq

def Cmp.flip : Cmp → Cmp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .eq => .eq
  | .ne => .ne

def _root_.Tazuna.Ir.BinOp.cmp? {a b c : Ty} : BinOp T a b c → Option Cmp
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .eq _ => some .eq
  | .ne _ => some .ne
  | .add | .sub | .mul | .div | .mod | .and | .or | .concat => none

structure Limit where
  cmp : Cmp
  lit : Lit

def Limit.ints (l : Limit) : List Int :=
  match l.lit with
  | .int c => match l.cmp with
    | .lt | .ge => [c - 1, c]
    | .le | .gt | .eq | .ne => [c, c + 1]
  | .str _ => []

def Limit.strs (l : Limit) : List Str :=
  match l.lit with
  | .str s => [s]
  | .int _ => []

inductive Src where
  | place (p : Place)
  | param (j : Nat)
deriving DecidableEq

def fieldSrc (here : Option Src) (i k : Nat) : Option Src :=
  if i == PreludeTy.commandContext.index || i == PreludeTy.queryContext.index then
    if k == 2 then some (.place .payload) else none
  else if i < PreludeTy.all.length then here
  else some (.place (.field i k))

def itemSrc (here : Option Src) (decl : Option Nat) (k : Nat) : Option Src :=
  match decl with
  | some i => fieldSrc here i k
  | none => here

def noSrcs (ts : List Ty) : GlobalTable (Option Src) ts := GlobalTable.ofFn (fun _ => none) ts

def paramSrcs (ps : List Ty) : GlobalTable (Option Src) ps := GlobalTable.ofFn (fun j => some (.param j)) ps

def bindParams (args : List (Option Src)) (ls : List (Src × Limit)) : List (Src × Limit) :=
  ls.filterMap fun (s, l) => match s with
    | .place p => some (.place p, l)
    | .param j => (args[j]?).join.map (·, l)

def placesOnly (ls : List (Src × Limit)) : List (Src × Limit) := bindParams [] ls

end Tazuna.Explore

namespace Tazuna.Ir

variable {T : List TypeDecl}

open Tazuna.Explore

mutual
def Pat.srcs {t : Ty} {Δ : List Ty} (here : Option Src) : Pat T t Δ → GlobalTable (Option Src) Δ
  | .wild | .int _ | .str _ | .bool _ => ()
  | .bind => (here, ())
  | .tuple ps => Pats.srcs here none 0 ps
  | .ctor (i := i) _ ps => Pats.srcs here (some i) 0 ps
  | .as p => (Pat.srcs here p).append (here, ())
def Pats.srcs {ts Δ : List Ty} (here : Option Src) (decl : Option Nat) (k : Nat) :
    Pats T ts Δ → GlobalTable (Option Src) Δ
  | .nil => ()
  | .cons p ps => (Pat.srcs (itemSrc here decl k) p).append (Pats.srcs here decl (k + 1) ps)
end

mutual
def Pat.limits {t : Ty} {Δ : List Ty} (here : Option Src) : Pat T t Δ → List (Src × Limit)
  | .int n => (here.map fun s => (s, ⟨.eq, .int n⟩)).toList
  | .str s => (here.map fun x => (x, ⟨.eq, .str s⟩)).toList
  | .wild | .bind | .bool _ => []
  | .tuple ps => Pats.limits here none 0 ps
  | .ctor (i := i) _ ps => Pats.limits here (some i) 0 ps
  | .as p => Pat.limits here p
def Pats.limits {ts Δ : List Ty} (here : Option Src) (decl : Option Nat) (k : Nat) :
    Pats T ts Δ → List (Src × Limit)
  | .nil => []
  | .cons p ps => Pat.limits (itemSrc here decl k) p ++ Pats.limits here decl (k + 1) ps
end

section
variable {G : List Ty}

def ExprAt.src {Γ : List Ty} {t : Ty} (env : GlobalTable (Option Src) Γ) : Expr T G Γ t → Option Src
  | .var v => v.entry env
  | .field (i := i) _ k _ e _ => fieldSrc (e.src env) i k
  | .index e _ _ => e.src env
  | _ => none

def ExprsAt.srcs {Γ : List Ty} (env : GlobalTable (Option Src) Γ) : {ts : List Ty} → Exprs T G Γ ts → List (Option Src)
  | _, .nil => []
  | _, .cons e es => e.src env :: ExprsAt.srcs env es

def comparedLimits {Γ : List Ty} {a b c : Ty} (tbl : GlobalTable Arg G) (env : GlobalTable (Option Src) Γ) (op : BinOp T a b c)
    (l : Expr T G Γ a) (r : Expr T G Γ b) : List (Src × Limit) :=
  match op.cmp?, l.litArg? tbl, r.litArg? tbl, l.src env, r.src env with
  | some o, none, some x, some s, _ => [(s, ⟨o, x⟩)]
  | some o, some x, none, _, some s => [(s, ⟨o.flip, x⟩)]
  | _, _, _, _, _ => []

mutual
def ExprAt.limits (tbl : GlobalTable Arg G) (sums : GlobalTable (List (Src × Limit)) G) {Γ : List Ty} {t : Ty}
    (env : GlobalTable (Option Src) Γ) : Expr T G Γ t → List (Src × Limit)
  | .bin op l r _ => comparedLimits tbl env op l r ++ ExprAt.limits tbl sums env l ++ ExprAt.limits tbl sums env r
  | .ctor _ es _ | .tuple es _ => ExprsAt.limits tbl sums env es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e => ExprAt.limits tbl sums env e
  | .lam (ps := ps) e => ExprAt.limits tbl sums ((noSrcs ps).append env) e
  | .update _ e p _ => ExprAt.limits tbl sums env e ++ PatchAt.limits tbl sums env p
  | .call (.global v) args => bindParams (ExprsAt.srcs env args) (v.entry sums) ++ ExprsAt.limits tbl sums env args
  | .call f args => ExprAt.limits tbl sums env f ++ ExprsAt.limits tbl sums env args
  | .let_ e body => ExprAt.limits tbl sums env e ++ ExprAt.limits tbl sums (show GlobalTable _ (_ :: _) from (e.src env, env)) body
  | .case e cs _ _ => ExprAt.limits tbl sums env e ++ ClausesAt.limits tbl sums env (e.src env) cs
  | .list items _ => ItemsAt.limits tbl sums env items
  | .close (Γ' := Γ') _ cenv _ _ _ body | .closeRequest (Γ' := Γ') _ cenv _ _ _ _ body =>
    ExprsAt.limits tbl sums env cenv ++ ExprAt.limits tbl sums (noSrcs Γ') body
  | .global v => placesOnly (v.entry sums)
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => []
def ExprsAt.limits (tbl : GlobalTable Arg G) (sums : GlobalTable (List (Src × Limit)) G) {Γ : List Ty} {ts : List Ty}
    (env : GlobalTable (Option Src) Γ) : Exprs T G Γ ts → List (Src × Limit)
  | .nil => []
  | .cons e es => ExprAt.limits tbl sums env e ++ ExprsAt.limits tbl sums env es
def ItemsAt.limits (tbl : GlobalTable Arg G) (sums : GlobalTable (List (Src × Limit)) G) {Γ : List Ty} {t : Ty}
    (env : GlobalTable (Option Src) Γ) : Items T G Γ t → List (Src × Limit)
  | .nil => []
  | .cons e es => ExprAt.limits tbl sums env e ++ ItemsAt.limits tbl sums env es
def PatchAt.limits (tbl : GlobalTable Arg G) (sums : GlobalTable (List (Src × Limit)) G) {Γ : List Ty} {ts : List Ty}
    (env : GlobalTable (Option Src) Γ) : Patch T G Γ ts → List (Src × Limit)
  | .nil => []
  | .keep rest => PatchAt.limits tbl sums env rest
  | .set e rest => ExprAt.limits tbl sums env e ++ PatchAt.limits tbl sums env rest
def ClausesAt.limits (tbl : GlobalTable Arg G) (sums : GlobalTable (List (Src × Limit)) G) {Γ : List Ty} {t r : Ty} {sh : List Shape}
    {ne : Bool} (env : GlobalTable (Option Src) Γ) (here : Option Src) : Clauses T G Γ t r sh ne → List (Src × Limit)
  | .nil => []
  | .cons p body rest =>
    p.limits here ++ ExprAt.limits tbl sums ((p.srcs here).append env) body ++ ClausesAt.limits tbl sums env here rest
  | .guarded p g body rest =>
    p.limits here ++ ExprAt.limits tbl sums ((p.srcs here).append env) g ++
      ExprAt.limits tbl sums ((p.srcs here).append env) body ++
      ClausesAt.limits tbl sums env here rest
end

def ExprAt.funLimits (tbl : GlobalTable Arg G) (sums : GlobalTable (List (Src × Limit)) G) {Γ : List Ty} {t : Ty}
    (param : (ps : List Ty) → GlobalTable (Option Src) ps) : Expr T G Γ t → List (Src × Limit)
  | .lam (ps := ps) e => e.limits tbl sums ((param ps).append (noSrcs Γ))
  | e => e.limits tbl sums (noSrcs Γ)

end

def Defs.limitTables : {G : List Ty} → Defs T G → GlobalTable Arg G × GlobalTable (List (Src × Limit)) G
  | _, .nil => ((), ())
  | _, .snoc defs _ body =>
    let (args, sums) := defs.limitTables
    ((body.constArg args, args), (body.funLimits args sums paramSrcs, sums))

end Tazuna.Ir

namespace Tazuna.Explore

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

def ruleLimits {t : Ty} (param : Option Src) (f : Fun T t) : List (Place × Limit) :=
  let (args, sums) := f.source.defs.limitTables
  (f.source.body.funLimits args sums (GlobalTable.ofFn fun _ => param)).filterMap fun (s, l) =>
    match s with
    | .place p => some (p, l)
    | .param _ => none

def kindLimits (v : ServiceV T) : List (DeclKind × String × List (Place × Limit)) :=
  v.commands.map (fun x =>
      (.command, x.name, x.validates.flatMap (ruleLimits (some (.place .payload)) ·.holds) ++ ruleLimits none x.decide)) ++
    v.queries.map fun q =>
      (.query, q.name, q.validates.flatMap (ruleLimits (some (.place .payload)) ·.holds))

end Tazuna.Explore
