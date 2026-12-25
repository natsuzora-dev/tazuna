import Tazuna.Explore.Inputs
import Tazuna.Semantics.BehaviorTarget
import Tazuna.Semantics.Rules

namespace Tazuna.Explore

variable {T : Ir.Signatures}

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

def Cmp.holds : Cmp → Int → Int → Bool
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b
  | .eq, a, b => a == b
  | .ne, a, b => a != b

theorem Cmp.flip_holds (o : Cmp) (a b : Int) : o.flip.holds b a = o.holds a b := by
  cases o <;> simp [Cmp.flip, Cmp.holds, bne, BEq.comm (a := a)]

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

/-- The values are on both sides of the limit: one meets the comparison with it, and one does not. -/
theorem Limit.ints_sides (o : Cmp) (c : Int) :
    (∃ a ∈ (Limit.mk o (.int c)).ints, o.holds a c = true) ∧ ∃ a ∈ (Limit.mk o (.int c)).ints, o.holds a c = false := by
  cases o <;> simp [Limit.ints, Cmp.holds] <;> omega

def Limit.strs (l : Limit) : List Str :=
  match l.lit with
  | .str s => [s]
  | .int _ => []

inductive Src where
  | place (p : Place)
  | param (j : Nat)
deriving DecidableEq

def fieldSrc (here : Option Src) (type : TypeName) (k : Nat) : Option Src :=
  match type with
  | .prelude .commandContext | .prelude .queryContext => if k == 2 then some (.place .payload) else none
  | .prelude _ => here
  | .declared n => some (.place (.field n k))

def itemSrc (here : Option Src) (decl : Option TypeName) (k : Nat) : Option Src :=
  match decl with
  | some i => fieldSrc here i k
  | none => here

def noSrcs (ts : List Ty) : Table (Option Src) ts := Table.ofFn (fun _ => none) ts

def paramSrcs (ps : List Ty) : Table (Option Src) ps := Table.ofFn (fun j => some (.param j)) ps

def bindParams (args : List (Option Src)) (ls : List (Src × Limit)) : List (Src × Limit) :=
  ls.filterMap fun (s, l) => match s with
    | .place p => some (.place p, l)
    | .param j => (args[j]?).join.map (·, l)

def placesOnly (ls : List (Src × Limit)) : List (Src × Limit) := bindParams [] ls

end Tazuna.Explore

namespace Tazuna.Ir

variable {T : Signatures}

open Tazuna.Explore

mutual
def Pat.srcs {t : Ty} {Δ : List Ty} (here : Option Src) : Pat T t Δ → Table (Option Src) Δ
  | .wild | .int _ | .str _ | .bool _ => ()
  | .bind => (here, ())
  | .tuple ps => Pats.srcs here none 0 ps
  | .ctor (i := i) _ ps => Pats.srcs here (some i) 0 ps
  | .as p => (Pat.srcs here p).append (here, ())
def Pats.srcs {ts Δ : List Ty} (here : Option Src) (decl : Option TypeName) (k : Nat) :
    Pats T ts Δ → Table (Option Src) Δ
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
def Pats.limits {ts Δ : List Ty} (here : Option Src) (decl : Option TypeName) (k : Nat) :
    Pats T ts Δ → List (Src × Limit)
  | .nil => []
  | .cons p ps => Pat.limits (itemSrc here decl k) p ++ Pats.limits here decl (k + 1) ps
end

section
variable {k : Nat}

def ExprAt.src {Γ : List Ty} {t : Ty} (env : Table (Option Src) Γ) : Expr T k Γ t → Option Src
  | .var v => v.entry env
  | .field (i := i) _ j _ e _ => fieldSrc (e.src env) i j
  | .index e _ _ => e.src env
  | _ => none

def ExprsAt.srcs {Γ : List Ty} (env : Table (Option Src) Γ) : {ts : List Ty} → Exprs T k Γ ts → List (Option Src)
  | _, .nil => []
  | _, .cons e es => e.src env :: ExprsAt.srcs env es

def comparedLimits {Γ : List Ty} {a b c : Ty} (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (env : Table (Option Src) Γ) (op : BinOp T a b c)
    (l : Expr T k Γ a) (r : Expr T k Γ b) : List (Src × Limit) :=
  match op.cmp?, l.litArg? consts, r.litArg? consts, l.src env, r.src env with
  | some o, none, some x, some s, _ => [(s, ⟨o, x⟩)]
  | some o, some x, none, _, some s => [(s, ⟨o.flip, x⟩)]
  | _, _, _, _, _ => []

mutual
def ExprAt.limits (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (sums : {s : Signature} → T.At k s → List (Src × Limit)) {Γ : List Ty} {t : Ty}
    (env : Table (Option Src) Γ) : Expr T k Γ t → List (Src × Limit)
  | .bin op l r _ => comparedLimits consts env op l r ++ ExprAt.limits consts sums env l ++ ExprAt.limits consts sums env r
  | .ctor _ es _ | .tuple es _ => ExprsAt.limits consts sums env es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e => ExprAt.limits consts sums env e
  | .lam (ps := ps) e => ExprAt.limits consts sums ((noSrcs ps).append env) e
  | .update _ e p _ => ExprAt.limits consts sums env e ++ PatchAt.limits consts sums env p
  | .call (.global g) args => bindParams (ExprsAt.srcs env args) (sums g.2) ++ ExprsAt.limits consts sums env args
  | .call f args => ExprAt.limits consts sums env f ++ ExprsAt.limits consts sums env args
  | .let_ e body => ExprAt.limits consts sums env e ++ ExprAt.limits consts sums (show Table _ (_ :: _) from (e.src env, env)) body
  | .case e cs _ _ => ExprAt.limits consts sums env e ++ ClausesAt.limits consts sums env (e.src env) cs
  | .list items _ => ItemsAt.limits consts sums env items
  | .close s cenv _ | .closeRequest s cenv _ _ => ExprsAt.limits consts sums env cenv ++ placesOnly (sums s.2)
  | .global g => placesOnly (sums g.2)
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => []
def ExprsAt.limits (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (sums : {s : Signature} → T.At k s → List (Src × Limit)) {Γ : List Ty} {ts : List Ty}
    (env : Table (Option Src) Γ) : Exprs T k Γ ts → List (Src × Limit)
  | .nil => []
  | .cons e es => ExprAt.limits consts sums env e ++ ExprsAt.limits consts sums env es
def ItemsAt.limits (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (sums : {s : Signature} → T.At k s → List (Src × Limit)) {Γ : List Ty} {t : Ty}
    (env : Table (Option Src) Γ) : Items T k Γ t → List (Src × Limit)
  | .nil => []
  | .cons e es => ExprAt.limits consts sums env e ++ ItemsAt.limits consts sums env es
def PatchAt.limits (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (sums : {s : Signature} → T.At k s → List (Src × Limit)) {Γ : List Ty} {ts : List Ty}
    (env : Table (Option Src) Γ) : Patch T k Γ ts → List (Src × Limit)
  | .nil => []
  | .keep rest => PatchAt.limits consts sums env rest
  | .set e rest => ExprAt.limits consts sums env e ++ PatchAt.limits consts sums env rest
def ClausesAt.limits (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (sums : {s : Signature} → T.At k s → List (Src × Limit)) {Γ : List Ty} {t r : Ty} {sh : List Shape}
    {ne : Bool} (env : Table (Option Src) Γ) (here : Option Src) : Clauses T k Γ t r sh ne → List (Src × Limit)
  | .nil => []
  | .cons p body rest =>
    p.limits here ++ ExprAt.limits consts sums ((p.srcs here).append env) body ++ ClausesAt.limits consts sums env here rest
  | .guarded p g body rest =>
    p.limits here ++ ExprAt.limits consts sums ((p.srcs here).append env) g ++
      ExprAt.limits consts sums ((p.srcs here).append env) body ++
      ClausesAt.limits consts sums env here rest
end

def ExprAt.funLimits (consts : {t : Ty} → T.GlobalBelow k t → Arg)
    (sums : {s : Signature} → T.At k s → List (Src × Limit)) {Γ : List Ty} {t : Ty}
    (param : (ps : List Ty) → Table (Option Src) ps) : Expr T k Γ t → List (Src × Limit)
  | .lam (ps := ps) e => e.limits consts sums ((param ps).append (noSrcs Γ))
  | e => e.limits consts sums (noSrcs Γ)

end

/-- What each definition compares its parameters and the places it reads with, its own and what it names. -/
def Code.limits (D : Code T) (consts : Vector Arg T.size) : Vector (List (Src × Limit)) T.size :=
  D.table fun e tbl => e.funLimits (·.2.row consts) (fun h => tbl ⟨h.place, h.place_lt⟩) paramSrcs

end Tazuna.Ir

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir

def ruleLimits (consts : Vector Arg T.size) (sums : Vector (List (Src × Limit)) T.size) {t : Ty} (param : Option Src) (f : Fun T t) :
    List (Place × Limit) :=
  ((T.code.site f.site).body.funLimits (·.2.row consts) (·.row sums) (Table.ofFn fun _ => param)).filterMap fun (s, l) =>
    match s with
    | .place p => some (p, l)
    | .param _ => none

def kindLimits (v : ServiceV T) : List (DeclKind × String × List (Place × Limit)) :=
  let consts := T.code.consts
  let sums := T.code.limits consts
  v.commands.map (fun x =>
      (.command, x.name, x.validates.flatMap (ruleLimits consts sums (some (.place .payload)) ·.holds) ++
        ruleLimits consts sums none x.decide)) ++
    v.queries.map fun q =>
      (.query, q.name, q.validates.flatMap (ruleLimits consts sums (some (.place .payload)) ·.holds))

end Tazuna.Explore
