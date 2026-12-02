import Tazuna.Explore.Inputs
import Tazuna.Semantics.GenTarget
import Tazuna.Semantics.Rules

/-! The limits a command's or query's rules compare a field with, read off the IR, from which `explore` takes each
field's boundary values. A field is a place (`Place`): `line.quantity` names the field `quantity` of `line`'s declared
type wherever that type sits in the input, as no rule says which item of a list `line` is. A helper function's limits
on its parameters move to what each call passes, so moving a comparison into a helper changes nothing. Reading the
limits is outside what explore's verdicts rest on: the values it gives are printed in every explore scope. -/

namespace Tazuna.Explore

open Tazuna.Ir

/-- A comparison, with the place on the left. -/
inductive Cmp where
  | lt | le | gt | ge | eq | ne
deriving DecidableEq

/-- The comparison with its sides swapped. -/
def Cmp.flip : Cmp → Cmp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le
  | .eq => .eq
  | .ne => .ne

/-- The comparison an operator makes. -/
def _root_.Tazuna.Ir.BinOp.cmp? {a b c : Ty} : BinOp a b c → Option Cmp
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | .eq _ => some .eq
  | .ne _ => some .ne
  | .add | .sub | .mul | .div | .mod | .and | .or | .concat => none

/-- A literal a rule compares a place with, and how. -/
structure Limit where
  cmp : Cmp
  lit : Lit

/-- The two Ints on either side of where the comparison flips: `c - 1` and `c` for `x < c` and `x >= c`, `c` and
`c + 1` for `x <= c`, `x > c`, `x == c` and `x != c`. -/
def Limit.ints (l : Limit) : List Int :=
  match l.lit with
  | .int c => match l.cmp with
    | .lt | .ge => [c - 1, c]
    | .le | .gt | .eq | .ne => [c, c + 1]
  | .str _ => []

/-- The String a rule compares a place with for equality. The other side of it is any other String. -/
def Limit.strs (l : Limit) : List Str :=
  match l.lit with
  | .str s => [s]
  | .int _ => []

/-- What a rule compares: a place of the input, or the `j`th parameter of the function the comparison is in, which a
call of that function binds to what its argument names. -/
inductive Src where
  | place (p : Place)
  | param (j : Nat)
deriving DecidableEq

/-- What field `k` of a value of the type at `i` that sits at `here` names (`none`: nothing of the input). The input of
a command's or query's context is the input itself, and a prelude type's fields keep their container's place
(`Place.enter`). -/
def fieldSrc (here : Option Src) (i k : Nat) : Option Src :=
  if i == PreludeTy.ctx.index || i == PreludeTy.queryCtx.index then
    if k == 2 then some (.place .input) else none
  else if i < PreludeTy.all.length then here
  else some (.place (.field i k))

/-- What the `k`th item of a list of types names: `decl`'s field, or the container's for a tuple's items. -/
def itemSrc (here : Option Src) (decl : Option Nat) (k : Nat) : Option Src :=
  match decl with
  | some i => fieldSrc here i k
  | none => here

/-- `none` for each of the types: variables that name nothing of the input. -/
def noSrcs (ts : List Ty) : List (Option Src) := ts.map fun _ => none

/-- Each parameter of a function of the types `ps` as itself. -/
def paramSrcs (ps : List Ty) : List (Option Src) := (List.range ps.length).map fun j => some (.param j)

/-- A function's limits at a call that passes arguments naming `args`: each limit on a parameter moves to what its
argument names, or goes where the argument names nothing. -/
def bindParams (args : List (Option Src)) (ls : List (Src × Limit)) : List (Src × Limit) :=
  ls.filterMap fun (s, l) => match s with
    | .place p => some (.place p, l)
    | .param j => (args[j]?).join.map (·, l)

/-- The limits on places alone, as a function passed as a value sets them: its parameters are bound to nothing. -/
def placesOnly (ls : List (Src × Limit)) : List (Src × Limit) := bindParams [] ls

end Tazuna.Explore

namespace Tazuna.Ir

open Tazuna.Explore

mutual
/-- What each variable the pattern binds names, matched against a value naming `here`. -/
def Pat.srcs {t : Ty} {Δ : List Ty} (here : Option Src) : Pat t Δ → List (Option Src)
  | .wild | .int _ | .str _ | .bool _ => []
  | .bind => [here]
  | .tuple ps => Pats.srcs here none 0 ps
  | .ctor (i := i) _ ps => Pats.srcs here (some i) 0 ps
  | .as p => Pat.srcs here p ++ [here]
def Pats.srcs {ts Δ : List Ty} (here : Option Src) (decl : Option Nat) (k : Nat) :
    Pats ts Δ → List (Option Src)
  | .nil => []
  | .cons p ps => Pat.srcs (itemSrc here decl k) p ++ Pats.srcs here decl (k + 1) ps
end

mutual
/-- Each literal the pattern compares what it matches with, matched against a value naming `here`. -/
def Pat.limits {t : Ty} {Δ : List Ty} (here : Option Src) : Pat t Δ → List (Src × Limit)
  | .int n => (here.map fun s => (s, ⟨.eq, .int n⟩)).toList
  | .str s => (here.map fun x => (x, ⟨.eq, .str s⟩)).toList
  | .wild | .bind | .bool _ => []
  | .tuple ps => Pats.limits here none 0 ps
  | .ctor (i := i) _ ps => Pats.limits here (some i) 0 ps
  | .as p => Pat.limits here p
def Pats.limits {ts Δ : List Ty} (here : Option Src) (decl : Option Nat) (k : Nat) :
    Pats ts Δ → List (Src × Limit)
  | .nil => []
  | .cons p ps => Pat.limits (itemSrc here decl k) p ++ Pats.limits here decl (k + 1) ps
end

section
variable {G : List Ty}

/-- What an expression names, given what each variable names (`env`, innermost first): a variable, or a field or
tuple item of one. -/
def Expr.src {Γ : List Ty} {t : Ty} (env : List (Option Src)) : Expr G Γ t → Option Src
  | .var v => env[v.idx]?.join
  | .field (i := i) _ k _ e => fieldSrc (e.src env) i k
  | .index e _ => e.src env
  | _ => none

/-- What each expression names. -/
def Exprs.srcs {Γ : List Ty} (env : List (Option Src)) : {ts : List Ty} → Exprs G Γ ts → List (Option Src)
  | _, .nil => []
  | _, .cons e es => e.src env :: Exprs.srcs env es

/-- The literal an expression is (`Expr.litArg?`), or the constant a global names (`Defs.limitTables`). -/
def Expr.limitLit? (tbl : List Arg) {Γ : List Ty} {t : Ty} : Expr G Γ t → Option Lit
  | .global v => match tbl[v.idx]? with
    | some (.lit l) => some l
    | _ => none
  | e => e.litArg? tbl

/-- The limit a comparison sets what one side names (`Expr.src`), where the other side is a literal. -/
def comparedLimits {Γ : List Ty} {a b c : Ty} (tbl : List Arg) (env : List (Option Src)) (op : BinOp a b c)
    (l : Expr G Γ a) (r : Expr G Γ b) : List (Src × Limit) :=
  match op.cmp?, l.limitLit? tbl, r.limitLit? tbl, l.src env, r.src env with
  | some o, none, some x, some s, _ => [(s, ⟨o, x⟩)]
  | some o, some x, none, _, some s => [(s, ⟨o.flip, x⟩)]
  | _, _, _, _, _ => []

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
mutual
/-- Every limit an expression sets what its comparisons name (`comparedLimits`, `Pat.limits`), at any depth, with
`sums` holding each global's limits on its parameters and on places. A variable a `let` or a pattern binds names what
it binds, a call of a global binds the global's parameters to what the arguments name (`bindParams`), and a function
written in place and the values a kept function captures name nothing. -/
def Expr.limits (tbl : List Arg) (sums : List (List (Src × Limit))) {Γ : List Ty} {t : Ty}
    (env : List (Option Src)) : Expr G Γ t → List (Src × Limit)
  | .bin op l r => comparedLimits tbl env op l r ++ Expr.limits tbl sums env l ++ Expr.limits tbl sums env r
  | .ctor _ es | .tuple es => Exprs.limits tbl sums env es
  | .field _ _ _ e | .index e _ | .not e | .neg e => Expr.limits tbl sums env e
  | .lam (ps := ps) e => Expr.limits tbl sums (noSrcs ps ++ env) e
  | .update e p => Expr.limits tbl sums env e ++ Patch.limits tbl sums env p
  | .call (.global v) args => bindParams (Exprs.srcs env args) (sums.getD v.idx []) ++ Exprs.limits tbl sums env args
  | .call f args => Expr.limits tbl sums env f ++ Exprs.limits tbl sums env args
  | .let_ e body => Expr.limits tbl sums env e ++ Expr.limits tbl sums (e.src env :: env) body
  | .case e cs _ => Expr.limits tbl sums env e ++ Clauses.limits tbl sums env (e.src env) cs
  | .list items => Items.limits tbl sums env items
  | .close (Γ' := Γ') _ cenv _ _ body | .closeEffect (Γ' := Γ') _ cenv _ _ _ body =>
    Exprs.limits tbl sums env cenv ++ Expr.limits tbl sums (noSrcs Γ') body
  | .global v => placesOnly (sums.getD v.idx [])
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => []
def Exprs.limits (tbl : List Arg) (sums : List (List (Src × Limit))) {Γ : List Ty} {ts : List Ty}
    (env : List (Option Src)) : Exprs G Γ ts → List (Src × Limit)
  | .nil => []
  | .cons e es => Expr.limits tbl sums env e ++ Exprs.limits tbl sums env es
def Items.limits (tbl : List Arg) (sums : List (List (Src × Limit))) {Γ : List Ty} {t : Ty}
    (env : List (Option Src)) : Items G Γ t → List (Src × Limit)
  | .nil => []
  | .cons e es => Expr.limits tbl sums env e ++ Items.limits tbl sums env es
def Patch.limits (tbl : List Arg) (sums : List (List (Src × Limit))) {Γ : List Ty} {ts : List Ty}
    (env : List (Option Src)) : Patch G Γ ts → List (Src × Limit)
  | .nil => []
  | .keep rest => Patch.limits tbl sums env rest
  | .set e rest => Expr.limits tbl sums env e ++ Patch.limits tbl sums env rest
def Clauses.limits (tbl : List Arg) (sums : List (List (Src × Limit))) {Γ : List Ty} {t r : Ty} {sh : List Shape}
    {ne : Bool} (env : List (Option Src)) (here : Option Src) : Clauses G Γ t r sh ne → List (Src × Limit)
  | .nil => []
  | .cons p body rest =>
    p.limits here ++ Expr.limits tbl sums (p.srcs here ++ env) body ++ Clauses.limits tbl sums env here rest
  | .guarded p g body rest =>
    p.limits here ++ Expr.limits tbl sums (p.srcs here ++ env) g ++ Expr.limits tbl sums (p.srcs here ++ env) body ++
      Clauses.limits tbl sums env here rest
end

/-- The limits a function sets, each parameter naming what `param` gives for its position. -/
def Expr.funLimits (tbl : List Arg) (sums : List (List (Src × Limit))) {Γ : List Ty} {t : Ty}
    (param : List Ty → List (Option Src)) : Expr G Γ t → List (Src × Limit)
  | .lam (ps := ps) e => e.limits tbl sums (param ps ++ noSrcs Γ)
  | e => e.limits tbl sums (noSrcs Γ)

end

/-- Per global, innermost first as `Defs.uses` lists them: what it gives (a function of no arguments what it returns,
as `Defs.consts` reads it with `Expr.constArg`, and a constant its value), and its limits on its parameters and on
places (`Expr.funLimits`). One pass, each global read once. -/
def Defs.limitTables : {G : List Ty} → Defs G → List Arg × List (List (Src × Limit))
  | [], .nil => ([], [])
  | _ :: _, .snoc defs _ body =>
    let (args, sums) := defs.limitTables
    let arg := match body with
      | .lam _ => body.constArg args
      | e => e.arg args
    (arg :: args, body.funLimits args sums paramSrcs :: sums)

end Tazuna.Ir

namespace Tazuna.Explore

open Tazuna.Ir

/-- The limits a kept rule function sets places, its parameter naming `param`: the input for an `accepts`, nothing for
a `decide`, which reaches its input as `ctx.input`. A function it calls reads the limits on its parameters as what the
call passes. -/
def ruleLimits {t : Ty} (param : Option Src) (f : Fun t) : List (Place × Limit) :=
  let (args, sums) := f.source.defs.limitTables
  (f.source.body.funLimits args sums (·.map fun _ => param)).filterMap fun (s, l) =>
    match s with
    | .place p => some (p, l)
    | .param _ => none

/-- The limits the rules of each command and query an outside caller may send set its places: its `accepts`, a
command's `decide` and every function they call. A command or query no outside caller may send has none, as every
input of it from outside is refused. -/
def kindLimits (v : ServiceV) : List (DeclKind × String × List (Place × Limit)) :=
  (v.commands.filter (hasOutside ·.callers)).map (fun x =>
      (.command, x.name, ruleLimits (some (.place .input)) x.accepts ++ ruleLimits none x.decide)) ++
    (v.queries.filter (hasOutside ·.callers)).map fun q =>
      (.query, q.name, ruleLimits (some (.place .input)) q.accepts)

end Tazuna.Explore
