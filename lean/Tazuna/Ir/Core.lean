import Tazuna.Ir.Builtin

/-! The elaborated IR: terms indexed by their type, so an ill-typed program cannot be represented. Elaboration
(`Tazuna.Ir.Elab`) is the only producer; it resolves names, labels and Gleam's surface syntax away. -/

namespace Tazuna.Ir

/-- Where a program writes a kept function, by the program's structure and never by a source position, so an edit
that changes no meaning (a blank line, an import, the order of declarations) names every site the same, as rustc
names a closure by its definition path and `{closure#n}`: the global instance that writes it (its name, with its type
arguments where it has type variables, since each instance is a global of its own) and which of that instance's kept
functions it is, counted from 1 in source order. Ordinal 0 is no site of the program's. -/
structure SiteName where
  global : String
  ordinal : Nat
deriving DecidableEq, Repr

/-- A site with its content's digest (`Content.Info.digest`), which loading sets: what orders and names sites apart
from where they are written. -/
structure SiteId extends SiteName where
  digest : String
deriving DecidableEq, Repr

/-- A variable of type `t` in the context `Γ`, the innermost binding first. -/
inductive Var : List Ty → Ty → Type
  | here {Γ t} : Var (t :: Γ) t
  | there {Γ t u} : Var Γ t → Var (u :: Γ) t

/-- The variable at position `i` from the innermost, if it has type `t`. -/
def Var.at? : (Γ : List Ty) → Nat → (t : Ty) → Option (Var Γ t)
  | [], _, _ => none
  | u :: _, 0, t => (Ty.same u t).map fun ⟨h⟩ => h ▸ .here
  | _ :: Γ, i + 1, t => (Var.at? Γ i t).map .there

/-- The variable's position from the innermost. -/
def Var.idx : {Γ : List Ty} → {t : Ty} → Var Γ t → Nat
  | _, _, .here => 0
  | _, _, .there v => v.idx + 1

/-- Operators with their operand and result types. Int arithmetic follows Gleam on Erlang: unbounded, `/` and `%`
truncate, and dividing by zero gives zero. -/
inductive BinOp : Ty → Ty → Ty → Type
  | add : BinOp .int .int .int
  | sub : BinOp .int .int .int
  | mul : BinOp .int .int .int
  | div : BinOp .int .int .int
  | mod : BinOp .int .int .int
  | lt : BinOp .int .int .bool
  | le : BinOp .int .int .bool
  | gt : BinOp .int .int .bool
  | ge : BinOp .int .int .bool
  | and : BinOp .bool .bool .bool
  | or : BinOp .bool .bool .bool
  | concat : BinOp .str .str .str
  | eq {t} (h : t.comparable = true) : BinOp t t .bool
  | ne {t} (h : t.comparable = true) : BinOp t t .bool

mutual
/-- A pattern matching values of type `t` and binding variables of types `Δ`, the first binding innermost. -/
inductive Pat : Ty → List Ty → Type
  | wild {t} : Pat t []
  | bind {t} : Pat t [t]
  | int (n : Int) : Pat .int []
  | str (s : Str) : Pat .str []
  | bool (b : Bool) : Pat .bool []
  | tuple {ts Δ} (ps : Pats ts Δ) : Pat (.tuple ts) Δ
  | ctor {i args vs Δ} (v : Fin vs.length) (ps : Pats (vs.get v) Δ) : Pat (.adt i args vs) Δ
  /-- `p as name`: the name binds after the variables of `p`. -/
  | as {t Δ} (p : Pat t Δ) : Pat t (Δ ++ [t])
inductive Pats : List Ty → List Ty → Type
  | nil : Pats [] []
  | cons {t ts Δ Δ'} (p : Pat t Δ) (ps : Pats ts Δ') : Pats (t :: ts) (Δ ++ Δ')
end


/-! Exhaustiveness. A case is checked when it is loaded, so evaluation never meets a value no clause matches. The check
works on the shapes of the unguarded clauses' patterns: specializing a pattern matrix by each variant, as Gleam's own
check does. A literal never counts as covering anything, since Int and String have no last value. -/

inductive Shape where
  | any
  | lit
  /-- Variant `k` of an ADT, `0` for a tuple, `0` for `True` and `1` for `False`, with the shapes of its fields. -/
  | ctor (k : Nat) (args : List Shape)
deriving Inhabited

mutual
def Pat.shape {t : Ty} {Δ : List Ty} : Pat t Δ → Shape
  | .wild | .bind => .any
  | .int _ | .str _ => .lit
  | .bool b => .ctor (if b then 0 else 1) []
  | .tuple ps => .ctor 0 (Pats.shapes ps)
  | .ctor v ps => .ctor v.val (Pats.shapes ps)
  | .as p => Pat.shape p
def Pats.shapes {ts : List Ty} {Δ : List Ty} : Pats ts Δ → List Shape
  | .nil => []
  | .cons p ps => Pat.shape p :: Pats.shapes ps
end

namespace Shape

/-- The rows that can match variant `k` (of `arity` fields) in the first column, with that column replaced by the
variant's fields. -/
def specialize (k arity : Nat) : List (List Shape) → List (List Shape)
  | [] => []
  | (.any :: rest) :: rows => (List.replicate arity .any ++ rest) :: specialize k arity rows
  | (.ctor j args :: rest) :: rows =>
    if j = k ∧ args.length = arity then (args ++ rest) :: specialize k arity rows else specialize k arity rows
  | _ :: rows => specialize k arity rows

/-- The rows whose first column matches anything, without that column. -/
def dflt : List (List Shape) → List (List Shape)
  | [] => []
  | (.any :: rest) :: rows => rest :: dflt rows
  | _ :: rows => dflt rows

/-- Whether `c` holds of the matrix specialized by each variant `k`, `k + 1`, ... of `vs`. -/
def eachVariant (c : List (List Shape) → List Ty → Bool) (rows : List (List Shape)) (ts : List Ty) (k : Nat) :
    List (List Ty) → Bool
  | [] => true
  | fs :: vs => c (specialize k fs.length rows) (fs ++ ts) && eachVariant c rows ts (k + 1) vs

/-- Whether every list of values of the types `ts` matches some row. `fuel` bounds the steps; running out answers
false, which refuses a case rather than accepting one. -/
def covers : (fuel : Nat) → List (List Shape) → List Ty → Bool
  | _, rows, [] => rows.any (·.isEmpty)
  | 0, _, _ :: _ => false
  | n + 1, rows, .adt _ _ vs :: ts => eachVariant (covers n) rows ts 0 vs
  | n + 1, rows, .bool :: ts => eachVariant (covers n) rows ts 0 [[], []]
  | n + 1, rows, .tuple us :: ts => covers n (specialize 0 us.length rows) (us ++ ts)
  | n + 1, rows, _ :: ts => covers n (dflt rows) ts

end Shape

mutual
/-- The number of columns the exhaustiveness check can split a type into; fuel that always suffices. -/
def Ty.size : Ty → Nat
  | .tuple ts => 1 + Ty.sizes ts
  | .adt _ _ vs => 1 + Ty.sizess vs
  | _ => 1
def Ty.sizes : List Ty → Nat
  | [] => 0
  | t :: ts => Ty.size t + Ty.sizes ts
def Ty.sizess : List (List Ty) → Nat
  | [] => 0
  | ts :: vs => Ty.sizes ts + Ty.sizess vs
end

/-- Clauses whose unguarded patterns have the shapes `sh` cover every value of `t`. -/
def Exhaustive (t : Ty) (sh : List Shape) : Prop := ∃ fuel, Shape.covers fuel (sh.map fun s => [s]) [t] = true

/-- Decides `Exhaustive` with fuel that suffices. -/
def exhaustive? (t : Ty) (sh : List Shape) : Option (PLift (Exhaustive t sh)) :=
  if h : Shape.covers (t.size + 1) (sh.map fun s => [s]) [t] = true then some ⟨⟨_, h⟩⟩ else none

mutual
/-- A term of type `t` over the globals `G` (earlier definitions only, so references are acyclic by construction) and
the locals `Γ`, each kept function's site labelled by an `L`. Calls are positional: elaboration has placed every
labelled argument. -/
inductive ExprAt (L : Type) (G : List Ty) : List Ty → Ty → Type
  | int {Γ} (n : Int) : ExprAt L G Γ .int
  | str {Γ} (s : Str) : ExprAt L G Γ .str
  | bool {Γ} (b : Bool) : ExprAt L G Γ .bool
  | var {Γ t} (v : Var Γ t) : ExprAt L G Γ t
  | global {Γ t} (v : Var G t) : ExprAt L G Γ t
  | ctor {Γ i args vs} (v : Fin vs.length) (es : ExprsAt L G Γ (vs.get v)) : ExprAt L G Γ (.adt i args vs)
  /-- Gleam's record accessor: the field sits at index `k` with type `ft` in every variant. -/
  | field {Γ i args vs ft} (label : String) (k : Nat) (hk : ∀ fs ∈ vs, fs[k]? = some ft)
      (e : ExprAt L G Γ (.adt i args vs)) : ExprAt L G Γ ft
  | index {Γ ts} (e : ExprAt L G Γ (.tuple ts)) (k : Fin ts.length) : ExprAt L G Γ (ts.get k)
  /-- Record update, only on a type with one variant, so it never meets another variant at run time. -/
  | update {Γ i args fs} (e : ExprAt L G Γ (.adt i args [fs])) (p : PatchAt L G Γ fs) : ExprAt L G Γ (.adt i args [fs])
  | call {Γ ps r} (f : ExprAt L G Γ (.fn ps r)) (args : ExprsAt L G Γ ps) : ExprAt L G Γ r
  | lam {Γ ps r} (body : ExprAt L G (ps ++ Γ) r) : ExprAt L G Γ (.fn ps r)
  | let_ {Γ t r} (e : ExprAt L G Γ t) (body : ExprAt L G (t :: Γ) r) : ExprAt L G Γ r
  | case {Γ t r sh} (e : ExprAt L G Γ t) (cs : ClausesAt L G Γ t r sh true) (hc : Exhaustive t sh) : ExprAt L G Γ r
  | list {Γ t} (items : ItemsAt L G Γ t) : ExprAt L G Γ (.list t)
  | tuple {Γ ts} (es : ExprsAt L G Γ ts) : ExprAt L G Γ (.tuple ts)
  | bin {Γ a b c} (op : BinOp a b c) (l : ExprAt L G Γ a) (r : ExprAt L G Γ b) : ExprAt L G Γ c
  | not {Γ} (e : ExprAt L G Γ .bool) : ExprAt L G Γ .bool
  | neg {Γ} (e : ExprAt L G Γ .int) : ExprAt L G Γ .int
  /-- A built-in at the type arguments `args`, which meet its demands. -/
  | prim {Γ} (p : Prim) (args : List Ty) (h : p.ok args = true) : ExprAt L G Γ (p.ty.inst args)
  /-- A function a structure value keeps: its source `body` over the values `env` it captures, all data, so the
  function's code is `body`'s encoding. Elaboration closes each function a structure built-in keeps over the
  variables it uses, and names it by `site`, where it is written. -/
  | close {Γ Γ' t} (site : L) (env : ExprsAt L G Γ Γ') (hΓ : (Ty.tuple Γ').isData = true)
      (hF : (Ty.tuple Γ').holdsFn = false) (ht : t.isData = true)
      (body : ExprAt L G Γ' t) : ExprAt L G Γ (.dsl .closure [t])
  /-- A function a structure value keeps that takes data and returns effects (a machine's `effect`, a reaction's
  `react`): its source `body` over the values `env` it captures, named by `site` as `close` names one. Its result is no
  data, so the function is none either and its sites are told from `close`'s by their type. -/
  | closeEffect {Γ Γ' ps r} (site : L) (env : ExprsAt L G Γ Γ') (hΓ : (Ty.tuple Γ').isData = true)
      (hF : (Ty.tuple Γ').holdsFn = false)
      (hps : (Ty.tuple ps).isData = true) (hr : r.isData = false) (body : ExprAt L G Γ' (.fn ps r)) :
      ExprAt L G Γ (.dsl .effectClosure [.fn ps r])
inductive ExprsAt (L : Type) (G : List Ty) : List Ty → List Ty → Type
  | nil {Γ} : ExprsAt L G Γ []
  | cons {Γ t ts} (e : ExprAt L G Γ t) (es : ExprsAt L G Γ ts) : ExprsAt L G Γ (t :: ts)
inductive ItemsAt (L : Type) (G : List Ty) : List Ty → Ty → Type
  | nil {Γ t} : ItemsAt L G Γ t
  | cons {Γ t} (e : ExprAt L G Γ t) (es : ItemsAt L G Γ t) : ItemsAt L G Γ t
/-- For each field in order, keep it or replace it. -/
inductive PatchAt (L : Type) (G : List Ty) : List Ty → List Ty → Type
  | nil {Γ} : PatchAt L G Γ []
  | keep {Γ t ts} (rest : PatchAt L G Γ ts) : PatchAt L G Γ (t :: ts)
  | set {Γ t ts} (e : ExprAt L G Γ t) (rest : PatchAt L G Γ ts) : PatchAt L G Γ (t :: ts)
/-- Clauses in order; the first whose pattern matches and whose guard holds is taken. The index `sh` lists the shapes
of the unguarded patterns, which the exhaustiveness check reads; the last index says whether there is a clause at
all, which a case needs, as Gleam does. -/
inductive ClausesAt (L : Type) (G : List Ty) : List Ty → Ty → Ty → List Shape → Bool → Type
  | nil {Γ t r} : ClausesAt L G Γ t r [] false
  | cons {Γ t r sh ne} {Δ : List Ty} (p : Pat t Δ) (body : ExprAt L G (Δ ++ Γ) r) (rest : ClausesAt L G Γ t r sh ne) :
      ClausesAt L G Γ t r (p.shape :: sh) true
  | guarded {Γ t r sh ne} {Δ : List Ty} (p : Pat t Δ) (guard : ExprAt L G (Δ ++ Γ) .bool) (body : ExprAt L G (Δ ++ Γ) r)
      (rest : ClausesAt L G Γ t r sh ne) : ClausesAt L G Γ t r sh true
end

/-- A loaded term: each site named by its `SiteId`. -/
abbrev Expr := ExprAt SiteId
abbrev Exprs := ExprsAt SiteId
abbrev Items := ItemsAt SiteId
abbrev Patch := PatchAt SiteId
abbrev Clauses := ClausesAt SiteId

section
variable {m : Type → Type} [Monad m] {L L' : Type} (f : L → m L') {G : List Ty}

mutual
/-- The expression with each kept function's site replaced by what `f` gives, visiting a site before the values and
the body it holds, and the parts of a node in order. -/
def ExprAt.mapSitesM {Γ : List Ty} {t : Ty} : ExprAt L G Γ t → m (ExprAt L' G Γ t)
  | .int n => pure (.int n)
  | .str s => pure (.str s)
  | .bool b => pure (.bool b)
  | .var v => pure (.var v)
  | .global v => pure (.global v)
  | .ctor v es => return .ctor v (← ExprsAt.mapSitesM es)
  | .field l k hk e => return .field l k hk (← ExprAt.mapSitesM e)
  | .index e k => return .index (← ExprAt.mapSitesM e) k
  | .update e p => return .update (← ExprAt.mapSitesM e) (← PatchAt.mapSitesM p)
  | .call g args => return .call (← ExprAt.mapSitesM g) (← ExprsAt.mapSitesM args)
  | .lam b => return .lam (← ExprAt.mapSitesM b)
  | .let_ e b => return .let_ (← ExprAt.mapSitesM e) (← ExprAt.mapSitesM b)
  | .case e cs hc => return .case (← ExprAt.mapSitesM e) (← ClausesAt.mapSitesM cs) hc
  | .list items => return .list (← ItemsAt.mapSitesM items)
  | .tuple es => return .tuple (← ExprsAt.mapSitesM es)
  | .bin op l r => return .bin op (← ExprAt.mapSitesM l) (← ExprAt.mapSitesM r)
  | .not e => return .not (← ExprAt.mapSitesM e)
  | .neg e => return .neg (← ExprAt.mapSitesM e)
  | .prim p args h => pure (.prim p args h)
  | .close s env hΓ hF ht b => do
    let s ← f s
    return .close s (← ExprsAt.mapSitesM env) hΓ hF ht (← ExprAt.mapSitesM b)
  | .closeEffect s env hΓ hF hps hr b => do
    let s ← f s
    return .closeEffect s (← ExprsAt.mapSitesM env) hΓ hF hps hr (← ExprAt.mapSitesM b)
def ExprsAt.mapSitesM {Γ ts : List Ty} : ExprsAt L G Γ ts → m (ExprsAt L' G Γ ts)
  | .nil => pure .nil
  | .cons e es => return .cons (← ExprAt.mapSitesM e) (← ExprsAt.mapSitesM es)
def ItemsAt.mapSitesM {Γ : List Ty} {t : Ty} : ItemsAt L G Γ t → m (ItemsAt L' G Γ t)
  | .nil => pure .nil
  | .cons e es => return .cons (← ExprAt.mapSitesM e) (← ItemsAt.mapSitesM es)
def PatchAt.mapSitesM {Γ ts : List Ty} : PatchAt L G Γ ts → m (PatchAt L' G Γ ts)
  | .nil => pure .nil
  | .keep rest => return .keep (← PatchAt.mapSitesM rest)
  | .set e rest => return .set (← ExprAt.mapSitesM e) (← PatchAt.mapSitesM rest)
def ClausesAt.mapSitesM {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt L G Γ t r sh ne → m (ClausesAt L' G Γ t r sh ne)
  | .nil => pure .nil
  | .cons p body rest => return .cons p (← ExprAt.mapSitesM body) (← ClausesAt.mapSitesM rest)
  | .guarded p g body rest => return .guarded p (← ExprAt.mapSitesM g) (← ExprAt.mapSitesM body) (← ClausesAt.mapSitesM rest)
end

end

/-- Global definitions in dependency order: each body sees only the definitions before it. A function is a definition
whose body is a lambda. -/
inductive Defs : List Ty → Type
  | nil : Defs []
  | snoc {G} (defs : Defs G) (t : Ty) (body : Expr G [] t) : Defs (t :: G)

/-- A table of the globals, innermost first: each global's entry is `f` of its body and the entries before it, so a
body reads the globals it names off the table. -/
def Defs.table {α : Type} (f : {G : List Ty} → {t : Ty} → Expr G [] t → List α → α) : {G : List Ty} → Defs G → List α
  | [], .nil => []
  | _ :: _, .snoc defs _ body => f body (defs.table f) :: defs.table f

/-- `d` holds the definitions of `d0` and then more, so every global of `d0` is one of `d` (`Var.liftPre`). -/
inductive Defs.Prefix {G0 : List Ty} (d0 : Defs G0) : {G : List Ty} → Defs G → Type
  | refl : Defs.Prefix d0 d0
  | snoc {G : List Ty} {d : Defs G} (p : Defs.Prefix d0 d) (t : Ty) (body : Expr G [] t) :
      Defs.Prefix d0 (.snoc d t body)

/-- A global of `d0` as the same global of definitions that extend it. -/
def Var.liftPre {G0 G : List Ty} {t : Ty} {d0 : Defs G0} {d : Defs G} : Defs.Prefix d0 d → Var G0 t → Var G t
  | .refl, x => x
  | .snoc p _ _, x => .there (x.liftPre p)

/-- A loaded program: its type table (the prelude first), its definitions, and the root definition. -/
structure Program (rootTy : Ty) where
  types : List TypeDecl
  globals : List Ty
  defs : Defs globals
  root : Var globals rootTy

end Tazuna.Ir
