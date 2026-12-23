import Tazuna.Ir.Builtin
import Tazuna.Ir.Place
import Tazuna.Ir.TyFold
import Tazuna.Ir.TyRequests
import Tazuna.Ir.TyDecl
import Tazuna.Ir.TypeKey
import Tazuna.Ir.Signatures

namespace Tazuna.Ir

variable {T : TypeTable}

inductive Var : List Ty → Ty → Type
  | here {Γ t} : Var (t :: Γ) t
  | there {Γ t u} : Var Γ t → Var (u :: Γ) t

def Var.at? : (Γ : List Ty) → Nat → (t : Ty) → Option (Var Γ t)
  | [], _, _ => none
  | u :: _, 0, t => (Ty.same u t).map fun ⟨h⟩ => h ▸ .here
  | _ :: Γ, i + 1, t => (Var.at? Γ i t).map .there

def Var.atIdx {t : Ty} : (Γ : List Ty) → (i : Nat) → Γ[i]? = some t → Var Γ t
  | u :: _, 0, h => (by simpa using h : u = t) ▸ .here
  | _ :: Γ, i + 1, h => .there (Var.atIdx Γ i (by simpa using h))
  | [], _, h => absurd h (by simp)

def Var.idx : {Γ : List Ty} → {t : Ty} → Var Γ t → Nat
  | _, _, .here => 0
  | _, _, .there v => v.idx + 1

/-- Int arithmetic follows Gleam on Erlang: unbounded, `/` and `%`
truncate, and dividing by zero gives zero. -/
inductive BinOp (T : TypeTable) : Ty → Ty → Ty → Type
  | add : BinOp T .int .int .int
  | sub : BinOp T .int .int .int
  | mul : BinOp T .int .int .int
  | div : BinOp T .int .int .int
  | mod : BinOp T .int .int .int
  | lt : BinOp T .int .int .bool
  | le : BinOp T .int .int .bool
  | gt : BinOp T .int .int .bool
  | ge : BinOp T .int .int .bool
  | and : BinOp T .bool .bool .bool
  | or : BinOp T .bool .bool .bool
  | concat : BinOp T .str .str .str
  | eq {t} (h : t.comparable T = true) : BinOp T t t .bool
  | ne {t} (h : t.comparable T = true) : BinOp T t t .bool

mutual
inductive Pat (T : TypeTable) : Ty → List Ty → Type
  | wild {t} : Pat T t []
  | bind {t} : Pat T t [t]
  | int (n : Int) : Pat T .int []
  | str (s : Str) : Pat T .str []
  | bool (b : Bool) : Pat T .bool []
  | tuple {ts Δ} (ps : Pats T ts Δ) : Pat T (.tuple ts) Δ
  | ctor {i args Δ} (v : Fin (TypeDecl.altsAt T i args).length) (ps : Pats T ((TypeDecl.altsAt T i args).get v).tys Δ) :
      Pat T (.adt i args) Δ
  | as {t Δ} (p : Pat T t Δ) : Pat T t (Δ ++ [t])
inductive Pats (T : TypeTable) : List Ty → List Ty → Type
  | nil : Pats T [] []
  | cons {t ts Δ Δ'} (p : Pat T t Δ) (ps : Pats T ts Δ') : Pats T (t :: ts) (Δ ++ Δ')
end

inductive Shape where
  | any
  | lit
  | ctor (k : Nat) (args : List Shape)
deriving Inhabited

mutual
def Pat.shape {t : Ty} {Δ : List Ty} : Pat T t Δ → Shape
  | .wild | .bind => .any
  | .int _ | .str _ => .lit
  | .bool b => .ctor (if b then 0 else 1) []
  | .tuple ps => .ctor 0 (Pats.shapes ps)
  | .ctor v ps => .ctor v.val (Pats.shapes ps)
  | .as p => Pat.shape p
def Pats.shapes {ts : List Ty} {Δ : List Ty} : Pats T ts Δ → List Shape
  | .nil => []
  | .cons p ps => Pat.shape p :: Pats.shapes ps
end

namespace Shape

def specialize (k arity : Nat) : List (List Shape) → List (List Shape)
  | [] => []
  | (.any :: rest) :: rows => (List.replicate arity .any ++ rest) :: specialize k arity rows
  | (.ctor j args :: rest) :: rows =>
    if j = k ∧ args.length = arity then (args ++ rest) :: specialize k arity rows else specialize k arity rows
  | _ :: rows => specialize k arity rows

def dflt : List (List Shape) → List (List Shape)
  | [] => []
  | (.any :: rest) :: rows => rest :: dflt rows
  | _ :: rows => dflt rows

def eachVariant (c : List (List Shape) → List Ty → Bool) (rows : List (List Shape)) (ts : List Ty) (k : Nat) :
    List (Alt Ty) → Bool
  | [] => true
  | a :: vs => c (specialize k a.tys.length rows) (a.tys ++ ts) && eachVariant c rows ts (k + 1) vs

def covers (T : TypeTable) : (fuel : Nat) → List (List Shape) → List Ty → Bool
  | _, rows, [] => rows.any (·.isEmpty)
  | 0, _, _ :: _ => false
  | n + 1, rows, .adt i args :: ts => eachVariant (covers T n) rows ts 0 (TypeDecl.altsAt T i args)
  | n + 1, rows, .bool :: ts => eachVariant (covers T n) rows ts 0 Ty.boolAlts
  | n + 1, rows, .tuple us :: ts => covers T n (specialize 0 us.length rows) (us ++ ts)
  | n + 1, rows, _ :: ts => covers T n (dflt rows) ts

end Shape

def Exhaustive (T : TypeTable) (t : Ty) (sh : List Shape) : Prop :=
  ∃ fuel, Shape.covers T fuel (sh.map fun s => [s]) [t] = true

def exhaustive? (T : TypeTable) (t : Ty) (sh : List Shape) : Option (PLift (Exhaustive T t sh)) :=
  if h : Shape.covers T (t.size T + 1) (sh.map fun s => [s]) [t] = true then some ⟨⟨_, h⟩⟩ else none

/-- Where a built-in is named, and what its function names. `R` names constructs. -/
structure PrimMark (R : Type) (p : Prim) where
  ref : R
  lit : p.Lit

abbrev PrimAt := PrimMark NodeRef

instance {p : Prim} : Inhabited (PrimAt p) := ⟨⟨default, default⟩⟩

mutual
/-- A construct the solver may have no terms for carries its name in the spec, an `R`, which check's line places. `Gl` are the
globals it can name and `S` the sites, a site by what it captures and its function's type. -/
inductive ExprAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) : List Ty → Ty → Type
  | int {Γ} (n : Int) : ExprAt T Gl S R Γ .int
  | str {Γ} (s : Str) : ExprAt T Gl S R Γ .str
  | bool {Γ} (b : Bool) : ExprAt T Gl S R Γ .bool
  | var {Γ t} (v : Var Γ t) : ExprAt T Gl S R Γ t
  | global {Γ t} (g : Gl t) : ExprAt T Gl S R Γ t
  | ctor {Γ i args} (v : Fin (TypeDecl.altsAt T i args).length) (es : ExprsAt T Gl S R Γ ((TypeDecl.altsAt T i args).get v).tys)
      (ref : R) : ExprAt T Gl S R Γ (.adt i args)
  | field {Γ i args ft} (label : String) (k : Nat) (hk : ∀ a ∈ TypeDecl.altsAt T i args, a.tys[k]? = some ft)
      (e : ExprAt T Gl S R Γ (.adt i args)) (ref : R) : ExprAt T Gl S R Γ ft
  | index {Γ ts} (e : ExprAt T Gl S R Γ (.tuple ts)) (k : Fin ts.length) (ref : R) : ExprAt T Gl S R Γ (ts.get k)
  | update {Γ i args fs} (hfs : TypeDecl.altsAt T i args = [fs]) (e : ExprAt T Gl S R Γ (.adt i args))
      (p : PatchAt T Gl S R Γ fs.tys) (ref : R) : ExprAt T Gl S R Γ (.adt i args)
  | call {Γ ps r} (f : ExprAt T Gl S R Γ (.fn ps r)) (args : ExprsAt T Gl S R Γ ps) : ExprAt T Gl S R Γ r
  | lam {Γ ps r} (body : ExprAt T Gl S R (ps ++ Γ) r) : ExprAt T Gl S R Γ (.fn ps r)
  | let_ {Γ t r} (e : ExprAt T Gl S R Γ t) (body : ExprAt T Gl S R (t :: Γ) r) : ExprAt T Gl S R Γ r
  | case {Γ t r sh} (e : ExprAt T Gl S R Γ t) (cs : ClausesAt T Gl S R Γ t r sh true) (hc : Exhaustive T t sh) (ref : R) :
      ExprAt T Gl S R Γ r
  | list {Γ t} (items : ItemsAt T Gl S R Γ t) (ref : R) : ExprAt T Gl S R Γ (.list t)
  | tuple {Γ ts} (es : ExprsAt T Gl S R Γ ts) (ref : R) : ExprAt T Gl S R Γ (.tuple ts)
  | bin {Γ a b c} (op : BinOp T a b c) (l : ExprAt T Gl S R Γ a) (r : ExprAt T Gl S R Γ b) (ref : R) : ExprAt T Gl S R Γ c
  | not {Γ} (e : ExprAt T Gl S R Γ .bool) : ExprAt T Gl S R Γ .bool
  | neg {Γ} (e : ExprAt T Gl S R Γ .int) : ExprAt T Gl S R Γ .int
  /-- A built-in, where the spec names it: the structure values it builds carry that ref. -/
  | prim {Γ} (p : Prim) (args : List Ty) (h : p.ok T args = true) (ref : PrimMark R p) : ExprAt T Gl S R Γ (p.ty.inst args)
  | close {Γ Γ' t} (site : S Γ' t) (env : ExprsAt T Gl S R Γ Γ') (ht : t.isStructureFree T = true) :
      ExprAt T Gl S R Γ (.dsl .closure [t])
  | closeRequest {Γ Γ' ps r} (site : S Γ' (.fn ps r)) (env : ExprsAt T Gl S R Γ Γ') (hps : (Ty.tuple ps).isStructureFree T = true)
      (hr : r.isStructureFree T = false) : ExprAt T Gl S R Γ (.dsl .requestClosure [.fn ps r])
inductive ExprsAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) : List Ty → List Ty → Type
  | nil {Γ} : ExprsAt T Gl S R Γ []
  | cons {Γ t ts} (e : ExprAt T Gl S R Γ t) (es : ExprsAt T Gl S R Γ ts) : ExprsAt T Gl S R Γ (t :: ts)
inductive ItemsAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) : List Ty → Ty → Type
  | nil {Γ t} : ItemsAt T Gl S R Γ t
  | cons {Γ t} (e : ExprAt T Gl S R Γ t) (es : ItemsAt T Gl S R Γ t) : ItemsAt T Gl S R Γ t
inductive PatchAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) : List Ty → List Ty → Type
  | nil {Γ} : PatchAt T Gl S R Γ []
  | keep {Γ t ts} (rest : PatchAt T Gl S R Γ ts) : PatchAt T Gl S R Γ (t :: ts)
  | set {Γ t ts} (e : ExprAt T Gl S R Γ t) (rest : PatchAt T Gl S R Γ ts) : PatchAt T Gl S R Γ (t :: ts)
inductive ClausesAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) : List Ty → Ty → Ty → List Shape → Bool → Type
  | nil {Γ t r} : ClausesAt T Gl S R Γ t r [] false
  | cons {Γ t r sh ne} {Δ : List Ty} (p : Pat T t Δ) (body : ExprAt T Gl S R (Δ ++ Γ) r) (rest : ClausesAt T Gl S R Γ t r sh ne) :
      ClausesAt T Gl S R Γ t r (p.shape :: sh) true
  | guarded {Γ t r sh ne} {Δ : List Ty} (p : Pat T t Δ) (guard : ExprAt T Gl S R (Δ ++ Γ) .bool) (body : ExprAt T Gl S R (Δ ++ Γ) r)
      (rest : ClausesAt T Gl S R Γ t r sh ne) : ClausesAt T Gl S R Γ t r sh true
end

/-- A construct of the program's `k`-th definition: it names only definitions before that one. -/
abbrev Expr (T : Signatures) (k : Nat) := ExprAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef
abbrev Exprs (T : Signatures) (k : Nat) := ExprsAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef
abbrev Items (T : Signatures) (k : Nat) := ItemsAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef
abbrev Patch (T : Signatures) (k : Nat) := PatchAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef
abbrev Clauses (T : Signatures) (k : Nat) := ClausesAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef

/-- A site of any signature. -/
abbrev AnyRef (S : List Ty → Ty → Type) := (Γ : List Ty) × (t : Ty) × S Γ t

section
variable {Gl Gl' : Ty → Type} {S S' : List Ty → Ty → Type} {R R' : Type}

mutual
/-- The globals an expression names, in the order it writes them. -/
def ExprAt.globals {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → List ((t : Ty) × Gl t)
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => []
  | .global g => [⟨_, g⟩]
  | .ctor _ es _ | .tuple es _ => ExprsAt.globals es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.globals e
  | .update _ e p _ => ExprAt.globals e ++ PatchAt.globals p
  | .call g args => ExprAt.globals g ++ ExprsAt.globals args
  | .let_ e b | .bin _ e b _ => ExprAt.globals e ++ ExprAt.globals b
  | .case e cs _ _ => ExprAt.globals e ++ ClausesAt.globals cs
  | .list items _ => ItemsAt.globals items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.globals env
def ExprsAt.globals {Γ ts : List Ty} : ExprsAt T Gl S R Γ ts → List ((t : Ty) × Gl t)
  | .nil => []
  | .cons e es => ExprAt.globals e ++ ExprsAt.globals es
def ItemsAt.globals {Γ : List Ty} {t : Ty} : ItemsAt T Gl S R Γ t → List ((t : Ty) × Gl t)
  | .nil => []
  | .cons e es => ExprAt.globals e ++ ItemsAt.globals es
def PatchAt.globals {Γ ts : List Ty} : PatchAt T Gl S R Γ ts → List ((t : Ty) × Gl t)
  | .nil => []
  | .keep rest => PatchAt.globals rest
  | .set e rest => ExprAt.globals e ++ PatchAt.globals rest
def ClausesAt.globals {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    ClausesAt T Gl S R Γ t r sh ne → List ((t : Ty) × Gl t)
  | .nil => []
  | .cons _ body rest => ExprAt.globals body ++ ClausesAt.globals rest
  | .guarded _ g body rest => ExprAt.globals g ++ ExprAt.globals body ++ ClausesAt.globals rest
end

mutual
/-- The sites an expression names, in the order it writes them. -/
def ExprAt.sites {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → List (AnyRef S)
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
  | .ctor _ es _ | .tuple es _ => ExprsAt.sites es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.sites e
  | .update _ e p _ => ExprAt.sites e ++ PatchAt.sites p
  | .call g args => ExprAt.sites g ++ ExprsAt.sites args
  | .let_ e b | .bin _ e b _ => ExprAt.sites e ++ ExprAt.sites b
  | .case e cs _ _ => ExprAt.sites e ++ ClausesAt.sites cs
  | .list items _ => ItemsAt.sites items
  | .close s env _ | .closeRequest s env _ _ => ⟨_, _, s⟩ :: ExprsAt.sites env
def ExprsAt.sites {Γ ts : List Ty} : ExprsAt T Gl S R Γ ts → List (AnyRef S)
  | .nil => []
  | .cons e es => ExprAt.sites e ++ ExprsAt.sites es
def ItemsAt.sites {Γ : List Ty} {t : Ty} : ItemsAt T Gl S R Γ t → List (AnyRef S)
  | .nil => []
  | .cons e es => ExprAt.sites e ++ ItemsAt.sites es
def PatchAt.sites {Γ ts : List Ty} : PatchAt T Gl S R Γ ts → List (AnyRef S)
  | .nil => []
  | .keep rest => PatchAt.sites rest
  | .set e rest => ExprAt.sites e ++ PatchAt.sites rest
def ClausesAt.sites {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S R Γ t r sh ne → List (AnyRef S)
  | .nil => []
  | .cons _ body rest => ExprAt.sites body ++ ClausesAt.sites rest
  | .guarded _ g body rest => ExprAt.sites g ++ ExprAt.sites body ++ ClausesAt.sites rest
end

section
variable (pg : (t : Ty) → Gl t → Prop) (ps : (Γ : List Ty) → (t : Ty) → S Γ t → Prop)

mutual
/-- Every global an expression names has `pg`, and every site `ps`. -/
def ExprAt.Uses {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → Prop
  | .int _ | .str _ | .bool _ | .var _ | .prim .. => True
  | .global g => pg _ g
  | .ctor _ es _ | .tuple es _ => ExprsAt.Uses es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.Uses e
  | .update _ e p _ => ExprAt.Uses e ∧ PatchAt.Uses p
  | .call g args => ExprAt.Uses g ∧ ExprsAt.Uses args
  | .let_ e b | .bin _ e b _ => ExprAt.Uses e ∧ ExprAt.Uses b
  | .case e cs _ _ => ExprAt.Uses e ∧ ClausesAt.Uses cs
  | .list items _ => ItemsAt.Uses items
  | .close s env _ | .closeRequest s env _ _ => ps _ _ s ∧ ExprsAt.Uses env
def ExprsAt.Uses {Γ ts : List Ty} : ExprsAt T Gl S R Γ ts → Prop
  | .nil => True
  | .cons e es => ExprAt.Uses e ∧ ExprsAt.Uses es
def ItemsAt.Uses {Γ : List Ty} {t : Ty} : ItemsAt T Gl S R Γ t → Prop
  | .nil => True
  | .cons e es => ExprAt.Uses e ∧ ItemsAt.Uses es
def PatchAt.Uses {Γ ts : List Ty} : PatchAt T Gl S R Γ ts → Prop
  | .nil => True
  | .keep rest => PatchAt.Uses rest
  | .set e rest => ExprAt.Uses e ∧ PatchAt.Uses rest
def ClausesAt.Uses {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S R Γ t r sh ne → Prop
  | .nil => True
  | .cons _ body rest => ExprAt.Uses body ∧ ClausesAt.Uses rest
  | .guarded _ g body rest => ExprAt.Uses g ∧ ExprAt.Uses body ∧ ClausesAt.Uses rest
end

variable (fg : {t : Ty} → (g : Gl t) → pg t g → Gl' t) (fs : {Γ : List Ty} → {t : Ty} → (s : S Γ t) → ps Γ t s → S' Γ t)
  (fr : R → R')

mutual
/-- The expression over other references: `fg` and `fs` take each with the proof of what `Uses` says of it. -/
def ExprAt.map {Γ : List Ty} {t : Ty} : (e : ExprAt T Gl S R Γ t) → e.Uses pg ps → ExprAt T Gl' S' R' Γ t
  | .int n, _ => .int n
  | .str s, _ => .str s
  | .bool b, _ => .bool b
  | .var v, _ => .var v
  | .global g, h => .global (fg g h)
  | .prim p args ok m, _ => .prim p args ok ⟨fr m.ref, m.lit⟩
  | .ctor v es r, h => .ctor v (ExprsAt.map es h) (fr r)
  | .tuple es r, h => .tuple (ExprsAt.map es h) (fr r)
  | .field l k hk e r, h => .field l k hk (ExprAt.map e h) (fr r)
  | .index e k r, h => .index (ExprAt.map e h) k (fr r)
  | .lam e, h => .lam (ExprAt.map e h)
  | .not e, h => .not (ExprAt.map e h)
  | .neg e, h => .neg (ExprAt.map e h)
  | .update hfs e p r, h => .update hfs (ExprAt.map e h.1) (PatchAt.map p h.2) (fr r)
  | .call g args, h => .call (ExprAt.map g h.1) (ExprsAt.map args h.2)
  | .let_ e b, h => .let_ (ExprAt.map e h.1) (ExprAt.map b h.2)
  | .bin op e b r, h => .bin op (ExprAt.map e h.1) (ExprAt.map b h.2) (fr r)
  | .case e cs hc r, h => .case (ExprAt.map e h.1) (ClausesAt.map cs h.2) hc (fr r)
  | .list items r, h => .list (ItemsAt.map items h) (fr r)
  | .close s env ht, h => .close (fs s h.1) (ExprsAt.map env h.2) ht
  | .closeRequest s env hps hr, h => .closeRequest (fs s h.1) (ExprsAt.map env h.2) hps hr
def ExprsAt.map {Γ ts : List Ty} : (es : ExprsAt T Gl S R Γ ts) → es.Uses pg ps → ExprsAt T Gl' S' R' Γ ts
  | .nil, _ => .nil
  | .cons e es, h => .cons (ExprAt.map e h.1) (ExprsAt.map es h.2)
def ItemsAt.map {Γ : List Ty} {t : Ty} : (es : ItemsAt T Gl S R Γ t) → es.Uses pg ps → ItemsAt T Gl' S' R' Γ t
  | .nil, _ => .nil
  | .cons e es, h => .cons (ExprAt.map e h.1) (ItemsAt.map es h.2)
def PatchAt.map {Γ ts : List Ty} : (p : PatchAt T Gl S R Γ ts) → p.Uses pg ps → PatchAt T Gl' S' R' Γ ts
  | .nil, _ => .nil
  | .keep rest, h => .keep (PatchAt.map rest h)
  | .set e rest, h => .set (ExprAt.map e h.1) (PatchAt.map rest h.2)
def ClausesAt.map {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T Gl S R Γ t r sh ne) → cs.Uses pg ps → ClausesAt T Gl' S' R' Γ t r sh ne
  | .nil, _ => .nil
  | .cons p body rest, h => .cons p (ExprAt.map body h.1) (ClausesAt.map rest h.2)
  | .guarded p g body rest, h => .guarded p (ExprAt.map g h.1) (ExprAt.map body h.2.1) (ClausesAt.map rest h.2.2)
end

end

end

structure SiteDefAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) (Γ : List Ty) (t : Ty) where
  ref : R
  body : ExprAt T Gl S R Γ t

/-- What a definition is, by its signature. -/
def Signature.DefAt (T : TypeTable) (Gl : Ty → Type) (S : List Ty → Ty → Type) (R : Type) : Signature → Type
  | .global _ t => ExprAt T Gl S R [] t
  | .site _ Γ t => SiteDefAt T Gl S R Γ t

abbrev SiteDef (T : Signatures) (k : Nat) := SiteDefAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef

/-- The program's `k`-th definition. -/
abbrev Signature.Def (T : Signatures) (k : Nat) : Signature → Type := Signature.DefAt T (T.GlobalBelow k) (T.SiteBelow k) NodeRef

def Signature.captured : Signature → List Ty
  | .global .. => []
  | .site _ Γ _ => Γ

def Signature.ty : Signature → Ty
  | .global _ t | .site _ _ t => t

def Signature.DefAt.body {T : TypeTable} {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} : {s : Signature} →
    s.DefAt T Gl S R → ExprAt T Gl S R s.captured s.ty
  | .global .., e => e
  | .site .., d => SiteDefAt.body d

/-- A program's code: a definition for every signature, naming only definitions before it. -/
structure Code (T : Signatures) where
  define : (k : Nat) → (s : Signature) → T.signatures[k]? = some s → s.Def T k

namespace Code

variable {T : Signatures} (D : Code T) {n : Nat}

def global {t : Ty} (g : T.GlobalBelow n t) : Expr T g.2.place [] t := D.define g.2.place _ g.2.getElem?_place

def site {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t) : SiteDef T s.2.place Γ t := D.define s.2.place _ s.2.getElem?_place

/-- The `k`-th definition's expression. -/
def body (k : Nat) (h : k < T.size) : Expr T k T.signatures[k].captured T.signatures[k].ty :=
  (D.define k _ (Array.getElem?_eq_getElem h)).body

section
variable {α : Type} (step : {k : Nat} → {Γ : List Ty} → {t : Ty} → Expr T k Γ t → (Fin k → α) → α)

/-- One entry for each of the first `n` definitions, each made from its expression and the entries before it. -/
def rows : (n : Nat) → n ≤ T.size → Vector α n
  | 0, _ => #v[]
  | n + 1, h =>
    let before := rows n (Nat.le_of_succ_le h)
    before.push (step (D.body n h) fun j => before[j])

theorem rows_get : {n : Nat} → (h : n ≤ T.size) → (k : Nat) → (hk : k < n) →
    (D.rows step n h)[k] = step (D.body k (Nat.lt_of_lt_of_le hk h)) fun j => (D.rows step n h)[j]
  | n + 1, h, k, hk => by
    have e (j : Nat) (hj : j < n) : (D.rows step (n + 1) h)[j] = (D.rows step n (Nat.le_of_succ_le h))[j] := by
      simp only [rows]; exact Vector.getElem_push_lt hj
    by_cases hkn : k < n
    · rw [e k hkn, rows_get _ k hkn]; congr 1; funext j; exact (e j (Nat.lt_trans j.2 hkn)).symm
    · obtain rfl : k = n := by omega
      have : (fun j : Fin k => (D.rows step (k + 1) h)[j]) = fun j => (D.rows step k (Nat.le_of_succ_le h))[j] := by
        funext j; exact e j j.2
      rw [this]; simp only [rows, Vector.getElem_push_eq]

/-- One entry for each definition, each made from its expression and the entries before it (`table_get`). -/
def table : Vector α T.size := D.rows step T.size (Nat.le_refl _)

theorem table_get (k : Nat) (hk : k < T.size) : (D.table step)[k] = step (D.body k hk) fun j => (D.table step)[j] :=
  D.rows_get step _ k hk

end

end Code

/-- A definition's entry in a table of the whole program. -/
def Signatures.At.entry {T : Signatures} {α : Type} {n : Nat} {s : Signature} (h : T.At n s) (tbl : Vector α T.size) : α :=
  tbl[h.place]'h.lt_size.place_lt

/-- A global's entry, and a site's, in a table of the definitions before the one that names it. -/
def Signatures.GlobalBelow.entry {T : Signatures} {α : Type} {n : Nat} {t : Ty} (g : T.GlobalBelow n t) (tbl : Fin n → α) : α :=
  tbl ⟨g.2.place, g.2.place_lt⟩

def Signatures.SiteBelow.entry {T : Signatures} {α : Type} {n : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow n Γ t)
    (tbl : Fin n → α) : α :=
  tbl ⟨s.2.place, s.2.place_lt⟩

/-- A definition's entry is made from its own expression and the entries it names. -/
theorem Code.entry_table {T : Signatures} (D : Code T) {α : Type}
    (step : {k : Nat} → {Γ : List Ty} → {t : Ty} → Expr T k Γ t → (Fin k → α) → α) {n : Nat} {s : Signature} (h : T.At n s) :
    h.entry (D.table step) = step (D.define h.place s h.getElem?_place).body fun j =>
        (D.table step)[j.1]'(Nat.lt_trans j.2 h.lt_size.place_lt) := by
  refine (D.table_get step h.place h.lt_size.place_lt).trans ?_
  have : ∀ (s' : Signature) (e : T.signatures[h.place]? = some s'), step (D.body h.place h.lt_size.place_lt) =
      step (D.define h.place s' e).body := by
    intro s' e
    obtain ⟨-, rfl⟩ := Array.getElem?_eq_some_iff.1 e
    rfl
  exact congrFun (this s h.getElem?_place) _

/-- What holds of every global's expression and every site's body holds of every definition's. -/
theorem Code.body_of {T : Signatures} (D : Code T) {Q : {k : Nat} → {Γ : List Ty} → {t : Ty} → Expr T k Γ t → Prop}
    (hg : ∀ {t : Ty} (g : T.Global t), Q (D.global g)) (hs : ∀ {Γ : List Ty} {t : Ty} (s : T.Site Γ t), Q (D.site s).body)
    (k : Nat) (hk : k < T.size) : Q (D.body k hk) := by
  have key : ∀ (s : Signature) (e : T.signatures[k]? = some s), Q (D.define k s e).body := by
    intro s e
    have hat : T.At T.size s := ⟨k, hk, e⟩
    have move : ∀ (j : Nat) (e' : T.signatures[j]? = some s), j = k → Q (D.define j s e').body → Q (D.define k s e).body := by
      rintro j e' rfl h; exact h
    refine move _ hat.getElem?_place (hat.place_eq e) ?_
    cases s with
    | global n t => exact hg (t := t) ⟨n, hat⟩
    | site n Γ t => exact hs (Γ := Γ) (t := t) ⟨n, hat⟩
  exact key _ _

/-- One entry per type of a context, innermost first, read by a `Var` so no position can miss. -/
def Table (α : Type) : List Ty → Type
  | [] => Unit
  | _ :: G => α × Table α G

def Table.append {α : Type} : {Δ Γ : List Ty} → Table α Δ → Table α Γ → Table α (Δ ++ Γ)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, Table.append xs ys)

def Table.ofFn {α : Type} (f : Nat → α) : (G : List Ty) → Table α G :=
  go 0
where
  go (k : Nat) : (G : List Ty) → Table α G
    | [] => ()
    | _ :: G => (f k, go (k + 1) G)

def Var.entry {α : Type} : {G : List Ty} → {t : Ty} → Var G t → Table α G → α
  | _ :: _, _, .here, (x, _) => x
  | _ :: _, _, .there v, (_, xs) => v.entry xs

theorem Var.entry_here {α : Type} {G : List Ty} {t : Ty} (x : α) (xs : Table α G) :
    (Var.here : Var (t :: G) t).entry (show Table α (t :: G) from (x, xs)) = x := rfl

theorem Var.entry_there {α : Type} {G : List Ty} {t u : Ty} (v : Var G t) (x : α) (xs : Table α G) :
    (Var.there v : Var (u :: G) t).entry (show Table α (u :: G) from (x, xs)) = v.entry xs := rfl

/-! A property of every type an expression is at, every type argument of a primitive it names, and every type a closure
in it captures. The elaborator builds each expression with every such type within the type table (`ExprAt.Within`), so
a line can name each declared type an expression meets. -/

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} (P : Ty → Prop)

abbrev ExprAt.ty {Γ : List Ty} {t : Ty} (_ : ExprAt T Gl S R Γ t) : Ty := t

mutual
def ExprAt.Parts {Γ : List Ty} {t : Ty} : ExprAt T Gl S R Γ t → Prop
  | .int _ | .str _ | .bool _ | .var _ | .global _ => True
  | .prim _ args _ _ => ∀ a ∈ args, P a
  | .ctor _ es _ | .tuple es _ => ExprsAt.All es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => P e.ty ∧ ExprAt.Parts e
  | .update _ e p _ => (P e.ty ∧ ExprAt.Parts e) ∧ PatchAt.All p
  | .call g args => (P g.ty ∧ ExprAt.Parts g) ∧ ExprsAt.All args
  | .let_ e b | .bin _ e b _ => (P e.ty ∧ ExprAt.Parts e) ∧ (P b.ty ∧ ExprAt.Parts b)
  | .case e cs _ _ => (P e.ty ∧ ExprAt.Parts e) ∧ ClausesAt.All cs
  | .list items _ => ItemsAt.All items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.All env
def ExprsAt.All {Γ ts : List Ty} : ExprsAt T Gl S R Γ ts → Prop
  | .nil => True
  | .cons e es => (P e.ty ∧ ExprAt.Parts e) ∧ ExprsAt.All es
def ItemsAt.All {Γ : List Ty} {t : Ty} : ItemsAt T Gl S R Γ t → Prop
  | .nil => True
  | .cons e es => (P e.ty ∧ ExprAt.Parts e) ∧ ItemsAt.All es
def PatchAt.All {Γ ts : List Ty} : PatchAt T Gl S R Γ ts → Prop
  | .nil => True
  | .keep rest => PatchAt.All rest
  | .set e rest => (P e.ty ∧ ExprAt.Parts e) ∧ PatchAt.All rest
def ClausesAt.All {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S R Γ t r sh ne → Prop
  | .nil => True
  | .cons _ body rest => (P body.ty ∧ ExprAt.Parts body) ∧ ClausesAt.All rest
  | .guarded _ g body rest =>
    (P g.ty ∧ ExprAt.Parts g) ∧ (P body.ty ∧ ExprAt.Parts body) ∧ ClausesAt.All rest
end

abbrev ExprAt.All {Γ : List Ty} {t : Ty} (e : ExprAt T Gl S R Γ t) : Prop := P t ∧ e.Parts P

def Code.All {T : Signatures} (D : Code T) : Prop :=
  (∀ {t : Ty} (g : T.Global t), (D.global g).All P) ∧ ∀ {Γ : List Ty} {t : Ty} (s : T.Site Γ t), P (.tuple Γ) ∧ (D.site s).body.All P

end

/-! A property of every construct an expression names, but not in the bodies of its sites. -/

section
variable {Gl : Ty → Type} {S : List Ty → Ty → Type} (W : NodeRef → Prop)

mutual
def ExprAt.Placed {Γ : List Ty} {t : Ty} : ExprAt T Gl S NodeRef Γ t → Prop
  | .int _ | .str _ | .bool _ | .var _ | .global _ => True
  | .prim _ _ _ pl => W pl.ref
  | .ctor _ es pl | .tuple es pl => W pl ∧ ExprsAt.Placed es
  | .field _ _ _ e pl | .index e _ pl => W pl ∧ ExprAt.Placed e
  | .lam e | .not e | .neg e => ExprAt.Placed e
  | .update _ e p pl => W pl ∧ ExprAt.Placed e ∧ PatchAt.Placed p
  | .call g args => ExprAt.Placed g ∧ ExprsAt.Placed args
  | .let_ e b => ExprAt.Placed e ∧ ExprAt.Placed b
  | .bin _ e b pl => W pl ∧ ExprAt.Placed e ∧ ExprAt.Placed b
  | .case e cs _ pl => W pl ∧ ExprAt.Placed e ∧ ClausesAt.Placed cs
  | .list items pl => W pl ∧ ItemsAt.Placed items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.Placed env
def ExprsAt.Placed {Γ ts : List Ty} : ExprsAt T Gl S NodeRef Γ ts → Prop
  | .nil => True
  | .cons e es => ExprAt.Placed e ∧ ExprsAt.Placed es
def ItemsAt.Placed {Γ : List Ty} {t : Ty} : ItemsAt T Gl S NodeRef Γ t → Prop
  | .nil => True
  | .cons e es => ExprAt.Placed e ∧ ItemsAt.Placed es
def PatchAt.Placed {Γ ts : List Ty} : PatchAt T Gl S NodeRef Γ ts → Prop
  | .nil => True
  | .keep rest => PatchAt.Placed rest
  | .set e rest => ExprAt.Placed e ∧ PatchAt.Placed rest
def ClausesAt.Placed {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T Gl S NodeRef Γ t r sh ne → Prop
  | .nil => True
  | .cons _ body rest => ExprAt.Placed body ∧ ClausesAt.Placed rest
  | .guarded _ g body rest => ExprAt.Placed g ∧ ExprAt.Placed body ∧ ClausesAt.Placed rest
end

def Code.Placed {T : Signatures} (D : Code T) : Prop :=
  (∀ {t : Ty} (g : T.Global t), (D.global g).Placed W) ∧
    ∀ {Γ : List Ty} {t : Ty} (s : T.Site Γ t), W (D.site s).ref ∧ (D.site s).body.Placed W

end

abbrev ExprAt.Within {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type} {Γ : List Ty} {t : Ty} (N : DeclaredName → Bool)
    (e : ExprAt T Gl S R Γ t) : Prop :=
  e.All fun u => u.within N = true

abbrev Code.Within {T : Signatures} (N : DeclaredName → Bool) (D : Code T) : Prop := D.All fun u => u.within N = true

end Tazuna.Ir
