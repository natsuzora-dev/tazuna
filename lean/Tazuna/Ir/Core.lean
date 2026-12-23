import Tazuna.Ir.Builtin
import Tazuna.Ir.Place
import Tazuna.Ir.TyFold
import Tazuna.Ir.TyRequests
import Tazuna.Ir.TyDecl
import Tazuna.Ir.TypeKey

namespace Tazuna.Ir

variable {T : TypeTable}

/-- A function or constant the spec writes, by its name with its module, at type arguments. -/
structure GlobalName where
  name : String
  args : List Ty
deriving DecidableEq

structure SiteName where
  global : GlobalName
  ordinal : Nat
deriving DecidableEq

/-- `label` shows the literals of a send's payload on the site that handles its response, and is empty on other sites. -/
structure SiteId extends SiteName where
  digest : String
  label : String
  ref : NodeRef
deriving DecidableEq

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

abbrev AnyVar (Γ : List Ty) := (t : Ty) × Var Γ t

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
/-- A construct the solver may have no terms for carries its name in the spec, an `R`, which check's line places. `L` names
sites. -/
inductive ExprAt (T : TypeTable) (L R : Type) (G : List Ty) : List Ty → Ty → Type
  | int {Γ} (n : Int) : ExprAt T L R G Γ .int
  | str {Γ} (s : Str) : ExprAt T L R G Γ .str
  | bool {Γ} (b : Bool) : ExprAt T L R G Γ .bool
  | var {Γ t} (v : Var Γ t) : ExprAt T L R G Γ t
  | global {Γ t} (v : Var G t) : ExprAt T L R G Γ t
  | ctor {Γ i args} (v : Fin (TypeDecl.altsAt T i args).length) (es : ExprsAt T L R G Γ ((TypeDecl.altsAt T i args).get v).tys)
      (ref : R) : ExprAt T L R G Γ (.adt i args)
  | field {Γ i args ft} (label : String) (k : Nat) (hk : ∀ a ∈ TypeDecl.altsAt T i args, a.tys[k]? = some ft)
      (e : ExprAt T L R G Γ (.adt i args)) (ref : R) : ExprAt T L R G Γ ft
  | index {Γ ts} (e : ExprAt T L R G Γ (.tuple ts)) (k : Fin ts.length) (ref : R) : ExprAt T L R G Γ (ts.get k)
  | update {Γ i args fs} (hfs : TypeDecl.altsAt T i args = [fs]) (e : ExprAt T L R G Γ (.adt i args))
      (p : PatchAt T L R G Γ fs.tys) (ref : R) : ExprAt T L R G Γ (.adt i args)
  | call {Γ ps r} (f : ExprAt T L R G Γ (.fn ps r)) (args : ExprsAt T L R G Γ ps) : ExprAt T L R G Γ r
  | lam {Γ ps r} (body : ExprAt T L R G (ps ++ Γ) r) : ExprAt T L R G Γ (.fn ps r)
  | let_ {Γ t r} (e : ExprAt T L R G Γ t) (body : ExprAt T L R G (t :: Γ) r) : ExprAt T L R G Γ r
  | case {Γ t r sh} (e : ExprAt T L R G Γ t) (cs : ClausesAt T L R G Γ t r sh true) (hc : Exhaustive T t sh) (ref : R) :
      ExprAt T L R G Γ r
  | list {Γ t} (items : ItemsAt T L R G Γ t) (ref : R) : ExprAt T L R G Γ (.list t)
  | tuple {Γ ts} (es : ExprsAt T L R G Γ ts) (ref : R) : ExprAt T L R G Γ (.tuple ts)
  | bin {Γ a b c} (op : BinOp T a b c) (l : ExprAt T L R G Γ a) (r : ExprAt T L R G Γ b) (ref : R) : ExprAt T L R G Γ c
  | not {Γ} (e : ExprAt T L R G Γ .bool) : ExprAt T L R G Γ .bool
  | neg {Γ} (e : ExprAt T L R G Γ .int) : ExprAt T L R G Γ .int
  /-- A built-in, where the spec names it: the structure values it builds carry that ref. -/
  | prim {Γ} (p : Prim) (args : List Ty) (h : p.ok T args = true) (ref : PrimMark R p) : ExprAt T L R G Γ (p.ty.inst args)
  | close {Γ Γ' t} (site : L) (env : ExprsAt T L R G Γ Γ') (hΓ : (Ty.tuple Γ').isStructureFree T = true)
      (hF : (Ty.tuple Γ').holdsFn T = false) (ht : t.isStructureFree T = true)
      (body : ExprAt T L R G Γ' t) : ExprAt T L R G Γ (.dsl .closure [t])
  | closeRequest {Γ Γ' ps r} (site : L) (env : ExprsAt T L R G Γ Γ') (hΓ : (Ty.tuple Γ').isStructureFree T = true)
      (hF : (Ty.tuple Γ').holdsFn T = false)
      (hps : (Ty.tuple ps).isStructureFree T = true) (hr : r.isStructureFree T = false) (body : ExprAt T L R G Γ' (.fn ps r)) :
      ExprAt T L R G Γ (.dsl .requestClosure [.fn ps r])
inductive ExprsAt (T : TypeTable) (L R : Type) (G : List Ty) : List Ty → List Ty → Type
  | nil {Γ} : ExprsAt T L R G Γ []
  | cons {Γ t ts} (e : ExprAt T L R G Γ t) (es : ExprsAt T L R G Γ ts) : ExprsAt T L R G Γ (t :: ts)
inductive ItemsAt (T : TypeTable) (L R : Type) (G : List Ty) : List Ty → Ty → Type
  | nil {Γ t} : ItemsAt T L R G Γ t
  | cons {Γ t} (e : ExprAt T L R G Γ t) (es : ItemsAt T L R G Γ t) : ItemsAt T L R G Γ t
inductive PatchAt (T : TypeTable) (L R : Type) (G : List Ty) : List Ty → List Ty → Type
  | nil {Γ} : PatchAt T L R G Γ []
  | keep {Γ t ts} (rest : PatchAt T L R G Γ ts) : PatchAt T L R G Γ (t :: ts)
  | set {Γ t ts} (e : ExprAt T L R G Γ t) (rest : PatchAt T L R G Γ ts) : PatchAt T L R G Γ (t :: ts)
inductive ClausesAt (T : TypeTable) (L R : Type) (G : List Ty) : List Ty → Ty → Ty → List Shape → Bool → Type
  | nil {Γ t r} : ClausesAt T L R G Γ t r [] false
  | cons {Γ t r sh ne} {Δ : List Ty} (p : Pat T t Δ) (body : ExprAt T L R G (Δ ++ Γ) r) (rest : ClausesAt T L R G Γ t r sh ne) :
      ClausesAt T L R G Γ t r (p.shape :: sh) true
  | guarded {Γ t r sh ne} {Δ : List Ty} (p : Pat T t Δ) (guard : ExprAt T L R G (Δ ++ Γ) .bool) (body : ExprAt T L R G (Δ ++ Γ) r)
      (rest : ClausesAt T L R G Γ t r sh ne) : ClausesAt T L R G Γ t r sh true
end

abbrev Expr (T : TypeTable) := ExprAt T SiteId NodeRef
abbrev Exprs (T : TypeTable) := ExprsAt T SiteId NodeRef
abbrev Items (T : TypeTable) := ItemsAt T SiteId NodeRef
abbrev Patch (T : TypeTable) := PatchAt T SiteId NodeRef
abbrev Clauses (T : TypeTable) := ClausesAt T SiteId NodeRef


section
variable {L L' R R' : Type} {G : List Ty} (g : R → R')

mutual
/-- The sites of the expression, closure sites before the sites inside them, left to right. -/
def ExprAt.siteList {Γ : List Ty} {t : Ty} : ExprAt T L R G Γ t → List L
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
  | .ctor _ es _ | .tuple es _ => ExprsAt.siteList es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => ExprAt.siteList e
  | .update _ e p _ => ExprAt.siteList e ++ PatchAt.siteList p
  | .call g args => ExprAt.siteList g ++ ExprsAt.siteList args
  | .let_ e b | .bin _ e b _ => ExprAt.siteList e ++ ExprAt.siteList b
  | .case e cs _ _ => ExprAt.siteList e ++ ClausesAt.siteList cs
  | .list items _ => ItemsAt.siteList items
  | .close s env _ _ _ b | .closeRequest s env _ _ _ _ b => s :: (ExprsAt.siteList env ++ ExprAt.siteList b)
def ExprsAt.siteList {Γ ts : List Ty} : ExprsAt T L R G Γ ts → List L
  | .nil => []
  | .cons e es => ExprAt.siteList e ++ ExprsAt.siteList es
def ItemsAt.siteList {Γ : List Ty} {t : Ty} : ItemsAt T L R G Γ t → List L
  | .nil => []
  | .cons e es => ExprAt.siteList e ++ ItemsAt.siteList es
def PatchAt.siteList {Γ ts : List Ty} : PatchAt T L R G Γ ts → List L
  | .nil => []
  | .keep rest => PatchAt.siteList rest
  | .set e rest => ExprAt.siteList e ++ PatchAt.siteList rest
def ClausesAt.siteList {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T L R G Γ t r sh ne → List L
  | .nil => []
  | .cons _ body rest => ExprAt.siteList body ++ ClausesAt.siteList rest
  | .guarded _ g body rest => ExprAt.siteList g ++ ExprAt.siteList body ++ ClausesAt.siteList rest
end

mutual
/-- The expression with its `i`-th site (`siteList`) replaced by `f (k + i)`. -/
def ExprAt.relabelFrom (f : Nat → L → L') {Γ : List Ty} {t : Ty} (k : Nat) : ExprAt T L R G Γ t → ExprAt T L' R G Γ t
  | .int n => .int n
  | .str s => .str s
  | .bool b => .bool b
  | .var v => .var v
  | .global v => .global v
  | .prim p args h pl => .prim p args h pl
  | .ctor v es pl => .ctor v (ExprsAt.relabelFrom f k es) pl
  | .tuple es pl => .tuple (ExprsAt.relabelFrom f k es) pl
  | .field l i hk e pl => .field l i hk (ExprAt.relabelFrom f k e) pl
  | .index e i pl => .index (ExprAt.relabelFrom f k e) i pl
  | .lam e => .lam (ExprAt.relabelFrom f k e)
  | .not e => .not (ExprAt.relabelFrom f k e)
  | .neg e => .neg (ExprAt.relabelFrom f k e)
  | .update hfs e p pl => .update hfs (ExprAt.relabelFrom f k e) (PatchAt.relabelFrom f (k + e.siteList.length) p) pl
  | .call g args => .call (ExprAt.relabelFrom f k g) (ExprsAt.relabelFrom f (k + g.siteList.length) args)
  | .let_ e b => .let_ (ExprAt.relabelFrom f k e) (ExprAt.relabelFrom f (k + e.siteList.length) b)
  | .bin op e b pl => .bin op (ExprAt.relabelFrom f k e) (ExprAt.relabelFrom f (k + e.siteList.length) b) pl
  | .case e cs hc pl => .case (ExprAt.relabelFrom f k e) (ClausesAt.relabelFrom f (k + e.siteList.length) cs) hc pl
  | .list items pl => .list (ItemsAt.relabelFrom f k items) pl
  | .close s env hΓ hF ht b =>
    .close (f k s) (ExprsAt.relabelFrom f (k + 1) env) hΓ hF ht (ExprAt.relabelFrom f (k + 1 + env.siteList.length) b)
  | .closeRequest s env hΓ hF hps hr b =>
    .closeRequest (f k s) (ExprsAt.relabelFrom f (k + 1) env) hΓ hF hps hr
      (ExprAt.relabelFrom f (k + 1 + env.siteList.length) b)
def ExprsAt.relabelFrom (f : Nat → L → L') {Γ ts : List Ty} (k : Nat) : ExprsAt T L R G Γ ts → ExprsAt T L' R G Γ ts
  | .nil => .nil
  | .cons e es => .cons (ExprAt.relabelFrom f k e) (ExprsAt.relabelFrom f (k + e.siteList.length) es)
def ItemsAt.relabelFrom (f : Nat → L → L') {Γ : List Ty} {t : Ty} (k : Nat) : ItemsAt T L R G Γ t → ItemsAt T L' R G Γ t
  | .nil => .nil
  | .cons e es => .cons (ExprAt.relabelFrom f k e) (ItemsAt.relabelFrom f (k + e.siteList.length) es)
def PatchAt.relabelFrom (f : Nat → L → L') {Γ ts : List Ty} (k : Nat) : PatchAt T L R G Γ ts → PatchAt T L' R G Γ ts
  | .nil => .nil
  | .keep rest => .keep (PatchAt.relabelFrom f k rest)
  | .set e rest => .set (ExprAt.relabelFrom f k e) (PatchAt.relabelFrom f (k + e.siteList.length) rest)
def ClausesAt.relabelFrom (f : Nat → L → L') {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (k : Nat) :
    ClausesAt T L R G Γ t r sh ne → ClausesAt T L' R G Γ t r sh ne
  | .nil => .nil
  | .cons p body rest => .cons p (ExprAt.relabelFrom f k body) (ClausesAt.relabelFrom f (k + body.siteList.length) rest)
  | .guarded p g body rest => .guarded p (ExprAt.relabelFrom f k g) (ExprAt.relabelFrom f (k + g.siteList.length) body)
      (ClausesAt.relabelFrom f (k + g.siteList.length + body.siteList.length) rest)
end

mutual
/-- The expression with each site replaced by `f`'s and each construct named by `g`. -/
def ExprAt.mapSitesIn {Γ : List Ty} {t : Ty} : (e : ExprAt T L R G Γ t) →
    ((s : L) → s ∈ e.siteList → L') → ExprAt T L' R' G Γ t
  | .int n, _ => .int n
  | .str s, _ => .str s
  | .bool b, _ => .bool b
  | .var v, _ => .var v
  | .global v, _ => .global v
  | .prim p args h pl, _ => .prim p args h ⟨g pl.ref, pl.lit⟩
  | .ctor v es pl, f => .ctor v (ExprsAt.mapSitesIn es fun s h => f s (by simpa [ExprAt.siteList] using h)) (g pl)
  | .tuple es pl, f => .tuple (ExprsAt.mapSitesIn es fun s h => f s (by simpa [ExprAt.siteList] using h)) (g pl)
  | .field l k hk e pl, f => .field l k hk (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h)) (g pl)
  | .index e k pl, f => .index (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h)) k (g pl)
  | .lam e, f => .lam (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .not e, f => .not (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .neg e, f => .neg (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .update hfs e p pl, f => .update hfs (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (PatchAt.mapSitesIn p fun s h => f s (by simp [ExprAt.siteList, h])) (g pl)
  | .call g args, f => .call (ExprAt.mapSitesIn g fun s h => f s (by simp [ExprAt.siteList, h]))
      (ExprsAt.mapSitesIn args fun s h => f s (by simp [ExprAt.siteList, h]))
  | .let_ e b, f => .let_ (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (ExprAt.mapSitesIn b fun s h => f s (by simp [ExprAt.siteList, h]))
  | .bin op e b pl, f => .bin op (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (ExprAt.mapSitesIn b fun s h => f s (by simp [ExprAt.siteList, h])) (g pl)
  | .case e cs hc pl, f => .case (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (ClausesAt.mapSitesIn cs fun s h => f s (by simp [ExprAt.siteList, h])) hc (g pl)
  | .list items pl, f => .list (ItemsAt.mapSitesIn items fun s h => f s (by simpa [ExprAt.siteList] using h)) (g pl)
  | .close s env hΓ hF ht b, f => .close (f s (by simp [ExprAt.siteList]))
      (ExprsAt.mapSitesIn env fun s' h => f s' (by simp [ExprAt.siteList, h])) hΓ hF ht
      (ExprAt.mapSitesIn b fun s' h => f s' (by simp [ExprAt.siteList, h]))
  | .closeRequest s env hΓ hF hps hr b, f => .closeRequest (f s (by simp [ExprAt.siteList]))
      (ExprsAt.mapSitesIn env fun s' h => f s' (by simp [ExprAt.siteList, h])) hΓ hF hps hr
      (ExprAt.mapSitesIn b fun s' h => f s' (by simp [ExprAt.siteList, h]))
def ExprsAt.mapSitesIn {Γ ts : List Ty} : (es : ExprsAt T L R G Γ ts) → ((s : L) → s ∈ es.siteList → L') →
    ExprsAt T L' R' G Γ ts
  | .nil, _ => .nil
  | .cons e es, f => .cons (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprsAt.siteList, h]))
      (ExprsAt.mapSitesIn es fun s h => f s (by simp [ExprsAt.siteList, h]))
def ItemsAt.mapSitesIn {Γ : List Ty} {t : Ty} : (es : ItemsAt T L R G Γ t) → ((s : L) → s ∈ es.siteList → L') →
    ItemsAt T L' R' G Γ t
  | .nil, _ => .nil
  | .cons e es, f => .cons (ExprAt.mapSitesIn e fun s h => f s (by simp [ItemsAt.siteList, h]))
      (ItemsAt.mapSitesIn es fun s h => f s (by simp [ItemsAt.siteList, h]))
def PatchAt.mapSitesIn {Γ ts : List Ty} : (p : PatchAt T L R G Γ ts) → ((s : L) → s ∈ p.siteList → L') →
    PatchAt T L' R' G Γ ts
  | .nil, _ => .nil
  | .keep rest, f => .keep (PatchAt.mapSitesIn rest fun s h => f s (by simpa [PatchAt.siteList] using h))
  | .set e rest, f => .set (ExprAt.mapSitesIn e fun s h => f s (by simp [PatchAt.siteList, h]))
      (PatchAt.mapSitesIn rest fun s h => f s (by simp [PatchAt.siteList, h]))
def ClausesAt.mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt T L R G Γ t r sh ne) → ((s : L) → s ∈ cs.siteList → L') → ClausesAt T L' R' G Γ t r sh ne
  | .nil, _ => .nil
  | .cons p body rest, f => .cons p (ExprAt.mapSitesIn body fun s h => f s (by simp [ClausesAt.siteList, h]))
      (ClausesAt.mapSitesIn rest fun s h => f s (by simp [ClausesAt.siteList, h]))
  | .guarded p g body rest, f => .guarded p (ExprAt.mapSitesIn g fun s h => f s (by simp [ClausesAt.siteList, h]))
      (ExprAt.mapSitesIn body fun s h => f s (by simp [ClausesAt.siteList, h]))
      (ClausesAt.mapSitesIn rest fun s h => f s (by simp [ClausesAt.siteList, h]))
end

end

inductive Defs (T : TypeTable) : List Ty → Type
  | nil : Defs T []
  | snoc {G} (defs : Defs T G) (t : Ty) (body : Expr T G [] t) : Defs T (t :: G)

/-- One entry per type of a context, its globals or its locals, innermost first, read by a `Var` so no position can
miss. -/
def GlobalTable (α : Type) : List Ty → Type
  | [] => Unit
  | _ :: G => α × GlobalTable α G

def GlobalTable.append {α : Type} : {Δ Γ : List Ty} → GlobalTable α Δ → GlobalTable α Γ → GlobalTable α (Δ ++ Γ)
  | [], _, (), ys => ys
  | _ :: _, _, (x, xs), ys => (x, GlobalTable.append xs ys)

def GlobalTable.ofFn {α : Type} (f : Nat → α) : (G : List Ty) → GlobalTable α G :=
  go 0
where
  go (k : Nat) : (G : List Ty) → GlobalTable α G
    | [] => ()
    | _ :: G => (f k, go (k + 1) G)

def Var.entry {α : Type} : {G : List Ty} → {t : Ty} → Var G t → GlobalTable α G → α
  | _ :: _, _, .here, (x, _) => x
  | _ :: _, _, .there v, (_, xs) => v.entry xs

theorem Var.entry_here {α : Type} {G : List Ty} {t : Ty} (x : α) (xs : GlobalTable α G) :
    (Var.here : Var (t :: G) t).entry (show GlobalTable α (t :: G) from (x, xs)) = x := rfl

theorem Var.entry_there {α : Type} {G : List Ty} {t u : Ty} (v : Var G t) (x : α) (xs : GlobalTable α G) :
    (Var.there v : Var (u :: G) t).entry (show GlobalTable α (u :: G) from (x, xs)) = v.entry xs := rfl

def Defs.table {α : Type} (f : {G : List Ty} → {t : Ty} → Expr T G [] t → GlobalTable α G → α) :
    {G : List Ty} → Defs T G → GlobalTable α G
  | _, .nil => ()
  | _, .snoc defs _ body => (f body (defs.table f), defs.table f)

inductive Defs.Prefix {G0 : List Ty} (d0 : Defs T G0) : {G : List Ty} → Defs T G → Type
  | refl : Defs.Prefix d0 d0
  | snoc {G : List Ty} {d : Defs T G} (p : Defs.Prefix d0 d) (t : Ty) (body : Expr T G [] t) :
      Defs.Prefix d0 (.snoc d t body)

def Defs.Prefix.trans {G0 G1 G2 : List Ty} {d0 : Defs T G0} {d1 : Defs T G1} {d2 : Defs T G2} :
    Defs.Prefix d0 d1 → Defs.Prefix d1 d2 → Defs.Prefix d0 d2
  | p, .refl => p
  | p, .snoc q t b => .snoc (p.trans q) t b

def Var.liftPre {G0 G : List Ty} {t : Ty} {d0 : Defs T G0} {d : Defs T G} : Defs.Prefix d0 d → Var G0 t → Var G t
  | .refl, x => x
  | .snoc p _ _, x => .there (x.liftPre p)

/-! A property of every type an expression is at, every type argument of a primitive it names, and every type a closure
in it captures. The elaborator builds each expression with every such type within the type table (`ExprAt.Within`), so
a line can name each declared type an expression meets. -/

section
variable {L R : Type} {G : List Ty} (P : Ty → Prop)

abbrev ExprAt.ty {Γ : List Ty} {t : Ty} (_ : ExprAt T L R G Γ t) : Ty := t

mutual
def ExprAt.Parts {Γ : List Ty} {t : Ty} : ExprAt T L R G Γ t → Prop
  | .int _ | .str _ | .bool _ | .var _ | .global _ => True
  | .prim _ args _ _ => ∀ a ∈ args, P a
  | .ctor _ es _ | .tuple es _ => ExprsAt.All es
  | .field _ _ _ e _ | .index e _ _ | .lam e | .not e | .neg e => P e.ty ∧ ExprAt.Parts e
  | .update _ e p _ => (P e.ty ∧ ExprAt.Parts e) ∧ PatchAt.All p
  | .call g args => (P g.ty ∧ ExprAt.Parts g) ∧ ExprsAt.All args
  | .let_ e b | .bin _ e b _ => (P e.ty ∧ ExprAt.Parts e) ∧ (P b.ty ∧ ExprAt.Parts b)
  | .case e cs _ _ => (P e.ty ∧ ExprAt.Parts e) ∧ ClausesAt.All cs
  | .list items _ => ItemsAt.All items
  | @ExprAt.close _ _ _ _ _ Γ' _ _ env _ _ _ b | @ExprAt.closeRequest _ _ _ _ _ Γ' _ _ _ env _ _ _ _ b =>
    P (Ty.tuple Γ') ∧ ExprsAt.All env ∧ (P b.ty ∧ ExprAt.Parts b)
def ExprsAt.All {Γ ts : List Ty} : ExprsAt T L R G Γ ts → Prop
  | .nil => True
  | .cons e es => (P e.ty ∧ ExprAt.Parts e) ∧ ExprsAt.All es
def ItemsAt.All {Γ : List Ty} {t : Ty} : ItemsAt T L R G Γ t → Prop
  | .nil => True
  | .cons e es => (P e.ty ∧ ExprAt.Parts e) ∧ ItemsAt.All es
def PatchAt.All {Γ ts : List Ty} : PatchAt T L R G Γ ts → Prop
  | .nil => True
  | .keep rest => PatchAt.All rest
  | .set e rest => (P e.ty ∧ ExprAt.Parts e) ∧ PatchAt.All rest
def ClausesAt.All {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt T L R G Γ t r sh ne → Prop
  | .nil => True
  | .cons _ body rest => (P body.ty ∧ ExprAt.Parts body) ∧ ClausesAt.All rest
  | .guarded _ g body rest =>
    (P g.ty ∧ ExprAt.Parts g) ∧ (P body.ty ∧ ExprAt.Parts body) ∧ ClausesAt.All rest
end

abbrev ExprAt.All {Γ : List Ty} {t : Ty} (e : ExprAt T L R G Γ t) : Prop := P t ∧ e.Parts P

def Defs.All : {G : List Ty} → Defs T G → Prop
  | [], .nil => True
  | _ :: _, .snoc defs _ body => Defs.All defs ∧ body.All P

end

/-! A property of every construct an expression names, its sites' included. -/

section
variable {G : List Ty} (W : NodeRef → Prop)

mutual
def ExprAt.Placed {Γ : List Ty} {t : Ty} : Expr T G Γ t → Prop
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
  | .close site env _ _ _ b | .closeRequest site env _ _ _ _ b =>
    W site.ref ∧ ExprsAt.Placed env ∧ ExprAt.Placed b
def ExprsAt.Placed {Γ ts : List Ty} : Exprs T G Γ ts → Prop
  | .nil => True
  | .cons e es => ExprAt.Placed e ∧ ExprsAt.Placed es
def ItemsAt.Placed {Γ : List Ty} {t : Ty} : Items T G Γ t → Prop
  | .nil => True
  | .cons e es => ExprAt.Placed e ∧ ItemsAt.Placed es
def PatchAt.Placed {Γ ts : List Ty} : Patch T G Γ ts → Prop
  | .nil => True
  | .keep rest => PatchAt.Placed rest
  | .set e rest => ExprAt.Placed e ∧ PatchAt.Placed rest
def ClausesAt.Placed {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → Prop
  | .nil => True
  | .cons _ body rest => ExprAt.Placed body ∧ ClausesAt.Placed rest
  | .guarded _ g body rest => ExprAt.Placed g ∧ ExprAt.Placed body ∧ ClausesAt.Placed rest
end

def Defs.Placed : {G : List Ty} → Defs T G → Prop
  | [], .nil => True
  | _ :: _, .snoc defs _ body => Defs.Placed defs ∧ body.Placed W

end

abbrev ExprAt.Within {L R : Type} {G Γ : List Ty} {t : Ty} (N : DeclaredName → Bool) (e : ExprAt T L R G Γ t) : Prop :=
  e.All fun u => u.within N = true

abbrev Defs.Within {G : List Ty} (N : DeclaredName → Bool) (D : Defs T G) : Prop := D.All fun u => u.within N = true

/-- The names of the sites every body lists, oldest body first. -/
def Defs.siteNames : {G : List Ty} → Defs T G → List SiteName
  | _, .nil => []
  | _, .snoc defs _ body => defs.siteNames ++ body.siteList.map (·.toSiteName)

end Tazuna.Ir
