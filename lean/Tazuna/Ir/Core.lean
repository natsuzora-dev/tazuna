import Tazuna.Ir.Builtin

namespace Tazuna.Ir

structure SiteName where
  global : String
  ordinal : Nat
deriving DecidableEq, Repr

/-- `label` shows the literals of a send's payload on the site that handles its answer, and is empty on other sites. -/
structure SiteId extends SiteName where
  digest : String
  label : String
deriving DecidableEq, Repr

inductive Var : List Ty → Ty → Type
  | here {Γ t} : Var (t :: Γ) t
  | there {Γ t u} : Var Γ t → Var (u :: Γ) t

def Var.at? : (Γ : List Ty) → Nat → (t : Ty) → Option (Var Γ t)
  | [], _, _ => none
  | u :: _, 0, t => (Ty.same u t).map fun ⟨h⟩ => h ▸ .here
  | _ :: Γ, i + 1, t => (Var.at? Γ i t).map .there

/-- The variable at position `i` of `Γ`, where `Γ` holds `t`. -/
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
inductive Pat : Ty → List Ty → Type
  | wild {t} : Pat t []
  | bind {t} : Pat t [t]
  | int (n : Int) : Pat .int []
  | str (s : Str) : Pat .str []
  | bool (b : Bool) : Pat .bool []
  | tuple {ts Δ} (ps : Pats ts Δ) : Pat (.tuple ts) Δ
  | ctor {i args vs Δ} (v : Fin vs.length) (ps : Pats (vs.get v).tys Δ) : Pat (.adt i args vs) Δ
  | as {t Δ} (p : Pat t Δ) : Pat t (Δ ++ [t])
inductive Pats : List Ty → List Ty → Type
  | nil : Pats [] []
  | cons {t ts Δ Δ'} (p : Pat t Δ) (ps : Pats ts Δ') : Pats (t :: ts) (Δ ++ Δ')
end


inductive Shape where
  | any
  | lit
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

def covers : (fuel : Nat) → List (List Shape) → List Ty → Bool
  | _, rows, [] => rows.any (·.isEmpty)
  | 0, _, _ :: _ => false
  | n + 1, rows, .adt _ _ vs :: ts => eachVariant (covers n) rows ts 0 vs
  | n + 1, rows, .bool :: ts => eachVariant (covers n) rows ts 0 Ty.boolAlts
  | n + 1, rows, .tuple us :: ts => covers n (specialize 0 us.length rows) (us ++ ts)
  | n + 1, rows, _ :: ts => covers n (dflt rows) ts

end Shape

mutual
def Ty.size : Ty → Nat
  | .tuple ts => 1 + Ty.sizes ts
  | .adt _ _ vs => 1 + Ty.sizess vs
  | _ => 1
def Ty.sizes : List Ty → Nat
  | [] => 0
  | t :: ts => Ty.size t + Ty.sizes ts
def Ty.sizess : List (Alt Ty) → Nat
  | [] => 0
  | ⟨_, fs⟩ :: vs => Ty.sizeFields fs + Ty.sizess vs
def Ty.sizeFields : List (Field Ty) → Nat
  | [] => 0
  | ⟨_, t⟩ :: fs => Ty.size t + Ty.sizeFields fs
end

def Exhaustive (t : Ty) (sh : List Shape) : Prop := ∃ fuel, Shape.covers fuel (sh.map fun s => [s]) [t] = true

def exhaustive? (t : Ty) (sh : List Shape) : Option (PLift (Exhaustive t sh)) :=
  if h : Shape.covers (t.size + 1) (sh.map fun s => [s]) [t] = true then some ⟨⟨_, h⟩⟩ else none

mutual
inductive ExprAt (L : Type) (G : List Ty) : List Ty → Ty → Type
  | int {Γ} (n : Int) : ExprAt L G Γ .int
  | str {Γ} (s : Str) : ExprAt L G Γ .str
  | bool {Γ} (b : Bool) : ExprAt L G Γ .bool
  | var {Γ t} (v : Var Γ t) : ExprAt L G Γ t
  | global {Γ t} (v : Var G t) : ExprAt L G Γ t
  | ctor {Γ i args vs} (v : Fin vs.length) (es : ExprsAt L G Γ (vs.get v).tys) : ExprAt L G Γ (.adt i args vs)
  | field {Γ i args vs ft} (label : String) (k : Nat) (hk : ∀ a ∈ vs, a.tys[k]? = some ft)
      (e : ExprAt L G Γ (.adt i args vs)) : ExprAt L G Γ ft
  | index {Γ ts} (e : ExprAt L G Γ (.tuple ts)) (k : Fin ts.length) : ExprAt L G Γ (ts.get k)
  | update {Γ i args fs} (e : ExprAt L G Γ (.adt i args [fs])) (p : PatchAt L G Γ fs.tys) : ExprAt L G Γ (.adt i args [fs])
  | call {Γ ps r} (f : ExprAt L G Γ (.fn ps r)) (args : ExprsAt L G Γ ps) : ExprAt L G Γ r
  | lam {Γ ps r} (body : ExprAt L G (ps ++ Γ) r) : ExprAt L G Γ (.fn ps r)
  | let_ {Γ t r} (e : ExprAt L G Γ t) (body : ExprAt L G (t :: Γ) r) : ExprAt L G Γ r
  | case {Γ t r sh} (e : ExprAt L G Γ t) (cs : ClausesAt L G Γ t r sh true) (hc : Exhaustive t sh) : ExprAt L G Γ r
  | list {Γ t} (items : ItemsAt L G Γ t) : ExprAt L G Γ (.list t)
  | tuple {Γ ts} (es : ExprsAt L G Γ ts) : ExprAt L G Γ (.tuple ts)
  | bin {Γ a b c} (op : BinOp a b c) (l : ExprAt L G Γ a) (r : ExprAt L G Γ b) : ExprAt L G Γ c
  | not {Γ} (e : ExprAt L G Γ .bool) : ExprAt L G Γ .bool
  | neg {Γ} (e : ExprAt L G Γ .int) : ExprAt L G Γ .int
  | prim {Γ} (p : Prim) (args : List Ty) (h : p.ok args = true) : ExprAt L G Γ (p.ty.inst args)
  | close {Γ Γ' t} (site : L) (env : ExprsAt L G Γ Γ') (hΓ : (Ty.tuple Γ').isData = true)
      (hF : (Ty.tuple Γ').holdsFn = false) (ht : t.isData = true)
      (body : ExprAt L G Γ' t) : ExprAt L G Γ (.dsl .closure [t])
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
inductive PatchAt (L : Type) (G : List Ty) : List Ty → List Ty → Type
  | nil {Γ} : PatchAt L G Γ []
  | keep {Γ t ts} (rest : PatchAt L G Γ ts) : PatchAt L G Γ (t :: ts)
  | set {Γ t ts} (e : ExprAt L G Γ t) (rest : PatchAt L G Γ ts) : PatchAt L G Γ (t :: ts)
inductive ClausesAt (L : Type) (G : List Ty) : List Ty → Ty → Ty → List Shape → Bool → Type
  | nil {Γ t r} : ClausesAt L G Γ t r [] false
  | cons {Γ t r sh ne} {Δ : List Ty} (p : Pat t Δ) (body : ExprAt L G (Δ ++ Γ) r) (rest : ClausesAt L G Γ t r sh ne) :
      ClausesAt L G Γ t r (p.shape :: sh) true
  | guarded {Γ t r sh ne} {Δ : List Ty} (p : Pat t Δ) (guard : ExprAt L G (Δ ++ Γ) .bool) (body : ExprAt L G (Δ ++ Γ) r)
      (rest : ClausesAt L G Γ t r sh ne) : ClausesAt L G Γ t r sh true
end

abbrev Expr := ExprAt SiteId
abbrev Exprs := ExprsAt SiteId
abbrev Items := ItemsAt SiteId
abbrev Patch := PatchAt SiteId
abbrev Clauses := ClausesAt SiteId

section
variable {m : Type → Type} [Monad m] {L L' : Type} (f : L → m L') {G : List Ty}

mutual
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

section
variable {L L' : Type} {G : List Ty}

mutual
/-- The sites of the expression, in the order `mapSitesM` visits them. -/
def ExprAt.siteList {Γ : List Ty} {t : Ty} : ExprAt L G Γ t → List L
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
  | .ctor _ es | .tuple es => ExprsAt.siteList es
  | .field _ _ _ e | .index e _ | .lam e | .not e | .neg e => ExprAt.siteList e
  | .update e p => ExprAt.siteList e ++ PatchAt.siteList p
  | .call g args => ExprAt.siteList g ++ ExprsAt.siteList args
  | .let_ e b | .bin _ e b => ExprAt.siteList e ++ ExprAt.siteList b
  | .case e cs _ => ExprAt.siteList e ++ ClausesAt.siteList cs
  | .list items => ItemsAt.siteList items
  | .close s env _ _ _ b | .closeEffect s env _ _ _ _ b => s :: (ExprsAt.siteList env ++ ExprAt.siteList b)
def ExprsAt.siteList {Γ ts : List Ty} : ExprsAt L G Γ ts → List L
  | .nil => []
  | .cons e es => ExprAt.siteList e ++ ExprsAt.siteList es
def ItemsAt.siteList {Γ : List Ty} {t : Ty} : ItemsAt L G Γ t → List L
  | .nil => []
  | .cons e es => ExprAt.siteList e ++ ItemsAt.siteList es
def PatchAt.siteList {Γ ts : List Ty} : PatchAt L G Γ ts → List L
  | .nil => []
  | .keep rest => PatchAt.siteList rest
  | .set e rest => ExprAt.siteList e ++ PatchAt.siteList rest
def ClausesAt.siteList {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : ClausesAt L G Γ t r sh ne → List L
  | .nil => []
  | .cons _ body rest => ExprAt.siteList body ++ ClausesAt.siteList rest
  | .guarded _ g body rest => ExprAt.siteList g ++ ExprAt.siteList body ++ ClausesAt.siteList rest
end

mutual
/-- The expression with each site replaced by what `f` gives it, which may read that it is one of the sites. -/
def ExprAt.mapSitesIn {Γ : List Ty} {t : Ty} : (e : ExprAt L G Γ t) → ((s : L) → s ∈ e.siteList → L') → ExprAt L' G Γ t
  | .int n, _ => .int n
  | .str s, _ => .str s
  | .bool b, _ => .bool b
  | .var v, _ => .var v
  | .global v, _ => .global v
  | .prim p args h, _ => .prim p args h
  | .ctor v es, f => .ctor v (ExprsAt.mapSitesIn es fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .tuple es, f => .tuple (ExprsAt.mapSitesIn es fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .field l k hk e, f => .field l k hk (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .index e k, f => .index (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h)) k
  | .lam e, f => .lam (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .not e, f => .not (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .neg e, f => .neg (ExprAt.mapSitesIn e fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .update e p, f => .update (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (PatchAt.mapSitesIn p fun s h => f s (by simp [ExprAt.siteList, h]))
  | .call g args, f => .call (ExprAt.mapSitesIn g fun s h => f s (by simp [ExprAt.siteList, h]))
      (ExprsAt.mapSitesIn args fun s h => f s (by simp [ExprAt.siteList, h]))
  | .let_ e b, f => .let_ (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (ExprAt.mapSitesIn b fun s h => f s (by simp [ExprAt.siteList, h]))
  | .bin op e b, f => .bin op (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (ExprAt.mapSitesIn b fun s h => f s (by simp [ExprAt.siteList, h]))
  | .case e cs hc, f => .case (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprAt.siteList, h]))
      (ClausesAt.mapSitesIn cs fun s h => f s (by simp [ExprAt.siteList, h])) hc
  | .list items, f => .list (ItemsAt.mapSitesIn items fun s h => f s (by simpa [ExprAt.siteList] using h))
  | .close s env hΓ hF ht b, f => .close (f s (by simp [ExprAt.siteList]))
      (ExprsAt.mapSitesIn env fun s' h => f s' (by simp [ExprAt.siteList, h])) hΓ hF ht
      (ExprAt.mapSitesIn b fun s' h => f s' (by simp [ExprAt.siteList, h]))
  | .closeEffect s env hΓ hF hps hr b, f => .closeEffect (f s (by simp [ExprAt.siteList]))
      (ExprsAt.mapSitesIn env fun s' h => f s' (by simp [ExprAt.siteList, h])) hΓ hF hps hr
      (ExprAt.mapSitesIn b fun s' h => f s' (by simp [ExprAt.siteList, h]))
def ExprsAt.mapSitesIn {Γ ts : List Ty} : (es : ExprsAt L G Γ ts) → ((s : L) → s ∈ es.siteList → L') →
    ExprsAt L' G Γ ts
  | .nil, _ => .nil
  | .cons e es, f => .cons (ExprAt.mapSitesIn e fun s h => f s (by simp [ExprsAt.siteList, h]))
      (ExprsAt.mapSitesIn es fun s h => f s (by simp [ExprsAt.siteList, h]))
def ItemsAt.mapSitesIn {Γ : List Ty} {t : Ty} : (es : ItemsAt L G Γ t) → ((s : L) → s ∈ es.siteList → L') →
    ItemsAt L' G Γ t
  | .nil, _ => .nil
  | .cons e es, f => .cons (ExprAt.mapSitesIn e fun s h => f s (by simp [ItemsAt.siteList, h]))
      (ItemsAt.mapSitesIn es fun s h => f s (by simp [ItemsAt.siteList, h]))
def PatchAt.mapSitesIn {Γ ts : List Ty} : (p : PatchAt L G Γ ts) → ((s : L) → s ∈ p.siteList → L') →
    PatchAt L' G Γ ts
  | .nil, _ => .nil
  | .keep rest, f => .keep (PatchAt.mapSitesIn rest fun s h => f s (by simpa [PatchAt.siteList] using h))
  | .set e rest, f => .set (ExprAt.mapSitesIn e fun s h => f s (by simp [PatchAt.siteList, h]))
      (PatchAt.mapSitesIn rest fun s h => f s (by simp [PatchAt.siteList, h]))
def ClausesAt.mapSitesIn {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : ClausesAt L G Γ t r sh ne) → ((s : L) → s ∈ cs.siteList → L') → ClausesAt L' G Γ t r sh ne
  | .nil, _ => .nil
  | .cons p body rest, f => .cons p (ExprAt.mapSitesIn body fun s h => f s (by simp [ClausesAt.siteList, h]))
      (ClausesAt.mapSitesIn rest fun s h => f s (by simp [ClausesAt.siteList, h]))
  | .guarded p g body rest, f => .guarded p (ExprAt.mapSitesIn g fun s h => f s (by simp [ClausesAt.siteList, h]))
      (ExprAt.mapSitesIn body fun s h => f s (by simp [ClausesAt.siteList, h]))
      (ClausesAt.mapSitesIn rest fun s h => f s (by simp [ClausesAt.siteList, h]))
end

end

inductive Defs : List Ty → Type
  | nil : Defs []
  | snoc {G} (defs : Defs G) (t : Ty) (body : Expr G [] t) : Defs (t :: G)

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

def Defs.table {α : Type} (f : {G : List Ty} → {t : Ty} → Expr G [] t → GlobalTable α G → α) :
    {G : List Ty} → Defs G → GlobalTable α G
  | _, .nil => ()
  | _, .snoc defs _ body => (f body (defs.table f), defs.table f)

inductive Defs.Prefix {G0 : List Ty} (d0 : Defs G0) : {G : List Ty} → Defs G → Type
  | refl : Defs.Prefix d0 d0
  | snoc {G : List Ty} {d : Defs G} (p : Defs.Prefix d0 d) (t : Ty) (body : Expr G [] t) :
      Defs.Prefix d0 (.snoc d t body)

def Var.liftPre {G0 G : List Ty} {t : Ty} {d0 : Defs G0} {d : Defs G} : Defs.Prefix d0 d → Var G0 t → Var G t
  | .refl, x => x
  | .snoc p _ _, x => .there (x.liftPre p)

structure Program (rootTy : Ty) where
  types : List TypeDecl
  globals : List Ty
  defs : Defs globals
  /-- Each global's name, as its sites name their global: the function or constant the user wrote, with its module. -/
  names : GlobalTable String globals
  root : Var globals rootTy

end Tazuna.Ir
