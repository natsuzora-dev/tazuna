import Tazuna.Ir.Program

/-! When two expressions, each read in its own program, are the same code. References do not count: they name constructs of
the source. -/

namespace Tazuna.Ir

section
variable {T : TypeTable} {Gl : Ty → Type} {S : List Ty → Ty → Type} {R : Type}

/-- A constructor whose variant is named among variants known to be its type's. -/
def ExprAt.ctorOf {Γ : List Ty} {i : TypeName} {args : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length)
    (es : ExprsAt T Gl S R Γ (vs.get v).tys) (ref : R) : ExprAt T Gl S R Γ (.adt i args) := by
  subst h; exact .ctor v es ref

/-- `ExprAt.ctorOf`, for a pattern. -/
def Pat.ctorOf {i : TypeName} {args Δ : List Ty} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (v : Fin vs.length)
    (ps : Pats T (vs.get v).tys Δ) : Pat T (.adt i args) Δ := by
  subst h; exact .ctor v ps

end

variable {T T' : TypeTable}

mutual
inductive Pat.Rel : {t : Ty} → {Δ : List Ty} → Pat T t Δ → Pat T' t Δ → Prop
  | wild {t} : Pat.Rel (.wild (t := t)) .wild
  | bind {t} : Pat.Rel (.bind (t := t)) .bind
  | int (n : Int) : Pat.Rel (.int n) (.int n)
  | str (s : Str) : Pat.Rel (.str s) (.str s)
  | bool (b : Bool) : Pat.Rel (.bool b) (.bool b)
  | tuple {ts Δ} {ps : Pats T ts Δ} {ps' : Pats T' ts Δ} : Pats.Rel ps ps' → Pat.Rel (.tuple ps) (.tuple ps')
  | ctor {i args Δ} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (h' : TypeDecl.altsAt T' i args = vs) (v : Fin vs.length)
      {ps : Pats T (vs.get v).tys Δ} {ps' : Pats T' (vs.get v).tys Δ} : Pats.Rel ps ps' → Pat.Rel (.ctorOf h v ps) (.ctorOf h' v ps')
  | as {t Δ} {p : Pat T t Δ} {p' : Pat T' t Δ} : Pat.Rel p p' → Pat.Rel (.as p) (.as p')
inductive Pats.Rel : {ts : List Ty} → {Δ : List Ty} → Pats T ts Δ → Pats T' ts Δ → Prop
  | nil : Pats.Rel .nil .nil
  | cons {t ts Δ Δ'} {p : Pat T t Δ} {p' : Pat T' t Δ} {ps : Pats T ts Δ'} {ps' : Pats T' ts Δ'} : Pat.Rel p p' → Pats.Rel ps ps' →
      Pats.Rel (.cons p ps) (.cons p' ps')
end

inductive BinOp.Rel : {a b c : Ty} → BinOp T a b c → BinOp T' a b c → Prop
  | add : BinOp.Rel .add .add
  | sub : BinOp.Rel .sub .sub
  | mul : BinOp.Rel .mul .mul
  | div : BinOp.Rel .div .div
  | mod : BinOp.Rel .mod .mod
  | lt : BinOp.Rel .lt .lt
  | le : BinOp.Rel .le .le
  | gt : BinOp.Rel .gt .gt
  | ge : BinOp.Rel .ge .ge
  | and : BinOp.Rel .and .and
  | or : BinOp.Rel .or .or
  | concat : BinOp.Rel .concat .concat
  | eq {t : Ty} (h : t.comparable T = true) (h' : t.comparable T' = true) : BinOp.Rel (.eq h) (.eq h')
  | ne {t : Ty} (h : t.comparable T = true) (h' : t.comparable T' = true) : BinOp.Rel (.ne h) (.ne h')

section
variable {T T' : Signatures} {k k' : Nat}

mutual
/-- The same code: globals and sites are named, and one name is one definition (`Program.Rel`). -/
inductive Expr.Rel : {Γ : List Ty} → {t : Ty} → Expr T k Γ t → Expr T' k' Γ t → Prop
  | int {Γ} (n : Int) : Expr.Rel (Γ := Γ) (.int n) (.int n)
  | str {Γ} (s : Str) : Expr.Rel (Γ := Γ) (.str s) (.str s)
  | bool {Γ} (b : Bool) : Expr.Rel (Γ := Γ) (.bool b) (.bool b)
  | var {Γ t} (v : Var Γ t) : Expr.Rel (.var v) (.var v)
  | global {Γ t} {g : T.GlobalBelow k t} {g' : T'.GlobalBelow k' t} : g.name = g'.name → Expr.Rel (Γ := Γ) (.global g) (.global g')
  | ctor {Γ i args} {vs : List (Alt Ty)} (h : TypeDecl.altsAt T i args = vs) (h' : TypeDecl.altsAt T' i args = vs) (v : Fin vs.length)
      {es : Exprs T k Γ (vs.get v).tys} {es' : Exprs T' k' Γ (vs.get v).tys} {r r' : NodeRef} : Exprs.Rel es es' →
      Expr.Rel (.ctorOf h v es r) (.ctorOf h' v es' r')
  | field {Γ i args ft} (label : String) (j : Nat) (hj : ∀ a ∈ TypeDecl.altsAt T i args, a.tys[j]? = some ft)
      (hj' : ∀ a ∈ TypeDecl.altsAt T' i args, a.tys[j]? = some ft) {e : Expr T k Γ (.adt i args)}
      {e' : Expr T' k' Γ (.adt i args)} {r r' : NodeRef} : Expr.Rel e e' →
      Expr.Rel (.field label j hj e r) (.field label j hj' e' r')
  | index {Γ ts} {e : Expr T k Γ (.tuple ts)} {e' : Expr T' k' Γ (.tuple ts)} (j : Fin ts.length) {r r' : NodeRef} :
      Expr.Rel e e' → Expr.Rel (.index e j r) (.index e' j r')
  | update {Γ i args fs} (h : TypeDecl.altsAt T i args = [fs]) (h' : TypeDecl.altsAt T' i args = [fs])
      {e : Expr T k Γ (.adt i args)} {e' : Expr T' k' Γ (.adt i args)} {p : Patch T k Γ fs.tys}
      {p' : Patch T' k' Γ fs.tys} {r r' : NodeRef} : Expr.Rel e e' → Patch.Rel p p' →
      Expr.Rel (.update h e p r) (.update h' e' p' r')
  | call {Γ ps r} {f : Expr T k Γ (.fn ps r)} {f' : Expr T' k' Γ (.fn ps r)} {args : Exprs T k Γ ps}
      {args' : Exprs T' k' Γ ps} : Expr.Rel f f' → Exprs.Rel args args' → Expr.Rel (.call f args) (.call f' args')
  | lam {Γ ps r} {body : Expr T k (ps ++ Γ) r} {body' : Expr T' k' (ps ++ Γ) r} : Expr.Rel body body' →
      Expr.Rel (.lam body) (.lam body')
  | let_ {Γ t r} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} {body : Expr T k (t :: Γ) r}
      {body' : Expr T' k' (t :: Γ) r} : Expr.Rel e e' → Expr.Rel body body' → Expr.Rel (.let_ e body) (.let_ e' body')
  | case {Γ t r sh sh'} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} {cs : Clauses T k Γ t r sh true}
      {cs' : Clauses T' k' Γ t r sh' true} {hc : Exhaustive T t sh} {hc' : Exhaustive T' t sh'} {ref ref' : NodeRef} :
      Expr.Rel e e' → Clauses.Rel cs cs' → Expr.Rel (.case e cs hc ref) (.case e' cs' hc' ref')
  | list {Γ t} {items : Items T k Γ t} {items' : Items T' k' Γ t} {r r' : NodeRef} : Items.Rel items items' →
      Expr.Rel (.list items r) (.list items' r')
  | tuple {Γ ts} {es : Exprs T k Γ ts} {es' : Exprs T' k' Γ ts} {r r' : NodeRef} : Exprs.Rel es es' →
      Expr.Rel (.tuple es r) (.tuple es' r')
  | bin {Γ a b c} {op : BinOp T a b c} {op' : BinOp T' a b c} {l : Expr T k Γ a} {l' : Expr T' k' Γ a}
      {r : Expr T k Γ b} {r' : Expr T' k' Γ b} {ref ref' : NodeRef} : BinOp.Rel op op' → Expr.Rel l l' →
      Expr.Rel r r' → Expr.Rel (.bin op l r ref) (.bin op' l' r' ref')
  | not {Γ} {e : Expr T k Γ .bool} {e' : Expr T' k' Γ .bool} : Expr.Rel e e' → Expr.Rel (.not e) (.not e')
  | neg {Γ} {e : Expr T k Γ .int} {e' : Expr T' k' Γ .int} : Expr.Rel e e' → Expr.Rel (.neg e) (.neg e')
  | prim {Γ} (p : Prim) (args : List Ty) (h : p.ok T args = true) (h' : p.ok T' args = true) {m m' : PrimAt p} :
      m.lit = m'.lit → Expr.Rel (Γ := Γ) (.prim p args h m) (.prim p args h' m')
  | close {Γ Γ' t} {s : T.SiteBelow k Γ' t} {s' : T'.SiteBelow k' Γ' t} {env : Exprs T k Γ Γ'} {env' : Exprs T' k' Γ Γ'}
      (ht : t.isStructureFree T = true) (ht' : t.isStructureFree T' = true) : s.name = s'.name → Exprs.Rel env env' →
      Expr.Rel (.close s env ht) (.close s' env' ht')
  | closeRequest {Γ Γ' ps r} {s : T.SiteBelow k Γ' (.fn ps r)} {s' : T'.SiteBelow k' Γ' (.fn ps r)} {env : Exprs T k Γ Γ'}
      {env' : Exprs T' k' Γ Γ'} (hps : (Ty.tuple ps).isStructureFree T = true)
      (hps' : (Ty.tuple ps).isStructureFree T' = true) (hr : r.isStructureFree T = false) (hr' : r.isStructureFree T' = false) :
      s.name = s'.name → Exprs.Rel env env' → Expr.Rel (.closeRequest s env hps hr) (.closeRequest s' env' hps' hr')
inductive Exprs.Rel : {Γ : List Ty} → {ts : List Ty} → Exprs T k Γ ts → Exprs T' k' Γ ts → Prop
  | nil {Γ} : Exprs.Rel (Γ := Γ) .nil .nil
  | cons {Γ t ts} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} {es : Exprs T k Γ ts} {es' : Exprs T' k' Γ ts} :
      Expr.Rel e e' → Exprs.Rel es es' → Exprs.Rel (.cons e es) (.cons e' es')
inductive Items.Rel : {Γ : List Ty} → {t : Ty} → Items T k Γ t → Items T' k' Γ t → Prop
  | nil {Γ t} : Items.Rel (Γ := Γ) (t := t) .nil .nil
  | cons {Γ t} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} {es : Items T k Γ t} {es' : Items T' k' Γ t} :
      Expr.Rel e e' → Items.Rel es es' → Items.Rel (.cons e es) (.cons e' es')
inductive Patch.Rel : {Γ : List Ty} → {ts : List Ty} → Patch T k Γ ts → Patch T' k' Γ ts → Prop
  | nil {Γ} : Patch.Rel (Γ := Γ) .nil .nil
  | keep {Γ t ts} {p : Patch T k Γ ts} {p' : Patch T' k' Γ ts} : Patch.Rel p p' →
      Patch.Rel (.keep (t := t) p) (.keep p')
  | set {Γ t ts} {e : Expr T k Γ t} {e' : Expr T' k' Γ t} {p : Patch T k Γ ts} {p' : Patch T' k' Γ ts} :
      Expr.Rel e e' → Patch.Rel p p' → Patch.Rel (.set e p) (.set e' p')
inductive Clauses.Rel : {Γ : List Ty} → {t r : Ty} → {sh sh' : List Shape} → {ne ne' : Bool} → Clauses T k Γ t r sh ne →
    Clauses T' k' Γ t r sh' ne' → Prop
  | nil {Γ t r} : Clauses.Rel (Γ := Γ) (t := t) (r := r) .nil .nil
  | cons {Γ t r sh sh' ne ne'} {Δ : List Ty} {p : Pat T t Δ} {p' : Pat T' t Δ} {b : Expr T k (Δ ++ Γ) r}
      {b' : Expr T' k' (Δ ++ Γ) r} {rest : Clauses T k Γ t r sh ne} {rest' : Clauses T' k' Γ t r sh' ne'} :
      Pat.Rel p p' → Expr.Rel b b' → Clauses.Rel rest rest' → Clauses.Rel (.cons p b rest) (.cons p' b' rest')
  | guarded {Γ t r sh sh' ne ne'} {Δ : List Ty} {p : Pat T t Δ} {p' : Pat T' t Δ} {g : Expr T k (Δ ++ Γ) .bool}
      {g' : Expr T' k' (Δ ++ Γ) .bool} {b : Expr T k (Δ ++ Γ) r} {b' : Expr T' k' (Δ ++ Γ) r}
      {rest : Clauses T k Γ t r sh ne} {rest' : Clauses T' k' Γ t r sh' ne'} :
      Pat.Rel p p' → Expr.Rel g g' → Expr.Rel b b' → Clauses.Rel rest rest' →
      Clauses.Rel (.guarded p g b rest) (.guarded p' g' b' rest')
end

end

mutual
theorem Pat.Rel.refl {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → Pat.Rel p p
  | .wild => .wild
  | .bind => .bind
  | .int n => .int n
  | .str s => .str s
  | .bool b => .bool b
  | .tuple ps => .tuple (Pats.Rel.refl ps)
  | .ctor v ps => .ctor rfl rfl v (Pats.Rel.refl ps)
  | .as p => .as (Pat.Rel.refl p)
theorem Pats.Rel.refl {ts Δ : List Ty} : (ps : Pats T ts Δ) → Pats.Rel ps ps
  | .nil => .nil
  | .cons p ps => .cons (Pat.Rel.refl p) (Pats.Rel.refl ps)
end

theorem BinOp.Rel.refl {a b c : Ty} (op : BinOp T a b c) : BinOp.Rel op op := by cases op <;> constructor

section
variable {T : Signatures} {k : Nat}

mutual
theorem Expr.Rel.refl {Γ : List Ty} {t : Ty} : (e : Expr T k Γ t) → Expr.Rel e e
  | .int n => .int n
  | .str s => .str s
  | .bool b => .bool b
  | .var v => .var v
  | .global g => .global rfl
  | .ctor v es _ => .ctor rfl rfl v (Exprs.Rel.refl es)
  | .field l k hk e _ => .field l k hk hk (Expr.Rel.refl e)
  | .index e k _ => .index k (Expr.Rel.refl e)
  | .update h e p _ => .update h h (Expr.Rel.refl e) (Patch.Rel.refl p)
  | .call f args => .call (Expr.Rel.refl f) (Exprs.Rel.refl args)
  | .lam body => .lam (Expr.Rel.refl body)
  | .let_ e body => .let_ (Expr.Rel.refl e) (Expr.Rel.refl body)
  | .case e cs _ _ => .case (Expr.Rel.refl e) (Clauses.Rel.refl cs)
  | .list items _ => .list (Items.Rel.refl items)
  | .tuple es _ => .tuple (Exprs.Rel.refl es)
  | .bin op l r _ => .bin (BinOp.Rel.refl op) (Expr.Rel.refl l) (Expr.Rel.refl r)
  | .not e => .not (Expr.Rel.refl e)
  | .neg e => .neg (Expr.Rel.refl e)
  | .prim p args h _ => .prim p args h h rfl
  | .close _ env ht => .close ht ht rfl (Exprs.Rel.refl env)
  | .closeRequest _ env hps hr => .closeRequest hps hps hr hr rfl (Exprs.Rel.refl env)
theorem Exprs.Rel.refl {Γ ts : List Ty} : (es : Exprs T k Γ ts) → Exprs.Rel es es
  | .nil => .nil
  | .cons e es => .cons (Expr.Rel.refl e) (Exprs.Rel.refl es)
theorem Items.Rel.refl {Γ : List Ty} {t : Ty} : (es : Items T k Γ t) → Items.Rel es es
  | .nil => .nil
  | .cons e es => .cons (Expr.Rel.refl e) (Items.Rel.refl es)
theorem Patch.Rel.refl {Γ ts : List Ty} : (p : Patch T k Γ ts) → Patch.Rel p p
  | .nil => .nil
  | .keep p => .keep (Patch.Rel.refl p)
  | .set e p => .set (Expr.Rel.refl e) (Patch.Rel.refl p)
theorem Clauses.Rel.refl {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T k Γ t r sh ne) →
    Clauses.Rel cs cs
  | .nil => .nil
  | .cons p b rest => .cons (Pat.Rel.refl p) (Expr.Rel.refl b) (Clauses.Rel.refl rest)
  | .guarded p g b rest => .guarded (Pat.Rel.refl p) (Expr.Rel.refl g) (Expr.Rel.refl b) (Clauses.Rel.refl rest)
end

end

/-- What two programs both define, at one type, they define the same. -/
structure Program.Rel (T T' : Program) : Prop where
  global : ∀ {t : Ty} (g : T.Global t) (g' : T'.Global t), g.name = g'.name → Expr.Rel (T.code.global g) (T'.code.global g')
  site : ∀ {Γ : List Ty} {t : Ty} (s : T.Site Γ t) (s' : T'.Site Γ t), s.name = s'.name →
    Expr.Rel (T.code.site s).body (T'.code.site s').body

theorem Program.Rel.refl (T : Program) : Program.Rel T T where
  global := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; exact .refl _
  site := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; exact .refl _

end Tazuna.Ir
