import Tazuna.Semantics.Step

/-! What a program's expressions use: the kept functions they write (`ExprAt.sites`), the handles they make
(`ExprAt.handles`) and the sends they make (`ExprAt.sends`), each gathered through called globals by one fold
(`ExprAt.uses`, over a `Collect`), and the kept functions a service's step starts from (`rootFuns`), whose uses are
everything the step can run. -/

namespace Tazuna.Ir

/-- One walk over an expression: what each node gives of its own (`own`), before what its parts give, and whether a
call's function is walked (`head`): a call whose own already names what its function would give skips it. -/
structure Visit (G : List Ty) (α : Type) where
  own : {Γ : List Ty} → {t : Ty} → Expr G Γ t → List α
  head : {Γ ps : List Ty} → {r : Ty} → Expr G Γ (.fn ps r) → Exprs G Γ ps → Bool := fun _ _ => true

section
variable {G : List Ty} {α : Type} (v : Visit G α)

-- A node's own is read where its parent holds it, at the indices the parent already has: reading it after matching
-- the node would compute the node's refined type (a built-in's instance, a constructor's fields) on every node.
mutual
/-- What the walk `v` collects of an expression's parts, each part's own before its parts, nested functions
included. -/
def ExprAt.parts {Γ : List Ty} {t : Ty} : Expr G Γ t → List α
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
  | .ctor _ es | .tuple es => ExprsAt.collect es
  | .field _ _ _ x | .index x _ | .not x | .neg x | .lam x => v.own x ++ ExprAt.parts x
  | .update x p => v.own x ++ ExprAt.parts x ++ PatchAt.collect p
  | .call f args => (if v.head f args then v.own f ++ ExprAt.parts f else []) ++ ExprsAt.collect args
  | .let_ x body | .bin _ x body => v.own x ++ ExprAt.parts x ++ (v.own body ++ ExprAt.parts body)
  | .case x cs _ => v.own x ++ ExprAt.parts x ++ ClausesAt.collect cs
  | .list items => ItemsAt.collect items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.collect env ++ (v.own body ++ ExprAt.parts body)
/-- What the walk `v` collects of expressions, in order. -/
def ExprsAt.collect {Γ ts : List Ty} : Exprs G Γ ts → List α
  | .nil => []
  | .cons e es => v.own e ++ ExprAt.parts e ++ ExprsAt.collect es
def ItemsAt.collect {Γ : List Ty} {t : Ty} : Items G Γ t → List α
  | .nil => []
  | .cons e es => v.own e ++ ExprAt.parts e ++ ItemsAt.collect es
def PatchAt.collect {Γ ts : List Ty} : Patch G Γ ts → List α
  | .nil => []
  | .keep rest => PatchAt.collect rest
  | .set e rest => v.own e ++ ExprAt.parts e ++ PatchAt.collect rest
def ClausesAt.collect {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List α
  | .nil => []
  | .cons _ body rest => v.own body ++ ExprAt.parts body ++ ClausesAt.collect rest
  | .guarded _ g body rest => v.own g ++ ExprAt.parts g ++ (v.own body ++ ExprAt.parts body) ++ ClausesAt.collect rest
end

/-- What the walk `v` collects of an expression, the node's own before its parts'. -/
def ExprAt.collect {Γ : List Ty} {t : Ty} (e : Expr G Γ t) : List α := v.own e ++ e.parts v

section
variable {Γ ts : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool}

/-! `collect`'s equations, a node's own before its parts', which the proofs read. -/

macro "collect_eq" : tactic => `(tactic| simp only [ExprAt.collect, ExprAt.parts, ExprsAt.collect, ItemsAt.collect,
  PatchAt.collect, ClausesAt.collect, List.append_assoc, List.append_nil])

@[simp] theorem ExprAt.collect_int (n : Int) : (ExprAt.int (G := G) (Γ := Γ) n).collect v = v.own (ExprAt.int (G := G) (Γ := Γ) n) := by collect_eq
@[simp] theorem ExprAt.collect_str (x : Str) : (ExprAt.str (G := G) (Γ := Γ) x).collect v = v.own (ExprAt.str (G := G) (Γ := Γ) x) := by collect_eq
@[simp] theorem ExprAt.collect_bool (b : Bool) : (ExprAt.bool (G := G) (Γ := Γ) b).collect v = v.own (ExprAt.bool (G := G) (Γ := Γ) b) := by collect_eq
@[simp] theorem ExprAt.collect_var (x : Var Γ t) : (ExprAt.var (G := G) x).collect v = v.own (ExprAt.var (G := G) x) := by collect_eq
@[simp] theorem ExprAt.collect_global (x : Var G t) : (ExprAt.global (Γ := Γ) x).collect v = v.own (ExprAt.global (Γ := Γ) x) := by collect_eq
@[simp] theorem ExprAt.collect_prim (p : Prim) (ts : List Ty) (h : p.ok ts = true) :
    (ExprAt.prim (G := G) (Γ := Γ) p ts h).collect v = v.own (ExprAt.prim (G := G) (Γ := Γ) p ts h) := by collect_eq
@[simp] theorem ExprAt.collect_ctor {i args} {vs : List (List Ty)} (k : Fin vs.length) (es : Exprs G Γ (vs.get k)) :
    (ExprAt.ctor (i := i) (args := args) k es).collect v = v.own (ExprAt.ctor (i := i) (args := args) k es) ++ es.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_tuple (es : Exprs G Γ ts) : (ExprAt.tuple es).collect v = v.own (ExprAt.tuple es) ++ es.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_field {i args vs ft} (l : String) (k : Nat) (hk : ∀ fs ∈ vs, fs[k]? = some ft)
    (x : Expr G Γ (.adt i args vs)) : (ExprAt.field l k hk x).collect v = v.own (ExprAt.field l k hk x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_index (x : Expr G Γ (.tuple ts)) (k : Fin ts.length) :
    (ExprAt.index x k).collect v = v.own (ExprAt.index x k) ++ x.collect v := by collect_eq
@[simp] theorem ExprAt.collect_not (x : Expr G Γ .bool) : (ExprAt.not x).collect v = v.own (ExprAt.not x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_neg (x : Expr G Γ .int) : (ExprAt.neg x).collect v = v.own (ExprAt.neg x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_lam {ps} (x : Expr G (ps ++ Γ) r) : (ExprAt.lam x).collect v = v.own (ExprAt.lam x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_update {i args fs} (x : Expr G Γ (.adt i args [fs])) (p : Patch G Γ fs) :
    (ExprAt.update x p).collect v = v.own (ExprAt.update x p) ++ x.collect v ++ p.collect v := by collect_eq
@[simp] theorem ExprAt.collect_call {ps} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    (ExprAt.call f args).collect v =
      v.own (ExprAt.call f args) ++ (if v.head f args then f.collect v else []) ++ args.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_let (x : Expr G Γ t) (body : Expr G (t :: Γ) r) :
    (ExprAt.let_ x body).collect v = v.own (ExprAt.let_ x body) ++ x.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprAt.collect_bin {a b c} (op : BinOp a b c) (l : Expr G Γ a) (r : Expr G Γ b) :
    (ExprAt.bin op l r).collect v = v.own (ExprAt.bin op l r) ++ l.collect v ++ r.collect v := by collect_eq
@[simp] theorem ExprAt.collect_case {sh} (x : Expr G Γ t) (cs : Clauses G Γ t r sh true) (hc : Exhaustive t sh) :
    (ExprAt.case x cs hc).collect v = v.own (ExprAt.case x cs hc) ++ x.collect v ++ cs.collect v := by collect_eq
@[simp] theorem ExprAt.collect_list (items : Items G Γ t) :
    (ExprAt.list items).collect v = v.own (ExprAt.list items) ++ items.collect v := by collect_eq
@[simp] theorem ExprAt.collect_close {Γ'} (site : SiteId) (env : Exprs G Γ Γ') (hΓ : (Ty.tuple Γ').isData = true)
    (hF : (Ty.tuple Γ').holdsFn = false) (ht : t.isData = true) (body : Expr G Γ' t) :
    (ExprAt.close site env hΓ hF ht body).collect v =
      v.own (ExprAt.close site env hΓ hF ht body) ++ env.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprAt.collect_closeEffect {Γ' ps} (site : SiteId) (env : Exprs G Γ Γ') (hΓ : (Ty.tuple Γ').isData = true)
    (hF : (Ty.tuple Γ').holdsFn = false) (hps : (Ty.tuple ps).isData = true) (hr : r.isData = false)
    (body : Expr G Γ' (.fn ps r)) :
    (ExprAt.closeEffect site env hΓ hF hps hr body).collect v =
      v.own (ExprAt.closeEffect site env hΓ hF hps hr body) ++ env.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprsAt.collect_nil : (ExprsAt.nil (G := G) (Γ := Γ)).collect v = [] := rfl
@[simp] theorem ExprsAt.collect_cons (e : Expr G Γ t) (es : Exprs G Γ ts) :
    (ExprsAt.cons e es).collect v = e.collect v ++ es.collect v := rfl
@[simp] theorem ItemsAt.collect_nil : (ItemsAt.nil (G := G) (Γ := Γ) (t := t)).collect v = [] := rfl
@[simp] theorem ItemsAt.collect_cons (e : Expr G Γ t) (es : Items G Γ t) :
    (ItemsAt.cons e es).collect v = e.collect v ++ es.collect v := rfl
@[simp] theorem PatchAt.collect_nil : (PatchAt.nil (G := G) (Γ := Γ)).collect v = [] := rfl
@[simp] theorem PatchAt.collect_keep {u} (rest : Patch G Γ ts) : (PatchAt.keep (t := u) rest).collect v = rest.collect v := rfl
@[simp] theorem PatchAt.collect_set (e : Expr G Γ t) (rest : Patch G Γ ts) :
    (PatchAt.set e rest).collect v = e.collect v ++ rest.collect v := rfl
@[simp] theorem ClausesAt.collect_nil : (ClausesAt.nil (G := G) (Γ := Γ) (t := t) (r := r)).collect v = [] := rfl
@[simp] theorem ClausesAt.collect_cons {Δ} (p : Pat t Δ) (body : Expr G (Δ ++ Γ) r) (rest : Clauses G Γ t r sh ne) :
    (ClausesAt.cons p body rest).collect v = body.collect v ++ rest.collect v := rfl
@[simp] theorem ClausesAt.collect_guarded {Δ} (p : Pat t Δ) (g : Expr G (Δ ++ Γ) .bool) (body : Expr G (Δ ++ Γ) r)
    (rest : Clauses G Γ t r sh ne) : (ClausesAt.guarded p g body rest).collect v = g.collect v ++ body.collect v ++ rest.collect v := by
  collect_eq
end

end

section
variable {G : List Ty}

/-- The handles an expression makes. A handle built-in passed as a value names whatever its caller gives it, which
check cannot see; a call that makes a handle names it in place of its function's. -/
abbrev handlesV : Visit G HandleSite where
  own
    | .prim p ts _ => (handleOf p ts none).toList
    | .call f args => (handleAt f args).toList
    | _ => []
  head f args := (handleAt f args).isNone

/-- The kept functions an expression writes, each over the definitions `D`. -/
abbrev sitesV (D : Defs G) : Visit G AnySite where
  own
    | @ExprAt.close _ _ _ Γ' t' site _ hΓ hF _ body => [⟨Γ', t', ⟨site, G, D, hΓ, hF, body⟩⟩]
    | @ExprAt.closeEffect _ _ _ Γ' ps r site _ hΓ hF _ _ body => [⟨Γ', .fn ps r, ⟨site, G, D, hΓ, hF, body⟩⟩]
    | _ => []

/-- The globals an expression reads, by position from the innermost. -/
abbrev globalsV : Visit G Nat where
  own
    | .global v => [v.idx]
    | _ => []

variable {Γ ts : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool}

abbrev ExprAt.handles (e : Expr G Γ t) : List HandleSite := e.collect handlesV
abbrev ExprsAt.handles (es : Exprs G Γ ts) : List HandleSite := es.collect handlesV
abbrev ItemsAt.handles (es : Items G Γ t) : List HandleSite := es.collect handlesV
abbrev PatchAt.handles (p : Patch G Γ ts) : List HandleSite := p.collect handlesV
abbrev ClausesAt.handles (cs : Clauses G Γ t r sh ne) : List HandleSite := cs.collect handlesV
abbrev ExprAt.sites (D : Defs G) (e : Expr G Γ t) : List AnySite := e.collect (sitesV D)
abbrev ExprsAt.sites (D : Defs G) (es : Exprs G Γ ts) : List AnySite := es.collect (sitesV D)
abbrev ItemsAt.sites (D : Defs G) (es : Items G Γ t) : List AnySite := es.collect (sitesV D)
abbrev PatchAt.sites (D : Defs G) (p : Patch G Γ ts) : List AnySite := p.collect (sitesV D)
abbrev ClausesAt.sites (D : Defs G) (cs : Clauses G Γ t r sh ne) : List AnySite := cs.collect (sitesV D)
abbrev ExprAt.globals (e : Expr G Γ t) : List Nat := e.collect globalsV
abbrev ExprsAt.globals (es : Exprs G Γ ts) : List Nat := es.collect globalsV
abbrev ItemsAt.globals (es : Items G Γ t) : List Nat := es.collect globalsV
abbrev PatchAt.globals (p : Patch G Γ ts) : List Nat := p.collect globalsV
abbrev ClausesAt.globals (cs : Clauses G Γ t r sh ne) : List Nat := cs.collect globalsV

end

/-! Compiled code walks each `Visit` above by a direct walk, proved equal to its `collect` (`csimp`, as the printer's
`print_eq_printFast`): `collect` calls the visit's `own` and `head` through closures on every node, a cost check
and prove pay on every expression. -/

/-- Closes the goals of `ExprAt.rec` whose motives equate a direct walk with its `collect`, given the walk's
definitions. -/
macro "walk_eq " fs:ident* : tactic =>
  `(tactic| (intros <;> simp_all [$[$fs:ident],*]) <;> first | done | (split <;> split <;> simp_all))

section
variable {G : List Ty}

mutual
def ExprAt.handlesFast {Γ : List Ty} {t : Ty} : Expr G Γ t → List HandleSite
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p ts _ => (handleOf p ts none).toList
  | .ctor _ es | .tuple es => ExprsAt.handlesFast es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.handlesFast e
  | .update e p => ExprAt.handlesFast e ++ PatchAt.handlesFast p
  | .call f args => match handleAt f args with
    | some h => h :: ExprsAt.handlesFast args
    | none => ExprAt.handlesFast f ++ ExprsAt.handlesFast args
  | .let_ e body | .bin _ e body => ExprAt.handlesFast e ++ ExprAt.handlesFast body
  | .case e cs _ => ExprAt.handlesFast e ++ ClausesAt.handlesFast cs
  | .list items => ItemsAt.handlesFast items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.handlesFast env ++ ExprAt.handlesFast body
def ExprsAt.handlesFast {Γ ts : List Ty} : Exprs G Γ ts → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handlesFast e ++ ExprsAt.handlesFast es
def ItemsAt.handlesFast {Γ : List Ty} {t : Ty} : Items G Γ t → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handlesFast e ++ ItemsAt.handlesFast es
def PatchAt.handlesFast {Γ ts : List Ty} : Patch G Γ ts → List HandleSite
  | .nil => []
  | .keep rest => PatchAt.handlesFast rest
  | .set e rest => ExprAt.handlesFast e ++ PatchAt.handlesFast rest
def ClausesAt.handlesFast {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses G Γ t r sh ne → List HandleSite
  | .nil => []
  | .cons _ body rest => ExprAt.handlesFast body ++ ClausesAt.handlesFast rest
  | .guarded _ g body rest => ExprAt.handlesFast g ++ ExprAt.handlesFast body ++ ClausesAt.handlesFast rest
end

@[csimp] theorem ExprAt.handles_eq_handlesFast : @ExprAt.handles = @ExprAt.handlesFast := by
  funext G Γ t e; revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.handles = e.handlesFast)
    (motive_2 := fun _ _ es => es.handles = es.handlesFast) (motive_3 := fun _ _ es => es.handles = es.handlesFast)
    (motive_4 := fun _ _ p => p.handles = p.handlesFast) (motive_5 := fun _ _ _ _ _ cs => cs.handles = cs.handlesFast)
  all_goals walk_eq ExprAt.handlesFast ExprsAt.handlesFast ItemsAt.handlesFast PatchAt.handlesFast ClausesAt.handlesFast

mutual
def ExprAt.sitesFast {Γ : List Ty} {t : Ty} (D : Defs G) : Expr G Γ t → List AnySite
  | .int _ | .str _ | .var _ | .global _ | .prim .. | .bool _ => []
  | .ctor _ es | .tuple es => ExprsAt.sitesFast D es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.sitesFast D e
  | .update e p => ExprAt.sitesFast D e ++ PatchAt.sitesFast D p
  | .call f args => ExprAt.sitesFast D f ++ ExprsAt.sitesFast D args
  | .let_ e body | .bin _ e body => ExprAt.sitesFast D e ++ ExprAt.sitesFast D body
  | .case e cs _ => ExprAt.sitesFast D e ++ ClausesAt.sitesFast D cs
  | .list items => ItemsAt.sitesFast D items
  | @ExprAt.close _ _ _ Γ' t' site env hΓ hF _ body =>
    ⟨Γ', t', ⟨site, G, D, hΓ, hF, body⟩⟩ :: ExprsAt.sitesFast D env ++ ExprAt.sitesFast D body
  | @ExprAt.closeEffect _ _ _ Γ' ps r site env hΓ hF _ _ body =>
    ⟨Γ', .fn ps r, ⟨site, G, D, hΓ, hF, body⟩⟩ :: ExprsAt.sitesFast D env ++ ExprAt.sitesFast D body
def ExprsAt.sitesFast {Γ ts : List Ty} (D : Defs G) : Exprs G Γ ts → List AnySite
  | .nil => []
  | .cons e es => ExprAt.sitesFast D e ++ ExprsAt.sitesFast D es
def ItemsAt.sitesFast {Γ : List Ty} {t : Ty} (D : Defs G) : Items G Γ t → List AnySite
  | .nil => []
  | .cons e es => ExprAt.sitesFast D e ++ ItemsAt.sitesFast D es
def PatchAt.sitesFast {Γ ts : List Ty} (D : Defs G) : Patch G Γ ts → List AnySite
  | .nil => []
  | .keep rest => PatchAt.sitesFast D rest
  | .set e rest => ExprAt.sitesFast D e ++ PatchAt.sitesFast D rest
def ClausesAt.sitesFast {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (D : Defs G) :
    Clauses G Γ t r sh ne → List AnySite
  | .nil => []
  | .cons _ body rest => ExprAt.sitesFast D body ++ ClausesAt.sitesFast D rest
  | .guarded _ g body rest => ExprAt.sitesFast D g ++ ExprAt.sitesFast D body ++ ClausesAt.sitesFast D rest
end

@[csimp] theorem ExprAt.sites_eq_sitesFast : @ExprAt.sites = @ExprAt.sitesFast := by
  funext G Γ t D e; revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sites D = e.sitesFast D)
    (motive_2 := fun _ _ es => es.sites D = es.sitesFast D) (motive_3 := fun _ _ es => es.sites D = es.sitesFast D)
    (motive_4 := fun _ _ p => p.sites D = p.sitesFast D)
    (motive_5 := fun _ _ _ _ _ cs => cs.sites D = cs.sitesFast D)
  all_goals walk_eq ExprAt.sitesFast ExprsAt.sitesFast ItemsAt.sitesFast PatchAt.sitesFast ClausesAt.sitesFast

mutual
def ExprAt.globalsFast {Γ : List Ty} {t : Ty} : Expr G Γ t → List Nat
  | .int _ | .str _ | .var _ | .prim .. | .bool _ => []
  | .global v => [v.idx]
  | .ctor _ es | .tuple es => ExprsAt.globalsFast es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.globalsFast e
  | .update e p => ExprAt.globalsFast e ++ PatchAt.globalsFast p
  | .call f args => ExprAt.globalsFast f ++ ExprsAt.globalsFast args
  | .let_ e body | .bin _ e body => ExprAt.globalsFast e ++ ExprAt.globalsFast body
  | .case e cs _ => ExprAt.globalsFast e ++ ClausesAt.globalsFast cs
  | .list items => ItemsAt.globalsFast items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.globalsFast env ++ ExprAt.globalsFast body
def ExprsAt.globalsFast {Γ ts : List Ty} : Exprs G Γ ts → List Nat
  | .nil => []
  | .cons e es => ExprAt.globalsFast e ++ ExprsAt.globalsFast es
def ItemsAt.globalsFast {Γ : List Ty} {t : Ty} : Items G Γ t → List Nat
  | .nil => []
  | .cons e es => ExprAt.globalsFast e ++ ItemsAt.globalsFast es
def PatchAt.globalsFast {Γ ts : List Ty} : Patch G Γ ts → List Nat
  | .nil => []
  | .keep rest => PatchAt.globalsFast rest
  | .set e rest => ExprAt.globalsFast e ++ PatchAt.globalsFast rest
def ClausesAt.globalsFast {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List Nat
  | .nil => []
  | .cons _ body rest => ExprAt.globalsFast body ++ ClausesAt.globalsFast rest
  | .guarded _ g body rest => ExprAt.globalsFast g ++ ExprAt.globalsFast body ++ ClausesAt.globalsFast rest
end

@[csimp] theorem ExprAt.globals_eq_globalsFast : @ExprAt.globals = @ExprAt.globalsFast := by
  funext G Γ t e; revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.globals = e.globalsFast)
    (motive_2 := fun _ _ es => es.globals = es.globalsFast) (motive_3 := fun _ _ es => es.globals = es.globalsFast)
    (motive_4 := fun _ _ p => p.globals = p.globalsFast)
    (motive_5 := fun _ _ _ _ _ cs => cs.globals = cs.globalsFast)
  all_goals walk_eq ExprAt.globalsFast ExprsAt.globalsFast ItemsAt.globalsFast PatchAt.globalsFast ClausesAt.globalsFast

end

/-- What an expression collects of its own source (`f`), its sites, handles or sends, over the definitions `D`. -/
abbrev Collect (α : Type) := {G Γ : List Ty} → {t : Ty} → Defs G → Expr G Γ t → List α

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
/-- What `f` collects of an expression and, by the table `tbl` of each global's, of every global it reads. -/
def ExprAt.usesWith {α : Type} (f : Collect α) {G Γ : List Ty} {t : Ty} (D : Defs G) (tbl : List (List α))
    (e : Expr G Γ t) : List α :=
  f D e ++ e.globals.flatMap fun i => tbl.getD i []

/-- For each global, innermost first, what `f` collects of it and of every global it reads, transitively: the kept
functions, handles or sends its value can hold or make. -/
def Defs.uses {α : Type} (f : Collect α) : {G : List Ty} → Defs G → List (List α)
  | [], .nil => []
  | _ :: _, .snoc defs _ body => body.usesWith f defs (defs.uses f) :: defs.uses f

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
/-- What `f` collects of the global at position `i` and of every global it reads. -/
def Defs.usesAt {α : Type} (f : Collect α) {G : List Ty} (D : Defs G) (i : Nat) : List α := (D.uses f).getD i []

/-- What `f` collects of an expression and of every global it reads, transitively. -/
def ExprAt.uses {α : Type} (f : Collect α) {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t) : List α :=
  e.usesWith f D (D.uses f)

/-- What `f` collects of every global. -/
def Defs.collect {α : Type} (f : Collect α) : {G : List Ty} → Defs G → List α
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.collect f ++ f defs body

/-- The kept functions an expression writes. -/
def sitesC : Collect AnySite := fun D e => e.sites D

/-- The handles an expression makes. -/
def handlesC : Collect HandleSite := fun _ e => e.handles

/-- Every kept function a program writes: each global's, over the definitions before it, as `Defs.eval` evaluates
it. -/
abbrev Defs.sites {G : List Ty} (D : Defs G) : List AnySite := D.collect sitesC

/-- Every handle a program makes. -/
abbrev Defs.handles {G : List Ty} (D : Defs G) : List HandleSite := D.collect handlesC

/-- An own command or query a call sends: the handles its first argument can make, when that argument calls a global
with no arguments (`none`: any of the function's), and the site of its `on_answer`, when written in place (`none`: any
of its type). The encoder codes a send by the handle's name and that site, so these bound its own kinds. -/
structure SendSite where
  handles : Option (List HandleSite)
  site : Option SiteId

/-- The global a call of no arguments calls. -/
def ExprAt.globalCall? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option Nat
  | .call (.global v) .nil => some v.idx
  | _ => none

/-- The site of a kept function written in place. -/
def ExprAt.closeSite? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option SiteId
  | .close site .. => some site
  | _ => none

/-- The global the `k`th expression calls with no arguments. -/
def ExprsAt.globalCallAt? {G Γ : List Ty} : {ts : List Ty} → Exprs G Γ ts → Nat → Option Nat
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.globalCall?
  | _, .cons _ es, k + 1 => es.globalCallAt? k

/-- The site of the `k`th expression, a kept function written in place. -/
def ExprsAt.closeSiteAt? {G Γ : List Ty} : {ts : List Ty} → Exprs G Γ ts → Nat → Option SiteId
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.closeSite?
  | _, .cons _ es, k + 1 => es.closeSiteAt? k

def Prim.sends : Prim → Bool
  | .sendCommand | .sendQuery => true
  | _ => false

/-- Whether the function is `send_command` or `send_query`. -/
def sendPrim {G Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ => p.sends
  | _ => false

/-- What a call sends, when it calls `send_command` or `send_query`: the command or query is its first argument, the
`on_answer` its third. -/
def sendAt {G Γ ps : List Ty} {r : Ty} (D : Defs G) (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    Option SendSite :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map (D.usesAt handlesC), args.closeSiteAt? 2⟩ else none

theorem sendPrim_of_sendAt {G Γ ps : List Ty} {r : Ty} {D : Defs G} {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps}
    (h : sendAt D f args = none) : sendPrim f = false := by
  unfold sendAt at h; split at h <;> simp_all

section
variable {G : List Ty} {Γ ts : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool}

/-- The own commands and queries an expression sends. A send built-in passed as a value sends whatever its caller
gives it; a call that sends names it in place of its function's. -/
abbrev sendsV (D : Defs G) : Visit G SendSite where
  own
    | .prim p _ _ => if p.sends then [⟨none, none⟩] else []
    | .call f args => (sendAt D f args).toList
    | _ => []
  head f _ := !sendPrim f

abbrev ExprAt.sends (D : Defs G) (e : Expr G Γ t) : List SendSite := e.collect (sendsV D)

end

section
variable {G : List Ty}

mutual
def ExprAt.sendsFast {Γ : List Ty} {t : Ty} (D : Defs G) : Expr G Γ t → List SendSite
  | .int _ | .str _ | .var _ | .global _ | .bool _ => []
  | .prim p _ _ => if p.sends then [⟨none, none⟩] else []
  | .ctor _ es | .tuple es => ExprsAt.sendsFast D es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => ExprAt.sendsFast D e
  | .update e p => ExprAt.sendsFast D e ++ PatchAt.sendsFast D p
  | .call f args => match sendAt D f args with
    | some w => w :: ExprsAt.sendsFast D args
    | none => ExprAt.sendsFast D f ++ ExprsAt.sendsFast D args
  | .let_ e body | .bin _ e body => ExprAt.sendsFast D e ++ ExprAt.sendsFast D body
  | .case e cs _ => ExprAt.sendsFast D e ++ ClausesAt.sendsFast D cs
  | .list items => ItemsAt.sendsFast D items
  | .close _ env _ _ _ body | .closeEffect _ env _ _ _ _ body => ExprsAt.sendsFast D env ++ ExprAt.sendsFast D body
def ExprsAt.sendsFast {Γ ts : List Ty} (D : Defs G) : Exprs G Γ ts → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sendsFast D e ++ ExprsAt.sendsFast D es
def ItemsAt.sendsFast {Γ : List Ty} {t : Ty} (D : Defs G) : Items G Γ t → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sendsFast D e ++ ItemsAt.sendsFast D es
def PatchAt.sendsFast {Γ ts : List Ty} (D : Defs G) : Patch G Γ ts → List SendSite
  | .nil => []
  | .keep rest => PatchAt.sendsFast D rest
  | .set e rest => ExprAt.sendsFast D e ++ PatchAt.sendsFast D rest
def ClausesAt.sendsFast {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (D : Defs G) :
    Clauses G Γ t r sh ne → List SendSite
  | .nil => []
  | .cons _ body rest => ExprAt.sendsFast D body ++ ClausesAt.sendsFast D rest
  | .guarded _ g body rest => ExprAt.sendsFast D g ++ ExprAt.sendsFast D body ++ ClausesAt.sendsFast D rest
end

@[csimp] theorem ExprAt.sends_eq_sendsFast : @ExprAt.sends = @ExprAt.sendsFast := by
  funext G Γ t D e; revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sends D = e.sendsFast D)
    (motive_2 := fun _ _ es => es.collect (sendsV D) = es.sendsFast D)
    (motive_3 := fun _ _ es => es.collect (sendsV D) = es.sendsFast D)
    (motive_4 := fun _ _ p => p.collect (sendsV D) = p.sendsFast D)
    (motive_5 := fun _ _ _ _ _ cs => cs.collect (sendsV D) = cs.sendsFast D)
  all_goals walk_eq ExprAt.sendsFast ExprsAt.sendsFast ItemsAt.sendsFast PatchAt.sendsFast ClausesAt.sendsFast sendAt

end

/-- The own commands and queries an expression sends. -/
def sendsC : Collect SendSite := fun D e => e.sends D

theorem Defs.uses_sub {α : Type} (f : Collect α) : {G : List Ty} → (D : Defs G) → (i : Nat) →
    ∀ x ∈ D.usesAt f i, x ∈ D.collect f
  | [], .nil, _, x, h => by simp [Defs.usesAt, Defs.uses] at h
  | _ :: _, .snoc defs _ body, 0, x, h => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_zero, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at h
    simp only [Defs.collect, List.mem_append]
    rcases h with h | ⟨j, -, h⟩
    · exact .inr h
    · exact .inl (Defs.uses_sub f defs j x h)
  | _ :: _, .snoc defs _ _, i + 1, x, h => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_succ] at h
    simp only [Defs.collect, List.mem_append]
    exact .inl (Defs.uses_sub f defs i x h)

/-! A site's body is a part of the expression that writes it, over the same definitions, so a walk collects no more
of the body than of the expression (`ExprAt.inside`), and what a site an expression uses uses is among what the
expression uses (`ExprAt.uses_closed`). -/

section
variable {G : List Ty}

theorem sites_of_handleAt {Γ ps : List Ty} {r : Ty} (D : Defs G) {f : Expr G Γ (.fn ps r)} {args : Exprs G Γ ps}
    {h : HandleSite} (hh : handleAt f args = some h) : ExprAt.sites D f = [] := by
  unfold handleAt at hh
  simp only at hh
  split at hh
  · rfl
  · simp at hh

variable {α : Type} (V : {G : List Ty} → Defs G → Visit G α)

/-- A source over the definitions `D` of whose body the walk `V` collects no more than `xs`. -/
def Inside (D : Defs G) (xs : List α) (s : AnySite) : Prop :=
  s.source.G = G ∧ HEq s.source.defs D ∧ ∀ y ∈ s.source.body.collect (V s.source.defs), y ∈ xs

theorem Inside.mono {D : Defs G} {xs ys : List α} {s : AnySite} (h : Inside V D xs s) (hs : ∀ y ∈ xs, y ∈ ys) :
    Inside V D ys s :=
  ⟨h.1, h.2.1, fun y hy => hs y (h.2.2 y hy)⟩

/-- The walk skips no call's function that writes a site. -/
def Visit.Deep : Prop :=
  ∀ {G Γ ps : List Ty} {r : Ty} (D : Defs G) (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps),
    (V D).head f args = false → f.collect (sitesV D) = []

variable {V} (D : Defs G)

mutual
/-- Every site an expression writes is inside it. -/
theorem ExprAt.inside (hV : Visit.Deep V) : {Γ : List Ty} → {t : Ty} → (e : Expr G Γ t) → ∀ s ∈ e.collect (sitesV D),
    Inside V D (e.collect (V D)) s
  | _, _, .int _, _, h | _, _, .str _, _, h | _, _, .bool _, _, h | _, _, .var _, _, h | _, _, .global _, _, h
  | _, _, .prim .., _, h => by simp at h
  | _, _, .ctor _ es, s, h | _, _, .tuple es, s, h =>
    (ExprsAt.inside hV es s (by simpa using h)).mono V fun y hy => by simp [hy]
  | _, _, .field _ _ _ x, s, h | _, _, .index x _, s, h | _, _, .not x, s, h | _, _, .neg x, s, h
  | _, _, .lam x, s, h => (ExprAt.inside hV x s (by simpa using h)).mono V fun y hy => by simp [hy]
  | _, _, .list items, s, h => (ItemsAt.inside hV items s (by simpa using h)).mono V fun y hy => by simp [hy]
  | _, _, .update x p, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV x s h).mono V fun y hy => by simp [hy]
    · exact (PatchAt.inside hV p s h).mono V fun y hy => by simp [hy]
  | _, _, .let_ x body, s, h | _, _, .bin _ x body, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV x s h).mono V fun y hy => by simp [hy]
    · exact (ExprAt.inside hV body s h).mono V fun y hy => by simp [hy]
  | _, _, .case x cs _, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV x s h).mono V fun y hy => by simp [hy]
    · exact (ClausesAt.inside hV cs s h).mono V fun y hy => by simp [hy]
  | _, _, .call f args, s, h => by
    simp at h
    rcases h with h | h
    · cases hh : (V D).head f args
      · rw [hV D f args hh] at h; cases h
      · exact (ExprAt.inside hV f s h).mono V fun y hy => by simp [hh, hy]
    · exact (ExprsAt.inside hV args s h).mono V fun y hy => by simp [hy]
  | _, _, .close _ env _ _ _ body, s, h | _, _, .closeEffect _ env _ _ _ _ body, s, h => by
    simp only [ExprAt.collect_close, ExprAt.collect_closeEffect, sitesV, List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | h) | h
    · exact ⟨rfl, HEq.rfl, fun y hy => by simp [hy]⟩
    · exact (ExprsAt.inside hV env s h).mono V fun y hy => by simp [hy]
    · exact (ExprAt.inside hV body s h).mono V fun y hy => by simp [hy]
theorem ExprsAt.inside (hV : Visit.Deep V) : {Γ ts : List Ty} → (es : Exprs G Γ ts) → ∀ s ∈ es.collect (sitesV D),
    Inside V D (es.collect (V D)) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV e s h).mono V fun y hy => by simp [hy]
    · exact (ExprsAt.inside hV es s h).mono V fun y hy => by simp [hy]
theorem ItemsAt.inside (hV : Visit.Deep V) : {Γ : List Ty} → {t : Ty} → (es : Items G Γ t) → ∀ s ∈ es.collect (sitesV D),
    Inside V D (es.collect (V D)) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV e s h).mono V fun y hy => by simp [hy]
    · exact (ItemsAt.inside hV es s h).mono V fun y hy => by simp [hy]
theorem PatchAt.inside (hV : Visit.Deep V) : {Γ ts : List Ty} → (p : Patch G Γ ts) → ∀ s ∈ p.collect (sitesV D),
    Inside V D (p.collect (V D)) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .keep rest, s, h => (PatchAt.inside hV rest s (by simpa using h)).mono V fun y hy => by simp [hy]
  | _, _, .set e rest, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV e s h).mono V fun y hy => by simp [hy]
    · exact (PatchAt.inside hV rest s h).mono V fun y hy => by simp [hy]
theorem ClausesAt.inside (hV : Visit.Deep V) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses G Γ t r sh ne) →
    ∀ s ∈ cs.collect (sitesV D), Inside V D (cs.collect (V D)) s
  | _, _, _, _, _, .nil, _, h => nomatch h
  | _, _, _, _, _, .cons _ body rest, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV body s h).mono V fun y hy => by simp [hy]
    · exact (ClausesAt.inside hV rest s h).mono V fun y hy => by simp [hy]
  | _, _, _, _, _, .guarded _ g body rest, s, h => by
    simp at h
    rcases h with h | h | h
    · exact (ExprAt.inside hV g s h).mono V fun y hy => by simp [hy]
    · exact (ExprAt.inside hV body s h).mono V fun y hy => by simp [hy]
    · exact (ClausesAt.inside hV rest s h).mono V fun y hy => by simp [hy]
end
end

/-- A walk that walks every call's function is deep. -/
theorem Visit.deep_of_head {α : Type} {V : {G : List Ty} → Defs G → Visit G α}
    (h : ∀ {G Γ ps : List Ty} {r : Ty} (D : Defs G) (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps),
      (V D).head f args = true) : Visit.Deep V :=
  fun D f args hf => by rw [h D f args] at hf; cases hf

/-- What `f` collects of a site's body is among what it collects of the expression that writes it: true of the sites
and of the handles (`ExprAt.inside`). -/
def Nested {α : Type} (f : Collect α) : Prop :=
  ∀ {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t), ∀ s ∈ ExprAt.sites D e, ∀ y ∈ f s.source.defs s.source.body,
    y ∈ f D e

theorem nested_sites : Nested sitesC := fun D e s hs y hy =>
  (ExprAt.inside D (Visit.deep_of_head (V := sitesV) fun _ _ _ => rfl) e s hs).2.2 y hy

theorem nested_handles : Nested handlesC := fun D e s hs y hy =>
  (ExprAt.inside (V := fun _ => handlesV) D (fun D f args hh => by
    cases hha : handleAt f args with
    | none => simp [hha] at hh
    | some _ => exact sites_of_handleAt D hha) e s hs).2.2 y hy

theorem inside_globals {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t} {s : AnySite} (hs : s ∈ ExprAt.sites D e) :
    Inside (fun _ => globalsV) D e.globals s :=
  ExprAt.inside D (Visit.deep_of_head (V := fun _ => globalsV) fun _ _ _ => rfl) e s hs

theorem inside_defs {G Γ : List Ty} {t : Ty} {D : Defs G} {e : Expr G Γ t} {s : AnySite} (hs : s ∈ ExprAt.sites D e) :
    s.source.G = G ∧ HEq s.source.defs D := ⟨(inside_globals hs).1, (inside_globals hs).2.1⟩

/-- What a site that a global's value holds uses is among what that global uses. -/
theorem Defs.usesAt_closed {α : Type} {f : Collect α} (hf : Nested f) : {G : List Ty} → (D : Defs G) → (i : Nat) →
    ∀ s ∈ D.usesAt sitesC i, ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ D.usesAt f i
  | [], .nil, _, s, hs, _, _ => by simp [Defs.usesAt, Defs.uses] at hs
  | _ :: _, .snoc defs _ body, 0, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_zero, ExprAt.usesWith, sitesC, List.mem_append,
      List.mem_flatMap] at hs ⊢
    rcases hs with hs | ⟨j, hj, hs⟩
    · obtain ⟨hG, hD⟩ := inside_defs hs
      obtain ⟨Γ', t', ⟨site, G', D', hΓ', b⟩⟩ := s
      simp only at hG hD hy ⊢
      subst hG
      obtain rfl := eq_of_heq hD
      simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
      rcases hy with hy | ⟨k, hk, hy⟩
      · exact .inl (hf D' body _ hs y hy)
      · exact .inr ⟨k, (inside_globals hs).2.2 k hk, hy⟩
    · exact .inr ⟨j, hj, Defs.usesAt_closed hf defs j s hs y hy⟩
  | _ :: _, .snoc defs _ _, i + 1, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_succ] at hs ⊢
    exact Defs.usesAt_closed hf defs i s hs y hy

/-- What a site an expression uses uses is among what the expression uses. -/
theorem ExprAt.uses_closed {α : Type} {f : Collect α} (hf : Nested f) {G Γ : List Ty} {t : Ty} {D : Defs G}
    {e : Expr G Γ t} {s : AnySite} (hs : s ∈ e.uses sitesC D) : ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ e.uses f D := by
  intro y hy
  simp only [ExprAt.uses, ExprAt.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hs ⊢
  rcases hs with hs | ⟨j, hj, hs⟩
  · obtain ⟨hG, hD⟩ := inside_defs hs
    obtain ⟨Γ', t', ⟨site, G', D', hΓ', b⟩⟩ := s
    simp only at hG hD hy ⊢
    subst hG
    obtain rfl := eq_of_heq hD
    simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
    rcases hy with hy | ⟨k, hk, hy⟩
    · exact .inl (hf D' e _ hs y hy)
    · exact .inr ⟨k, (inside_globals hs).2.2 k hk, hy⟩
  · exact .inr ⟨j, hj, Defs.usesAt_closed hf D j s hs y hy⟩

/-- A kept function of any type. -/
abbrev AnyClosure := (t : Ty) × Closure t

abbrev Closure.any {t : Ty} (f : Closure t) : AnyClosure := ⟨t, f⟩

/-- What `c` collects of a kept function's source and of every global it reads, transitively: the kept functions its
values can hold (`sitesC`), the handles it makes (`handlesC`) or the sends it runs (`sendsC`). -/
def Closure.uses {α : Type} (c : Collect α) {t : Ty} (f : Closure t) : List α := f.source.body.uses c f.source.defs

/-- Each function a step of the service runs, each response function a run's goal applies and each bound's
function: every kept function of the service (`rootFuns_eq`). A site such a function uses (a pending
request's `on_answer`, an own command's) uses no more (`ExprAt.uses_closed`), so these are all the codes a script
meets. -/
def rootFuns (v : ServiceV) : List AnyClosure :=
  [v.apply.any, v.invariants.any] ++
    v.commands.flatMap (fun x => [x.accepts.any, x.decide.any, x.ensures.any]) ++
    v.queries.flatMap (fun q => [q.accepts.any, q.resolve.any]) ++
    v.machines.flatMap (fun m =>
      [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++ [m.invariants.any, m.effect.any]) ++
    v.reactions.map (·.react.any) ++ v.subscribes.map (·.wrap.any) ++
    v.responses.flatMap (fun r => [r.after.any, r.then_.any, r.deadline.any])

/-- Every kept function of a service, by field. Each structure is matched whole, so a field added to one of them stops
this from compiling until it is listed or matched as `_`; `rootFuns_eq` then holds only once `rootFuns` reads it too.
`_` marks a field that holds no function a script runs: data, names and types; `declared` holds the externals'
declarations, whose functions a step reaches through the program's sites; `scenarios` run in `test` alone. -/
def keptFuns : ServiceV → List AnyClosure
  | ⟨⟨_name, _records, _event, _caller, _init, apply, subscribes, declares, machines, reactions, invariants, responses,
      _cascade, _scenarios⟩, _declared⟩ =>
    [apply.any, invariants.any] ++
      (declares.filterMap DeclaredV.command?).flatMap (fun (⟨_name, _input, _rejection, _callers, accepts, decide, ensures⟩ : CommandV _records _event _caller) =>
        [accepts.any, decide.any, ensures.any]) ++
      (declares.filterMap DeclaredV.query?).flatMap (fun (⟨_name, _input, _output, _callers, accepts, resolve⟩ : QueryV _records _caller) =>
        [accepts.any, resolve.any]) ++
      machines.flatMap (fun (⟨_name, _key, _state, instances, _initial, on, timer, effect, invariants⟩ :
          MachineV _records _event) =>
        [instances.any, on.any] ++ timer.toList.map (fun (⟨due, _firing⟩ : TimersV _ _ _) => due.any) ++
          [invariants.any, effect.any]) ++
      reactions.map (fun (⟨_name, react⟩ : ReactionV _records _event) => react.any) ++
      subscribes.map (fun (⟨⟨_name, _sourceEvent, wrap⟩, _source⟩ : SubscriptionV _event) => wrap.any) ++
      responses.flatMap (fun (⟨_name, after, then_, _within, deadline⟩ : ResponseV _records _event) =>
        [after.any, then_.any, deadline.any])

/-- `rootFuns` reads every kept function of the service. -/
theorem rootFuns_eq (v : ServiceV) : rootFuns v = keptFuns v := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  rfl

/-- The handles of `H` a send can make. -/
def SendSite.handlesIn (w : SendSite) (H : List HandleSite) : List HandleSite :=
  match w.handles with
  | some hs => hs
  | none => H

/-- The sends a function of the step can run: its own, and those of each kept function it uses that an answer or an
own command's result can reach: one whose function is data, as an `on_answer` is. -/
def rootSends (r : AnyClosure) : List SendSite :=
  r.2.uses sendsC ++ (dataSites (r.2.uses sitesC)).flatMap fun s => s.2.2.body.uses sendsC s.2.2.defs

/-- The handles the service's own sends can name: each send's own, or for a send whose handle is no global called in
place, every handle of the function it is in. Every own effect of the service names one of these. -/
def ServiceV.sentHandles (v : ServiceV) : List HandleSite :=
  (rootFuns v).flatMap fun r =>
    let hs := r.2.uses handlesC
    (rootSends r).flatMap (·.handlesIn hs)

/-- The handles the service's own sends name for certain: each send whose handle is a global called in place that
makes exactly one handle. -/
def ServiceV.definiteSends (v : ServiceV) : List HandleSite :=
  (rootFuns v).flatMap fun r => (rootSends r).filterMap fun w => match w.handles with
    | some [h] => some h
    | _ => none

/-- Whether a handle names the command, by the name and types an own effect of it carries. -/
def _root_.Tazuna.Ir.CommandV.namedBy {r e c : Ty} (x : CommandV r e c) (h : HandleSite) : Bool :=
  match h with
  | .command n _ _ _ i j => n == some x.name && (Ty.same i x.input).isSome && (Ty.same j x.rejection).isSome
  | _ => false

/-- Whether a handle names the query, by the name and types an own effect of it carries. -/
def _root_.Tazuna.Ir.QueryV.namedBy {r c : Ty} (x : QueryV r c) (h : HandleSite) : Bool :=
  match h with
  | .query n _ _ i o => n == some x.name && (Ty.same i x.input).isSome && (Ty.same o x.output).isSome
  | _ => false

/-- The findings of `Illegal.callers` for a service: `Own` listed exactly when one of its sends may name the request,
read on `sentHandles` (every handle a send may name, so a request it lacks is never sent) and `definiteSends` (the
handles a send names for certain). -/
def ServiceV.callerRules (v : ServiceV) : List Finding :=
  let rule (kind name : String) (callers : List (Ty.origin v.caller).den0) (named : HandleSite → Bool) :=
    let own := callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 Step.own)
    if callers.isEmpty then
      [(Finding.of .callers s!"{v.name}.{name}: callers is empty, so nothing may run the {kind}; list Outside for each outside caller that may send it, and Own if the service sends it")]
    else if own && !v.sentHandles.any named then
      [(Finding.of .callers s!"{v.name}.{name} lists Own, but nothing in {v.name} sends it; remove Own")]
    else if !own && v.definiteSends.any named then
      [(Finding.of .callers s!"{v.name} sends the {kind} {name}, whose callers lack Own; add Own to its callers")]
    else []
  v.commands.flatMap (fun x => rule "command" x.name x.callers x.namedBy) ++
    v.queries.flatMap fun q => rule "query" q.name q.callers q.namedBy

end Tazuna.Ir
