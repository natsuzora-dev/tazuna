import Tazuna.Semantics.Step

namespace Tazuna.Ir

variable {T : TypeTable}

structure Visit (T : TypeTable) (G : List Ty) (α : Type) where
  own : {Γ : List Ty} → {t : Ty} → Expr T G Γ t → List α
  head : {Γ ps : List Ty} → {r : Ty} → Expr T G Γ (.fn ps r) → Exprs T G Γ ps → Bool := fun _ _ => true

section
variable {G : List Ty} {α : Type} (v : Visit T G α)

mutual
def ExprAt.parts {Γ : List Ty} {t : Ty} : Expr T G Γ t → List α
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
  | .ctor _ es _ | .tuple es _ => ExprsAt.collect es
  | .field _ _ _ x _ | .index x _ _ | .not x | .neg x | .lam x => v.own x ++ ExprAt.parts x
  | .update _ x p _ => v.own x ++ ExprAt.parts x ++ PatchAt.collect p
  | .call f args => (if v.head f args then v.own f ++ ExprAt.parts f else []) ++ ExprsAt.collect args
  | .let_ x body | .bin _ x body _ => v.own x ++ ExprAt.parts x ++ (v.own body ++ ExprAt.parts body)
  | .case x cs _ _ => v.own x ++ ExprAt.parts x ++ ClausesAt.collect cs
  | .list items _ => ItemsAt.collect items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.collect env ++ (v.own body ++ ExprAt.parts body)
def ExprsAt.collect {Γ ts : List Ty} : Exprs T G Γ ts → List α
  | .nil => []
  | .cons e es => v.own e ++ ExprAt.parts e ++ ExprsAt.collect es
def ItemsAt.collect {Γ : List Ty} {t : Ty} : Items T G Γ t → List α
  | .nil => []
  | .cons e es => v.own e ++ ExprAt.parts e ++ ItemsAt.collect es
def PatchAt.collect {Γ ts : List Ty} : Patch T G Γ ts → List α
  | .nil => []
  | .keep rest => PatchAt.collect rest
  | .set e rest => v.own e ++ ExprAt.parts e ++ PatchAt.collect rest
def ClausesAt.collect {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → List α
  | .nil => []
  | .cons _ body rest => v.own body ++ ExprAt.parts body ++ ClausesAt.collect rest
  | .guarded _ g body rest => v.own g ++ ExprAt.parts g ++ (v.own body ++ ExprAt.parts body) ++ ClausesAt.collect rest
end

def ExprAt.collect {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : List α := v.own e ++ e.parts v

section
variable {Γ ts : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool}

macro "collect_eq" : tactic => `(tactic| simp only [ExprAt.collect, ExprAt.parts, ExprsAt.collect, ItemsAt.collect,
  PatchAt.collect, ClausesAt.collect, List.append_assoc, List.append_nil])

@[simp] theorem ExprAt.collect_int (n : Int) : (ExprAt.int (G := G) (Γ := Γ) n).collect v = v.own (ExprAt.int (G := G) (Γ := Γ) n) := by collect_eq
@[simp] theorem ExprAt.collect_str (x : Str) : (ExprAt.str (G := G) (Γ := Γ) x).collect v = v.own (ExprAt.str (G := G) (Γ := Γ) x) := by collect_eq
@[simp] theorem ExprAt.collect_bool (b : Bool) : (ExprAt.bool (G := G) (Γ := Γ) b).collect v = v.own (ExprAt.bool (G := G) (Γ := Γ) b) := by collect_eq
@[simp] theorem ExprAt.collect_var (x : Var Γ t) : (ExprAt.var (G := G) x).collect v = v.own (ExprAt.var (G := G) x) := by collect_eq
@[simp] theorem ExprAt.collect_global (x : Var G t) : (ExprAt.global (Γ := Γ) x).collect v = v.own (ExprAt.global (Γ := Γ) x) := by collect_eq
@[simp] theorem ExprAt.collect_prim (p : Prim) (ts : List Ty) (h : p.ok T ts = true) (pl : PrimAt p) :
    (ExprAt.prim (G := G) (Γ := Γ) p ts h pl).collect v = v.own (ExprAt.prim (G := G) (Γ := Γ) p ts h pl) := by collect_eq
@[simp] theorem ExprAt.collect_ctor {i args} (k : Fin (TypeDecl.altsAt T i args).length)
    (es : Exprs T G Γ ((TypeDecl.altsAt T i args).get k).tys) (pl : SpecPlace) :
    (ExprAt.ctor (i := i) (args := args) k es pl).collect v = v.own (ExprAt.ctor (i := i) (args := args) k es pl) ++ es.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_tuple (es : Exprs T G Γ ts) (pl : SpecPlace) : (ExprAt.tuple es pl).collect v = v.own (ExprAt.tuple es pl) ++ es.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_field {i args ft} (l : String) (k : Nat) (hk : ∀ a ∈ TypeDecl.altsAt T i args, a.tys[k]? = some ft)
    (x : Expr T G Γ (.adt i args)) (pl : SpecPlace) : (ExprAt.field l k hk x pl).collect v = v.own (ExprAt.field l k hk x pl) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_index (x : Expr T G Γ (.tuple ts)) (k : Fin ts.length) (pl : SpecPlace) :
    (ExprAt.index x k pl).collect v = v.own (ExprAt.index x k pl) ++ x.collect v := by collect_eq
@[simp] theorem ExprAt.collect_not (x : Expr T G Γ .bool) : (ExprAt.not x).collect v = v.own (ExprAt.not x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_neg (x : Expr T G Γ .int) : (ExprAt.neg x).collect v = v.own (ExprAt.neg x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_lam {ps} (x : Expr T G (ps ++ Γ) r) : (ExprAt.lam x).collect v = v.own (ExprAt.lam x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_update {i args fs} (hfs : TypeDecl.altsAt T i args = [fs]) (x : Expr T G Γ (.adt i args))
    (p : Patch T G Γ fs.tys) (pl : SpecPlace) :
    (ExprAt.update hfs x p pl).collect v = v.own (ExprAt.update hfs x p pl) ++ x.collect v ++ p.collect v := by collect_eq
@[simp] theorem ExprAt.collect_call {ps} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps) :
    (ExprAt.call f args).collect v =
      v.own (ExprAt.call f args) ++ (if v.head f args then f.collect v else []) ++ args.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_let (x : Expr T G Γ t) (body : Expr T G (t :: Γ) r) :
    (ExprAt.let_ x body).collect v = v.own (ExprAt.let_ x body) ++ x.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprAt.collect_bin {a b c} (op : BinOp T a b c) (l : Expr T G Γ a) (r : Expr T G Γ b) (pl : SpecPlace) :
    (ExprAt.bin op l r pl).collect v = v.own (ExprAt.bin op l r pl) ++ l.collect v ++ r.collect v := by collect_eq
@[simp] theorem ExprAt.collect_case {sh} (x : Expr T G Γ t) (cs : Clauses T G Γ t r sh true) (hc : Exhaustive T t sh) (pl : SpecPlace) :
    (ExprAt.case x cs hc pl).collect v = v.own (ExprAt.case x cs hc pl) ++ x.collect v ++ cs.collect v := by collect_eq
@[simp] theorem ExprAt.collect_list (items : Items T G Γ t) (pl : SpecPlace) :
    (ExprAt.list items pl).collect v = v.own (ExprAt.list items pl) ++ items.collect v := by collect_eq
@[simp] theorem ExprAt.collect_close {Γ'} (site : SiteId) (env : Exprs T G Γ Γ') (hΓ : (Ty.tuple Γ').isStructureFree T = true)
    (hF : (Ty.tuple Γ').holdsFn T = false) (ht : t.isStructureFree T = true) (body : Expr T G Γ' t) :
    (ExprAt.close site env hΓ hF ht body).collect v =
      v.own (ExprAt.close site env hΓ hF ht body) ++ env.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprAt.collect_closeRequest {Γ' ps} (site : SiteId) (env : Exprs T G Γ Γ') (hΓ : (Ty.tuple Γ').isStructureFree T = true)
    (hF : (Ty.tuple Γ').holdsFn T = false) (hps : (Ty.tuple ps).isStructureFree T = true) (hr : r.isStructureFree T = false)
    (body : Expr T G Γ' (.fn ps r)) :
    (ExprAt.closeRequest site env hΓ hF hps hr body).collect v =
      v.own (ExprAt.closeRequest site env hΓ hF hps hr body) ++ env.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprsAt.collect_nil : (ExprsAt.nil (G := G) (Γ := Γ)).collect v = [] := rfl
@[simp] theorem ExprsAt.collect_cons (e : Expr T G Γ t) (es : Exprs T G Γ ts) :
    (ExprsAt.cons e es).collect v = e.collect v ++ es.collect v := rfl
@[simp] theorem ItemsAt.collect_nil : (ItemsAt.nil (G := G) (Γ := Γ) (t := t)).collect v = [] := rfl
@[simp] theorem ItemsAt.collect_cons (e : Expr T G Γ t) (es : Items T G Γ t) :
    (ItemsAt.cons e es).collect v = e.collect v ++ es.collect v := rfl
@[simp] theorem PatchAt.collect_nil : (PatchAt.nil (G := G) (Γ := Γ)).collect v = [] := rfl
@[simp] theorem PatchAt.collect_keep {u} (rest : Patch T G Γ ts) : (PatchAt.keep (t := u) rest).collect v = rest.collect v := rfl
@[simp] theorem PatchAt.collect_set (e : Expr T G Γ t) (rest : Patch T G Γ ts) :
    (PatchAt.set e rest).collect v = e.collect v ++ rest.collect v := rfl
@[simp] theorem ClausesAt.collect_nil : (ClausesAt.nil (G := G) (Γ := Γ) (t := t) (r := r)).collect v = [] := rfl
@[simp] theorem ClausesAt.collect_cons {Δ} (p : Pat T t Δ) (body : Expr T G (Δ ++ Γ) r) (rest : Clauses T G Γ t r sh ne) :
    (ClausesAt.cons p body rest).collect v = body.collect v ++ rest.collect v := rfl
@[simp] theorem ClausesAt.collect_guarded {Δ} (p : Pat T t Δ) (g : Expr T G (Δ ++ Γ) .bool) (body : Expr T G (Δ ++ Γ) r)
    (rest : Clauses T G Γ t r sh ne) : (ClausesAt.guarded p g body rest).collect v = g.collect v ++ body.collect v ++ rest.collect v := by
  collect_eq
end

end

section
variable {G : List Ty}

abbrev handlesV : Visit T G HandleSite where
  own
    | .prim p ts _ pl => (handleOf p ts pl.lit).toList
    | .call f args => (handleAt f args).toList
    | _ => []
  head f args := (handleAt f args).isNone

abbrev sitesV (D : Defs T G) : Visit T G (AnySite T) where
  own
    | @ExprAt.close _ _ _ _ Γ' t' site _ hΓ hF _ body => [⟨Γ', t', ⟨site, G, D, hΓ, hF, body⟩⟩]
    | @ExprAt.closeRequest _ _ _ _ Γ' ps r site _ hΓ hF _ _ body => [⟨Γ', .fn ps r, ⟨site, G, D, hΓ, hF, body⟩⟩]
    | _ => []

abbrev globalsV : Visit T G (AnyVar G) where
  own
    | .global v => [⟨_, v⟩]
    | _ => []

/-- `handlesV`, each handle with the place of the built-in that makes it. -/
abbrev handlesAtV : Visit T G (SpecPlace × HandleSite) where
  own
    | .prim p ts _ pl => (handleOf p ts pl.lit).toList.map (pl.place, ·)
    | .call f args => (handleAtPlaced f args).toList
    | _ => []
  head f args := (handleAt f args).isNone

end

macro "walk_eq " fs:ident* : tactic =>
  `(tactic| (intros <;> simp_all [$[$fs:ident],*]) <;> first | done | (split <;> split <;> simp_all))

section
variable {G : List Ty}

mutual
def ExprAt.handles {Γ : List Ty} {t : Ty} : Expr T G Γ t → List HandleSite
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  | .prim p ts _ pl => (handleOf p ts pl.lit).toList
  | .ctor _ es _ | .tuple es _ => ExprsAt.handles es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.handles e
  | .update _ e p _ => ExprAt.handles e ++ PatchAt.handles p
  | .call f args => match handleAt f args with
    | some h => h :: ExprsAt.handles args
    | none => ExprAt.handles f ++ ExprsAt.handles args
  | .let_ e body | .bin _ e body _ => ExprAt.handles e ++ ExprAt.handles body
  | .case e cs _ _ => ExprAt.handles e ++ ClausesAt.handles cs
  | .list items _ => ItemsAt.handles items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.handles env ++ ExprAt.handles body
def ExprsAt.handles {Γ ts : List Ty} : Exprs T G Γ ts → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handles e ++ ExprsAt.handles es
def ItemsAt.handles {Γ : List Ty} {t : Ty} : Items T G Γ t → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handles e ++ ItemsAt.handles es
def PatchAt.handles {Γ ts : List Ty} : Patch T G Γ ts → List HandleSite
  | .nil => []
  | .keep rest => PatchAt.handles rest
  | .set e rest => ExprAt.handles e ++ PatchAt.handles rest
def ClausesAt.handles {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses T G Γ t r sh ne → List HandleSite
  | .nil => []
  | .cons _ body rest => ExprAt.handles body ++ ClausesAt.handles rest
  | .guarded _ g body rest => ExprAt.handles g ++ ExprAt.handles body ++ ClausesAt.handles rest
end

theorem ExprAt.handles_eq_collect {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : e.handles = e.collect handlesV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.handles = e.collect handlesV)
    (motive_2 := fun _ _ es => es.handles = es.collect handlesV)
    (motive_3 := fun _ _ es => es.handles = es.collect handlesV)
    (motive_4 := fun _ _ p => p.handles = p.collect handlesV)
    (motive_5 := fun _ _ _ _ _ cs => cs.handles = cs.collect handlesV)
  all_goals walk_eq ExprAt.handles ExprsAt.handles ItemsAt.handles PatchAt.handles ClausesAt.handles

mutual
def ExprAt.sites {Γ : List Ty} {t : Ty} (D : Defs T G) : Expr T G Γ t → List (AnySite T)
  | .int _ | .str _ | .var _ | .global _ | .prim .. | .bool _ => []
  | .ctor _ es _ | .tuple es _ => ExprsAt.sites D es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.sites D e
  | .update _ e p _ => ExprAt.sites D e ++ PatchAt.sites D p
  | .call f args => ExprAt.sites D f ++ ExprsAt.sites D args
  | .let_ e body | .bin _ e body _ => ExprAt.sites D e ++ ExprAt.sites D body
  | .case e cs _ _ => ExprAt.sites D e ++ ClausesAt.sites D cs
  | .list items _ => ItemsAt.sites D items
  | @ExprAt.close _ _ _ _ Γ' t' site env hΓ hF _ body =>
    ⟨Γ', t', ⟨site, G, D, hΓ, hF, body⟩⟩ :: ExprsAt.sites D env ++ ExprAt.sites D body
  | @ExprAt.closeRequest _ _ _ _ Γ' ps r site env hΓ hF _ _ body =>
    ⟨Γ', .fn ps r, ⟨site, G, D, hΓ, hF, body⟩⟩ :: ExprsAt.sites D env ++ ExprAt.sites D body
def ExprsAt.sites {Γ ts : List Ty} (D : Defs T G) : Exprs T G Γ ts → List (AnySite T)
  | .nil => []
  | .cons e es => ExprAt.sites D e ++ ExprsAt.sites D es
def ItemsAt.sites {Γ : List Ty} {t : Ty} (D : Defs T G) : Items T G Γ t → List (AnySite T)
  | .nil => []
  | .cons e es => ExprAt.sites D e ++ ItemsAt.sites D es
def PatchAt.sites {Γ ts : List Ty} (D : Defs T G) : Patch T G Γ ts → List (AnySite T)
  | .nil => []
  | .keep rest => PatchAt.sites D rest
  | .set e rest => ExprAt.sites D e ++ PatchAt.sites D rest
def ClausesAt.sites {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (D : Defs T G) :
    Clauses T G Γ t r sh ne → List (AnySite T)
  | .nil => []
  | .cons _ body rest => ExprAt.sites D body ++ ClausesAt.sites D rest
  | .guarded _ g body rest => ExprAt.sites D g ++ ExprAt.sites D body ++ ClausesAt.sites D rest
end

theorem ExprAt.sites_eq_collect {Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t) :
    e.sites D = e.collect (sitesV D) := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sites D = e.collect (sitesV D))
    (motive_2 := fun _ _ es => es.sites D = es.collect (sitesV D))
    (motive_3 := fun _ _ es => es.sites D = es.collect (sitesV D))
    (motive_4 := fun _ _ p => p.sites D = p.collect (sitesV D))
    (motive_5 := fun _ _ _ _ _ cs => cs.sites D = cs.collect (sitesV D))
  all_goals walk_eq ExprAt.sites ExprsAt.sites ItemsAt.sites PatchAt.sites ClausesAt.sites

mutual
def ExprAt.globals {Γ : List Ty} {t : Ty} : Expr T G Γ t → List (AnyVar G)
  | .int _ | .str _ | .var _ | .prim .. | .bool _ => []
  | .global v => [⟨_, v⟩]
  | .ctor _ es _ | .tuple es _ => ExprsAt.globals es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.globals e
  | .update _ e p _ => ExprAt.globals e ++ PatchAt.globals p
  | .call f args => ExprAt.globals f ++ ExprsAt.globals args
  | .let_ e body | .bin _ e body _ => ExprAt.globals e ++ ExprAt.globals body
  | .case e cs _ _ => ExprAt.globals e ++ ClausesAt.globals cs
  | .list items _ => ItemsAt.globals items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.globals env ++ ExprAt.globals body
def ExprsAt.globals {Γ ts : List Ty} : Exprs T G Γ ts → List (AnyVar G)
  | .nil => []
  | .cons e es => ExprAt.globals e ++ ExprsAt.globals es
def ItemsAt.globals {Γ : List Ty} {t : Ty} : Items T G Γ t → List (AnyVar G)
  | .nil => []
  | .cons e es => ExprAt.globals e ++ ItemsAt.globals es
def PatchAt.globals {Γ ts : List Ty} : Patch T G Γ ts → List (AnyVar G)
  | .nil => []
  | .keep rest => PatchAt.globals rest
  | .set e rest => ExprAt.globals e ++ PatchAt.globals rest
def ClausesAt.globals {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → List (AnyVar G)
  | .nil => []
  | .cons _ body rest => ExprAt.globals body ++ ClausesAt.globals rest
  | .guarded _ g body rest => ExprAt.globals g ++ ExprAt.globals body ++ ClausesAt.globals rest
end

theorem ExprAt.globals_eq_collect {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : e.globals = e.collect globalsV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.globals = e.collect globalsV)
    (motive_2 := fun _ _ es => es.globals = es.collect globalsV)
    (motive_3 := fun _ _ es => es.globals = es.collect globalsV)
    (motive_4 := fun _ _ p => p.globals = p.collect globalsV)
    (motive_5 := fun _ _ _ _ _ cs => cs.globals = cs.collect globalsV)
  all_goals walk_eq ExprAt.globals ExprsAt.globals ItemsAt.globals PatchAt.globals ClausesAt.globals

end

theorem ExprsAt.globals_eq_collect {G Γ : List Ty} : {ts : List Ty} → (es : Exprs T G Γ ts) →
    es.globals = es.collect globalsV
  | _, .nil => rfl
  | _, .cons e es => by
    rw [ExprsAt.globals, ExprsAt.collect_cons, ExprAt.globals_eq_collect, ExprsAt.globals_eq_collect es]

abbrev Collect (T : TypeTable) (α : Type) := {G Γ : List Ty} → {t : Ty} → Defs T G → Expr T G Γ t → List α

def ExprAt.usesWith {α : Type} (f : Collect T α) {G Γ : List Ty} {t : Ty} (D : Defs T G) (tbl : GlobalTable (List α) G)
    (e : Expr T G Γ t) : List α :=
  f D e ++ e.globals.flatMap fun x => x.2.entry tbl

def Defs.uses {α : Type} (f : Collect T α) : {G : List Ty} → Defs T G → GlobalTable (List α) G
  | _, .nil => ()
  | _, .snoc defs _ body => (body.usesWith f defs (defs.uses f), defs.uses f)

def Defs.usesAt {α : Type} (f : Collect T α) {G : List Ty} {t : Ty} (D : Defs T G) (v : Var G t) : List α :=
  v.entry (D.uses f)

def ExprAt.uses {α : Type} (f : Collect T α) {G Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t) : List α :=
  e.usesWith f D (D.uses f)

def Defs.collect {α : Type} (f : Collect T α) : {G : List Ty} → Defs T G → List α
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.collect f ++ f defs body

theorem ExprAt.collect_map {G : List Ty} {α β : Type} {v : Visit T G α} {w : Visit T G β} (g : β → α)
    (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr T G Γ t), (w.own e).map g = v.own e)
    (hhead : ∀ {Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps), w.head f args = v.head f args)
    {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : (e.collect w).map g = e.collect v := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => (e.collect w).map g = e.collect v)
    (motive_2 := fun _ _ es => (es.collect w).map g = es.collect v)
    (motive_3 := fun _ _ es => (es.collect w).map g = es.collect v)
    (motive_4 := fun _ _ p => (p.collect w).map g = p.collect v)
    (motive_5 := fun _ _ _ _ _ cs => (cs.collect w).map g = cs.collect v)
  all_goals intros
  all_goals simp_all only [ExprAt.collect_int, ExprAt.collect_str, ExprAt.collect_bool, ExprAt.collect_var,
    ExprAt.collect_global, ExprAt.collect_prim, ExprAt.collect_ctor, ExprAt.collect_tuple, ExprAt.collect_field,
    ExprAt.collect_index, ExprAt.collect_not, ExprAt.collect_neg, ExprAt.collect_lam, ExprAt.collect_update,
    ExprAt.collect_call, ExprAt.collect_let, ExprAt.collect_bin, ExprAt.collect_case, ExprAt.collect_list,
    ExprAt.collect_close, ExprAt.collect_closeRequest, ExprsAt.collect_nil, ExprsAt.collect_cons, ItemsAt.collect_nil,
    ItemsAt.collect_cons, PatchAt.collect_nil, PatchAt.collect_keep, PatchAt.collect_set, ClausesAt.collect_nil,
    ClausesAt.collect_cons, ClausesAt.collect_guarded, List.map_append, List.map_nil]
  all_goals (try split) <;> simp_all

theorem Defs.collect_map {α β : Type} {f : Collect T α} {f' : Collect T β} (g : β → α)
    (h : ∀ {G Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t), (f' D e).map g = f D e) :
    {G : List Ty} → (D : Defs T G) → (D.collect f').map g = D.collect f
  | [], .nil => rfl
  | _ :: _, .snoc defs _ body => by simp [Defs.collect, Defs.collect_map g h defs, h]

def sitesC : Collect T (AnySite T) := fun D e => e.sites D

def handlesC : Collect T HandleSite := fun _ e => e.handles

abbrev Defs.sites {G : List Ty} (D : Defs T G) : List (AnySite T) := D.collect sitesC

abbrev Defs.handles {G : List Ty} (D : Defs T G) : List HandleSite := D.collect handlesC

def handlesAtC : Collect T (SpecPlace × HandleSite) := fun _ e => e.collect handlesAtV

theorem handlesAtV_own {G Γ : List Ty} {t : Ty} (e : Expr T G Γ t) :
    ((handlesAtV (G := G)).own e).map (·.2) = (handlesV (G := G)).own e := by
  cases e <;> try rfl
  case prim => simp [List.map_map, Function.comp_def]
  case call args f =>
    show ((handleAtPlaced f args).toList).map (·.2) = (handleAt f args).toList
    rw [← handleAtPlaced_snd]; cases handleAtPlaced f args <;> rfl

theorem Defs.handlesAt_snd {G : List Ty} (D : Defs T G) : (D.collect handlesAtC).map (·.2) = D.handles :=
  Defs.collect_map (f := handlesC) (f' := handlesAtC) (·.2)
    (fun _ e => (ExprAt.collect_map (v := handlesV) (w := handlesAtV) (·.2) handlesAtV_own (fun _ _ => rfl) e).trans
      (ExprAt.handles_eq_collect e).symm) D

structure SendSite where
  handles : Option (List HandleSite)
  site : Option SiteId

def ExprAt.globalCall? {G Γ : List Ty} {t : Ty} : Expr T G Γ t → Option (AnyVar G)
  | .call (.global v) .nil => some ⟨_, v⟩
  | _ => none

def ExprAt.closeSite? {G Γ : List Ty} {t : Ty} : Expr T G Γ t → Option SiteId
  | .close site .. => some site
  | _ => none

def ExprsAt.globalCallAt? {G Γ : List Ty} : {ts : List Ty} → Exprs T G Γ ts → Nat → Option (AnyVar G)
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.globalCall?
  | _, .cons _ es, k + 1 => es.globalCallAt? k

def ExprsAt.closeSiteAt? {G Γ : List Ty} : {ts : List Ty} → Exprs T G Γ ts → Nat → Option SiteId
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.closeSite?
  | _, .cons _ es, k + 1 => es.closeSiteAt? k

def Prim.sends : Prim → Bool
  | .requestCommand | .requestQuery => true
  | _ => false

def sendPrim {G Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ _ => p.sends
  | _ => false

def sendAt {G Γ ps : List Ty} {r : Ty} (D : Defs T G) (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps) :
    Option SendSite :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map fun x => D.usesAt handlesC x.2, args.closeSiteAt? 2⟩ else none

theorem sendPrim_of_sendAt {G Γ ps : List Ty} {r : Ty} {D : Defs T G} {f : Expr T G Γ (.fn ps r)} {args : Exprs T G Γ ps}
    (h : sendAt D f args = none) : sendPrim f = false := by
  unfold sendAt at h; split at h <;> simp_all

section
variable {G : List Ty}

abbrev sendsV (D : Defs T G) : Visit T G SendSite where
  own
    | .prim p _ _ _ => if p.sends then [⟨none, none⟩] else []
    | .call f args => (sendAt D f args).toList
    | _ => []
  head f _ := !sendPrim f

mutual
def ExprAt.sends {Γ : List Ty} {t : Ty} (D : Defs T G) : Expr T G Γ t → List SendSite
  | .int _ | .str _ | .var _ | .global _ | .bool _ => []
  | .prim p _ _ _ => if p.sends then [⟨none, none⟩] else []
  | .ctor _ es _ | .tuple es _ => ExprsAt.sends D es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.sends D e
  | .update _ e p _ => ExprAt.sends D e ++ PatchAt.sends D p
  | .call f args => match sendAt D f args with
    | some w => w :: ExprsAt.sends D args
    | none => ExprAt.sends D f ++ ExprsAt.sends D args
  | .let_ e body | .bin _ e body _ => ExprAt.sends D e ++ ExprAt.sends D body
  | .case e cs _ _ => ExprAt.sends D e ++ ClausesAt.sends D cs
  | .list items _ => ItemsAt.sends D items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.sends D env ++ ExprAt.sends D body
def ExprsAt.sends {Γ ts : List Ty} (D : Defs T G) : Exprs T G Γ ts → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sends D e ++ ExprsAt.sends D es
def ItemsAt.sends {Γ : List Ty} {t : Ty} (D : Defs T G) : Items T G Γ t → List SendSite
  | .nil => []
  | .cons e es => ExprAt.sends D e ++ ItemsAt.sends D es
def PatchAt.sends {Γ ts : List Ty} (D : Defs T G) : Patch T G Γ ts → List SendSite
  | .nil => []
  | .keep rest => PatchAt.sends D rest
  | .set e rest => ExprAt.sends D e ++ PatchAt.sends D rest
def ClausesAt.sends {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (D : Defs T G) :
    Clauses T G Γ t r sh ne → List SendSite
  | .nil => []
  | .cons _ body rest => ExprAt.sends D body ++ ClausesAt.sends D rest
  | .guarded _ g body rest => ExprAt.sends D g ++ ExprAt.sends D body ++ ClausesAt.sends D rest
end

theorem ExprAt.sends_eq_collect {Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t) :
    e.sends D = e.collect (sendsV D) := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sends D = e.collect (sendsV D))
    (motive_2 := fun _ _ es => es.sends D = es.collect (sendsV D))
    (motive_3 := fun _ _ es => es.sends D = es.collect (sendsV D))
    (motive_4 := fun _ _ p => p.sends D = p.collect (sendsV D))
    (motive_5 := fun _ _ _ _ _ cs => cs.sends D = cs.collect (sendsV D))
  all_goals walk_eq ExprAt.sends ExprsAt.sends ItemsAt.sends PatchAt.sends ClausesAt.sends sendAt

end

def sendsC : Collect T SendSite := fun D e => e.sends D

theorem Defs.uses_sub {α : Type} (f : Collect T α) : {G : List Ty} → (D : Defs T G) → {t : Ty} → (v : Var G t) →
    ∀ x ∈ D.usesAt f v, x ∈ D.collect f
  | _ :: _, .snoc defs _ body, _, .here, x, h => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at h
    simp only [Defs.collect, List.mem_append]
    rcases h with h | ⟨w, -, h⟩
    · exact .inr h
    · exact .inl (Defs.uses_sub f defs w.2 x h)
  | _ :: _, .snoc defs _ _, _, .there v, x, h => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at h
    simp only [Defs.collect, List.mem_append]
    exact .inl (Defs.uses_sub f defs v x h)

section
variable {G : List Ty}

theorem sites_of_handleAt {Γ ps : List Ty} {r : Ty} (D : Defs T G) {f : Expr T G Γ (.fn ps r)} {args : Exprs T G Γ ps}
    {h : HandleSite} (hh : handleAt f args = some h) : ExprAt.sites D f = [] := by
  unfold handleAt at hh
  split at hh
  · rfl
  · simp at hh

variable {α : Type} (V : Visit T G α) (D : Defs T G)

/-- `s` is a function written at `D`, and what `V` collects in its body is in `xs`. -/
def Inside (xs : List α) (s : AnySite T) : Prop :=
  ∃ (Γ' : List Ty) (t' : Ty) (site : SiteId) (hΓ : (Ty.tuple Γ').isStructureFree T = true) (hF : (Ty.tuple Γ').holdsFn T = false)
    (body : Expr T G Γ' t'), s = ⟨Γ', t', ⟨site, G, D, hΓ, hF, body⟩⟩ ∧ ∀ y ∈ body.collect V, y ∈ xs

theorem Inside.mono {V : Visit T G α} {D : Defs T G} {xs ys : List α} {s : AnySite T} (h : Inside V D xs s)
    (hs : ∀ y ∈ xs, y ∈ ys) : Inside V D ys s := by
  obtain ⟨_, _, _, _, _, _, rfl, h⟩ := h
  exact ⟨_, _, _, _, _, _, rfl, fun y hy => hs y (h y hy)⟩

def Visit.Deep : Prop :=
  ∀ {Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps),
    V.head f args = false → f.collect (sitesV D) = []

variable {V}

mutual
theorem ExprAt.inside (hV : Visit.Deep V D) : {Γ : List Ty} → {t : Ty} → (e : Expr T G Γ t) → ∀ s ∈ e.collect (sitesV D),
    Inside V D (e.collect V) s
  | _, _, .int _, _, h | _, _, .str _, _, h | _, _, .bool _, _, h | _, _, .var _, _, h | _, _, .global _, _, h
  | _, _, .prim .., _, h => by simp at h
  | _, _, .ctor _ es _, s, h | _, _, .tuple es _, s, h =>
    (ExprsAt.inside hV es s (by simpa using h)).mono fun y hy => by simp [hy]
  | _, _, .field _ _ _ x _, s, h | _, _, .index x _ _, s, h | _, _, .not x, s, h | _, _, .neg x, s, h
  | _, _, .lam x, s, h => (ExprAt.inside hV x s (by simpa using h)).mono fun y hy => by simp [hy]
  | _, _, .list items _, s, h => (ItemsAt.inside hV items s (by simpa using h)).mono fun y hy => by simp [hy]
  | _, _, .update _ x p _, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV x s h).mono fun y hy => by simp [hy]
    · exact (PatchAt.inside hV p s h).mono fun y hy => by simp [hy]
  | _, _, .let_ x body, s, h | _, _, .bin _ x body _, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV x s h).mono fun y hy => by simp [hy]
    · exact (ExprAt.inside hV body s h).mono fun y hy => by simp [hy]
  | _, _, .case x cs _ _, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV x s h).mono fun y hy => by simp [hy]
    · exact (ClausesAt.inside hV cs s h).mono fun y hy => by simp [hy]
  | _, _, .call f args, s, h => by
    simp at h
    rcases h with h | h
    · cases hh : V.head f args
      · rw [hV f args hh] at h; cases h
      · exact (ExprAt.inside hV f s h).mono fun y hy => by simp [hh, hy]
    · exact (ExprsAt.inside hV args s h).mono fun y hy => by simp [hy]
  | _, _, .close _ env _ _ _ body, s, h | _, _, .closeRequest _ env _ _ _ _ body, s, h => by
    simp only [ExprAt.collect_close, ExprAt.collect_closeRequest, sitesV, List.mem_append, List.mem_singleton] at h
    rcases h with (rfl | h) | h
    · exact ⟨_, _, _, _, _, _, rfl, fun y hy => by simp [hy]⟩
    · exact (ExprsAt.inside hV env s h).mono fun y hy => by simp [hy]
    · exact (ExprAt.inside hV body s h).mono fun y hy => by simp [hy]
theorem ExprsAt.inside (hV : Visit.Deep V D) : {Γ ts : List Ty} → (es : Exprs T G Γ ts) → ∀ s ∈ es.collect (sitesV D),
    Inside V D (es.collect V) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV e s h).mono fun y hy => by simp [hy]
    · exact (ExprsAt.inside hV es s h).mono fun y hy => by simp [hy]
theorem ItemsAt.inside (hV : Visit.Deep V D) : {Γ : List Ty} → {t : Ty} → (es : Items T G Γ t) → ∀ s ∈ es.collect (sitesV D),
    Inside V D (es.collect V) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .cons e es, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV e s h).mono fun y hy => by simp [hy]
    · exact (ItemsAt.inside hV es s h).mono fun y hy => by simp [hy]
theorem PatchAt.inside (hV : Visit.Deep V D) : {Γ ts : List Ty} → (p : Patch T G Γ ts) → ∀ s ∈ p.collect (sitesV D),
    Inside V D (p.collect V) s
  | _, _, .nil, _, h => nomatch h
  | _, _, .keep rest, s, h => (PatchAt.inside hV rest s (by simpa using h)).mono fun y hy => by simp [hy]
  | _, _, .set e rest, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV e s h).mono fun y hy => by simp [hy]
    · exact (PatchAt.inside hV rest s h).mono fun y hy => by simp [hy]
theorem ClausesAt.inside (hV : Visit.Deep V D) : {Γ : List Ty} → {t r : Ty} → {sh : List Shape} → {ne : Bool} → (cs : Clauses T G Γ t r sh ne) →
    ∀ s ∈ cs.collect (sitesV D), Inside V D (cs.collect V) s
  | _, _, _, _, _, .nil, _, h => nomatch h
  | _, _, _, _, _, .cons _ body rest, s, h => by
    simp at h
    rcases h with h | h
    · exact (ExprAt.inside hV body s h).mono fun y hy => by simp [hy]
    · exact (ClausesAt.inside hV rest s h).mono fun y hy => by simp [hy]
  | _, _, _, _, _, .guarded _ g body rest, s, h => by
    simp at h
    rcases h with h | h | h
    · exact (ExprAt.inside hV g s h).mono fun y hy => by simp [hy]
    · exact (ExprAt.inside hV body s h).mono fun y hy => by simp [hy]
    · exact (ClausesAt.inside hV rest s h).mono fun y hy => by simp [hy]
end
end

theorem Visit.deep_of_head {G : List Ty} {α : Type} {V : Visit T G α} {D : Defs T G}
    (h : ∀ {Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (args : Exprs T G Γ ps), V.head f args = true) :
    Visit.Deep V D :=
  fun f args hf => by rw [h f args] at hf; cases hf

def Nested {α : Type} (f : Collect T α) : Prop :=
  ∀ {G Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t), ∀ s ∈ ExprAt.sites D e, ∀ y ∈ f s.source.defs s.source.body,
    y ∈ f D e

theorem nested_sites : Nested (T := T) sitesC := fun D e s hs y hy => by
  rw [ExprAt.sites_eq_collect] at hs
  obtain ⟨_, _, _, _, _, _, rfl, h⟩ := ExprAt.inside D (Visit.deep_of_head (V := sitesV D) fun _ _ => rfl) e s hs
  simp only [sitesC, ExprAt.sites_eq_collect] at hy ⊢
  exact h y hy

theorem nested_handles : Nested (T := T) handlesC := fun D e s hs y hy => by
  rw [ExprAt.sites_eq_collect] at hs
  obtain ⟨_, _, _, _, _, _, rfl, h⟩ := ExprAt.inside (V := handlesV) D (fun f args hh => by
    cases hha : handleAt f args with
    | none => simp [hha] at hh
    | some _ => rw [← ExprAt.sites_eq_collect]; exact sites_of_handleAt D hha) e s hs
  simp only [handlesC, ExprAt.handles_eq_collect] at hy ⊢
  exact h y hy

theorem inside_globals {G Γ : List Ty} {t : Ty} {D : Defs T G} {e : Expr T G Γ t} {s : AnySite T} (hs : s ∈ ExprAt.sites D e) :
    Inside globalsV D e.globals s := by
  rw [ExprAt.sites_eq_collect] at hs
  rw [ExprAt.globals_eq_collect]
  exact ExprAt.inside D (Visit.deep_of_head fun _ _ => rfl) e s hs

theorem inside_defs {G Γ : List Ty} {t : Ty} {D : Defs T G} {e : Expr T G Γ t} {s : AnySite T} (hs : s ∈ ExprAt.sites D e) :
    s.source.G = G ∧ HEq s.source.defs D := by
  obtain ⟨_, _, _, _, _, _, rfl, _⟩ := inside_globals hs
  exact ⟨rfl, HEq.rfl⟩

theorem Defs.usesAt_closed {α : Type} {f : Collect T α} (hf : Nested f) : {G : List Ty} → (D : Defs T G) → {t : Ty} →
    (v : Var G t) → ∀ s ∈ D.usesAt sitesC v, ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ D.usesAt f v
  | _ :: _, .snoc defs _ body, _, .here, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, sitesC, List.mem_append,
      List.mem_flatMap] at hs ⊢
    rcases hs with hs | ⟨w, hw, hs⟩
    · have hn := hf defs body _ hs
      obtain ⟨_, _, _, _, _, b, rfl, hk⟩ := inside_globals hs
      simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
      rcases hy with hy | ⟨k, hk', hy⟩
      · exact .inl (hn y hy)
      · exact .inr ⟨k, hk k (ExprAt.globals_eq_collect b ▸ hk'), hy⟩
    · exact .inr ⟨w, hw, Defs.usesAt_closed hf defs w.2 s hs y hy⟩
  | _ :: _, .snoc defs _ _, _, .there v, s, hs, y, hy => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at hs ⊢
    exact Defs.usesAt_closed hf defs v s hs y hy

theorem ExprAt.uses_closed {α : Type} {f : Collect T α} (hf : Nested f) {G Γ : List Ty} {t : Ty} {D : Defs T G}
    {e : Expr T G Γ t} {s : AnySite T} (hs : s ∈ e.uses sitesC D) : ∀ y ∈ s.source.body.uses f s.source.defs, y ∈ e.uses f D := by
  intro y hy
  simp only [ExprAt.uses, ExprAt.usesWith, sitesC, List.mem_append, List.mem_flatMap] at hs ⊢
  rcases hs with hs | ⟨w, hw, hs⟩
  · have hn := hf D e _ hs
    obtain ⟨_, _, _, _, _, b, rfl, hk⟩ := inside_globals hs
    simp only [ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hy
    rcases hy with hy | ⟨k, hk', hy⟩
    · exact .inl (hn y hy)
    · exact .inr ⟨k, hk k (ExprAt.globals_eq_collect b ▸ hk'), hy⟩
  · exact .inr ⟨w, hw, Defs.usesAt_closed hf D w.2 s hs y hy⟩

abbrev AnyClosure (T : TypeTable) := (t : Ty) × Closure T t

abbrev Closure.any {t : Ty} (f : Closure T t) : AnyClosure T := ⟨t, f⟩

def Closure.uses {α : Type} (c : Collect T α) {t : Ty} (f : Closure T t) : List α := f.source.body.uses c f.source.defs

def RuleV.anys {t : Ty} (rs : List (RuleV T t)) : List (AnyClosure T) := rs.map (·.holds.any)

def rootFuns {O N : Type} (v : ServiceIn T O N) : List (AnyClosure T) :=
  [v.apply.any] ++ RuleV.anys v.invariants ++
    v.commands.flatMap (fun x => RuleV.anys x.validates ++ [x.decide.any] ++ RuleV.anys x.ensures) ++
    v.queries.flatMap (fun q => RuleV.anys q.validates ++ [q.resolve.any]) ++
    v.ownCommands.flatMap (fun x => RuleV.anys x.validates ++ [x.decide.any] ++ RuleV.anys x.ensures) ++
    v.ownQueries.flatMap (fun q => RuleV.anys q.validates ++ [q.resolve.any]) ++
    v.machines.flatMap (fun m =>
      [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++ RuleV.anys m.invariants ++ [m.entry.any]) ++
    v.reactions.map (·.react.any) ++ v.subscriptions.map (·.wrap.any) ++
    v.deadlines.flatMap (fun r => [r.after.any, r.then_.any, r.at_.any])

def keptFuns {O N : Type} : ServiceIn T O N → List (AnyClosure T)
  | ⟨⟨_name, _data, _event, _caller, _initial, apply, declarations, subscriptions, machines, reactions, invariants, deadlines,
      _cascadeLimit, _place⟩, _declared⟩ =>
    [apply.any] ++ RuleV.anys invariants ++
      (declarations.filterMap DeclaredV.command?).flatMap (fun (⟨_name, _payload, _rejection, _callers, validates, decide, ensures, _place⟩ : CommandV T _data _event _caller) =>
        RuleV.anys validates ++ [decide.any] ++ RuleV.anys ensures) ++
      (declarations.filterMap DeclaredV.query?).flatMap (fun (⟨_name, _payload, _result, _callers, validates, resolve, _place⟩ : QueryV T _data _caller) =>
        RuleV.anys validates ++ [resolve.any]) ++
      (declarations.filterMap DeclaredV.ownCommand?).flatMap (fun (⟨_name, _payload, _rejection, _callers, validates, decide, ensures, _place⟩ : OwnCommandV T _data _event) =>
        RuleV.anys validates ++ [decide.any] ++ RuleV.anys ensures) ++
      (declarations.filterMap DeclaredV.ownQuery?).flatMap (fun (⟨_name, _payload, _result, _callers, validates, resolve, _place⟩ : OwnQueryV T _data) =>
        RuleV.anys validates ++ [resolve.any]) ++
      machines.flatMap (fun (⟨_name, _key, _state, instances, _initial, on, timer, entry, invariants, _place⟩ :
          MachineV T _data _event) =>
        [instances.any, on.any] ++ timer.toList.map (fun (⟨due, _lateness⟩ : TimersV T _ _ _) => due.any) ++
          RuleV.anys invariants ++ [entry.any]) ++
      reactions.map (fun (⟨_name, react, _place⟩ : ReactionV T _data _event) => react.any) ++
      subscriptions.map (fun (⟨⟨_name, _topicEvent, wrap, _place⟩, _declaredBy⟩ : SubscriptionV T _ _event) => wrap.any) ++
      deadlines.flatMap (fun (⟨_name, after, then_, _within, at_, _place⟩ : DeadlineV T _ _data _event) =>
        [after.any, then_.any, at_.any])

theorem rootFuns_eq {O N : Type} (v : ServiceIn T O N) : rootFuns v = keptFuns v := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  rfl

def SendSite.handlesIn (w : SendSite) (H : List HandleSite) : List HandleSite :=
  match w.handles with
  | some hs => hs
  | none => H

def rootSends (r : AnyClosure T) : List SendSite :=
  r.2.uses sendsC ++ (structureFreeSites (r.2.uses sitesC)).flatMap fun s => s.2.2.body.uses sendsC s.2.2.defs

def ServiceIn.sentHandles {O N : Type} (v : ServiceIn T O N) : List HandleSite :=
  (rootFuns v).flatMap fun r =>
    let hs := r.2.uses handlesC
    (rootSends r).flatMap (·.handlesIn hs)

section
variable {G : List Ty}

abbrev tysV : Visit T G Ty where
  own {_ t} e := t :: match e with
    | @ExprAt.case _ _ _ _ u _ _ _ _ _ _ => [u]
    | _ => []

mutual
def ExprAt.tys {Γ : List Ty} {t : Ty} : Expr T G Γ t → List Ty
  | .ctor _ es _ => t :: ExprsAt.tys es
  | .field _ _ _ e _ => t :: ExprAt.tys e
  | .index e _ _ => t :: ExprAt.tys e
  | .update _ e p _ => t :: ExprAt.tys e ++ PatchAt.tys p
  | .call f args => t :: ExprAt.tys f ++ ExprsAt.tys args
  | .lam body => t :: ExprAt.tys body
  | .let_ e body => t :: ExprAt.tys e ++ ExprAt.tys body
  | @ExprAt.case _ _ _ _ u _ _ e cs _ _ => t :: u :: ExprAt.tys e ++ ClausesAt.tys cs
  | .list items _ => t :: ItemsAt.tys items
  | .tuple es _ => t :: ExprsAt.tys es
  | .bin _ l r _ => t :: ExprAt.tys l ++ ExprAt.tys r
  | .not e | .neg e => t :: ExprAt.tys e
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => t :: ExprsAt.tys env ++ ExprAt.tys body
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => [t]
def ExprsAt.tys {Γ ts : List Ty} : Exprs T G Γ ts → List Ty
  | .nil => []
  | .cons e es => ExprAt.tys e ++ ExprsAt.tys es
def ItemsAt.tys {Γ : List Ty} {t : Ty} : Items T G Γ t → List Ty
  | .nil => []
  | .cons e es => ExprAt.tys e ++ ItemsAt.tys es
def PatchAt.tys {Γ ts : List Ty} : Patch T G Γ ts → List Ty
  | .nil => []
  | .keep rest => PatchAt.tys rest
  | .set e rest => ExprAt.tys e ++ PatchAt.tys rest
def ClausesAt.tys {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → List Ty
  | .nil => []
  | .cons _ body rest => ExprAt.tys body ++ ClausesAt.tys rest
  | .guarded _ g body rest => ExprAt.tys g ++ ExprAt.tys body ++ ClausesAt.tys rest
end

theorem ExprAt.tys_eq_collect {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : e.tys = e.collect tysV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.tys = e.collect tysV)
    (motive_2 := fun _ _ es => es.tys = es.collect tysV) (motive_3 := fun _ _ es => es.tys = es.collect tysV)
    (motive_4 := fun _ _ p => p.tys = p.collect tysV) (motive_5 := fun _ _ _ _ _ cs => cs.tys = cs.collect tysV)
  all_goals walk_eq ExprAt.tys ExprsAt.tys ItemsAt.tys PatchAt.tys ClausesAt.tys

end

theorem ExprsAt.tys_eq_collect {G Γ : List Ty} : {ts : List Ty} → (es : Exprs T G Γ ts) → es.tys = es.collect tysV
  | _, .nil => rfl
  | _, .cons e es => by rw [ExprsAt.tys, ExprsAt.collect_cons, ExprAt.tys_eq_collect, ExprsAt.tys_eq_collect es]

def tysC : Collect T Ty := fun _ e => ExprAt.tys e

end Tazuna.Ir
