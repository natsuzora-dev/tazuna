import Tazuna.Semantics.Step

namespace Tazuna.Ir

variable {T : Signatures}

structure Visit (T : Signatures) (k : Nat) (α : Type) where
  own : {Γ : List Ty} → {t : Ty} → Expr T k Γ t → List α
  head : {Γ ps : List Ty} → {r : Ty} → Expr T k Γ (.fn ps r) → Exprs T k Γ ps → Bool := fun _ _ => true

section
variable {k : Nat} {α : Type} (v : Visit T k α)

mutual
def ExprAt.parts {Γ : List Ty} {t : Ty} : Expr T k Γ t → List α
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => []
  | .ctor _ es _ | .tuple es _ => ExprsAt.collect es
  | .field _ _ _ x _ | .index x _ _ | .not x | .neg x | .lam x => v.own x ++ ExprAt.parts x
  | .update _ x p _ => v.own x ++ ExprAt.parts x ++ PatchAt.collect p
  | .call f args => (if v.head f args then v.own f ++ ExprAt.parts f else []) ++ ExprsAt.collect args
  | .let_ x body | .bin _ x body _ => v.own x ++ ExprAt.parts x ++ (v.own body ++ ExprAt.parts body)
  | .case x cs _ _ => v.own x ++ ExprAt.parts x ++ ClausesAt.collect cs
  | .list items _ => ItemsAt.collect items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.collect env
def ExprsAt.collect {Γ ts : List Ty} : Exprs T k Γ ts → List α
  | .nil => []
  | .cons e es => v.own e ++ ExprAt.parts e ++ ExprsAt.collect es
def ItemsAt.collect {Γ : List Ty} {t : Ty} : Items T k Γ t → List α
  | .nil => []
  | .cons e es => v.own e ++ ExprAt.parts e ++ ItemsAt.collect es
def PatchAt.collect {Γ ts : List Ty} : Patch T k Γ ts → List α
  | .nil => []
  | .keep rest => PatchAt.collect rest
  | .set e rest => v.own e ++ ExprAt.parts e ++ PatchAt.collect rest
def ClausesAt.collect {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ t r sh ne → List α
  | .nil => []
  | .cons _ body rest => v.own body ++ ExprAt.parts body ++ ClausesAt.collect rest
  | .guarded _ g body rest => v.own g ++ ExprAt.parts g ++ (v.own body ++ ExprAt.parts body) ++ ClausesAt.collect rest
end

def ExprAt.collect {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : List α := v.own e ++ e.parts v

section
variable {Γ ts : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool}

macro "collect_eq" : tactic => `(tactic| simp only [ExprAt.collect, ExprAt.parts, ExprsAt.collect, ItemsAt.collect,
  PatchAt.collect, ClausesAt.collect, List.append_assoc, List.append_nil])

@[simp] theorem ExprAt.collect_int (n : Int) : (ExprAt.int (Gl := T.GlobalBelow k) (S := T.SiteBelow k)
    (Γ := Γ) n).collect v = v.own (ExprAt.int (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) n) := by collect_eq
@[simp] theorem ExprAt.collect_str (x : Str) : (ExprAt.str (Gl := T.GlobalBelow k) (S := T.SiteBelow k)
    (Γ := Γ) x).collect v = v.own (ExprAt.str (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) x) := by collect_eq
@[simp] theorem ExprAt.collect_bool (b : Bool) : (ExprAt.bool (Gl := T.GlobalBelow k) (S := T.SiteBelow k)
    (Γ := Γ) b).collect v = v.own (ExprAt.bool (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) b) := by collect_eq
@[simp] theorem ExprAt.collect_var (x : Var Γ t) : (ExprAt.var (Gl := T.GlobalBelow k)
    (S := T.SiteBelow k) x).collect v = v.own (ExprAt.var (Gl := T.GlobalBelow k) (S := T.SiteBelow k) x) :=
    by collect_eq
@[simp] theorem ExprAt.collect_global (x : T.GlobalBelow k t) : (ExprAt.global (Γ := Γ) x).collect v = v.own
    (ExprAt.global (Γ := Γ) x) := by collect_eq
@[simp] theorem ExprAt.collect_prim (p : Prim) (ts : List Ty) (h : p.ok T ts = true) (pl : PrimAt p) :
    (ExprAt.prim (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) p ts h pl).collect v = v.own
        (ExprAt.prim (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) p ts h pl) := by collect_eq
@[simp] theorem ExprAt.collect_ctor {i args} (j : Fin (TypeDecl.altsAt T i args).length)
    (es : Exprs T k Γ ((TypeDecl.altsAt T i args).get j).tys) (pl : NodeRef) :
    (ExprAt.ctor (i := i) (args := args) j es pl).collect v = v.own (ExprAt.ctor (i := i) (args := args) j es pl) ++ es.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_tuple (es : Exprs T k Γ ts) (pl : NodeRef) : (ExprAt.tuple es pl).collect v = v.own
    (ExprAt.tuple es pl) ++ es.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_field {i args ft} (l : String) (j : Nat) (hj : ∀ a ∈ TypeDecl.altsAt T i args, a.tys[j]? = some ft)
    (x : Expr T k Γ (.adt i args)) (pl : NodeRef) : (ExprAt.field l j hj x pl).collect v = v.own
        (ExprAt.field l j hj x pl) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_index (x : Expr T k Γ (.tuple ts)) (j : Fin ts.length) (pl : NodeRef) :
    (ExprAt.index x j pl).collect v = v.own (ExprAt.index x j pl) ++ x.collect v := by collect_eq
@[simp] theorem ExprAt.collect_not (x : Expr T k Γ .bool) : (ExprAt.not x).collect v = v.own (ExprAt.not x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_neg (x : Expr T k Γ .int) : (ExprAt.neg x).collect v = v.own (ExprAt.neg x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_lam {ps} (x : Expr T k (ps ++ Γ) r) : (ExprAt.lam x).collect v = v.own (ExprAt.lam x) ++ x.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_update {i args fs} (hfs : TypeDecl.altsAt T i args = [fs]) (x : Expr T k Γ (.adt i args))
    (p : Patch T k Γ fs.tys) (pl : NodeRef) :
    (ExprAt.update hfs x p pl).collect v = v.own (ExprAt.update hfs x p pl) ++ x.collect v ++ p.collect v := by collect_eq
@[simp] theorem ExprAt.collect_call {ps} (f : Expr T k Γ (.fn ps r)) (args : Exprs T k Γ ps) :
    (ExprAt.call f args).collect v =
      v.own (ExprAt.call f args) ++ (if v.head f args then f.collect v else []) ++ args.collect v := by
  collect_eq
@[simp] theorem ExprAt.collect_let (x : Expr T k Γ t) (body : Expr T k (t :: Γ) r) :
    (ExprAt.let_ x body).collect v = v.own (ExprAt.let_ x body) ++ x.collect v ++ body.collect v := by collect_eq
@[simp] theorem ExprAt.collect_bin {a b c} (op : BinOp T a b c) (l : Expr T k Γ a) (r : Expr T k Γ b) (pl : NodeRef) :
    (ExprAt.bin op l r pl).collect v = v.own (ExprAt.bin op l r pl) ++ l.collect v ++ r.collect v := by collect_eq
@[simp] theorem ExprAt.collect_case {sh} (x : Expr T k Γ t) (cs : Clauses T k Γ t r sh true) (hc : Exhaustive T t sh) (pl : NodeRef) :
    (ExprAt.case x cs hc pl).collect v = v.own (ExprAt.case x cs hc pl) ++ x.collect v ++ cs.collect v := by collect_eq
@[simp] theorem ExprAt.collect_list (items : Items T k Γ t) (pl : NodeRef) :
    (ExprAt.list items pl).collect v = v.own (ExprAt.list items pl) ++ items.collect v := by collect_eq
@[simp] theorem ExprAt.collect_close {Γ'} (s : T.SiteBelow k Γ' t) (env : Exprs T k Γ Γ') (ht : t.isStructureFree T = true) :
    (ExprAt.close s env ht).collect v = v.own (ExprAt.close s env ht) ++ env.collect v := by collect_eq
@[simp] theorem ExprAt.collect_closeRequest {Γ' ps} (s : T.SiteBelow k Γ' (.fn ps r)) (env : Exprs T k Γ Γ')
    (hps : (Ty.tuple ps).isStructureFree T = true) (hr : r.isStructureFree T = false) :
    (ExprAt.closeRequest s env hps hr).collect v = v.own (ExprAt.closeRequest s env hps hr) ++ env.collect v := by collect_eq
@[simp] theorem ExprsAt.collect_nil : (ExprsAt.nil (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ)).collect v = [] := rfl
@[simp] theorem ExprsAt.collect_cons (e : Expr T k Γ t) (es : Exprs T k Γ ts) :
    (ExprsAt.cons e es).collect v = e.collect v ++ es.collect v := rfl
@[simp] theorem ItemsAt.collect_nil : (ItemsAt.nil (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) (t := t)).collect v = [] := rfl
@[simp] theorem ItemsAt.collect_cons (e : Expr T k Γ t) (es : Items T k Γ t) :
    (ItemsAt.cons e es).collect v = e.collect v ++ es.collect v := rfl
@[simp] theorem PatchAt.collect_nil : (PatchAt.nil (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ)).collect v = [] := rfl
@[simp] theorem PatchAt.collect_keep {u} (rest : Patch T k Γ ts) : (PatchAt.keep (t := u) rest).collect v = rest.collect v := rfl
@[simp] theorem PatchAt.collect_set (e : Expr T k Γ t) (rest : Patch T k Γ ts) :
    (PatchAt.set e rest).collect v = e.collect v ++ rest.collect v := rfl
@[simp] theorem ClausesAt.collect_nil : (ClausesAt.nil (Gl := T.GlobalBelow k) (S := T.SiteBelow k) (Γ := Γ) (t := t)
    (r := r)).collect v = [] := rfl
@[simp] theorem ClausesAt.collect_cons {Δ} (p : Pat T t Δ) (body : Expr T k (Δ ++ Γ) r) (rest : Clauses T k Γ t r sh ne) :
    (ClausesAt.cons p body rest).collect v = body.collect v ++ rest.collect v := rfl
@[simp] theorem ClausesAt.collect_guarded {Δ} (p : Pat T t Δ) (g : Expr T k (Δ ++ Γ) .bool) (body : Expr T k (Δ ++ Γ) r)
    (rest : Clauses T k Γ t r sh ne) : (ClausesAt.guarded p g body rest).collect v = g.collect v ++ body.collect v ++ rest.collect v := by
  collect_eq
end

end

section
variable {k : Nat}

abbrev handlesV : Visit T k HandleSite where
  own
    | .prim p ts _ pl => (handleOf p ts pl.lit).toList
    | .call f args => (handleAt f args).toList
    | _ => []
  head f args := (handleAt f args).isNone

/-- `handlesV`, each handle with the built-in that makes it. -/
abbrev handlesAtV : Visit T k (NodeRef × HandleSite) where
  own
    | .prim p ts _ pl => (handleOf p ts pl.lit).toList.map (pl.ref, ·)
    | .call f args => (handleAtPlaced f args).toList
    | _ => []
  head f args := (handleAt f args).isNone

end

macro "walk_eq " fs:ident* : tactic =>
  `(tactic| (intros <;> simp_all [$[$fs:ident],*]) <;> first | done | (split <;> split <;> simp_all))

section
variable {k : Nat}

mutual
def ExprAt.handles {Γ : List Ty} {t : Ty} : Expr T k Γ t → List HandleSite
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
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.handles env
def ExprsAt.handles {Γ ts : List Ty} : Exprs T k Γ ts → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handles e ++ ExprsAt.handles es
def ItemsAt.handles {Γ : List Ty} {t : Ty} : Items T k Γ t → List HandleSite
  | .nil => []
  | .cons e es => ExprAt.handles e ++ ItemsAt.handles es
def PatchAt.handles {Γ ts : List Ty} : Patch T k Γ ts → List HandleSite
  | .nil => []
  | .keep rest => PatchAt.handles rest
  | .set e rest => ExprAt.handles e ++ PatchAt.handles rest
def ClausesAt.handles {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    Clauses T k Γ t r sh ne → List HandleSite
  | .nil => []
  | .cons _ body rest => ExprAt.handles body ++ ClausesAt.handles rest
  | .guarded _ g body rest => ExprAt.handles g ++ ExprAt.handles body ++ ClausesAt.handles rest
end

theorem ExprAt.handles_eq_collect {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : e.handles = e.collect handlesV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.handles = e.collect handlesV)
    (motive_2 := fun _ _ es => es.handles = es.collect handlesV)
    (motive_3 := fun _ _ es => es.handles = es.collect handlesV)
    (motive_4 := fun _ _ p => p.handles = p.collect handlesV)
    (motive_5 := fun _ _ _ _ _ cs => cs.handles = cs.collect handlesV)
  all_goals walk_eq ExprAt.handles ExprsAt.handles ItemsAt.handles PatchAt.handles ClausesAt.handles

end

/-- What a walk collects of one expression. -/
abbrev Collect (T : Signatures) (α : Type) := {k : Nat} → {Γ : List Ty} → {t : Ty} → Expr T k Γ t → List α

/-- What `f` collects of an expression and of every definition it reaches, each definition's own from `tbl`. -/
def ExprAt.usesWith {α : Type} (f : Collect T α) {k : Nat} (tbl : {s : Signature} → T.At k s → List α) {Γ : List Ty} {t : Ty}
    (e : Expr T k Γ t) : List α :=
  f e ++ e.globals.flatMap (fun g => tbl g.2.2) ++ e.sites.flatMap fun s => tbl s.2.2.2

/-- What `f` collects of each definition and of every one it reaches. -/
def Code.uses {α : Type} (D : Code T) (f : Collect T α) : Vector (List α) T.size :=
  D.table fun e tbl => e.usesWith f fun h => tbl ⟨h.place, h.place_lt⟩

theorem Code.uses_entry {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) :
    h.entry (D.uses f) = (D.define h.place s h.getElem?_place).body.usesWith f (·.entry (D.uses f)) :=
  D.entry_table _ h

/-- What `f` collects of every definition. -/
def Code.collect {α : Type} (D : Code T) (f : Collect T α) : List α :=
  (List.finRange T.size).flatMap fun (k : Fin T.size) => f (D.body k k.2)

theorem ExprAt.collect_map {k : Nat} {α β : Type} {v : Visit T k α} {w : Visit T k β} (g : β → α)
    (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr T k Γ t), (w.own e).map g = v.own e)
    (hhead : ∀ {Γ ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) (args : Exprs T k Γ ps), w.head f args = v.head f args)
    {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : (e.collect w).map g = e.collect v := by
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

theorem Code.collect_map {α β : Type} {f : Collect T α} {f' : Collect T β} (g : β → α)
    (h : ∀ {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t), (f' e).map g = f e) (D : Code T) :
    (D.collect f').map g = D.collect f := by
  simp [Code.collect, List.map_flatMap, h]

def sitesC : Collect T (AnySite T) := fun e => e.sites.map fun s => ⟨s.1, s.2.1, s.2.2.any⟩

def handlesC : Collect T HandleSite := fun e => e.handles

def handlesAtC : Collect T (NodeRef × HandleSite) := fun e => e.collect handlesAtV

theorem handlesAtV_own {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) :
    ((handlesAtV (k := k)).own e).map (·.2) = (handlesV (k := k)).own e := by
  cases e <;> try rfl
  case prim => simp [List.map_map, Function.comp_def]
  case call args f =>
    show ((handleAtPlaced f args).toList).map (·.2) = (handleAt f args).toList
    rw [← handleAtPlaced_snd]; cases handleAtPlaced f args <;> rfl

theorem Code.handlesAt_snd (D : Code T) : (D.collect handlesAtC).map (·.2) = D.collect handlesC :=
  Code.collect_map (f := handlesC) (f' := handlesAtC) (·.2) (fun e =>
      (ExprAt.collect_map (v := handlesV) (w := handlesAtV) (·.2) handlesAtV_own (fun _ _ => rfl) e).trans
    (ExprAt.handles_eq_collect e).symm) D

structure SendSite (T : Signatures) where
  handles : Option (List HandleSite)
  site : Option (AnySite T)

def ExprAt.globalCall? {k : Nat} {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option ((t : Ty) × T.GlobalBelow k t)
  | .call (.global v) .nil => some ⟨_, v⟩
  | _ => none

def ExprAt.closeSite? {k : Nat} {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option (AnySite T)
  | .close s .. => some ⟨_, _, s.any⟩
  | _ => none

def ExprsAt.globalCallAt? {k : Nat} {Γ : List Ty} : {ts : List Ty} → Exprs T k Γ ts → Nat → Option ((t : Ty) × T.GlobalBelow k t)
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.globalCall?
  | _, .cons _ es, j + 1 => es.globalCallAt? j

def ExprsAt.closeSiteAt? {k : Nat} {Γ : List Ty} : {ts : List Ty} → Exprs T k Γ ts → Nat → Option (AnySite T)
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.closeSite?
  | _, .cons _ es, j + 1 => es.closeSiteAt? j

def Prim.sends : Prim → Bool
  | .requestCommand | .requestQuery => true
  | _ => false

def sendPrim {k : Nat} {Γ ps : List Ty} {r : Ty} (f : Expr T k Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ _ => p.sends
  | _ => false

def sendAt {k : Nat} {Γ ps : List Ty} {r : Ty} (H : Vector (List HandleSite) T.size) (f : Expr T k Γ (.fn ps r)) (args : Exprs T k Γ ps) :
    Option (SendSite T) :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map fun x => x.2.2.entry H, args.closeSiteAt? 2⟩ else none

theorem sendPrim_of_sendAt {k : Nat} {Γ ps : List Ty} {r : Ty} {H : Vector (List HandleSite) T.size}
    {f : Expr T k Γ (.fn ps r)} {args : Exprs T k Γ ps}
    (h : sendAt H f args = none) : sendPrim f = false := by
  unfold sendAt at h; split at h <;> simp_all

section
variable {k : Nat}

abbrev sendsV (H : Vector (List HandleSite) T.size) : Visit T k (SendSite T) where
  own
    | .prim p _ _ _ => if p.sends then [⟨none, none⟩] else []
    | .call f args => (sendAt H f args).toList
    | _ => []
  head f _ := !sendPrim f

mutual
def ExprAt.sends {Γ : List Ty} {t : Ty} (H : Vector (List HandleSite) T.size) : Expr T k Γ t → List (SendSite T)
  | .int _ | .str _ | .var _ | .global _ | .bool _ => []
  | .prim p _ _ _ => if p.sends then [⟨none, none⟩] else []
  | .ctor _ es _ | .tuple es _ => ExprsAt.sends H es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.sends H e
  | .update _ e p _ => ExprAt.sends H e ++ PatchAt.sends H p
  | .call f args => match sendAt H f args with
    | some w => w :: ExprsAt.sends H args
    | none => ExprAt.sends H f ++ ExprsAt.sends H args
  | .let_ e body | .bin _ e body _ => ExprAt.sends H e ++ ExprAt.sends H body
  | .case e cs _ _ => ExprAt.sends H e ++ ClausesAt.sends H cs
  | .list items _ => ItemsAt.sends H items
  | .close _ env _ | .closeRequest _ env _ _ => ExprsAt.sends H env
def ExprsAt.sends {Γ ts : List Ty} (H : Vector (List HandleSite) T.size) : Exprs T k Γ ts → List (SendSite T)
  | .nil => []
  | .cons e es => ExprAt.sends H e ++ ExprsAt.sends H es
def ItemsAt.sends {Γ : List Ty} {t : Ty} (H : Vector (List HandleSite) T.size) : Items T k Γ t → List (SendSite T)
  | .nil => []
  | .cons e es => ExprAt.sends H e ++ ItemsAt.sends H es
def PatchAt.sends {Γ ts : List Ty} (H : Vector (List HandleSite) T.size) : Patch T k Γ ts → List (SendSite T)
  | .nil => []
  | .keep rest => PatchAt.sends H rest
  | .set e rest => ExprAt.sends H e ++ PatchAt.sends H rest
def ClausesAt.sends {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (H : Vector (List HandleSite) T.size) :
    Clauses T k Γ t r sh ne → List (SendSite T)
  | .nil => []
  | .cons _ body rest => ExprAt.sends H body ++ ClausesAt.sends H rest
  | .guarded _ g body rest => ExprAt.sends H g ++ ExprAt.sends H body ++ ClausesAt.sends H rest
end

theorem ExprAt.sends_eq_collect {Γ : List Ty} {t : Ty} (H : Vector (List HandleSite) T.size) (e : Expr T k Γ t) :
    e.sends H = e.collect (sendsV H) := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.sends H = e.collect (sendsV H))
    (motive_2 := fun _ _ es => es.sends H = es.collect (sendsV H))
    (motive_3 := fun _ _ es => es.sends H = es.collect (sendsV H))
    (motive_4 := fun _ _ p => p.sends H = p.collect (sendsV H))
    (motive_5 := fun _ _ _ _ _ cs => cs.sends H = cs.collect (sendsV H))
  all_goals walk_eq ExprAt.sends ExprsAt.sends ItemsAt.sends PatchAt.sends ClausesAt.sends sendAt

end

/-- The sends of an expression, the handles of each read from the table `H` of every definition's (`Code.uses`). -/
def sendsC (H : Vector (List HandleSite) T.size) : Collect T (SendSite T) := fun e => e.sends H

theorem Code.mem_collect {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) {x : α}
    (hx : x ∈ f (D.define h.place s h.getElem?_place).body) : x ∈ D.collect f := by
  refine List.mem_flatMap.2 ⟨⟨h.place, h.lt_size.place_lt⟩, List.mem_finRange _, ?_⟩
  have : ∀ (s' : Signature) (e : T.signatures[h.place]? = some s'), x ∈ f (D.define h.place s' e).body →
      x ∈ f (D.body h.place h.lt_size.place_lt) := by
    intro s' e
    obtain ⟨-, rfl⟩ := Array.getElem?_eq_some_iff.1 e
    exact id
  exact this s h.getElem?_place hx

theorem Code.uses_sub {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) :
    ∀ x ∈ h.entry (D.uses f), x ∈ D.collect f := by
  intro x hx
  rw [D.uses_entry] at hx
  simp only [ExprAt.usesWith, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨g, -, hx⟩) | ⟨r, -, hx⟩
  · exact D.mem_collect f h hx
  · have := g.2.2.place_lt; exact D.uses_sub f g.2.2 x hx
  · have := r.2.2.2.place_lt; exact D.uses_sub f r.2.2.2 x hx
termination_by h.place

/-- What a definition reaches holds what each site it reaches does. -/
theorem Code.uses_closed {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) :
    ∀ r ∈ h.entry (D.uses sitesC), ∀ x ∈ r.source.2.entry (D.uses f), x ∈ h.entry (D.uses f) := by
  intro r hr x hx
  rw [D.uses_entry] at hr ⊢
  simp only [ExprAt.usesWith, sitesC, List.mem_append, List.mem_flatMap, List.mem_map] at hr ⊢
  rcases hr with (⟨q, hq, rfl⟩ | ⟨g, hg, hr⟩) | ⟨q, hq, hr⟩
  · exact .inr ⟨q, hq, hx⟩
  · have := g.2.2.place_lt; exact .inl (.inr ⟨g, hg, D.uses_closed f g.2.2 r hr x hx⟩)
  · have := q.2.2.2.place_lt; exact .inr ⟨q, hq, D.uses_closed f q.2.2.2 r hr x hx⟩
termination_by h.place

abbrev AnyClosure (T : Signatures) := (t : Ty) × Closure T t

abbrev Closure.any {t : Ty} (f : Closure T t) : AnyClosure T := ⟨t, f⟩

/-- A kept function's entry in a table of the program (`Code.uses`). -/
abbrev Closure.entry {α : Type} {t : Ty} (f : Closure T t) (tbl : Vector α T.size) : α := f.source.2.entry tbl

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

def SendSite.handlesIn (w : SendSite T) (H : List HandleSite) : List HandleSite :=
  match w.handles with
  | some hs => hs
  | none => H

/-- The handles, sites and sends of each definition and of every one it reaches. -/
structure ProgramUses (T : Program) where
  handles : Vector (List HandleSite) T.size
  handles_eq : handles = T.code.uses handlesC
  sites : Vector (List (AnySite T)) T.size
  sites_eq : sites = T.code.uses sitesC
  sends : Vector (List (SendSite T)) T.size
  sends_eq : sends = T.code.uses (sendsC (T.code.uses handlesC))

def Program.uses (T : Program) : ProgramUses T :=
  let H := T.code.uses handlesC
  ⟨H, rfl, T.code.uses sitesC, rfl, T.code.uses (sendsC H), rfl⟩

theorem ProgramUses.eq {T : Program} (U : ProgramUses T) : U = T.uses := by
  obtain ⟨_, rfl, _, rfl, _, rfl⟩ := U; rfl

/-- The handles the functions a service keeps send to. -/
def ServiceIn.sentHandles {T : Program} (U : ProgramUses T) {O N : Type} (v : ServiceIn T O N) : List HandleSite :=
  (rootFuns v).flatMap fun r => (r.2.entry U.sends).flatMap (·.handlesIn (r.2.entry U.handles))

section
variable {k : Nat}

abbrev tysV : Visit T k Ty where
  own {_ t} e := t :: match e with
    | @ExprAt.case _ _ _ _ _ u _ _ _ _ _ _ => [u]
    | _ => []

mutual
def ExprAt.tys {Γ : List Ty} {t : Ty} : Expr T k Γ t → List Ty
  | .ctor _ es _ => t :: ExprsAt.tys es
  | .field _ _ _ e _ => t :: ExprAt.tys e
  | .index e _ _ => t :: ExprAt.tys e
  | .update _ e p _ => t :: ExprAt.tys e ++ PatchAt.tys p
  | .call f args => t :: ExprAt.tys f ++ ExprsAt.tys args
  | .lam body => t :: ExprAt.tys body
  | .let_ e body => t :: ExprAt.tys e ++ ExprAt.tys body
  | @ExprAt.case _ _ _ _ _ u _ _ e cs _ _ => t :: u :: ExprAt.tys e ++ ClausesAt.tys cs
  | .list items _ => t :: ItemsAt.tys items
  | .tuple es _ => t :: ExprsAt.tys es
  | .bin _ l r _ => t :: ExprAt.tys l ++ ExprAt.tys r
  | .not e | .neg e => t :: ExprAt.tys e
  | .close _ env _ | .closeRequest _ env _ _ => t :: ExprsAt.tys env
  | .int _ | .str _ | .bool _ | .var _ | .global _ | .prim .. => [t]
def ExprsAt.tys {Γ ts : List Ty} : Exprs T k Γ ts → List Ty
  | .nil => []
  | .cons e es => ExprAt.tys e ++ ExprsAt.tys es
def ItemsAt.tys {Γ : List Ty} {t : Ty} : Items T k Γ t → List Ty
  | .nil => []
  | .cons e es => ExprAt.tys e ++ ItemsAt.tys es
def PatchAt.tys {Γ ts : List Ty} : Patch T k Γ ts → List Ty
  | .nil => []
  | .keep rest => PatchAt.tys rest
  | .set e rest => ExprAt.tys e ++ PatchAt.tys rest
def ClausesAt.tys {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T k Γ t r sh ne → List Ty
  | .nil => []
  | .cons _ body rest => ExprAt.tys body ++ ClausesAt.tys rest
  | .guarded _ g body rest => ExprAt.tys g ++ ExprAt.tys body ++ ClausesAt.tys rest
end

theorem ExprAt.tys_eq_collect {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : e.tys = e.collect tysV := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.tys = e.collect tysV)
    (motive_2 := fun _ _ es => es.tys = es.collect tysV) (motive_3 := fun _ _ es => es.tys = es.collect tysV)
    (motive_4 := fun _ _ p => p.tys = p.collect tysV) (motive_5 := fun _ _ _ _ _ cs => cs.tys = cs.collect tysV)
  all_goals walk_eq ExprAt.tys ExprsAt.tys ItemsAt.tys PatchAt.tys ClausesAt.tys

end

theorem ExprsAt.tys_eq_collect {k : Nat} {Γ : List Ty} : {ts : List Ty} → (es : Exprs T k Γ ts) → es.tys = es.collect tysV
  | _, .nil => rfl
  | _, .cons e es => by rw [ExprsAt.tys, ExprsAt.collect_cons, ExprAt.tys_eq_collect, ExprsAt.tys_eq_collect es]

def tysC : Collect T Ty := fun e => ExprAt.tys e

end Tazuna.Ir
