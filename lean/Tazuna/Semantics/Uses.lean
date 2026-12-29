import Tazuna.Semantics.Step

/-! A `Visit` (`…V`) names what one expression uses, and a `Collect` (`…C`) gathers it over a body. -/

namespace Tazuna.Ir

variable {T : Signatures}

/-- `head` is whether to enter the function a call names: a built-in called is collected with its arguments, at the
call. -/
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
    | .call f _ => (handleAt f).toList
    | _ => []
  head f _ := (handleAt f).isNone

abbrev handlesAtV : Visit T k (NodeRef × HandleSite) where
  own
    | .prim p ts _ pl => (handleOf p ts pl.lit).toList.map (pl.ref, ·)
    | .call f _ => (handleAtPlaced f).toList
    | _ => []
  head f _ := (handleAt f).isNone

end

macro "walk_eq " fs:ident* : tactic =>
  `(tactic| (intros <;> simp_all [$[$fs:ident],*]) <;> first | done | (split <;> split <;> simp_all))

abbrev Collect (T : Signatures) (α : Type) := {k : Nat} → {Γ : List Ty} → {t : Ty} → Expr T k Γ t → List α

def ExprAt.reachedWith {α : Type} (f : Collect T α) {k : Nat} (tbl : {s : Signature} → T.At k s → List α) {Γ : List Ty} {t : Ty}
    (e : Expr T k Γ t) : List α :=
  f e ++ e.globals.flatMap (fun g => tbl g.2.found) ++ e.sites.flatMap fun s => tbl s.site.found

def Code.reached {α : Type} (D : Code T) (f : Collect T α) : Vector (List α) T.size :=
  D.table fun e tbl => e.reachedWith f fun h => tbl ⟨h.place, h.place_lt⟩

/-- A table of another question or of other code has another type. -/
abbrev Code.ReachedOf {α : Type} (D : Code T) (f : Collect T α) : Type := {tbl : Vector (List α) T.size // tbl = D.reached f}

abbrev Code.reachedOf {α : Type} (D : Code T) (f : Collect T α) : D.ReachedOf f := ⟨D.reached f, rfl⟩

theorem Code.reached_row {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) :
    h.row (D.reached f) = (D.definition h.place s h.getElem?_place).body.reachedWith f (·.row (D.reached f)) :=
  D.row_table _ h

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

def sitesC : Collect T (AnySite T) := fun e => e.sites.map fun s => ⟨s.Γ, s.t, s.site.any⟩

def handlesC : Collect T HandleSite := fun e => e.collect handlesV

def handlesAtC : Collect T (NodeRef × HandleSite) := fun e => e.collect handlesAtV

theorem handlesAtV_own {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) :
    ((handlesAtV (k := k)).own e).map (·.2) = (handlesV (k := k)).own e := by
  cases e <;> try rfl
  case prim => simp [List.map_map, Function.comp_def]
  case call args f =>
    show ((handleAtPlaced f).toList).map (·.2) = (handleAt f).toList
    rw [← handleAtPlaced_snd]; cases handleAtPlaced f <;> rfl

theorem Code.handlesAt_snd (D : Code T) : (D.collect handlesAtC).map (·.2) = D.collect handlesC :=
  Code.collect_map (f := handlesC) (f' := handlesAtC) (·.2)
    (ExprAt.collect_map (v := handlesV) (w := handlesAtV) (·.2) handlesAtV_own fun _ _ => rfl) D

/-- A request built for the service itself: the handles it can name and the site of its `on_response`, each none where the
expression does not write it, and then any the definition reaches. -/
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

def sendAt {D : Code T} {k : Nat} {Γ ps : List Ty} {r : Ty} (H : D.ReachedOf handlesC) (f : Expr T k Γ (.fn ps r)) (args : Exprs T k Γ ps) :
    Option (SendSite T) :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map fun x => x.2.found.row H.1, args.closeSiteAt? 2⟩ else none

theorem sendPrim_of_sendAt {D : Code T} {k : Nat} {Γ ps : List Ty} {r : Ty} {H : D.ReachedOf handlesC}
    {f : Expr T k Γ (.fn ps r)} {args : Exprs T k Γ ps}
    (h : sendAt H f args = none) : sendPrim f = false := by
  unfold sendAt at h; split at h <;> simp_all

section
variable {k : Nat}

abbrev sendsV {D : Code T} (H : D.ReachedOf handlesC) : Visit T k (SendSite T) where
  own
    | .prim p _ _ _ => if p.sends then [⟨none, none⟩] else []
    | .call f args => (sendAt H f args).toList
    | _ => []
  head f _ := !sendPrim f

end

def sendsC {D : Code T} (H : D.ReachedOf handlesC) : Collect T (SendSite T) := fun e => e.collect (sendsV H)

theorem Code.mem_collect {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) {x : α}
    (hx : x ∈ f (D.definition h.place s h.getElem?_place).body) : x ∈ D.collect f := by
  refine List.mem_flatMap.2 ⟨⟨h.place, h.lt_size.place_lt⟩, List.mem_finRange _, ?_⟩
  have : ∀ (s' : Signature) (e : T.signatures[h.place]? = some s'), x ∈ f (D.definition h.place s' e).body →
      x ∈ f (D.body h.place h.lt_size.place_lt) := by
    intro s' e
    obtain ⟨-, rfl⟩ := Array.getElem?_eq_some_iff.1 e
    exact id
  exact this s h.getElem?_place hx

theorem Code.reached_sub {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) :
    ∀ x ∈ h.row (D.reached f), x ∈ D.collect f := by
  intro x hx
  rw [D.reached_row] at hx
  simp only [ExprAt.reachedWith, List.mem_append, List.mem_flatMap] at hx
  rcases hx with (hx | ⟨g, -, hx⟩) | ⟨r, -, hx⟩
  · exact D.mem_collect f h hx
  · have := g.2.found.place_lt; exact D.reached_sub f g.2.found x hx
  · have := r.site.found.place_lt; exact D.reached_sub f r.site.found x hx
termination_by h.place

theorem Code.reached_closed {α : Type} (D : Code T) (f : Collect T α) {n : Nat} {s : Signature} (h : T.At n s) :
    ∀ r ∈ h.row (D.reached sitesC), ∀ x ∈ r.site.found.row (D.reached f), x ∈ h.row (D.reached f) := by
  intro r hr x hx
  rw [D.reached_row] at hr ⊢
  simp only [ExprAt.reachedWith, sitesC, List.mem_append, List.mem_flatMap, List.mem_map] at hr ⊢
  rcases hr with (⟨q, hq, rfl⟩ | ⟨g, hg, hr⟩) | ⟨q, hq, hr⟩
  · exact .inr ⟨q, hq, hx⟩
  · have := g.2.found.place_lt; exact .inl (.inr ⟨g, hg, D.reached_closed f g.2.found r hr x hx⟩)
  · have := q.site.found.place_lt; exact .inr ⟨q, hq, D.reached_closed f q.site.found r hr x hx⟩
termination_by h.place

abbrev AnyClosure (T : Signatures) := (t : Ty) × Closure T t

abbrev Closure.any {t : Ty} (f : Closure T t) : AnyClosure T := ⟨t, f⟩

abbrev Closure.row {α : Type} {t : Ty} (f : Closure T t) (tbl : Vector α T.size) : α := f.site.found.row tbl

def RuleV.anys {t : Ty} (rs : List (RuleV T t)) : List (AnyClosure T) := rs.map (·.holds.any)

/-- The functions a step prove asks about can run: every function of the service but those of the queries called from
outside. -/
def askedFuns {O N : Type} (v : ServiceIn T O N) : List (AnyClosure T) :=
  [v.apply.any] ++ RuleV.anys v.invariants ++
    v.commands.flatMap (fun x => RuleV.anys x.validates ++ [x.decide.any] ++ RuleV.anys x.ensures) ++
    v.ownCommands.flatMap (fun x => RuleV.anys x.validates ++ [x.decide.any] ++ RuleV.anys x.ensures) ++
    v.ownQueries.flatMap (fun q => RuleV.anys q.validates ++ [q.resolve.any]) ++
    v.machines.flatMap (fun m =>
      [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++ RuleV.anys m.invariants ++ [m.entry.any]) ++
    v.reactions.map (·.react.any) ++ v.subscriptions.map (·.wrap.any) ++
    v.deadlines.flatMap (fun r => [r.after.any, r.then_.any, r.at_.any])

/-- Every function of the service. -/
def rootFuns {O N : Type} (v : ServiceIn T O N) : List (AnyClosure T) :=
  askedFuns v ++ v.queries.flatMap (fun q => RuleV.anys q.validates ++ [q.resolve.any])

theorem askedFuns_sub {O N : Type} {v : ServiceIn T O N} : ∀ r ∈ askedFuns v, r ∈ rootFuns v :=
  fun _ => List.mem_append_left _

/-- Every field of every declaration is named, so one more field a declaration can keep a function in does not compile
here (`rootFuns_eq`). -/
def keptFuns {O N : Type} : ServiceIn T O N → List (AnyClosure T)
  | ⟨⟨⟨_data, _event, _caller⟩, _name, _initial, apply, declarations, subscriptions, machines, reactions, invariants, deadlines,
      _cascadeLimit, _place⟩, _declared⟩ =>
    [apply.any] ++ RuleV.anys invariants ++
      (declarations.filterMap DeclaredV.command?).flatMap (fun (⟨_name, _payload, _rejection, _callers, validates, decide, ensures, _place⟩ : CommandV T _data _event _caller) =>
        RuleV.anys validates ++ [decide.any] ++ RuleV.anys ensures) ++
      (declarations.filterMap DeclaredV.ownCommand?).flatMap (fun (⟨_name, _payload, _rejection, _callers, validates, decide, ensures, _place⟩ : OwnCommandV T _data _event) =>
        RuleV.anys validates ++ [decide.any] ++ RuleV.anys ensures) ++
      (declarations.filterMap DeclaredV.ownQuery?).flatMap (fun (⟨_name, _payload, _result, _callers, validates, resolve, _place⟩ : OwnQueryV T _data) =>
        RuleV.anys validates ++ [resolve.any]) ++
      machines.flatMap (fun (⟨⟨_key, _state⟩, _name, instances, _initial, on, timer, entry, invariants, _place⟩ :
          MachineV T _data _event) =>
        [instances.any, on.any] ++ timer.toList.map (fun (⟨due, _lateness⟩ : TimersV T _ _ _) => due.any) ++
          RuleV.anys invariants ++ [entry.any]) ++
      reactions.map (fun (⟨_name, react, _place⟩ : ReactionV T _data _event) => react.any) ++
      subscriptions.map (fun (⟨⟨_name, _topicEvent, wrap, _place⟩, _declaredBy⟩ : SubscriptionV T _ _event) => wrap.any) ++
      deadlines.flatMap (fun (⟨_name, after, then_, _within, at_, _place⟩ : DeadlineV T _ _data _event) =>
        [after.any, then_.any, at_.any]) ++
      (declarations.filterMap DeclaredV.query?).flatMap (fun (⟨_name, _payload, _result, _callers, validates, resolve, _place⟩ : QueryV T _data _caller) =>
        RuleV.anys validates ++ [resolve.any])

theorem rootFuns_eq {O N : Type} (v : ServiceIn T O N) : rootFuns v = keptFuns v := by
  obtain ⟨⟨⟨_, _, _⟩, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  rfl

section
variable {v : ServiceV T}

theorem asked_apply : v.apply.any ∈ askedFuns v := by simp [askedFuns]

theorem asked_invariants : ∀ r ∈ v.invariants, r.holds.any ∈ askedFuns v := fun r hr => by
  simp only [askedFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact .inr (.inl ⟨r, hr, rfl⟩)

theorem asked_command {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) :
    (∀ r ∈ x.validates, r.holds.any ∈ askedFuns v) ∧ x.decide.any ∈ askedFuns v ∧ (∀ r ∈ x.ensures, r.holds.any ∈ askedFuns v) := by
  simp only [askedFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inl ⟨x, hx, .inl ⟨r, hr, rfl⟩⟩)), .inr (.inr (.inl ⟨x, hx, .inr (.inl rfl)⟩)),
    fun r hr => .inr (.inr (.inl ⟨x, hx, .inr (.inr ⟨r, hr, rfl⟩)⟩))⟩

theorem asked_ownCommand {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) :
    (∀ r ∈ x.validates, r.holds.any ∈ askedFuns v) ∧ x.decide.any ∈ askedFuns v ∧ (∀ r ∈ x.ensures, r.holds.any ∈ askedFuns v) := by
  simp only [askedFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inr (.inl ⟨x, hx, .inl ⟨r, hr, rfl⟩⟩))),
    .inr (.inr (.inr (.inl ⟨x, hx, .inr (.inl rfl)⟩))),
    fun r hr => .inr (.inr (.inr (.inl ⟨x, hx, .inr (.inr ⟨r, hr, rfl⟩)⟩)))⟩

theorem asked_ownQuery {q : OwnQueryV T v.data} (hq : q ∈ v.ownQueries) :
    (∀ r ∈ q.validates, r.holds.any ∈ askedFuns v) ∧ q.resolve.any ∈ askedFuns v := by
  simp only [askedFuns, RuleV.anys, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil,
    or_false, or_assoc]
  exact ⟨fun r hr => .inr (.inr (.inr (.inr (.inl ⟨q, hq, .inl ⟨r, hr, rfl⟩⟩)))),
    .inr (.inr (.inr (.inr (.inl ⟨q, hq, .inr rfl⟩))))⟩

theorem asked_machine {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    m.instances.any ∈ askedFuns v ∧ m.on.any ∈ askedFuns v ∧ (∀ t ∈ m.timers, t.due.any ∈ askedFuns v) ∧
      (∀ r ∈ m.invariants, r.holds.any ∈ askedFuns v) ∧ m.entry.any ∈ askedFuns v := by
  have hin : ∀ u ∈ [m.instances.any, m.on.any] ++ m.timers.toList.map (·.due.any) ++
      RuleV.anys m.invariants ++ [m.entry.any], u ∈ askedFuns v := fun u hu => by
    unfold askedFuns
    exact List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2
      (.inr (List.mem_flatMap.2 ⟨m, hm, hu⟩))))))))
  exact ⟨hin _ (by simp), hin _ (by simp),
    fun t ht => hin _ (List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2
      ⟨t, by rw [Option.mem_def] at ht; simp [ht], rfl⟩))))))),
    fun r hr => hin _ (List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2 ⟨r, hr, rfl⟩))))),
    hin _ (by simp)⟩

theorem asked_reaction {x : ReactionV T v.data v.event} (hx : x ∈ v.reactions) : x.react.any ∈ askedFuns v := by
  simp only [askedFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩))))))

theorem asked_subscribe {x : SubscriptionV T String v.event} (hx : x ∈ v.subscriptions) : x.wrap.any ∈ askedFuns v := by
  simp only [askedFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, hx, rfl⟩)))))))

theorem asked_deadline {r : DeadlineV T Nat v.data v.event} (hr : r ∈ v.deadlines) :
    r.after.any ∈ askedFuns v ∧ r.then_.any ∈ askedFuns v ∧ r.at_.any ∈ askedFuns v := by
  simp only [askedFuns, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map, List.not_mem_nil, or_false,
    or_assoc]
  exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inl rfl⟩))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inl rfl)⟩))))))),
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inr rfl)⟩)))))))⟩

end

def SendSite.handlesIn (w : SendSite T) (H : List HandleSite) : List HandleSite :=
  match w.handles with
  | some hs => hs
  | none => H

abbrev tysV {k : Nat} : Visit T k Ty where
  own {_ t} e := t :: match e with
    | @ExprAt.case _ _ _ _ _ u _ _ _ _ _ _ => [u]
    | _ => []

def tysC : Collect T Ty := fun e => e.collect tysV

def ItemsAt.len {k : Nat} {Γ : List Ty} {t : Ty} : Items T k Γ t → Nat
  | .nil => 0
  | .cons _ es => ItemsAt.len es + 1

abbrev litsV {k : Nat} : Visit T k (Ty × Nat) where
  own {_ t} e := match e with
    | .list items _ => [(t, items.len)]
    | _ => []

def litsC : Collect T (Ty × Nat) := fun e => e.collect litsV

structure ProgramUses (T : Program) where
  handles : T.code.ReachedOf handlesC
  sites : T.code.ReachedOf sitesC
  sends : T.code.ReachedOf (sendsC handles)
  tys : T.code.ReachedOf tysC
  lits : T.code.ReachedOf litsC

def Program.uses (T : Program) : ProgramUses T :=
  let H := T.code.reachedOf handlesC
  ⟨H, T.code.reachedOf sitesC, T.code.reachedOf (sendsC H), T.code.reachedOf tysC, T.code.reachedOf litsC⟩

theorem ProgramUses.eq {T : Program} (U : ProgramUses T) : U = T.uses := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := U; rfl

def ServiceIn.sentHandles {T : Program} (U : ProgramUses T) {O N : Type} (v : ServiceIn T O N) : List HandleSite :=
  (rootFuns v).flatMap fun r => (r.2.row U.sends.1).flatMap (·.handlesIn (r.2.row U.handles.1))

/-- The text the expression writes: a literal, or a constant or a function without parameters that writes one. -/
def ExprAt.text? {k : Nat} (look : {t : Ty} → T.GlobalBelow k t → Option Str) {Γ : List Ty} {t : Ty} : Expr T k Γ t → Option Str
  | .str s => some s
  | .global (t := .str) g => look g
  | .call (.global g) .nil => look g
  | .lam body => body.text? look
  | _ => none

def ExprsAt.texts {k : Nat} (look : {t : Ty} → T.GlobalBelow k t → Option Str) {Γ ts : List Ty} : Exprs T k Γ ts → List (Option Str)
  | .nil => []
  | .cons e es => e.text? look :: es.texts look

def Code.texts (D : Code T) : Vector (Option Str) T.size := D.table fun e tbl => e.text? (·.row tbl)

/-- A place that names a built-in: a call, with the text each argument writes, or the built-in as a value, with none. -/
structure PrimUse where
  texts : List (Option Str)
  ref : NodeRef

/-- The name that `outside_id` and `fresh` take, both as their last argument. -/
def PrimUse.name? (u : PrimUse) : Option Str := u.texts.getLast?.join

abbrev primUsesV {k : Nat} (texts : Vector (Option Str) T.size) (want : Prim → Bool) : Visit T k PrimUse where
  own
    | .prim p _ _ pl => if want p then [⟨[], pl.ref⟩] else []
    | .call (.prim p _ _ pl) args => if want p then [⟨args.texts (·.2.row texts), pl.ref⟩] else []
    | _ => []
  head
    | .prim .., _ => false
    | _, _ => true

def Program.primUses (T : Program) (want : Prim → Bool) (among : Fin T.size → Bool) : List PrimUse :=
  let texts := T.code.texts
  (List.finRange T.size).flatMap fun (k : Fin T.size) =>
    if among k then (T.code.body k k.2).collect (primUsesV texts want) else []

def unnamedRules (call : NamedBy) (us : List PrimUse) : List Finding :=
  us.filterMap fun u => if u.name?.isSome then none else some ⟨u.ref, .nameNotLiteral call⟩

/-- The built-ins only a model function reaches are not the spec's. -/
def Program.outsideNameRules (T : Program) (spec : T.Global (.fn [] Ty.spec)) : List Finding :=
  let reached := T.reachedFrom [⟨spec.2.place, spec.2.place_lt⟩]
  unnamedRules .outsideId (T.primUses (· == .outsideId) (reached[·]))

def Program.freshUses (T : Program) : List PrimUse := T.primUses (· == .fresh) fun _ => true

def Program.freshNameRules (T : Program) : List Finding := unnamedRules .fresh T.freshUses

def PrimUse.label? (u : PrimUse) : Option (String × NodeRef) := u.name?.map (·.1, u.ref)

def Program.freshLabels (T : Program) : List (String × NodeRef) := T.freshUses.filterMap (·.label?)

def Program.reachedLabels (T : Program) : Vector (List (String × NodeRef)) T.size :=
  let texts := T.code.texts
  T.code.reached fun e => (e.collect (primUsesV texts (· == .fresh))).filterMap (·.label?)

/-- A label is one id of the command's run, so one call writes it. Two commands may each write the label. -/
def freshLabelRules {T : Program} (s : UnresolvedSpec T) : List Finding :=
  let labels := T.reachedLabels
  let dups {side : Side} {d e : Ty} (x : CommandEntry T d e side) : List Finding :=
    let reached := ((x.decide.any :: RuleV.anys x.ensures).flatMap (·.2.row labels)).eraseDups
    (laterDups (·.1) reached).map fun (n, pl) => ⟨pl, .duplicateName .command n⟩
  s.services.flatMap fun v => v.commands.flatMap dups ++ v.ownCommands.flatMap dups

end Tazuna.Ir
