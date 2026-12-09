import Tazuna.Ir.Table
import Tazuna.Ir.ExprWithin
import Tazuna.Ir.Typed

/-! Elaboration of an inferred body into typed terms. Inference (`Infer`) settled every type and Gleam's surface forms,
so each node here elaborates from its parts:

- `let p = e` followed by the rest of the block matches `e` against `p`, which must match every value. A block that ends
  with `let p = e` has the value of `e`.
- `case a, b { p, q | r, s -> .. }` matches the tuple `#(a, b)`; each alternative is its own clause.
- An argument whose parameter is a kept function (`Closure`, `EffectClosure`) becomes a closure over the data it
  captures. -/

namespace Tazuna.Ir.Elab

open Surface (SurfaceTy At)

abbrev Scope := List (String × Ty)

section
variable {T : List TypeDecl} {g : Bool}

theorem _root_.Tazuna.Ir.Ty.ok_tuple {ts : List Ty} : Ty.Ok T g (.tuple ts) ↔ ∀ u ∈ ts, Ty.Ok T g u := by
  simp only [Ty.Ok, Ty.within_tuple, Ty.effectsOk, Ty.effectsOks_iff, Ty.adtsOk, Ty.adtsOks_iff, Ty.paramsBelow,
    Ty.paramsBelows_iff]
  exact ⟨fun h u hu => ⟨h.1 u hu, h.2.1 u hu, h.2.2.1 u hu, fun hg => h.2.2.2 hg u hu⟩,
    fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2.1, fun u hu => (h u hu).2.2.1,
      fun hg u hu => (h u hu).2.2.2 hg⟩⟩

theorem _root_.Tazuna.Ir.Ty.ok_fn {ps : List Ty} {r : Ty} :
    Ty.Ok T g (.fn ps r) ↔ (∀ u ∈ ps, Ty.Ok T g u) ∧ Ty.Ok T g r := by
  simp only [Ty.Ok, Ty.within_fn, Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff, Ty.adtsOk, Ty.adtsOks_iff,
    Ty.paramsBelow, Ty.paramsBelows_iff]
  exact ⟨fun h => ⟨fun u hu => ⟨h.1.1 u hu, h.2.1.1 u hu, h.2.2.1.1 u hu, fun hg => (h.2.2.2 hg).1 u hu⟩,
      h.1.2, h.2.1.2, h.2.2.1.2, fun hg => (h.2.2.2 hg).2⟩,
    fun h => ⟨⟨fun u hu => (h.1 u hu).1, h.2.1⟩, ⟨fun u hu => (h.1 u hu).2.1, h.2.2.1⟩,
      ⟨fun u hu => (h.1 u hu).2.2.1, h.2.2.2.1⟩, fun hg => ⟨fun u hu => (h.1 u hu).2.2.2 hg, h.2.2.2.2 hg⟩⟩⟩

theorem _root_.Tazuna.Ir.Ty.ok_list {t : Ty} : Ty.Ok T g (.list t) ↔ Ty.Ok T g t := by
  simp [Ty.Ok, Ty.effectsOk, Ty.adtsOk, Ty.paramsBelow]

theorem _root_.Tazuna.Ir.Ty.ok_adt {i : Nat} {ts : List Ty} {vs : List (Alt Ty)} (h : Ty.Ok T g (.adt i ts vs)) :
    i < T.length ∧ (∀ u ∈ ts, Ty.Ok T g u) ∧ ∀ a ∈ vs, ∀ u ∈ a.tys, Ty.Ok T g u := by
  have hw := Ty.within_adt.1 h.1
  have he := h.2.1
  have ha := Ty.adtsOk_adt.1 h.2.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff, Ty.effectsOkss_iff] at he
  have hp : g = true → (∀ u ∈ ts, u.paramsBelow 0 = true) ∧ ∀ a ∈ vs, ∀ u ∈ a.tys, u.paramsBelow 0 = true := fun hg => by
    have := h.2.2.2 hg
    simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff, Ty.paramsBelowss_iff] at this
    exact this
  exact ⟨hw.1, fun u hu => ⟨hw.2.1 u hu, he.1 u hu, ha.2.1 u hu, fun hg => (hp hg).1 u hu⟩,
    fun a ha' u hu => ⟨hw.2.2 a ha' u hu, he.2 a ha' u hu, ha.2.2 a ha' u hu, fun hg => (hp hg).2 a ha' u hu⟩⟩

theorem _root_.Tazuna.Ir.Ty.ok_get {vs : List (Alt Ty)} (h : ∀ a ∈ vs, ∀ u ∈ a.tys, Ty.Ok T g u) (v : Fin vs.length) :
    ∀ u ∈ (vs.get v).tys, Ty.Ok T g u :=
  h _ (List.get_mem _ _)

theorem _root_.Tazuna.Ir.Ty.ok_dsl {k : Dsl} {ts : List Ty} (h : Ty.Ok T g (.dsl k ts)) : ∀ u ∈ ts, Ty.Ok T g u := by
  have hw := Ty.within_dsl.1 h.1
  have he := h.2.1
  have ha := h.2.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff] at he
  simp only [Ty.adtsOk, Ty.adtsOks_iff] at ha
  exact fun u hu => ⟨hw u hu, he.2 u hu, ha u hu, fun hg => by
    have := h.2.2.2 hg
    simp only [Ty.paramsBelow, Ty.paramsBelows_iff] at this
    exact this u hu⟩

theorem _root_.Tazuna.Ir.Ty.effect_result {ps : List Ty} {r : Ty} (h : Ty.Ok T g (.dsl .effectClosure [.fn ps r])) :
    r.isData = false := by
  have he := h.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Bool.or_eq_true] at he
  exact Ty.isData_of_neverData (by simpa [Ty.effectArgs] using he.1)

end

/-- The text of a type the elaborator builds. -/
abbrev showOk (T : List TypeDecl) {g : Bool} (t : Ty) (h : Ty.Ok T g t) : String := showTy T t h.1

def ctx (sc : Scope) : List Ty := sc.map Prod.snd

/-- The first binding whose type holds a function, in a scope that holds one. -/
def firstHoldingFn : (sc : Scope) → Ty.holdsFns (ctx sc) = true → String
  | (n, t) :: sc, h => if ht : t.holdsFn then n else firstHoldingFn sc (by simpa [ctx, Ty.holdsFns, ht] using h)
  | [], h => absurd h (by simp [ctx, Ty.holdsFns])

/-- The first binding whose type is no data, with that type, in a scope that is no data. -/
def firstNonData : (sc : Scope) → Ty.isDatas (ctx sc) = false → {b : String × Ty // b.2 ∈ ctx sc}
  | (n, t) :: sc, h =>
    if ht : t.isData then
      let ⟨b, hb⟩ := firstNonData sc (by simpa [ctx, Ty.isDatas, ht] using h)
      ⟨b, by simp only [ctx, List.map_cons, List.mem_cons] at hb ⊢; exact Or.inr hb⟩
    else ⟨(n, t), by simp [ctx]⟩
  | [], h => absurd h (by simp [ctx, Ty.isDatas])

def lookupVar : (sc : Scope) → String → Option ((t : Ty) × Var (ctx sc) t)
  | [], _ => none
  | (n, t) :: sc, x =>
    if n == x then some ⟨t, .here⟩ else (lookupVar sc x).map fun ⟨u, v⟩ => ⟨u, .there v⟩

theorem ctx_append (a b : Scope) : ctx (a ++ b) = ctx a ++ ctx b := by simp [ctx]

/-- `f` on each of `xs`, which gives as many results. -/
def mapMLen {α β : Type} (f : α → E β) : (xs : List α) → E {ys : List β // ys.length = xs.length}
  | [] => pure ⟨[], rfl⟩
  | x :: xs => do
    let y ← f x
    let ⟨ys, h⟩ ← mapMLen f xs
    pure ⟨y :: ys, by simp [h]⟩

/-- Every type a scope binds is within the type table. -/
abbrev ScopeWithin (T : List TypeDecl) (g : Bool) (sc : Scope) : Prop := ∀ u ∈ ctx sc, Ty.Ok T g u

theorem ScopeWithin.append {T : List TypeDecl} {g : Bool} {a b : Scope} (ha : ScopeWithin T g a) (hb : ScopeWithin T g b) :
    ScopeWithin T g (a ++ b) := fun u hu => by
  rw [ctx_append] at hu
  rcases List.mem_append.1 hu with hu | hu
  · exact ha u hu
  · exact hb u hu

theorem ScopeWithin.cons {T : List TypeDecl} {g : Bool} {x : String} {t : Ty} {sc : Scope} (ht : Ty.Ok T g t)
    (hsc : ScopeWithin T g sc) : ScopeWithin T g ((x, t) :: sc) := fun u hu => by
  simp only [ctx, List.map_cons, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact ht
  · exact hsc u hu

theorem ctx_zip {ns : List String} {tys : List Ty} (h : tys.length = ns.length) : ctx (ns.zip tys) = tys := by
  simp only [ctx]
  exact List.map_snd_zip (by omega)

section Patterns
variable (T : List TypeDecl) {g : Bool}

def lookupDecl (pos : At) (name : String) : E ((i : Nat) × (d : TypeDecl) × PLift (T[i]? = some d)) := do
  let some i := typeIndex T name | fail pos s!"unknown type {name}"
  match h : T[i]? with
  | some d => pure ⟨i, d, ⟨h⟩⟩
  | none => fail pos s!"unknown type {name}"

/-- The variant named `name` among `vs`, the variants a type of `d` carries. -/
def variantIndex (pos : At) (d : TypeDecl) (vs : List (Alt Ty)) (name : String) : E (Fin vs.length) :=
  match h : vs.findIdx? (·.name == name) with
  | some k => pure ⟨k, (List.findIdx?_eq_some_iff_getElem.1 h).1⟩
  | none => fail pos s!"{d.name} has no variant {name}"

/-- The pattern on `t`, and the scope it binds: a pattern binds only parts of `t`, so the scope is within the table
where `t` is. -/
abbrev PatOut (g : Bool) (t : Ty) := (Δ : Scope) × {_p : Pat t (ctx Δ) // ScopeWithin T g Δ}

abbrev PatsOut (g : Bool) (ts : List Ty) := (Δ : Scope) × {_p : Pats ts (ctx Δ) // ScopeWithin T g Δ}

mutual
def elabPat (t : Ty) (ht : Ty.Ok T g t) : Typed.Pat → E (PatOut T g t)
  | .mk pos node => match node with
    | .discard => pure ⟨[], .wild, fun _ h => by cases h⟩
    | .var n => pure ⟨[(n, t)], .bind, ScopeWithin.cons ht fun _ h => by cases h⟩
    | .int text => do
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      match Ty.same .int t with
      | some ⟨h⟩ => pure ⟨[], h ▸ .int n, fun _ h => by cases h⟩
      | none => fail pos s!"Int pattern on {showOk T t ht}"
    | .str text => do
      let s ← strLit pos text
      match Ty.same .str t with
      | some ⟨h⟩ => pure ⟨[], h ▸ .str s, fun _ h => by cases h⟩
      | none => fail pos s!"String pattern on {showOk T t ht}"
    | .tuple items =>
      match t, ht with
      | .tuple ts, ht => do
        unless ts.length == items.length do fail pos s!"tuple pattern of {items.length} on {showOk T (.tuple ts) ht}"
        let ⟨Δ, ps, hΔ⟩ ← elabPats pos ts (Ty.ok_tuple.1 ht) items
        pure ⟨Δ, .tuple ps, hΔ⟩
      | t, ht => fail pos s!"tuple pattern on {showOk T t ht}"
    | .ctor type variant args =>
      if type == boolDecl.name then do
        unless args.isEmpty do fail pos s!"{type}.{variant} pattern with arguments"
        let v ← variantIndex pos boolDecl Ty.boolAlts variant
        match Ty.same .bool t with
        | some ⟨h⟩ => return ⟨[], h ▸ .bool (v.val == 0), fun _ h => by cases h⟩
        | none => fail pos s!"pattern for Bool on {showOk T t ht}"
      else
      match t, ht with
      | .adt j targs vs, ht => do
        let ⟨i, d, _⟩ ← lookupDecl T pos type
        unless i == j do fail pos s!"{type}.{variant} pattern on {showOk T (.adt j targs vs) ht}"
        let v ← variantIndex pos d vs variant
        let ⟨Δ, ps, hΔ⟩ ← elabPats pos (vs.get v).tys (Ty.ok_get (Ty.ok_adt ht).2.2 v) args
        pure ⟨Δ, .ctor v ps, hΔ⟩
      | t, ht => do
        let _ ← lookupDecl T pos type
        fail pos s!"{type}.{variant} pattern on {showOk T t ht}"
    | .as p n => do
      let ⟨Δ, p', hΔ⟩ ← elabPat t ht p
      pure ⟨Δ ++ [(n, t)], (by simp [ctx] : ctx Δ ++ [t] = ctx (Δ ++ [(n, t)])) ▸ Pat.as p',
        hΔ.append (ScopeWithin.cons ht fun _ h => by cases h)⟩

def elabPats (pos : At) : (ts : List Ty) → (∀ u ∈ ts, Ty.Ok T g u) → List Typed.Pat → E (PatsOut T g ts)
  | [], _, [] => pure ⟨[], .nil, fun _ h => by cases h⟩
  | t :: ts, hts, p :: ps => do
    let ⟨Δ, p', hΔ⟩ ← elabPat t (hts t List.mem_cons_self) p
    let ⟨Δ', ps', hΔ'⟩ ← elabPats pos ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) ps
    pure ⟨Δ ++ Δ', (ctx_append Δ Δ').symm ▸ Pats.cons p' ps', hΔ.append hΔ'⟩
  | _, _, _ => fail pos "internal: pattern count"
end

def elabPatTop (pos : At) (t : Ty) (ht : Ty.Ok T g t) (p : Typed.Pat) : E (PatOut T g t) := do
  let r ← elabPat T t ht p
  if let some n := nodup (r.1.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
  return r

end Patterns

def irrefutable {t : Ty} {Δ : List Ty} (pos : At) (p : Pat t Δ) : E (PLift (Exhaustive t [p.shape])) :=
  match exhaustive? t [p.shape] with
  | some h => pure h
  | none => fail pos "let pattern can fail to match"

mutual
def usesE {G Γ : List Ty} {t : Ty} (d : Nat) : ExprAt At G Γ t → List Nat
  | .var v => if d ≤ v.idx then [v.idx - d] else []
  | .int _ | .str _ | .bool _ | .global _ | .prim .. => []
  | .ctor _ es | .tuple es => usesEs d es
  | .field _ _ _ e | .index e _ | .not e | .neg e => usesE d e
  | .update e p => usesE d e ++ usesP d p
  | .call f args => usesE d f ++ usesEs d args
  | @ExprAt.lam _ _ _ ps _ body => usesE (d + ps.length) body
  | .let_ e body => usesE d e ++ usesE (d + 1) body
  | .case e cs _ => usesE d e ++ usesC d cs
  | .list items => usesI d items
  | .bin _ l r => usesE d l ++ usesE d r
  | .close _ env _ _ _ _ | .closeEffect _ env _ _ _ _ _ => usesEs d env
def usesEs {G Γ : List Ty} {ts : List Ty} (d : Nat) : ExprsAt At G Γ ts → List Nat
  | .nil => []
  | .cons e es => usesE d e ++ usesEs d es
def usesI {G Γ : List Ty} {t : Ty} (d : Nat) : ItemsAt At G Γ t → List Nat
  | .nil => []
  | .cons e es => usesE d e ++ usesI d es
def usesP {G Γ : List Ty} {ts : List Ty} (d : Nat) : PatchAt At G Γ ts → List Nat
  | .nil => []
  | .keep rest => usesP d rest
  | .set e rest => usesE d e ++ usesP d rest
def usesC {G Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (d : Nat) : ClausesAt At G Γ t r sh ne → List Nat
  | .nil => []
  | @ClausesAt.cons _ _ _ _ _ _ _ Δ _ body rest => usesE (d + Δ.length) body ++ usesC d rest
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δ _ g body rest => usesE (d + Δ.length) g ++ usesE (d + Δ.length) body ++ usesC d rest
end

/-- The captured variables, each read at its place in the scope. -/
def varsAt {G Γ : List Ty} : (bs : List ((String × Ty) × Nat)) → (∀ b ∈ bs, Γ[b.2]? = some b.1.2) →
    ExprsAt At G Γ (bs.map (·.1.2))
  | [], _ => .nil
  | b :: bs, h => .cons (.var (Var.atIdx Γ b.2 (h b List.mem_cons_self))) (varsAt bs fun b' hb => h b' (List.mem_cons_of_mem _ hb))

theorem varsAt_all {P : Ty → Prop} {G Γ : List Ty} : (bs : List ((String × Ty) × Nat)) →
    (h : ∀ b ∈ bs, Γ[b.2]? = some b.1.2) → (∀ b ∈ bs, P b.1.2) → (varsAt (G := G) bs h).All P
  | [], _, _ => trivial
  | b :: bs, _, hw => ⟨⟨hw b List.mem_cons_self, trivial⟩, varsAt_all bs _ fun b' hb => hw b' (List.mem_cons_of_mem _ hb)⟩

/-- What a body names once the loader elaborated it: a built-in, or a global of `G`. -/
inductive Resolved (G : List Ty) where
  | prim (p : Prim)
  | global (v : AnyVar G)

/-- What elaboration reads besides the body: the type variables' types, and that every type it starts from (the
table's declarations, the type variables', the globals') is within the table. -/
structure ElabContext (T : List TypeDecl) (g : Bool) (G : List Ty) where
  σ : List (String × Ty)
  table : TableOk T
  prelude : prelude <+: T
  σOk : ∀ p ∈ σ, Ty.Ok T g p.2
  globals : ∀ t ∈ G, Ty.Ok T g t

/-- An expression at some type, built within the type table (`ExprAt.Within`). -/
abbrev Out (T : List TypeDecl) (g : Bool) (G Γ : List Ty) := (t : Ty) × {e : ExprAt At G Γ t // e.All (Ty.Ok T g)}

section Exprs
variable {T : List TypeDecl} {g : Bool} {G : List Ty} (cx : ElabContext T g G)

def toTyAt (pos : At) (t : SurfaceTy) : E {u : Ty // Ty.Ok T g u} :=
  match h : toTy T cx.σ t with
  | .ok u => pure ⟨u, toTy_closed (cx.table.ok_closed g) cx.σOk t h⟩
  | .error e => fail pos e

def toTysAt (pos : At) : (ss : List SurfaceTy) →
    E {us : List Ty // us.length = ss.length ∧ ∀ u ∈ us, Ty.Ok T g u}
  | [] => pure ⟨[], rfl, fun _ h => by cases h⟩
  | s :: ss => do
    let ⟨u, hu⟩ ← toTyAt cx pos s
    let ⟨us, hl, hus⟩ ← toTysAt pos ss
    pure ⟨u :: us, by simp [hl], fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · exact hus x hx⟩

def coerce {Γ : List Ty} (pos : At) (want got : Ty) (hw : Ty.Ok T g want) (e : ExprAt At G Γ got)
    (he : e.All (Ty.Ok T g)) : E {e' : ExprAt At G Γ want // e'.All (Ty.Ok T g)} :=
  let _ := cx
  match Ty.same got want with
  | some ⟨h⟩ => pure ⟨h ▸ e, by subst h; exact he⟩
  | none => fail pos s!"expected {showOk T want hw}, found {showOk T got he.1}"

def elabBin {Γ : List Ty} (pos : At) (op : String) (a : Ty) (l : ExprAt At G Γ a) (hl : l.All (Ty.Ok T g)) (b : Ty)
    (r : ExprAt At G Γ b) (hr : r.All (Ty.Ok T g)) : E (Out T g G Γ) := do
  let ints (o : BinOp .int .int .int) : E (Out T g G Γ) := do
    let ⟨l', hl'⟩ ← coerce cx pos .int a ⟨rfl, rfl, rfl, fun _ => rfl⟩ l hl
    let ⟨r', hr'⟩ ← coerce cx pos .int b ⟨rfl, rfl, rfl, fun _ => rfl⟩ r hr
    return ⟨.int, ExprAt.bin o l' r', ⟨rfl, rfl, rfl, fun _ => rfl⟩, hl', hr'⟩
  let cmp (o : BinOp .int .int .bool) : E (Out T g G Γ) := do
    let ⟨l', hl'⟩ ← coerce cx pos .int a ⟨rfl, rfl, rfl, fun _ => rfl⟩ l hl
    let ⟨r', hr'⟩ ← coerce cx pos .int b ⟨rfl, rfl, rfl, fun _ => rfl⟩ r hr
    return ⟨.bool, ExprAt.bin o l' r', ⟨rfl, rfl, rfl, fun _ => rfl⟩, hl', hr'⟩
  let logic (o : BinOp .bool .bool .bool) : E (Out T g G Γ) := do
    let ⟨l', hl'⟩ ← coerce cx pos .bool a ⟨rfl, rfl, rfl, fun _ => rfl⟩ l hl
    let ⟨r', hr'⟩ ← coerce cx pos .bool b ⟨rfl, rfl, rfl, fun _ => rfl⟩ r hr
    return ⟨.bool, ExprAt.bin o l' r', ⟨rfl, rfl, rfl, fun _ => rfl⟩, hl', hr'⟩
  match op with
  | "+" => ints .add | "-" => ints .sub | "*" => ints .mul | "/" => ints .div | "%" => ints .mod
  | "<" => cmp .lt | "<=" => cmp .le | ">" => cmp .gt | ">=" => cmp .ge
  | "&&" => logic .and | "||" => logic .or
  | "<>" =>
    let ⟨l', hl'⟩ ← coerce cx pos .str a ⟨rfl, rfl, rfl, fun _ => rfl⟩ l hl
    let ⟨r', hr'⟩ ← coerce cx pos .str b ⟨rfl, rfl, rfl, fun _ => rfl⟩ r hr
    return ⟨.str, ExprAt.bin .concat l' r', ⟨rfl, rfl, rfl, fun _ => rfl⟩, hl', hr'⟩
  | "==" | "!=" =>
    if h : a.comparable = true then
      let ⟨r', hr'⟩ ← coerce cx pos a b hl.1 r hr
      return ⟨.bool, ExprAt.bin (if op == "==" then .eq h else .ne h) l r', ⟨rfl, rfl, rfl, fun _ => rfl⟩, hl, hr'⟩
    else refuse .incomparable pos s!"`{op}` on {showOk T a hl.1}, which holds functions: Gleam compares functions by \
      reference, which means nothing in a spec"
  | _ => fail pos s!"unknown operator {op}"

/-- The function or constant a global name refers to, at these type arguments. -/
def elabRef (sc : Scope) (pos : At) (r : Resolved G) (targs : List SurfaceTy) : E (Out T g G (ctx sc)) := do
  match r with
  | .global ⟨t, v⟩ => pure ⟨t, .global v, cx.globals t v.mem, trivial⟩
  | .prim p =>
    let ⟨args, _, ha⟩ ← toTysAt cx pos targs
    if hl : args.length = p.sig.tvars.length then
      if h : p.ok args = true then
        return ⟨_, .prim p args h,
          ⟨Ty.within_inst (fun a h => (ha a h).1) p.ty (Ty.within_mono cx.prelude.length_le p.ty (Prim.ty_ok p).1),
            Ty.effectsOk_inst (fun a h => (ha a h).2.1) p.ty (Prim.ty_ok p).2.2.1,
            Ty.adtsOk_inst (fun a h => (ha a h).2.2.1) p.ty
              (Ty.adtsOk_mono (fun _ => labelIn_of_prefix cx.prelude) p.ty (Prim.ty_ok p).2.2.2),
            fun hg => Ty.paramsBelow_inst (fun a h => (ha a h).2.2.2 hg) p.ty (hl ▸ (Prim.ty_ok p).2.1)⟩, ha⟩ else
      let arg (k : Fin p.sig.tvars.length) : Ty := args[k.val]'(by have := k.isLt; omega)
      have harg (k : Fin p.sig.tvars.length) : Ty.Ok T g (arg k) := ha _ (List.getElem_mem _)
      match hk : p.sig.needsEq.find? fun k => !(arg k).comparable with
      | some k =>
        refuse .incomparable pos s!"{p.global} compares values of its type {p.sig.tvars[k]}, here \
          {showOk T (arg k) (harg k)}, which holds functions"
      | none =>
      match ht : args.attach.find? (!·.1.isData) with
      | some ⟨t, htm⟩ =>
        let named := (p.sig.tvars.zip args).attach.map fun ⟨(v, t), hm⟩ =>
          s!"{v} = {showOk T t (ha t (List.of_mem_zip hm).2)}"
        refuse .structureValue pos s!"{p.global} keeps its values as data, but {showOk T t (ha t htm)} holds a \
          structure value, which has no constant ({", ".intercalate named})"
      | none =>
        have h1 := List.find?_eq_none.1 hk
        have h2 := List.find?_eq_none.1 ht
        absurd (Prim.ok_iff.2 ⟨hl, fun k hk => by simpa using h1 k hk,
          fun _ t ht => by simpa using h2 ⟨t, ht⟩ (List.mem_attach _ _)⟩) h
    else fail pos s!"{p.global} takes {p.sig.tvars.length} type arguments, given {args.length}"

mutual
def elabExpr (sc : Scope) (hsc : ScopeWithin T g sc) : Typed.Expr (Resolved G) SurfaceTy → E (Out T g G (ctx sc))
  | .mk pos node => match node with
    | .int text => do
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      pure ⟨.int, .int n, ⟨rfl, rfl, rfl, fun _ => rfl⟩, trivial⟩
    | .str text => do
      let s ← strLit pos text
      pure ⟨.str, .str s, ⟨rfl, rfl, rfl, fun _ => rfl⟩, trivial⟩
    | .var n => do
      let some ⟨t, v⟩ := lookupVar sc n | fail pos s!"unbound variable {n}"
      pure ⟨t, .var v, hsc t v.mem, trivial⟩
    | .global n targs => elabRef cx sc pos n targs
    | .ctor type variant ty args => do
      let ⟨want, hw⟩ ← toTyAt cx pos ty
      if type == boolDecl.name then
        unless args.isEmpty && want matches .bool do fail pos s!"{type}.{variant} typed {showOk T want hw}"
        let v ← variantIndex pos boolDecl Ty.boolAlts variant
        return ⟨.bool, .bool (v.val == 0), ⟨rfl, rfl, rfl, fun _ => rfl⟩, trivial⟩
      let ⟨i, d, _⟩ ← lookupDecl T pos type
      match want, hw with
      | .adt j targs vs, hw =>
        unless i == j do fail pos s!"{type}.{variant} annotated {showOk T (.adt j targs vs) hw}"
        let v ← variantIndex pos d vs variant
        let ⟨es, hes⟩ ← elabSlots sc hsc pos (vs.get v).tys (Ty.ok_get (Ty.ok_adt hw).2.2 v) args
        pure ⟨.adt j targs vs, .ctor v es, hw, hes⟩
      | want, hw => fail pos s!"{type}.{variant} annotated {showOk T want hw}"
    | .field record label => do
      let ⟨rt, x⟩ ← elabExpr sc hsc record
      match rt, x with
      | .adt i targs vs, ⟨re, hre⟩ =>
        have hadt := Ty.ok_adt hre.1
        let some ⟨k, ft, hk⟩ := Ty.sharedField vs label
          | fail pos s!"{(T[i]'hadt.1).name} has no field labelled {label} shared by every variant"
        have hft : Ty.Ok T g ft := by
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil vs hk.down.2
          exact hadt.2.2 v hv ft (List.mem_of_getElem? (hk.down.1 v hv))
        pure ⟨ft, .field label k hk.down.1 re, hft, hre⟩
      | rt, x => fail pos s!"field {label} of {showOk T rt x.2.1}"
    | .index tuple k => do
      let ⟨tt, x⟩ ← elabExpr sc hsc tuple
      match tt, x with
      | .tuple ts, ⟨te, hte⟩ =>
        if hk : k < ts.length then
          pure ⟨ts.get ⟨k, hk⟩, .index te ⟨k, hk⟩, Ty.ok_tuple.1 hte.1 _ (List.get_mem _ _), hte⟩
        else fail pos s!"index {k} of a tuple of {ts.length}"
      | tt, x => fail pos s!"index {k} of {showOk T tt x.2.1}"
    | .update type variant record fields => do
      let ⟨i, _, _⟩ ← lookupDecl T pos type
      let ⟨rt, x⟩ ← elabExpr sc hsc record
      match rt, x with
      | .adt j targs [fs], ⟨re, hre⟩ =>
        unless i == j do fail pos s!"{variant} update of {showOk T (.adt j targs [fs]) hre.1}"
        let ⟨p, hp⟩ ← elabPatch sc hsc pos fs.tys ((Ty.ok_adt hre.1).2.2 fs List.mem_cons_self) fields
        pure ⟨.adt j targs [fs], .update re p, hre.1, hre, hp⟩
      | .adt j targs vs, x =>
        unless i == j do fail pos s!"{variant} update of {showOk T (.adt j targs vs) x.2.1}"
        fail pos s!"record update on {type}, which has several variants"
      | rt, x => fail pos s!"record update of {showOk T rt x.2.1}"
    | .call f args => do
      let ⟨ft, x⟩ ← elabExpr sc hsc f
      match ft, x with
      | .fn ps r, ⟨fe, hfe⟩ =>
        have hf := Ty.ok_fn.1 hfe.1
        let ⟨es, hes⟩ ← elabSlots sc hsc pos ps hf.1 args
        pure ⟨r, .call fe es, hf.2, hfe, hes⟩
      | ft, x => fail pos s!"call of {showOk T ft x.2.1}"
    | .lam params body => do
      let ⟨tys, hl, htys⟩ ← toTysAt cx pos (params.map (·.2))
      let pl : Scope := (params.map (·.1)).zip tys
      have hl' : tys.length = (params.map (·.1)).length := by simpa using hl
      have hpl : ScopeWithin T g pl := fun u hu => by rw [ctx_zip hl'] at hu; exact htys u hu
      let ⟨bt, be, hbe⟩ ← elabExpr (pl ++ sc) (hpl.append hsc) body
      have hc : ctx (pl ++ sc) = tys ++ ctx sc := by rw [ctx_append, ctx_zip hl']
      pure ⟨.fn tys bt, .lam (hc ▸ be), Ty.ok_fn.2 ⟨htys, hbe.1⟩, (ExprAt.all_cast hc be).2 hbe⟩
    | .block stmts => elabBlock sc hsc pos stmts
    | .case subjects ty clauses => do
      let ⟨want, hw⟩ ← toTyAt cx pos ty
      match _h : subjects with
      | [s] =>
        let ⟨st, se, hse⟩ ← elabExpr sc hsc s
        let ⟨sh, true, cs, hcs⟩ ← elabClauses sc hsc pos st want hse.1 hw (fun alt => match alt with
          | [p] => elabPatTop T pos st hse.1 p
          | _ => fail pos "a clause alternative has a pattern per subject") clauses
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? st sh | fail pos "case is not exhaustive"
        pure ⟨want, .case se cs hc, hw, hse, hcs⟩
      | _ =>
        let ⟨sts, ses, hses⟩ ← elabExprs sc hsc subjects
        have hsts := ExprsAt.All.tys hses
        let ⟨sh, true, cs, hcs⟩ ← elabClauses sc hsc pos (.tuple sts) want (Ty.ok_tuple.2 hsts) hw (fun alt => do
          unless alt.length == sts.length do fail pos "a clause alternative has a pattern per subject"
          let ⟨Δ, ps, hΔ⟩ ← elabPats T pos sts hsts alt
          if let some n := nodup (Δ.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
          pure ⟨Δ, .tuple ps, hΔ⟩) clauses
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? (.tuple sts) sh | fail pos "case is not exhaustive"
        pure ⟨want, .case (.tuple ses) cs hc, hw, ⟨Ty.ok_tuple.2 hsts, hses⟩, hcs⟩
    | .list item items => do
      let ⟨t, ht⟩ ← toTyAt cx pos item
      let ⟨xs, hxs⟩ ← elabItems sc hsc t ht items
      pure ⟨.list t, .list xs, Ty.ok_list.2 ht, hxs⟩
    | .tuple items => do
      let ⟨ts, es, hes⟩ ← elabExprs sc hsc items
      pure ⟨.tuple ts, .tuple es, Ty.ok_tuple.2 (ExprsAt.All.tys hes), hes⟩
    | .bin op l r => do
      let ⟨lt, le, hle⟩ ← elabExpr sc hsc l
      let ⟨rt, re, hre⟩ ← elabExpr sc hsc r
      elabBin cx pos op lt le hle rt re hre
    | .un op e => do
      let ⟨t, e, he⟩ ← elabExpr sc hsc e
      match op with
      | "!" =>
        let ⟨e', he'⟩ ← coerce cx pos .bool t ⟨rfl, rfl, rfl, fun _ => rfl⟩ e he
        pure ⟨.bool, .not e', ⟨rfl, rfl, rfl, fun _ => rfl⟩, he'⟩
      | "-" =>
        let ⟨e', he'⟩ ← coerce cx pos .int t ⟨rfl, rfl, rfl, fun _ => rfl⟩ e he
        pure ⟨.int, .neg e', ⟨rfl, rfl, rfl, fun _ => rfl⟩, he'⟩
      | _ => fail pos s!"unknown operator {op}"
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

/-- A kept function: `close` builds the closure from the data the function captures, its body elaborated in a scope
of only that data. -/
def elabKept {r : Ty} (sc : Scope) (hsc : ScopeWithin T g sc) (u : Ty) (hu : Ty.Ok T g u)
    (src : Typed.Expr (Resolved G) SurfaceTy)
    (close : {Γ' : List Ty} → At → (env : ExprsAt At G (ctx sc) Γ') → env.All (Ty.Ok T g) →
      Ty.Ok T g (Ty.tuple Γ') → (Ty.tuple Γ').isData = true → (Ty.tuple Γ').holdsFn = false →
      (body : ExprAt At G Γ' u) → body.All (Ty.Ok T g) → E {e : ExprAt At G (ctx sc) r // e.All (Ty.Ok T g)}) :
    E {e : ExprAt At G (ctx sc) r // e.All (Ty.Ok T g)} := do
  let pos := src.pos
  let ⟨u0, x, hx⟩ ← elabExpr sc hsc src
  let used := usesE 0 (← coerce cx pos u u0 hu x hx).1
  let bs := sc.zipIdx.filter fun (_, i) => used.contains i
  let sc' : Scope := bs.map (·.1)
  have hbs' : ∀ b ∈ bs, b.1.2 ∈ ctx sc := fun b hb => by
    have := List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hb).1
    exact List.mem_map_of_mem this
  have hsc' : ScopeWithin T g sc' := fun t ht => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (by simpa [ctx, sc', List.map_map] using ht :
      t ∈ bs.map (·.1.2))
    exact hsc _ (hbs' b hb)
  let ⟨u1, x1, hx1⟩ ← elabExpr sc' hsc' src
  let ⟨body, hbody⟩ ← coerce cx pos u u1 hu x1 hx1
  have hbs : ∀ b ∈ bs, (ctx sc)[b.2]? = some b.1.2
    | (x, i), hb => by
      have := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hb).1
      simp [ctx, List.getElem?_map, this]
  have hc : bs.map (·.1.2) = ctx sc' := by simp [ctx, sc']
  let env : ExprsAt At G (ctx sc) (ctx sc') := hc ▸ varsAt bs hbs
  have henv : env.All (Ty.Ok T g) :=
    (ExprsAt.all_cast hc _).2 (varsAt_all bs hbs fun b hb => hsc _ (hbs' b hb))
  if hF : (Ty.tuple (ctx sc')).holdsFn = true then
    if let .mk _ (.var x) := src then
      refuse .keptCapture pos s!"the function kept here is the local function `{x}`, which Lean cannot keep as \
        data: define it at the top level and pass it by name"
    let n := firstHoldingFn sc' (by simpa [Ty.holdsFn] using hF)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a function Lean cannot keep as \
      data: define the function at the top level and call it by name"
  else if hΓ : (Ty.tuple (ctx sc')).isData = true then
    close pos env henv (Ty.ok_tuple.2 hsc') hΓ (by simpa using hF) body hbody
  else
    let ⟨(n, t), ht⟩ := firstNonData sc' (by simpa [Ty.isData] using hΓ)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a {showOk T t (hsc' t ht)}, a \
      structure value Lean cannot keep as data: capture only the data the function reads"
termination_by (sizeOf src, 1)
decreasing_by all_goals (apply Prod.Lex.right; omega)

def elabSlot (sc : Scope) (hsc : ScopeWithin T g sc) (t : Ty) (ht : Ty.Ok T g t)
    (src : Typed.Expr (Resolved G) SurfaceTy) : E {e : ExprAt At G (ctx sc) t // e.All (Ty.Ok T g)} :=
  let pos := src.pos
  match t, ht with
  | .dsl .closure [u], ht =>
    have hu : Ty.Ok T g u := Ty.ok_dsl ht u List.mem_cons_self
    elabKept sc hsc u hu src fun site env henv hΓw hΓ hF body hbody =>
      if hd : u.isData = true then pure ⟨.close site env hΓ hF hd body, ht, hΓw, henv, hbody⟩
      else refuse .structureValue pos s!"a function the spec keeps has the type {showOk T u hu}, which holds a \
        structure value, and a structure value has no constant"
  | .dsl .effectClosure [.fn ps r], ht =>
    have hu : Ty.Ok T g (Ty.fn ps r) := Ty.ok_dsl ht _ List.mem_cons_self
    elabKept sc hsc (.fn ps r) hu src fun site env henv hΓw hΓ hF body hbody =>
      if hps : (Ty.tuple ps).isData = true then
        pure ⟨.closeEffect site env hΓ hF hps (Ty.effect_result ht) body, ht, hΓw, henv, hbody⟩
      else refuse .structureValue pos s!"a function the spec keeps takes \
        {showOk T (.tuple ps) (Ty.ok_tuple.2 (Ty.ok_fn.1 hu).1)}, which holds a structure value, and a \
        structure value has no constant"
  | t, ht => do
    let ⟨u, x, hx⟩ ← elabExpr sc hsc src
    coerce cx pos t u ht x hx
termination_by (sizeOf src, 2)
decreasing_by all_goals (apply Prod.Lex.right; omega)

def elabSlots (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) : (ts : List Ty) → (∀ u ∈ ts, Ty.Ok T g u) →
    List (Typed.Expr (Resolved G) SurfaceTy) → E {es : ExprsAt At G (ctx sc) ts // es.All (Ty.Ok T g)}
  | [], _, [] => pure ⟨.nil, trivial⟩
  | t :: ts, hts, e :: es => do
    let ⟨x, hx⟩ ← elabSlot sc hsc t (hts t List.mem_cons_self) e
    let ⟨xs, hxs⟩ ← elabSlots sc hsc pos ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) es
    pure ⟨.cons x xs, hx, hxs⟩
  | _, _, _ => fail pos "internal: argument count"
termination_by _ _ es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabPatch (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) : (ts : List Ty) → (∀ u ∈ ts, Ty.Ok T g u) →
    List (Option (Typed.Expr (Resolved G) SurfaceTy)) → E {p : PatchAt At G (ctx sc) ts // p.All (Ty.Ok T g)}
  | t :: ts, hts, f :: fs => do
    let ⟨rest, hrest⟩ ← elabPatch sc hsc pos ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) fs
    match f with
    | some e =>
      let ⟨x, hx⟩ ← elabSlot sc hsc t (hts t List.mem_cons_self) e
      pure ⟨.set x rest, hx, hrest⟩
    | none => pure ⟨.keep rest, hrest⟩
  | [], _, [] => pure ⟨.nil, trivial⟩
  | _, _, _ => fail pos "internal: field count"
termination_by _ _ fs => (sizeOf fs, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabExprs (sc : Scope) (hsc : ScopeWithin T g sc) : List (Typed.Expr (Resolved G) SurfaceTy) →
    E ((ts : List Ty) × {es : ExprsAt At G (ctx sc) ts // es.All (Ty.Ok T g)})
  | [] => pure ⟨[], .nil, trivial⟩
  | e :: es => do
    let ⟨t, x, hx⟩ ← elabExpr sc hsc e
    let ⟨ts, xs, hxs⟩ ← elabExprs sc hsc es
    pure ⟨t :: ts, .cons x xs, hx, hxs⟩
termination_by es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabItems (sc : Scope) (hsc : ScopeWithin T g sc) (t : Ty) (ht : Ty.Ok T g t) :
    List (Typed.Expr (Resolved G) SurfaceTy) → E {xs : ItemsAt At G (ctx sc) t // xs.All (Ty.Ok T g)}
  | [] => pure ⟨.nil, trivial⟩
  | e :: es => do
    let ⟨u, x, hx⟩ ← elabExpr sc hsc e
    let ⟨x', hx'⟩ ← coerce cx e.pos t u ht x hx
    let ⟨xs, hxs⟩ ← elabItems sc hsc t ht es
    pure ⟨.cons x' xs, hx', hxs⟩
termination_by es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabBlock (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) : List (Typed.Stmt (Resolved G) SurfaceTy) →
    E (Out T g G (ctx sc))
  | [] => fail pos "empty block"
  | [.expr e] => elabExpr sc hsc e
  | [.let_ p pat value] => do
    let ⟨t, x, hx⟩ ← elabExpr sc hsc value
    let ⟨_, pat', _⟩ ← elabPatTop T p t hx.1 pat
    let _ ← irrefutable p pat'
    pure ⟨t, x, hx⟩
  | .expr e :: rest => do
    let ⟨t, x, hx⟩ ← elabExpr sc hsc e
    let ⟨r, body, hbody⟩ ← elabBlock (("", t) :: sc) (ScopeWithin.cons hx.1 hsc) pos rest
    pure ⟨r, .let_ x body, hbody.1, hx, hbody⟩
  | .let_ p pat value :: rest => do
    let ⟨t, x, hx⟩ ← elabExpr sc hsc value
    match pat with
    | .mk _ (.var n) =>
      let ⟨r, body, hbody⟩ ← elabBlock ((n, t) :: sc) (ScopeWithin.cons hx.1 hsc) pos rest
      pure ⟨r, .let_ x body, hbody.1, hx, hbody⟩
    | _ =>
      let ⟨Δ, pat', hΔ⟩ ← elabPatTop T p t hx.1 pat
      let ⟨hc⟩ ← irrefutable p pat'
      let ⟨r, body, hbody⟩ ← elabBlock (Δ ++ sc) (hΔ.append hsc) pos rest
      pure ⟨r, .case x (.cons pat' (ctx_append Δ sc ▸ body) .nil) hc, hbody.1, hx,
        (ExprAt.all_cast (ctx_append Δ sc) body).2 hbody, trivial⟩
termination_by stmts => (sizeOf stmts, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabClauses (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) (st r : Ty) (hst : Ty.Ok T g st)
    (hr : Ty.Ok T g r) (pat : List Typed.Pat → E (PatOut T g st)) :
    List (Typed.Clause (Resolved G) SurfaceTy) →
    E ((sh : List Shape) × (ne : Bool) × {cs : ClausesAt At G (ctx sc) st r sh ne // cs.All (Ty.Ok T g)})
  | [] => pure ⟨[], _, .nil, trivial⟩
  | .mk alts guard body :: rest => do
    let rest ← elabClauses sc hsc pos st r hst hr pat rest
    let elabAlt (alt : List Typed.Pat)
        (rest : (sh : List Shape) × (ne : Bool) × {cs : ClausesAt At G (ctx sc) st r sh ne // cs.All (Ty.Ok T g)}) :
        E ((sh : List Shape) × (ne : Bool) × {cs : ClausesAt At G (ctx sc) st r sh ne // cs.All (Ty.Ok T g)}) := do
      let ⟨Δ, p, hΔ⟩ ← pat alt
      let ⟨bt, be, hbe⟩ ← elabExpr (Δ ++ sc) (hΔ.append hsc) body
      let ⟨be, hbe⟩ ← coerce cx body.pos r bt hr be hbe
      have hbe' := (ExprAt.all_cast (ctx_append Δ sc) be).2 hbe
      let be := ctx_append Δ sc ▸ be
      match guard with
      | none => pure ⟨_, _, .cons p be rest.2.2.1, hbe', rest.2.2.2⟩
      | some g =>
        let ⟨gt, ge, hge⟩ ← elabExpr (Δ ++ sc) (hΔ.append hsc) g
        let ⟨ge, hge⟩ ← coerce cx g.pos .bool gt ⟨rfl, rfl, rfl, fun _ => rfl⟩ ge hge
        have hge' := (ExprAt.all_cast (ctx_append Δ sc) ge).2 hge
        let ge := ctx_append Δ sc ▸ ge
        pure ⟨_, _, .guarded p ge be rest.2.2.1, hge', hbe', rest.2.2.2⟩
    let bound ← alts.mapM fun alt => do
      let ⟨Δ, _, hΔ⟩ ← pat alt
      pure (((Δ.filter (·.1 != "")).attach.map fun ⟨(n, t), hm⟩ =>
        (n, showOk T t (hΔ t (List.mem_map_of_mem (List.mem_filter.1 hm).1)))).mergeSort fun a b => a.1 ≤ b.1)
    if let b :: bs := bound then
      unless bs.all (· == b) do fail pos "alternatives bind different variables"
    else fail pos "a clause has no pattern"
    alts.foldrM elabAlt rest
termination_by cs => (sizeOf cs, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)
end

end Exprs

end Tazuna.Ir.Elab
