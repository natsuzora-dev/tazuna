import Tazuna.Ir.Resolve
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

def ctx (sc : Scope) : List Ty := sc.map Prod.snd

/-- The first binding whose type holds a function, in a scope that holds one. -/
def firstHoldingFn : (sc : Scope) → Ty.holdsFns (ctx sc) = true → String
  | (n, t) :: sc, h => if ht : t.holdsFn then n else firstHoldingFn sc (by simpa [ctx, Ty.holdsFns, ht] using h)
  | [], h => absurd h (by simp [ctx, Ty.holdsFns])

/-- The first binding whose type is no data, with that type, in a scope that is no data. -/
def firstNonData : (sc : Scope) → Ty.isDatas (ctx sc) = false → String × Ty
  | (n, t) :: sc, h => if ht : t.isData then firstNonData sc (by simpa [ctx, Ty.isDatas, ht] using h) else (n, t)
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

theorem ctx_zip {ns : List String} {tys : List Ty} (h : tys.length = ns.length) : ctx (ns.zip tys) = tys := by
  simp only [ctx]
  exact List.map_snd_zip (by omega)

section Patterns
variable (T : List TypeDecl)

def castPat {Δ : List Ty} (pos : At) (u t : Ty) (p : Pat u Δ) : E (Pat t Δ) :=
  match Ty.same u t with
  | some ⟨h⟩ => pure (h ▸ p)
  | none => do fail pos s!"pattern for {← showTy T u} on {← showTy T t}"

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

mutual
def elabPat (t : Ty) : Typed.Pat → E ((Δ : Scope) × Pat t (ctx Δ))
  | .mk pos node => match node with
    | .discard => pure ⟨[], .wild⟩
    | .var n => pure ⟨[(n, t)], .bind⟩
    | .int text => do
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      match Ty.same .int t with
      | some ⟨h⟩ => pure ⟨[], h ▸ .int n⟩
      | none => fail pos s!"Int pattern on {← showTy T t}"
    | .str text => do
      let s ← strLit pos text
      match Ty.same .str t with
      | some ⟨h⟩ => pure ⟨[], h ▸ .str s⟩
      | none => fail pos s!"String pattern on {← showTy T t}"
    | .tuple items => do
      match t with
      | .tuple ts =>
        unless ts.length == items.length do fail pos s!"tuple pattern of {items.length} on {← showTy T (.tuple ts)}"
        let ⟨Δ, ps⟩ ← elabPats pos ts items
        pure ⟨Δ, ← castPat T pos (.tuple ts) t (.tuple ps)⟩
      | t => fail pos s!"tuple pattern on {← showTy T t}"
    | .ctor type variant args => do
      if type == boolDecl.name then
        unless args.isEmpty do fail pos s!"{type}.{variant} pattern with arguments"
        let v ← variantIndex pos boolDecl Ty.boolAlts variant
        return ⟨[], ← castPat T pos .bool t (.bool (v.val == 0))⟩
      let ⟨i, d, _⟩ ← lookupDecl T pos type
      match t with
      | .adt j targs vs =>
        unless i == j do fail pos s!"{type}.{variant} pattern on {← showTy T t}"
        let v ← variantIndex pos d vs variant
        let ⟨Δ, ps⟩ ← elabPats pos (vs.get v).tys args
        pure ⟨Δ, ← castPat T pos (.adt j targs vs) t (.ctor v ps)⟩
      | t => fail pos s!"{type}.{variant} pattern on {← showTy T t}"
    | .as p n => do
      let ⟨Δ, p'⟩ ← elabPat t p
      pure ⟨Δ ++ [(n, t)], (by simp [ctx] : ctx Δ ++ [t] = ctx (Δ ++ [(n, t)])) ▸ Pat.as p'⟩

def elabPats (pos : At) : (ts : List Ty) → List Typed.Pat → E ((Δ : Scope) × Pats ts (ctx Δ))
  | [], [] => pure ⟨[], .nil⟩
  | t :: ts, p :: ps => do
    let ⟨Δ, p'⟩ ← elabPat t p
    let ⟨Δ', ps'⟩ ← elabPats pos ts ps
    pure ⟨Δ ++ Δ', (ctx_append Δ Δ').symm ▸ Pats.cons p' ps'⟩
  | _, _ => fail pos "internal: pattern count"
end

def elabPatTop (pos : At) (t : Ty) (p : Typed.Pat) : E ((Δ : Scope) × Pat t (ctx Δ)) := do
  let r ← elabPat T t p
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

/-- What a body names once the loader elaborated it: a built-in, or a global of `G`. -/
inductive Resolved (G : List Ty) where
  | prim (p : Prim)
  | global (v : AnyVar G)

structure ElabContext (T : List TypeDecl) (G : List Ty) where
  σ : List (String × Ty)

section Exprs
variable {T : List TypeDecl} {G : List Ty} (cx : ElabContext T G)

def toTyAt (pos : At) (t : SurfaceTy) : E Ty :=
  match toTy T cx.σ t with
  | .ok t => pure t
  | .error e => fail pos e

def coerce {Γ : List Ty} (pos : At) (want got : Ty) (e : ExprAt At G Γ got) : E (ExprAt At G Γ want) :=
  let _ := cx
  match Ty.same got want with
  | some ⟨h⟩ => pure (h ▸ e)
  | none => do fail pos s!"expected {← showTy T want}, found {← showTy T got}"

def elabBin {Γ : List Ty} (pos : At) (op : String) (a : Ty) (l : ExprAt At G Γ a) (b : Ty) (r : ExprAt At G Γ b) :
    E ((c : Ty) × ExprAt At G Γ c) := do
  let ints (o : BinOp .int .int .int) : E ((c : Ty) × ExprAt At G Γ c) := do
    return ⟨.int, ExprAt.bin o (← coerce cx pos .int a l) (← coerce cx pos .int b r)⟩
  let cmp (o : BinOp .int .int .bool) : E ((c : Ty) × ExprAt At G Γ c) := do
    return ⟨.bool, ExprAt.bin o (← coerce cx pos .int a l) (← coerce cx pos .int b r)⟩
  let logic (o : BinOp .bool .bool .bool) : E ((c : Ty) × ExprAt At G Γ c) := do
    return ⟨.bool, ExprAt.bin o (← coerce cx pos .bool a l) (← coerce cx pos .bool b r)⟩
  match op with
  | "+" => ints .add | "-" => ints .sub | "*" => ints .mul | "/" => ints .div | "%" => ints .mod
  | "<" => cmp .lt | "<=" => cmp .le | ">" => cmp .gt | ">=" => cmp .ge
  | "&&" => logic .and | "||" => logic .or
  | "<>" => return ⟨.str, ExprAt.bin .concat (← coerce cx pos .str a l) (← coerce cx pos .str b r)⟩
  | "==" | "!=" =>
    if h : a.comparable = true then
      let r ← coerce cx pos a b r
      return ⟨.bool, ExprAt.bin (if op == "==" then .eq h else .ne h) l r⟩
    else refuse .incomparable pos s!"`{op}` on {← showTy T a}, which holds functions: Gleam compares functions by \
      reference, which means nothing in a spec"
  | _ => fail pos s!"unknown operator {op}"

/-- The function or constant a global name refers to, at these type arguments. -/
def elabRef (sc : Scope) (pos : At) (r : Resolved G) (targs : List SurfaceTy) : E ((t : Ty) × ExprAt At G (ctx sc) t) := do
  match r with
  | .global ⟨t, v⟩ => pure ⟨t, .global v⟩
  | .prim p =>
    let args ← targs.mapM (toTyAt cx pos)
    if hl : args.length = p.sig.tvars.length then
      if h : p.ok args = true then return ⟨_, .prim p args h⟩ else
      let arg (k : Fin p.sig.tvars.length) : Ty := args[k.val]'(by have := k.isLt; omega)
      match hk : p.sig.needsEq.find? fun k => !(arg k).comparable with
      | some k =>
        refuse .incomparable pos s!"{p.global} compares values of its type {p.sig.tvars[k]}, here {← showTy T (arg k)}, \
          which holds functions"
      | none =>
      match ht : args.find? (!·.isData) with
      | some t =>
        let named ← (p.sig.tvars.zip args).mapM fun (v, t) => do pure s!"{v} = {← showTy T t}"
        refuse .structureValue pos s!"{p.global} keeps its values as data, but {← showTy T t} holds a structure value, \
          which has no constant ({", ".intercalate named})"
      | none =>
        have h1 := List.find?_eq_none.1 hk
        have h2 := List.find?_eq_none.1 ht
        absurd (Prim.ok_iff.2 ⟨hl, fun k hk => by simpa using h1 k hk, fun _ t ht => by simpa using h2 t ht⟩) h
    else fail pos s!"{p.global} takes {p.sig.tvars.length} type arguments, given {args.length}"

mutual
def elabExpr (sc : Scope) : Typed.Expr (Resolved G) SurfaceTy → E ((t : Ty) × ExprAt At G (ctx sc) t)
  | .mk pos node => match node with
    | .int text => do
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      pure ⟨.int, .int n⟩
    | .str text => do
      let s ← strLit pos text
      pure ⟨.str, .str s⟩
    | .var n => do
      let some ⟨t, v⟩ := lookupVar sc n | fail pos s!"unbound variable {n}"
      pure ⟨t, .var v⟩
    | .global n targs => elabRef cx sc pos n targs
    | .ctor type variant ty args => do
      let want ← toTyAt cx pos ty
      if type == boolDecl.name then
        unless args.isEmpty && want matches .bool do fail pos s!"{type}.{variant} typed {← showTy T want}"
        let v ← variantIndex pos boolDecl Ty.boolAlts variant
        return ⟨.bool, .bool (v.val == 0)⟩
      let ⟨i, d, _⟩ ← lookupDecl T pos type
      let .adt j targs vs := want | fail pos s!"{type}.{variant} annotated {← showTy T want}"
      unless i == j do fail pos s!"{type}.{variant} annotated {← showTy T want}"
      let v ← variantIndex pos d vs variant
      let es ← elabSlots sc pos (vs.get v).tys args
      pure ⟨.adt i targs vs, .ctor v es⟩
    | .field record label => do
      let ⟨rt, re⟩ ← elabExpr sc record
      let .adt i targs vs := rt | fail pos s!"field {label} of {← showTy T rt}"
      let re ← coerce cx pos (.adt i targs vs) rt re
      let some d := T[i]? | fail pos "internal: type index"
      let some (k, ft) := d.accessor label
        | fail pos s!"{d.name} has no field labelled {label} shared by every variant"
      let ft := ft.inst targs
      let some ⟨hk⟩ := Ty.fieldAt k ft vs | fail pos s!"internal: field {label} of {← showTy T rt}"
      pure ⟨ft, .field label k hk re⟩
    | .index tuple k => do
      let ⟨tt, te⟩ ← elabExpr sc tuple
      let .tuple ts := tt | fail pos s!"index {k} of {← showTy T tt}"
      let te ← coerce cx pos (.tuple ts) tt te
      if hk : k < ts.length then pure ⟨ts.get ⟨k, hk⟩, .index te ⟨k, hk⟩⟩
      else fail pos s!"index {k} of a tuple of {ts.length}"
    | .update type variant record fields => do
      let ⟨i, _, _⟩ ← lookupDecl T pos type
      let ⟨rt, re⟩ ← elabExpr sc record
      let .adt j targs vs := rt | fail pos s!"record update of {← showTy T rt}"
      unless i == j do fail pos s!"{variant} update of {← showTy T rt}"
      let [fs] := vs | fail pos s!"record update on {type}, which has several variants"
      let re ← coerce cx pos (.adt i targs [fs]) rt re
      let p ← elabPatch sc pos fs.tys fields
      pure ⟨.adt i targs [fs], .update re p⟩
    | .call f args => do
      let ⟨ft, fe⟩ ← elabExpr sc f
      let .fn ps r := ft | fail pos s!"call of {← showTy T ft}"
      let fe ← coerce cx pos (.fn ps r) ft fe
      pure ⟨r, .call fe (← elabSlots sc pos ps args)⟩
    | .lam params body => do
      let ⟨tys, hl⟩ ← mapMLen (fun (_, t) => toTyAt cx pos t) params
      let pl : Scope := (params.map (·.1)).zip tys
      let ⟨bt, be⟩ ← elabExpr (pl ++ sc) body
      have hc : ctx (pl ++ sc) = tys ++ ctx sc := by rw [ctx_append, ctx_zip (by simpa using hl)]
      pure ⟨.fn tys bt, .lam (hc ▸ be)⟩
    | .block stmts => elabBlock sc pos stmts
    | .case subjects ty clauses => do
      let want ← toTyAt cx pos ty
      match _h : subjects with
      | [s] =>
        let ⟨st, se⟩ ← elabExpr sc s
        let ⟨sh, true, cs⟩ ← elabClauses sc pos st want (fun alt => match alt with
          | [p] => elabPatTop T pos st p
          | _ => fail pos "a clause alternative has a pattern per subject") clauses
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? st sh | fail pos "case is not exhaustive"
        pure ⟨want, .case se cs hc⟩
      | _ =>
        let ⟨sts, ses⟩ ← elabExprs sc subjects
        let ⟨sh, true, cs⟩ ← elabClauses sc pos (.tuple sts) want (fun alt => do
          unless alt.length == sts.length do fail pos "a clause alternative has a pattern per subject"
          let ⟨Δ, ps⟩ ← elabPats T pos sts alt
          if let some n := nodup (Δ.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
          pure ⟨Δ, .tuple ps⟩) clauses
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? (.tuple sts) sh | fail pos "case is not exhaustive"
        pure ⟨want, .case (.tuple ses) cs hc⟩
    | .list item items => do
      let t ← toTyAt cx pos item
      pure ⟨.list t, .list (← elabItems sc t items)⟩
    | .tuple items => do
      let ⟨ts, es⟩ ← elabExprs sc items
      pure ⟨.tuple ts, .tuple es⟩
    | .bin op l r => do
      let ⟨lt, le⟩ ← elabExpr sc l
      let ⟨rt, re⟩ ← elabExpr sc r
      elabBin cx pos op lt le rt re
    | .un op e => do
      let ⟨t, e⟩ ← elabExpr sc e
      match op with
      | "!" => pure ⟨.bool, .not (← coerce cx pos .bool t e)⟩
      | "-" => pure ⟨.int, .neg (← coerce cx pos .int t e)⟩
      | _ => fail pos s!"unknown operator {op}"
termination_by e => (sizeOf e, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

/-- A kept function: `close` builds the closure from the data the function captures, its body elaborated in a scope
of only that data. -/
def elabKept {r : Ty} (sc : Scope) (u : Ty) (src : Typed.Expr (Resolved G) SurfaceTy)
    (close : {Γ' : List Ty} → At → ExprsAt At G (ctx sc) Γ' → (Ty.tuple Γ').isData = true →
      (Ty.tuple Γ').holdsFn = false → ExprAt At G Γ' u → E (ExprAt At G (ctx sc) r)) : E (ExprAt At G (ctx sc) r) := do
  let pos := src.pos
  let ⟨u0, x⟩ ← elabExpr sc src
  let used := usesE 0 (← coerce cx pos u u0 x)
  let bs := sc.zipIdx.filter fun (_, i) => used.contains i
  let sc' : Scope := bs.map (·.1)
  let ⟨u1, x1⟩ ← elabExpr sc' src
  let body ← coerce cx pos u u1 x1
  have hbs : ∀ b ∈ bs, (ctx sc)[b.2]? = some b.1.2
    | (x, i), hb => by
      have := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hb).1
      simp [ctx, List.getElem?_map, this]
  have hc : bs.map (·.1.2) = ctx sc' := by simp [ctx, sc']
  let env := hc ▸ varsAt bs hbs
  if hF : (Ty.tuple (ctx sc')).holdsFn = true then
    if let .mk _ (.var x) := src then
      refuse .keptCapture pos s!"the function kept here is the local function `{x}`, which Lean cannot keep as \
        data: define it at the top level and pass it by name"
    let n := firstHoldingFn sc' (by simpa [Ty.holdsFn] using hF)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a function Lean cannot keep as \
      data: define the function at the top level and call it by name"
  else if hΓ : (Ty.tuple (ctx sc')).isData = true then close pos env hΓ (by simpa using hF) body
  else
    let (n, t) := firstNonData sc' (by simpa [Ty.isData] using hΓ)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a {← showTy T t}, a structure \
      value Lean cannot keep as data: capture only the data the function reads"
termination_by (sizeOf src, 1)
decreasing_by all_goals (apply Prod.Lex.right; omega)

def elabSlot (sc : Scope) (t : Ty) (src : Typed.Expr (Resolved G) SurfaceTy) : E (ExprAt At G (ctx sc) t) := do
  let pos := src.pos
  if let .dsl .closure [u] := t then
    let k ← elabKept sc u src fun site env hΓ hF body =>
      if ht : u.isData = true then pure (.close site env hΓ hF ht body)
      else do refuse .structureValue pos s!"a function the spec keeps has the type {← showTy T u}, which holds a \
        structure value, and a structure value has no constant"
    return ← coerce cx pos t (.dsl .closure [u]) k
  if let .dsl .effectClosure [.fn ps r] := t then
    let k ← elabKept sc (.fn ps r) src fun site env hΓ hF body =>
      if hps : (Ty.tuple ps).isData = true then
        if hr : r.isData = false then pure (.closeEffect site env hΓ hF hps hr body)
        else do fail pos s!"internal: a kept function returning effects returns {← showTy T r}, which is data"
      else do refuse .structureValue pos s!"a function the spec keeps takes {← showTy T (.tuple ps)}, which holds a \
        structure value, and a structure value has no constant"
    return ← coerce cx pos t (.dsl .effectClosure [.fn ps r]) k
  let ⟨u, x⟩ ← elabExpr sc src
  coerce cx pos t u x
termination_by (sizeOf src, 2)
decreasing_by all_goals (apply Prod.Lex.right; omega)

def elabSlots (sc : Scope) (pos : At) : (ts : List Ty) → List (Typed.Expr (Resolved G) SurfaceTy) → E (ExprsAt At G (ctx sc) ts)
  | [], [] => pure .nil
  | t :: ts, e :: es => do pure (.cons (← elabSlot sc t e) (← elabSlots sc pos ts es))
  | _, _ => fail pos "internal: argument count"
termination_by _ es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabPatch (sc : Scope) (pos : At) : (ts : List Ty) → List (Option (Typed.Expr (Resolved G) SurfaceTy)) → E (PatchAt At G (ctx sc) ts)
  | t :: ts, f :: fs => do
    let rest ← elabPatch sc pos ts fs
    match f with
    | some e => pure (.set (← elabSlot sc t e) rest)
    | none => pure (.keep rest)
  | [], [] => pure .nil
  | _, _ => fail pos "internal: field count"
termination_by _ fs => (sizeOf fs, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabExprs (sc : Scope) : List (Typed.Expr (Resolved G) SurfaceTy) → E ((ts : List Ty) × ExprsAt At G (ctx sc) ts)
  | [] => pure ⟨[], .nil⟩
  | e :: es => do
    let ⟨t, x⟩ ← elabExpr sc e
    let ⟨ts, xs⟩ ← elabExprs sc es
    pure ⟨t :: ts, .cons x xs⟩
termination_by es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabItems (sc : Scope) (t : Ty) : List (Typed.Expr (Resolved G) SurfaceTy) → E (ItemsAt At G (ctx sc) t)
  | [] => pure .nil
  | e :: es => do
    let ⟨u, x⟩ ← elabExpr sc e
    pure (.cons (← coerce cx e.pos t u x) (← elabItems sc t es))
termination_by es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabBlock (sc : Scope) (pos : At) : List (Typed.Stmt (Resolved G) SurfaceTy) → E ((t : Ty) × ExprAt At G (ctx sc) t)
  | [] => fail pos "empty block"
  | [.expr e] => elabExpr sc e
  | [.let_ p pat value] => do
    let ⟨t, x⟩ ← elabExpr sc value
    let ⟨_, pat'⟩ ← elabPatTop T p t pat
    let _ ← irrefutable p pat'
    pure ⟨t, x⟩
  | .expr e :: rest => do
    let ⟨t, x⟩ ← elabExpr sc e
    let ⟨r, body⟩ ← elabBlock (("", t) :: sc) pos rest
    pure ⟨r, .let_ x body⟩
  | .let_ p pat value :: rest => do
    let ⟨t, x⟩ ← elabExpr sc value
    match pat with
    | .mk _ (.var n) =>
      let ⟨r, body⟩ ← elabBlock ((n, t) :: sc) pos rest
      pure ⟨r, .let_ x body⟩
    | _ =>
      let ⟨Δ, pat'⟩ ← elabPatTop T p t pat
      let ⟨hc⟩ ← irrefutable p pat'
      let ⟨r, body⟩ ← elabBlock (Δ ++ sc) pos rest
      pure ⟨r, .case x (.cons pat' (ctx_append Δ sc ▸ body) .nil) hc⟩
termination_by stmts => (sizeOf stmts, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def elabClauses (sc : Scope) (pos : At) (st r : Ty)
    (pat : List Typed.Pat → E ((Δ : Scope) × Pat st (ctx Δ))) :
    List (Typed.Clause (Resolved G) SurfaceTy) → E ((sh : List Shape) × (ne : Bool) × ClausesAt At G (ctx sc) st r sh ne)
  | [] => pure ⟨[], _, .nil⟩
  | .mk alts guard body :: rest => do
    let rest ← elabClauses sc pos st r pat rest
    let elabAlt (alt : List Typed.Pat) (rest : (sh : List Shape) × (ne : Bool) × ClausesAt At G (ctx sc) st r sh ne) :
        E ((sh : List Shape) × (ne : Bool) × ClausesAt At G (ctx sc) st r sh ne) := do
      let ⟨Δ, p⟩ ← pat alt
      let ⟨bt, be⟩ ← elabExpr (Δ ++ sc) body
      let be ← coerce cx body.pos r bt be
      let be := ctx_append Δ sc ▸ be
      match guard with
      | none => pure ⟨_, _, .cons p be rest.2.2⟩
      | some g =>
        let ⟨gt, ge⟩ ← elabExpr (Δ ++ sc) g
        let ge ← coerce cx g.pos .bool gt ge
        let ge := ctx_append Δ sc ▸ ge
        pure ⟨_, _, .guarded p ge be rest.2.2⟩
    let bound ← alts.mapM fun alt => do
      let ⟨Δ, _⟩ ← pat alt
      pure ((← (Δ.filter (·.1 != "")).mapM fun (n, t) => do pure (n, ← showTy T t)).mergeSort fun a b => a.1 ≤ b.1)
    if let b :: bs := bound then
      unless bs.all (· == b) do fail pos "alternatives bind different variables"
    else fail pos "a clause has no pattern"
    alts.foldrM elabAlt rest
termination_by cs => (sizeOf cs, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)
end

end Exprs

end Tazuna.Ir.Elab
