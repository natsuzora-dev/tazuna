import Tazuna.Ir.Resolve
import Tazuna.Ir.Table
import Tazuna.Ir.TypedShape
import Tazuna.Ir.Unify

/-! Type inference for the converter's IR: Gleam's Hindley-Milner rules, in the order Gleam applies them, so that Lean
infers every type the source does not write, and the converter infers none. Each node is inferred once, left to right,
binding inference variables as it goes:

- A call's arguments are checked against their parameters in three passes: the plain ones, then lambdas, whose
  parameter types the plain ones may have fixed, then a `use` callback.
- A lambda checked against a function type of its arity takes that type's parameter types.
- `.label` and `.k` need the record's or tuple's type known when they are met.
- A type variable the function does not declare, and a hole, in an annotation is a fresh inference variable, one per
  occurrence; an inference variable nothing binds is `Nil`, as nothing inspects a value of it.

What it returns is `Typed`: the body with Gleam's surface forms desugared and each type settled. -/

namespace Tazuna.Ir.Infer

open Surface (SurfaceTy At)
open Elab (E Failure Placed Sig)
open Unify (ITy Head Subst)

structure St where
  next : Nat
  sub : Subst

abbrev M := StateT St (Except Failure)

def St.empty : St := ⟨0, Subst.empty⟩

def fail {α} (pos : At) (msg : String) : M α := throw ⟨some pos, msg, .converterBug⟩

def refuse {α} (k : Restricted) (pos : At) (msg : String) (h : k.byEngine = true := by decide) : M α :=
  throw ⟨some pos, msg, .restricted k h⟩

def liftE {α} (e : E α) : M α := match e with
  | .ok a => pure a
  | .error f => throw f

def fresh : M ITy := modifyGet fun st => (.mvar st.next, { st with next := st.next + 1 })

def freshMany : (n : Nat) → M {ts : List ITy // ts.length = n}
  | 0 => pure ⟨[], rfl⟩
  | n + 1 => do
    let t ← fresh
    let ⟨ts, h⟩ ← freshMany n
    pure ⟨t :: ts, by simp [h]⟩

def con (n : String) (args : List ITy) : ITy := .app (.con n) args
def fnT (ps : List ITy) (r : ITy) : ITy := .app .fn (r :: ps)
def rigid (n : String) : ITy := .app (.var n) []
def intT : ITy := con "Int" []
def strT : ITy := con "String" []
def boolT : ITy := con "Bool" []

def prune (t : ITy) : M ITy := return t.apply (← get).sub.pairs

/-- The type inference settled on: an inference variable nothing bound is `Nil`. -/
def settled : ITy → SurfaceTy
  | .mvar _ => .con "Nil" []
  | .app (.con n) args => .con n (args.attach.map fun ⟨a, _⟩ => settled a)
  | .app .fn (r :: ps) => .fn (ps.attach.map fun ⟨p, _⟩ => settled p) (settled r)
  | .app .fn [] => .tuple []
  | .app .tuple ts => .tuple (ts.attach.map fun ⟨t, _⟩ => settled t)
  | .app (.var n) _ => .var n

def showSurface : SurfaceTy → String
  | .con n args => applied n (args.attach.map fun ⟨a, _⟩ => showSurface a)
  | .fn ps r => "fn(" ++ ", ".intercalate (ps.attach.map fun ⟨p, _⟩ => showSurface p) ++ ") -> " ++ showSurface r
  | .tuple ts => "#(" ++ ", ".intercalate (ts.attach.map fun ⟨t, _⟩ => showSurface t) ++ ")"
  | .var n => n
  | .hole h => h

def shown (t : ITy) : M String := return showSurface (settled (← prune t))

def unifyAt (pos : At) (want got : ITy) : M Unit := do
  let st ← get
  match Unify.unify st.sub want got with
  | some s => set { st with sub := s }
  | none => fail pos s!"expected {← shown want}, found {← shown got}"

def ofSurface (var : String → M ITy) : SurfaceTy → M ITy
  | .hole _ => fresh
  | .var n => var n
  | .con n args => return con n (← args.attach.mapM fun ⟨a, _⟩ => ofSurface var a)
  | .fn ps r => return fnT (← ps.attach.mapM fun ⟨p, _⟩ => ofSurface var p) (← ofSurface var r)
  | .tuple ts => return .app .tuple (← ts.attach.mapM fun ⟨t, _⟩ => ofSurface var t)

/-- A source annotation: a type variable in `rigid` is the function's own; another, and a hole, is fresh. -/
def annotation (rigidVars : List String) : SurfaceTy → M ITy :=
  ofSurface fun n => if rigidVars.contains n then pure (rigid n) else fresh

/-- A signature's type with its type variables replaced. -/
def instantiate (by_ : List (String × ITy)) : SurfaceTy → M ITy :=
  ofSurface fun n => match by_.lookup n with
    | some t => pure t
    | none => pure (rigid n)

/-- A type of the table as Gleam sees it, its parameters replaced by `args`: a kept function is its function type. -/
def ofTy (T : List TypeDecl) (args : List ITy) (t : Ty) (hw : t.within T.length = true)
    (hp : t.paramsBelow args.length = true) : ITy :=
  match t, hw, hp with
  | .dsl .closure [u], hw, hp | .dsl .effectClosure [u], hw, hp =>
    ofTy T args u (by simpa using hw) (by simpa [Ty.paramsBelow] using hp)
  | t, hw, hp =>
    let parts (us : List Ty) (hu : ∀ u ∈ us, u ∈ t.head.parts) : List ITy :=
      us.attach.map fun ⟨u, h⟩ => ofTy T args u (within_head hw u (hu u h)) (paramsBelow_head hp u (hu u h))
    match _h : t.head with
    | .named n as => con n (parts as fun _ h => by rw [_h]; exact h)
    | .decl i as => con (T[i]'(decl_lt _h hw)).name (parts as fun _ h => by rw [_h]; exact h)
    | .tuple ts => .app .tuple (parts ts fun _ h => by rw [_h]; exact h)
    | .fn ps r => fnT (parts ps fun _ h => by rw [_h]; exact List.mem_cons_of_mem _ h)
        (ofTy T args r (within_head hw r (by rw [_h]; exact List.mem_cons_self))
          (paramsBelow_head hp r (by rw [_h]; exact List.mem_cons_self)))
    | .param k => args[k]'(param_lt _h hp)
termination_by sizeOf t
decreasing_by all_goals first | (simp; omega) | exact Ty.sizeOf_head _ _ (by assumption) | exact Ty.sizeOf_head _ _ (by simp_all [TyHead.parts])

/-- What inference reads besides the body: the type table, the `k` globals before this one by name, and the function's
own type variables. -/
structure Cx (k : Nat) where
  T : List TypeDecl
  table : TableOk T
  prelude : prelude.length ≤ T.length
  sigs : String → Option (Fin k × Sig)
  rigid : List String

variable {k : Nat}

abbrev Scope := List (String × ITy)
abbrev TE (k : Nat) := Typed.Expr (Elab.Ref k) ITy

/-- An inferred expression whose patterns and record updates have an entry per field (`Typed.Expr.Shaped`). -/
abbrev STE (cx : Cx k) := {x : TE k // x.Shaped cx.T}

theorem shapeds_vals {cx : Cx k} (xs : List (STE cx × ITy)) : Typed.Expr.Shapeds cx.T (xs.map (·.1.1)) :=
  Typed.Expr.shapeds_iff.2 fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; exact x.1.2

/-- A global or built-in by name: its value, its type at fresh type arguments, and its parameter labels. -/
def globalValue (cx : Cx k) (pos : At) (n : String) : M (STE cx × ITy × Option (List (Option String))) := do
  if let some p := Prim.byName? n then
    let ⟨targs, h⟩ ← freshMany p.sig.tvars.length
    return (⟨.mk pos (.global (.prim p) targs), trivial⟩,
      ofTy cx.T targs p.ty (Ty.within_mono cx.prelude _ (Prim.ty_ok p).1) (h ▸ (Prim.ty_ok p).2.1), some p.labels)
  let some (i, sig) := cx.sigs n | fail pos s!"unknown global {n}"
  let ⟨targs, _⟩ ← freshMany sig.tvars.length
  return (⟨.mk pos (.global (.global i) targs), trivial⟩, ← instantiate (sig.tvars.zip targs) sig.ty, sig.labels)

/-- The table's declaration named `n`, with what the table guarantees its fields. -/
def tableDecl (cx : Cx k) (n : String) : Option {d : TypeDecl // d.FieldsOk cx.T} :=
  match h : cx.T.find? (·.name == n) with
  | some d => some ⟨d, cx.table.fields d (List.mem_of_find?_eq_some h)⟩
  | none => none

theorem boolDecl_fieldsOk (T : List TypeDecl) : Elab.boolDecl.FieldsOk T := by
  simp [TypeDecl.FieldsOk, Elab.boolDecl]

/-- A variant at fresh type arguments, found by name as `Typed.ctorFields` finds it: the type it builds, its fields'
labels and types, and the declaration and variant they come from. -/
structure VariantAt (cx : Cx k) (type variant : String) where
  ty : ITy
  fields : List (Option String × ITy)
  decl : TypeDecl
  alt : Alt Ty
  found : (type = Elab.boolDecl.name ∧ decl = Elab.boolDecl) ∨
    (type ≠ Elab.boolDecl.name ∧ cx.T.find? (·.name == type) = some decl)
  hv : decl.variants.find? (·.name == variant) = some alt
  len : fields.length = alt.fields.length

theorem VariantAt.ctorFields {cx : Cx k} {type variant : String} (r : VariantAt cx type variant)
    (h : type ≠ Elab.boolDecl.name) : Typed.ctorFields cx.T type variant = some r.alt.fields := by
  rcases r.found with ⟨e, -⟩ | ⟨-, hf⟩
  · exact absurd e h
  · simp [Typed.ctorFields, hf, r.hv]

theorem VariantAt.recordFields {cx : Cx k} {type variant : String} (r : VariantAt cx type variant)
    (h : r.decl.variants.length = 1) : Typed.recordFields cx.T type = some r.alt.fields := by
  have hv := List.mem_of_find?_eq_some r.hv
  match hd : r.decl.variants, h, hv with
  | [w], _, hw =>
    simp only [List.mem_singleton] at hw
    subst hw
    rcases r.found with ⟨-, e⟩ | ⟨-, hf⟩
    · rw [e] at hd; simp [Elab.boolDecl] at hd
    · simp [Typed.recordFields, hf, hd]

/-- A variant at fresh type arguments: the type it builds, and its fields' labels and types. -/
def variantType (cx : Cx k) (pos : At) (type variant : String) : M (VariantAt cx type variant) := do
  let ⟨d, hd, hfound⟩ ← (if hb : type = Elab.boolDecl.name then
      pure ⟨Elab.boolDecl, boolDecl_fieldsOk _, .inl ⟨hb, rfl⟩⟩
    else
      match h : cx.T.find? (·.name == type) with
      | none => fail pos s!"unknown type {type}"
      | some d => pure ⟨d, cx.table.fields d (List.mem_of_find?_eq_some h), .inr ⟨hb, h⟩⟩ :
    M {d : TypeDecl // d.FieldsOk cx.T ∧ ((type = Elab.boolDecl.name ∧ d = Elab.boolDecl) ∨
      (type ≠ Elab.boolDecl.name ∧ cx.T.find? (·.name == type) = some d))})
  match hv : d.variants.find? (·.name == variant) with
  | none => fail pos s!"{d.name} has no variant {variant}"
  | some v =>
    let ⟨targs, hl⟩ ← freshMany d.params.length
    let ok := hd v (List.mem_of_find?_eq_some hv)
    let fields := v.fields.attach.map fun ⟨f, hf⟩ => (f.label, ofTy cx.T targs f.ty (ok f hf).1 (hl ▸ (ok f hf).2.1))
    return { ty := con d.name targs, fields, decl := d, alt := v, found := hfound, hv, len := by simp [fields] }

def lookupScope (sc : Scope) (pos : At) (n : String) : M ITy :=
  match sc.lookup n with
  | some t => pure t
  | none => fail pos s!"unbound variable {n}"

mutual
def inferPat (cx : Cx k) (t : ITy) : Surface.Pat → M ({p : Typed.Pat // p.Shaped cx.T} × Scope)
  | .mk pos node => match node with
    | .discard _ => pure (⟨.mk pos .discard, trivial⟩, [])
    | .var n => pure (⟨.mk pos (.var n), trivial⟩, [(n, t)])
    | .int text => do unifyAt pos intT t; pure (⟨.mk pos (.int text), trivial⟩, [])
    | .str text => do unifyAt pos strT t; pure (⟨.mk pos (.str text), trivial⟩, [])
    | .as p n => do
      let (⟨q, hq⟩, bs) ← inferPat cx t p
      pure (⟨.mk pos (.as q n), hq⟩, bs ++ [(n, t)])
    | .tuple items => do
      let ts := (← freshMany items.length).1
      unifyAt pos (.app .tuple ts) t
      let (⟨qs, hqs⟩, bs) ← inferPats cx pos ts items
      pure (⟨.mk pos (.tuple qs), hqs⟩, bs)
    | .ctor type variant args spread => do
      let r ← variantType cx pos type variant
      unifyAt pos r.ty t
      let placed := args.attach.map fun x => ({ pos := x.1.pos, label := x.1.label, value := x } : Placed _)
      let ⟨slots, hsl⟩ ← liftE (Elab.place pos s!"pattern {variant}" (r.fields.map (·.1)) [] placed [] spread)
      let (⟨qs, hqs, hlen⟩, bs) ← inferFields cx pos args (slots.zip r.fields)
      pure (⟨.mk pos (.ctor type variant qs), fun hb => ⟨r.alt.fields, r.ctorFields hb, by
        rw [hlen, List.length_zip, hsl, List.length_map, r.len, Nat.min_self]⟩, hqs⟩, bs)
termination_by p => (sizeOf p, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferPats (cx : Cx k) (pos : At) : List ITy → (ps : List Surface.Pat) →
    M ({qs : List Typed.Pat // Typed.Pat.Shapeds cx.T qs} × Scope)
  | t :: ts, p :: ps => do
    let (⟨q, hq⟩, bs) ← inferPat cx t p
    let (⟨qs, hqs⟩, bs') ← inferPats cx pos ts ps
    pure (⟨q :: qs, hq, hqs⟩, bs ++ bs')
  | [], [] => pure (⟨[], trivial⟩, [])
  | _, _ => fail pos "a tuple pattern has a pattern per item"
termination_by _ ps => (sizeOf ps, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferFields (cx : Cx k) (pos : At) (args : List Surface.PatArg) :
    (rest : List (Option {a // a ∈ args} × (Option String × ITy))) →
      M ({qs : List Typed.Pat // Typed.Pat.Shapeds cx.T qs ∧ qs.length = rest.length} × Scope)
  | [] => pure (⟨[], trivial, rfl⟩, [])
  | (slot, (_, ft)) :: rest => do
    let (⟨q, hq⟩, bs) ← match slot with
      | some ⟨.pattern _ p, hp⟩ =>
        have := List.sizeOf_lt_of_mem hp
        inferPat cx ft p
      | some ⟨.shorthand p l, _⟩ => pure (⟨.mk p (.var l), trivial⟩, [(l, ft)])
      | none => pure (⟨.mk pos .discard, trivial⟩, [])
    let (⟨qs, hqs, hl⟩, bs') ← inferFields cx pos args rest
    pure (⟨q :: qs, ⟨hq, hqs⟩, by simp [hl]⟩, bs ++ bs')
termination_by rest => (sizeOf args, rest.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp_all; omega)
    | (apply Prod.Lex.right; simp)
end

theorem sizeOf_at_pos (p : At) : 0 < sizeOf p := by cases p; simp; omega

theorem sizeOf_list_pos {α : Type} [SizeOf α] (l : List α) : 0 < sizeOf l := by
  cases l
  · simp
  · simp; omega

inductive Pass where
  | plain | lambda | callback
deriving BEq

/-- The node or block a call's arguments come from, which bounds what inferring them recurses on. -/
abbrev Parent := Surface.Node ⊕ List Surface.Stmt

/-- What fills one parameter of a call. -/
inductive Slot (k : Nat) (T : List TypeDecl) (parent : Parent) where
  | written (e : Surface.Expr) (h : sizeOf e < sizeOf parent)
  | shorthand (pos : At) (label : String)
  | piped (e : TE k) (he : e.Shaped T) (t : ITy)
  | callback (pos : At) (pats : List (Surface.Pat × Option SurfaceTy)) (rest : List Surface.Stmt)
      (h : sizeOf rest + 3 < sizeOf parent)

def Slot.pass {T : List TypeDecl} {parent : Parent} : Slot k T parent → Pass
  | .written (.mk _ (.lam ..)) _ => .lambda
  | .callback .. => .callback
  | _ => .plain

inductive Callee (k : Nat) (T : List TypeDecl) where
  | fn (e : TE k) (he : e.Shaped T) (t : ITy) (what : String) (labels : Option (List (Option String)))
  | ctor (type variant : String) (pos : At)

def argSlots {T : List TypeDecl} (parent : Parent) (args : List Surface.Arg) (h : sizeOf args < sizeOf parent) :
    List (Placed (Slot k T parent)) :=
  args.attach.map fun ⟨a, ha⟩ => match a with
    | .value label v => { pos := v.pos, label, value := .written v (by
        have := List.sizeOf_lt_of_mem ha; simp at this; omega) }
    | .shorthand pos label => { pos, label := some label, value := .shorthand pos label }

/-- Where a capture's hole sits: after the last argument before it. -/
def holePos (pos : At) (before : List Surface.Arg) : At :=
  match before.getLast? with
  | some a => ⟨a.pos.line, a.pos.col + 1⟩
  | none => pos

mutual
def inferExpr (cx : Cx k) (sc : Scope) (hint : Option ITy) : Surface.Expr → M (STE cx × ITy)
  | .mk pos node => match node with
    | .int text => pure (⟨.mk pos (.int text), trivial⟩, intT)
    | .str text => pure (⟨.mk pos (.str text), trivial⟩, strT)
    | .var n => do return (⟨.mk pos (.var n), trivial⟩, ← lookupScope sc pos n)
    | .ref n => do
      let (x, t, _) ← globalValue cx pos n
      pure (x, t)
    | .ctor type variant [] => do
      let r ← variantType cx pos type variant
      if r.fields.isEmpty then return (⟨.mk pos (.ctor type variant r.ty []), trivial⟩, r.ty)
      let names := r.fields.mapIdx fun k _ => s!"${k}"
      let args := names.mapIdx fun j n => (.mk ⟨pos.line, pos.col + j⟩ (.var n) : TE k)
      have hargs : Typed.Expr.Shapeds cx.T args := Typed.Expr.shapeds_iff.2 fun e he => by
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 he
        trivial
      pure (⟨.mk pos (.lam (names.zip (r.fields.map (·.2))) (.mk pos (.ctor type variant r.ty args))), hargs⟩,
        fnT (r.fields.map (·.2)) r.ty)
    | .ctor type variant (a :: as) =>
      inferApply cx sc pos (.inl (.ctor type variant (a :: as))) (.ctor type variant pos)
        (argSlots _ (a :: as) (by simp; omega)) none false
    | .field record label => do
      let (⟨rx, hrx⟩, rt) ← inferExpr cx sc none record
      let .app (.con n) targs ← prune rt | fail pos s!"field {label} of {← shown rt}"
      let some ⟨d, hd⟩ := tableDecl cx n | fail pos s!"field {label} of {n}"
      match hacc : d.accessor label with
      | none =>
        if d.variants.any (·.fields.any (·.label == some label)) then
          refuse .variantField pos s!"{label} is not a field every variant of {d.name} has at the same place; \
            match the variant with case"
        else fail pos s!"{d.name} has no field labelled {label}"
      | some (_, ft) =>
        if hl : targs.length = d.params.length then
          have ok : ft.within cx.T.length = true ∧ ft.paramsBelow d.params.length = true := by
            obtain ⟨v, hv, f, hf, rfl⟩ := TypeDecl.accessor_mem hacc
            exact ⟨(hd v hv f hf).1, (hd v hv f hf).2.1⟩
          return (⟨.mk pos (.field rx label), hrx⟩, ofTy cx.T targs ft ok.1 (hl ▸ ok.2))
        else fail pos s!"field {label} of {← shown rt}: type {d.name} takes {d.params.length} arguments, given \
          {targs.length}"
    | .index tuple k => do
      let (⟨tx, htx⟩, tt) ← inferExpr cx sc none tuple
      let .app .tuple ts ← prune tt | fail pos s!"index {k} of {← shown tt}"
      let some t := ts[k]? | fail pos s!"index {k} of a tuple of {ts.length}"
      pure (⟨.mk pos (.index tx k), htx⟩, t)
    | .update type variant record fields => do
      let r ← variantType cx pos type variant
      if hone : r.decl.variants.length = 1 then
        let (⟨rx, hrx⟩, rt) ← inferExpr cx sc (some r.ty) record
        unifyAt record.pos r.ty rt
        let ⟨given, hgiven⟩ ← inferUpdate cx sc pos variant r.fields fields
        if let some l := Elab.nodup (given.map (·.1)) then fail pos s!"record update sets {l} twice"
        let fs := r.fields.map fun (l, _) => l.bind fun l => given.lookup l
        have hfs : Typed.Expr.ShapedOpts cx.T fs := Typed.Expr.shapedOpts_of fun e he => by
          obtain ⟨⟨l, _⟩, -, hl⟩ := List.mem_map.1 he
          obtain ⟨l', -, hl'⟩ := Option.bind_eq_some_iff.1 hl
          exact hgiven _ (mem_of_lookup hl')
        pure (⟨.mk pos (.update type variant rx fs), ⟨r.alt.fields, r.recordFields hone, by simp [fs, r.len]⟩, hrx, hfs⟩,
          r.ty)
      else fail pos s!"record update on {type}, which has several variants"
    | .call f args => do
      let c ← inferCallee cx sc f
      inferApply cx sc pos (.inl (.call f args)) c (argSlots _ args (by simp; omega)) none false
    | .capture label f before after => do
      let c ← match f with
        | .mk fpos (.ctor type variant []) => pure (Callee.ctor type variant fpos)
        | f => inferCallee cx sc f
      let holeTy ← fresh
      let hp := holePos pos before
      let parent : Parent := .inl (.capture label f before after)
      let slots := argSlots parent before (by simp [parent]; omega) ++
        [{ pos := hp, label, value := .shorthand hp "$" }] ++ argSlots parent after (by simp [parent]; omega)
      let (⟨call, hcall⟩, ct) ← inferApply cx (("$", holeTy) :: sc) pos parent c slots none false
      pure (⟨.mk pos (.lam [("$", holeTy)] call), hcall⟩, fnT [holeTy] ct)
    | .pipe left right => do
      let (⟨lx, hlx⟩, lt) ← inferExpr cx sc none left
      let applyTo (x : STE cx) (t : ITy) : M (STE cx × ITy) := do
        let res ← fresh
        unifyAt pos (fnT [lt] res) t
        pure (⟨.mk pos (.call x.1 [lx]), x.2, hlx, trivial⟩, res)
      match right with
      | .mk rpos (.call f args) =>
        let c ← inferCallee cx sc f
        let inserted ← match c with
          | .fn _ _ t .. => do
            let t ← prune t
            pure (match t with
              | .app .fn (_ :: ps) => ps.length == args.length + 1
              | _ => false)
          | .ctor .. => pure true
        let slots := argSlots (.inl (.call f args)) args (by simp; omega)
        if inserted then inferApply cx sc rpos (.inl (.call f args)) c slots (some (⟨lx, hlx⟩, lt)) false
        else
          let (call, ct) ← inferApply cx sc rpos (.inl (.call f args)) c slots none false
          applyTo call ct
      | right =>
        let (rx, rt) ← inferExpr cx sc none right
        applyTo rx rt
    | .lam params ret body => do
      let hinted ← match hint with
        | some h => do
          match ← prune h with
          | .app .fn (_ :: ps) => pure (if ps.length == params.length then ps.map some else params.map fun _ => none)
          | _ => pure (params.map fun _ => none)
        | none => pure (params.map fun _ => none)
      let ps ← (params.zip hinted).mapM fun (p, h) => match p with
        | .mk n (some a) => do
          let t ← annotation cx.rigid a
          if let some h := h then unifyAt pos h t
          pure (n, t)
        | .mk n none => match h with
          | some h => pure (n, h)
          | none => return (n, ← fresh)
      let (⟨bx, hbx⟩, bt) ← inferExpr cx (ps ++ sc) none body
      if let some a := ret then unifyAt pos (← annotation cx.rigid a) bt
      pure (⟨.mk pos (.lam ps bx), hbx⟩, fnT (ps.map (·.2)) bt)
    | .block stmts => do
      let (⟨ss, hss⟩, t) ← inferBlock cx sc pos stmts
      pure (⟨.mk pos (.block ss), hss⟩, t)
    | .case subjects clauses => do
      let subs ← inferExprs cx sc subjects
      let res ← fresh
      let ⟨cs, hcs⟩ ← inferClauses cx sc pos (subs.map (·.2)) res clauses
      let ss : List (TE k) := subs.map fun x => x.1.1
      pure (⟨.mk pos (.case ss res cs), shapeds_vals subs, hcs⟩, res)
    | .list items => do
      let t ← fresh
      let xs ← checkItems cx sc t items
      let es : List (TE k) := xs.map fun x => x.1
      have hes : Typed.Expr.Shapeds cx.T es := Typed.Expr.shapeds_iff.2 fun e he => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; exact x.2
      pure (⟨.mk pos (.list t es), hes⟩, con "List" [t])
    | .tuple items => do
      let xs ← inferExprs cx sc items
      let es : List (TE k) := xs.map fun x => x.1.1
      have hes : Typed.Expr.Shapeds cx.T es := shapeds_vals xs
      pure (⟨.mk pos (.tuple es), hes⟩, .app .tuple (xs.map (·.2)))
    | .bin op l r => do
      let both (operand result : ITy) : M (STE cx × ITy) := do
        let (⟨lx, hlx⟩, lt) ← inferExpr cx sc (some operand) l
        unifyAt l.pos operand lt
        let (⟨rx, hrx⟩, rt) ← inferExpr cx sc (some operand) r
        unifyAt r.pos operand rt
        pure (⟨.mk pos (.bin op lx rx), hlx, hrx⟩, result)
      match op with
      | "&&" | "||" => both boolT boolT
      | "<" | "<=" | ">" | ">=" => both intT boolT
      | "+" | "-" | "*" | "/" | "%" => both intT intT
      | "<>" => both strT strT
      | "==" | "!=" =>
        let (⟨lx, hlx⟩, lt) ← inferExpr cx sc none l
        let (⟨rx, hrx⟩, rt) ← inferExpr cx sc (some lt) r
        unifyAt r.pos lt rt
        pure (⟨.mk pos (.bin op lx rx), hlx, hrx⟩, boolT)
      | _ => fail pos s!"unknown operator {op}"
    | .un op e => do
      let operand ← match op with
        | "!" => pure boolT
        | "-" => pure intT
        | _ => fail pos s!"unknown operator {op}"
      let (⟨x, hx⟩, t) ← inferExpr cx sc (some operand) e
      unifyAt e.pos operand t
      pure (⟨.mk pos (.un op x), hx⟩, operand)
termination_by e => (sizeOf e, 3)
decreasing_by all_goals (apply Prod.Lex.left; have := sizeOf_at_pos pos; simp_all; try omega)

def inferCallee (cx : Cx k) (sc : Scope) (f : Surface.Expr) : M (Callee k cx.T) :=
  match f with
  | .mk pos (.ref n) => do
    let (⟨x, hx⟩, t, labels) ← globalValue cx pos n
    pure (.fn x hx t n labels)
  | f => do
    let (⟨x, hx⟩, t) ← inferExpr cx sc none f
    pure (.fn x hx t "the function" none)
termination_by (sizeOf f, 4)
decreasing_by all_goals (apply Prod.Lex.right; omega)

/-- A call or constructor of `c` with these slots, each placed at its parameter and checked against it in Gleam's three
passes. -/
def inferApply (cx : Cx k) (sc : Scope) (pos : At) (parent : Parent) (c : Callee k cx.T)
    (slots : List (Placed (Slot k cx.T parent))) (piped : Option (STE cx × ITy)) (through : Bool) : M (STE cx × ITy) := do
  let first : List (Slot k cx.T parent) := match piped with
    | some (x, t) => [.piped x.1 x.2 t]
    | none => []
  let (what, labels, ps, r) ← match c with
    | .ctor type variant cpos => do
      if piped.isSome || through then
        fail cpos s!"{variant} called through a pipe or use: the converter refuses this"
      let r ← variantType cx cpos type variant
      pure (s!"constructor {variant}", r.fields.map (·.1), r.fields.map (·.2), r.ty)
    | .fn _ _ t what labels => do
      match ← prune t with
      | .app .fn (r :: ps) => pure (what, (match labels with
          | some ls => ls
          | none => ps.map fun _ => none), ps, r)
      | t => do
        let ps := (← freshMany (first.length + slots.length)).1
        let r ← fresh
        unifyAt pos (fnT ps r) t
        pure (what, ps.map fun _ => none, ps, r)
  let (callbacks, written) := slots.partition fun s => s.value.pass == .callback
  let ⟨placed, _⟩ ← liftE (Elab.place pos what labels first written (callbacks.map (·.value)) false)
  let pairs := placed.zip ps
  let check (pass : Pass) (done : List (Option (STE cx))) : M (List (Option (STE cx))) :=
    (pairs.zip done).mapM fun ((slot, want), prev) => match slot with
      | some s => if s.pass == pass then return some (← checkSlot cx sc pos parent s want) else pure prev
      | none => fail pos "an argument is missing"
  let done ← check .callback (← check .lambda (← check .plain (pairs.map fun _ => none)))
  let args ← done.mapM fun
    | some x => pure x
    | none => fail pos "an argument is missing"
  let as : List (TE k) := args.map fun x => x.1
  have hargs : Typed.Expr.Shapeds cx.T as := Typed.Expr.shapeds_iff.2 fun e he => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; exact x.2
  match c with
  | .ctor type variant _ => pure (⟨.mk pos (.ctor type variant r as), hargs⟩, r)
  | .fn x hx .. => pure (⟨.mk pos (.call x as), hx, hargs⟩, r)
termination_by (sizeOf parent, 2)
decreasing_by all_goals (apply Prod.Lex.right; omega)

def checkSlot (cx : Cx k) (sc : Scope) (pos : At) (parent : Parent) : Slot k cx.T parent → ITy → M (STE cx)
  | .written e _, want => do
    let (x, t) ← inferExpr cx sc (some want) e
    unifyAt e.pos want t
    pure x
  | .shorthand p l, want => do
    unifyAt p want (← lookupScope sc p l)
    pure ⟨.mk p (.var l), trivial⟩
  | .piped x hx t, want => do
    unifyAt pos want t
    pure ⟨x, hx⟩
  | .callback p pats rest _, want => useCallback cx sc p pats rest want
termination_by _ => (sizeOf parent, 1)
decreasing_by all_goals (apply Prod.Lex.left; assumption)

/-- `use p <- f(..)` and the statements after it: the callback, a lambda whose body is those statements. -/
def useCallback (cx : Cx k) (sc : Scope) (pos : At) (pats : List (Surface.Pat × Option SurfaceTy))
    (rest : List Surface.Stmt) (want : ITy) : M (STE cx) := do
  let (ps, r) ← match ← prune want with
    | .app .fn (r :: ps) => pure (ps, r)
    | t => do
      let ps := (← freshMany pats.length).1
      let r ← fresh
      unifyAt pos (fnT ps r) t
      pure (ps, r)
  unless ps.length == pats.length do fail pos s!"use binds {pats.length} values; the callback takes {ps.length}"
  let mut params : List (String × ITy) := []
  let mut lets : {ls : List (Typed.Stmt (Elab.Ref k) ITy) // Typed.Stmt.Shapeds cx.T ls} := ⟨[], trivial⟩
  let mut bound : Scope := []
  for (((p, ann), t), k) in (pats.zip ps).zipIdx do
    if let some a := ann then unifyAt pos (← annotation cx.rigid a) t
    let (⟨q, hq⟩, bs) ← inferPat cx t p
    bound := bound ++ bs
    match q with
    | .mk _ (.var n) => params := params ++ [(n, t)]
    | .mk _ .discard => params := params ++ [("", t)]
    | _ =>
      let n := s!"use pattern {k}"
      params := params ++ [(n, t)]
      lets := ⟨lets.1 ++ [.let_ pos q (.mk pos (.var n))], Typed.Stmt.shapeds_append (b := [.let_ pos q (.mk pos (.var n))]) lets.2 ⟨hq, trivial, trivial⟩⟩
  let (⟨ss, hss⟩, t) ← inferBlock cx (bound.reverse ++ sc) pos rest
  unifyAt pos r t
  pure ⟨.mk pos (.lam params (.mk pos (.block (lets.1 ++ ss)))), Typed.Stmt.shapeds_append lets.2 hss⟩
termination_by (sizeOf rest + 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; omega)

def inferBlock (cx : Cx k) (sc : Scope) (pos : At) :
    List Surface.Stmt → M ({ss : List (Typed.Stmt (Elab.Ref k) ITy) // Typed.Stmt.Shapeds cx.T ss} × ITy)
  | [] => fail pos "empty block"
  | [.expr e] => do
    let (⟨x, hx⟩, t) ← inferExpr cx sc none e
    pure (⟨[.expr x], hx, trivial⟩, t)
  | .expr e :: rest => do
    let (⟨x, hx⟩, _) ← inferExpr cx sc none e
    let (⟨ss, hss⟩, t) ← inferBlock cx sc pos rest
    pure (⟨.expr x :: ss, hx, hss⟩, t)
  | .let_ p pat ann value :: rest => do
    let (x, t) ← match ann with
      | some a => do
        let at_ ← annotation cx.rigid a
        let (x, t) ← inferExpr cx sc (some at_) value
        unifyAt value.pos at_ t
        pure (x, t)
      | none => inferExpr cx sc none value
    let (⟨q, hq⟩, bs) ← inferPat cx t pat
    if rest.isEmpty then return (⟨[.let_ p q x.1], hq, x.2, trivial⟩, t)
    let (⟨ss, hss⟩, r) ← inferBlock cx (bs.reverse ++ sc) pos rest
    pure (⟨.let_ p q x.1 :: ss, hq, x.2, hss⟩, r)
  | .use p pats (.mk cpos (.call f args)) :: rest => do
    let c ← inferCallee cx sc f
    let parent : Parent := .inr (.use p pats (.mk cpos (.call f args)) :: rest)
    let cb : Placed (Slot k cx.T parent) := { pos := p, label := none, value := .callback p pats rest (by
      have := sizeOf_at_pos p; have := sizeOf_list_pos pats; simp [parent]; omega) }
    let (⟨x, hx⟩, t) ← inferApply cx sc cpos parent c (argSlots parent args (by simp [parent]; omega) ++ [cb]) none true
    pure (⟨[.expr x], hx, trivial⟩, t)
  | .use p pats f :: rest => do
    let c ← inferCallee cx sc f
    let parent : Parent := .inr (.use p pats f :: rest)
    let cb : Placed (Slot k cx.T parent) := { pos := p, label := none, value := .callback p pats rest (by
      have := sizeOf_at_pos p; have := sizeOf_list_pos pats; simp [parent]; omega) }
    let (⟨x, hx⟩, t) ← inferApply cx sc p parent c [cb] none true
    pure (⟨[.expr x], hx, trivial⟩, t)
termination_by stmts => (sizeOf stmts + 2, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferUpdate (cx : Cx k) (sc : Scope) (pos : At) (variant : String) (fieldTys : List (Option String × ITy)) :
    (as : List Surface.Arg) → M {g : List (String × TE k) // ∀ p ∈ g, p.2.Shaped cx.T}
  | [] => pure ⟨[], fun _ h => nomatch h⟩
  | a :: as => do
    let (l, x) ← match a with
      | .value (some l) v => do
        let some (_, want) := fieldTys.find? (·.1 == some l) | fail pos s!"{variant} has no field labelled {l}"
        let (x, t) ← inferExpr cx sc (some want) v
        unifyAt v.pos want t
        pure (l, x)
      | .shorthand p l => do
        let some (_, want) := fieldTys.find? (·.1 == some l) | fail pos s!"{variant} has no field labelled {l}"
        unifyAt p want (← lookupScope sc p l)
        pure (l, (⟨.mk p (.var l), trivial⟩ : STE cx))
      | .value none v => fail v.pos "a record update field needs a label"
    let ⟨rest, hrest⟩ ← inferUpdate cx sc pos variant fieldTys as
    return ⟨(l, x.1) :: rest, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact x.2
      · exact hrest p hp⟩
termination_by as => (sizeOf as, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferExprs (cx : Cx k) (sc : Scope) : List Surface.Expr → M (List (STE cx × ITy))
  | [] => pure []
  | e :: es => return (← inferExpr cx sc none e) :: (← inferExprs cx sc es)
termination_by es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def checkItems (cx : Cx k) (sc : Scope) (t : ITy) : List Surface.Expr → M (List (STE cx))
  | [] => pure []
  | e :: es => do
    let (x, u) ← inferExpr cx sc (some t) e
    unifyAt e.pos t u
    return x :: (← checkItems cx sc t es)
termination_by es => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferClauses (cx : Cx k) (sc : Scope) (pos : At) (subjects : List ITy) (res : ITy) :
    List Surface.Clause → M {cs : List (Typed.Clause (Elab.Ref k) ITy) // Typed.Clause.Shapeds cx.T cs}
  | [] => pure ⟨[], trivial⟩
  | .mk alts guard body :: rest => do
    let alts' ← alts.mapM fun alt => do
      unless alt.length == subjects.length do fail pos "a clause alternative has a pattern per subject"
      (alt.zip subjects).mapM fun (p, t) => inferPat cx t p
    let bound : Scope := match alts' with
      | first :: _ => first.flatMap (·.2)
      | [] => []
    let inner := bound.reverse ++ sc
    have halts : ∀ alt ∈ alts'.map (·.map (·.1.1)), Typed.Pat.Shapeds cx.T alt := fun alt halt => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 halt
      exact Typed.Pat.shapeds_iff.2 fun q hq => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq; exact x.1.2
    let (⟨bx, hbx⟩, bt) ← (match guard with
      | some g => do
        let (⟨gx, hgx⟩, gt) ← inferExpr cx inner (some boolT) g
        unifyAt g.pos boolT gt
        let (⟨bx, hbx⟩, bt) ← inferExpr cx inner (some res) body
        unifyAt body.pos res bt
        let ⟨cs, hcs⟩ ← inferClauses cx sc pos subjects res rest
        pure (⟨.mk (alts'.map (·.map (·.1.1))) (some gx) bx :: cs, halts, hgx, hbx, hcs⟩, bt)
      | none => do
        let (⟨bx, hbx⟩, bt) ← inferExpr cx inner (some res) body
        unifyAt body.pos res bt
        let ⟨cs, hcs⟩ ← inferClauses cx sc pos subjects res rest
        pure (⟨.mk (alts'.map (·.map (·.1.1))) none bx :: cs, halts, hbx, hcs⟩, bt) :
      M ({cs : List (Typed.Clause (Elab.Ref k) ITy) // Typed.Clause.Shapeds cx.T cs} × ITy))
    let _ := bt
    return ⟨bx, hbx⟩
termination_by cs => (sizeOf cs, 3)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)
end

/-- A global's body with every node typed, at the global's own type variables. -/
def settle {cx : Cx k} (e : STE cx) : M {x : Typed.Expr (Elab.Ref k) SurfaceTy // x.Shaped cx.T} := do
  let σ := (← get).sub.pairs
  return ⟨e.1.map fun t => settled (t.apply σ), (Typed.Expr.shaped_map _ e.1).2 e.2⟩

/-- A function's body, its parameters at their written types. -/
def function (cx : Cx k) (params : List (String × SurfaceTy)) (ret : SurfaceTy) (body : Surface.Expr) :
    E {x : Typed.Expr (Elab.Ref k) SurfaceTy // x.Shaped cx.T} :=
  let run : M {x : Typed.Expr (Elab.Ref k) SurfaceTy // x.Shaped cx.T} := do
    let sc ← params.mapM fun (n, t) => do return (n, ← ofSurface (fun v => pure (rigid v)) t)
    let (x, t) ← inferExpr cx sc none body
    unifyAt body.pos (← ofSurface (fun v => pure (rigid v)) ret) t
    settle x
  (run.run' St.empty)

/-- A constant's value, checked against its annotation, or typed by it when the constant has none: then its type must
leave nothing open, as a constant's type has no type variable. -/
def constant (cx : Cx k) (pos : At) (annotation : Option SurfaceTy) (value : Surface.Expr) :
    E ({x : Typed.Expr (Elab.Ref k) SurfaceTy // x.Shaped cx.T} × SurfaceTy) :=
  let run : M ({x : Typed.Expr (Elab.Ref k) SurfaceTy // x.Shaped cx.T} × SurfaceTy) := do
    let want ← annotation.mapM (ofSurface fun v => pure (rigid v))
    let (x, t) ← inferExpr cx [] want value
    if let some w := want then unifyAt value.pos w t
    let t ← prune t
    unless (ITy.metas t).isEmpty do refuse .annotationNeeded pos "annotate the constant's type: its value leaves it open"
    return (← settle x, settled t)
  (run.run' St.empty)

end Tazuna.Ir.Infer
