import Tazuna.Ir.InferBase

/-! Type inference for the converter's IR: Gleam's Hindley-Milner rules, in the order Gleam applies them, so that Lean
infers every type the source does not write, and the converter infers none. Each node is inferred once, left to right,
binding inference variables as it goes:

- A call's arguments are checked against their parameters in three passes: the plain ones, then lambdas, whose
  parameter types the plain ones may have fixed, then a `use` callback.
- A lambda checked against a function type of its arity takes that type's parameter types.
- `.label` and `.k` need the record's or tuple's type known when they are met.
- A type variable the function does not declare, and a hole, in an annotation is a fresh inference variable, one per
  occurrence; an inference variable nothing binds is `Nil`, as nothing inspects a value of it.

What it returns is `Typed`: the body with Gleam's surface forms desugared and each type settled, with the typing
(`Typed.HasTy`) its settled types have. -/

namespace Tazuna.Ir.Infer

open Surface (SurfaceTy At)
open Elab (E Failure Placed Sig)
open Unify (ITy Head Subst Ext)
open Typed (Sc surfOf? surfOfs?)

mutual
/-- A type of the table as Gleam sees it, its parameters replaced by `args`: a kept function is its function type. -/
def ofTy (T : List TypeDecl) (args : List ITy) : (t : Ty) → t.within T.length = true →
    t.paramsBelow args.length = true → ITy
  | .int, _, _ => intT
  | .str, _, _ => strT
  | .bool, _, _ => boolT
  | .list t, hw, hp => con "List" [ofTy T args t (by simpa using hw) (by simpa [Ty.paramsBelow] using hp)]
  | .adt i as _, hw, hp =>
    con (T[i]'(Ty.within_adt.1 hw).1).name (ofTys T args as (Ty.within_adt.1 hw).2.1
      (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact Ty.paramsBelows_iff.1 hp.1))
  | .dsl .closure [u], hw, hp => ofTy T args u (Ty.within_dsl.1 hw u (by simp)) (by simpa [Ty.paramsBelow] using hp)
  | .dsl .effectClosure [u], hw, hp =>
    ofTy T args u (Ty.within_dsl.1 hw u (by simp)) (by simpa [Ty.paramsBelow] using hp)
  | .dsl k as, hw, hp => con (DslModule.tazuna.name ++ "." ++ k.name) (ofTys T args as (Ty.within_dsl.1 hw)
      (by simpa [Ty.paramsBelow] using hp))
  | .bag a, hw, hp => con Opaque.bag.type.qualified [ofTy T args a (by simpa using hw) (by simpa [Ty.paramsBelow] using hp)]
  | .table k v, hw, hp =>
    con Opaque.table.type.qualified [ofTy T args k (Ty.within_table.1 hw).1 (by
        simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.1),
      ofTy T args v (Ty.within_table.1 hw).2 (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.2)]
  | .point .day, _, _ => con Opaque.date.type.qualified []
  | .point .ms, _, _ => con Opaque.instant.type.qualified []
  | .span, _, _ => con Opaque.duration.type.qualified []
  | .id, _, _ => con Opaque.id.type.qualified []
  | .tuple ts, hw, hp => .app .tuple (ofTys T args ts (Ty.within_tuple.1 hw) (by simpa [Ty.paramsBelow] using hp))
  | .fn ps r, hw, hp =>
    fnT (ofTys T args ps (Ty.within_fn.1 hw).1 (by
        simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact Ty.paramsBelows_iff.1 hp.1))
      (ofTy T args r (Ty.within_fn.1 hw).2 (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.2))
  | .param k, _, hp => args[k]'(by simpa [Ty.paramsBelow] using hp)
def ofTys (T : List TypeDecl) (args : List ITy) : (ts : List Ty) → (∀ t ∈ ts, t.within T.length = true) →
    (∀ t ∈ ts, t.paramsBelow args.length = true) → List ITy
  | [], _, _ => []
  | t :: ts, hw, hp => ofTy T args t (hw t List.mem_cons_self) (hp t List.mem_cons_self) ::
      ofTys T args ts (fun u hu => hw u (List.mem_cons_of_mem _ hu)) (fun u hu => hp u (List.mem_cons_of_mem _ hu))
end

mutual
/-- A table type inference reads settles to the type `Typed.surfOf?` writes from the settled arguments. -/
theorem surfOf_ofTy (T : List TypeDecl) (args : List ITy) (σ : List (Nat × ITy)) : (t : Ty) →
    (hw : t.within T.length = true) → (hp : t.paramsBelow args.length = true) →
    surfOf? T (args.map (Sg σ)) t = some (Sg σ (ofTy T args t hw hp))
  | .int, _, _ | .str, _, _ | .bool, _, _ | .point .day, _, _ | .point .ms, _, _ | .span, _, _ | .id, _, _ => by
    simp [surfOf?, ofTy, intT, strT, boolT]
  | .list t, hw, hp => by
    have := surfOf_ofTy T args σ t (by simpa using hw) (by simpa [Ty.paramsBelow] using hp)
    simp [surfOf?, ofTy, this]
  | .bag t, hw, hp => by
    have := surfOf_ofTy T args σ t (by simpa using hw) (by simpa [Ty.paramsBelow] using hp)
    simp [surfOf?, ofTy, this]
  | .table k v, hw, hp => by
    simp only [Ty.paramsBelow, Bool.and_eq_true] at hp
    have h1 := surfOf_ofTy T args σ k (Ty.within_table.1 hw).1 hp.1
    have h2 := surfOf_ofTy T args σ v (Ty.within_table.1 hw).2 hp.2
    simp [surfOf?, ofTy, h1, h2]
  | .adt i as _, hw, hp => by
    have hp' := hp
    simp only [Ty.paramsBelow, Bool.and_eq_true] at hp'
    have h := surfOfs_ofTys T args σ as (Ty.within_adt.1 hw).2.1 (Ty.paramsBelows_iff.1 hp'.1)
    simp [surfOf?, ofTy, List.getElem?_eq_getElem (Ty.within_adt.1 hw).1, h]
  | .dsl .closure [u], hw, hp => by
    simp only [surfOf?, ofTy]; exact surfOf_ofTy T args σ u _ _
  | .dsl .effectClosure [u], hw, hp => by
    simp only [surfOf?, ofTy]; exact surfOf_ofTy T args σ u _ _
  | .dsl .closure [], hw, hp | .dsl .effectClosure [], hw, hp => by simp [surfOf?, ofTy, surfOfs?, ofTys]
  | .dsl .closure (a :: b :: as), hw, hp | .dsl .effectClosure (a :: b :: as), hw, hp => by
    have h := surfOfs_ofTys T args σ (a :: b :: as) (Ty.within_dsl.1 hw) (by simpa [Ty.paramsBelow] using hp)
    simp only [surfOf?, ofTy]; rw [h]; simp
  | .dsl .spec as, hw, hp | .dsl .service as, hw, hp | .dsl .command as, hw, hp | .dsl .query as, hw, hp
  | .dsl .callers as, hw, hp | .dsl .machine as, hw, hp | .dsl .firing as, hw, hp | .dsl .reaction as, hw, hp
  | .dsl .external as, hw, hp | .dsl .externalCommand as, hw, hp | .dsl .externalQuery as, hw, hp
  | .dsl .source as, hw, hp | .dsl .declared as, hw, hp | .dsl .effect as, hw, hp | .dsl .subscription as, hw, hp
  | .dsl .model as, hw, hp | .dsl .scope as, hw, hp | .dsl .values as, hw, hp | .dsl .domain as, hw, hp
  | .dsl .budget as, hw, hp | .dsl .bounds as, hw, hp | .dsl .bound as, hw, hp | .dsl .collection as, hw, hp
  | .dsl .response as, hw, hp | .dsl .scenario as, hw, hp | .dsl .step as, hw, hp | .dsl .requester as, hw, hp
  | .dsl .fresh as, hw, hp | .dsl .anyService as, hw, hp | .dsl .anyMachine as, hw, hp | .dsl .timers as, hw, hp
  | .dsl .inputKind as, hw, hp | .dsl .explore as, hw, hp | .dsl .search as, hw, hp | .dsl .rule as, hw, hp => by
    have h := surfOfs_ofTys T args σ as (Ty.within_dsl.1 hw) (by simpa [Ty.paramsBelow] using hp)
    simp only [surfOf?, ofTy]; rw [h]; simp
  | .tuple ts, hw, hp => by
    have h := surfOfs_ofTys T args σ ts (Ty.within_tuple.1 hw) (by simpa [Ty.paramsBelow] using hp)
    simp only [surfOf?, ofTy]; rw [h]; simp
  | .fn ps r, hw, hp => by
    have hp' := hp
    simp only [Ty.paramsBelow, Bool.and_eq_true] at hp'
    have h1 := surfOfs_ofTys T args σ ps (Ty.within_fn.1 hw).1 (Ty.paramsBelows_iff.1 hp'.1)
    have h2 := surfOf_ofTy T args σ r (Ty.within_fn.1 hw).2 hp'.2
    simp only [surfOf?, ofTy]; rw [h1, h2]; simp
  | .param k, hw, hp => by
    have hk : k < args.length := by simpa [Ty.paramsBelow] using hp
    simp [surfOf?, ofTy, List.getElem?_eq_getElem hk]
theorem surfOfs_ofTys (T : List TypeDecl) (args : List ITy) (σ : List (Nat × ITy)) : (ts : List Ty) →
    (hw : ∀ t ∈ ts, t.within T.length = true) → (hp : ∀ t ∈ ts, t.paramsBelow args.length = true) →
    surfOfs? T (args.map (Sg σ)) ts = some ((ofTys T args ts hw hp).map (Sg σ))
  | [], _, _ => rfl
  | t :: ts, hw, hp => by
    have h1 := surfOf_ofTy T args σ t (hw t List.mem_cons_self) (hp t List.mem_cons_self)
    have h2 := surfOfs_ofTys T args σ ts (fun u hu => hw u (List.mem_cons_of_mem _ hu))
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    simp [surfOfs?, ofTys, h1, h2]
end

theorem length_ofTys (T : List TypeDecl) (args : List ITy) : (ts : List Ty) → (hw : ∀ t ∈ ts, t.within T.length = true) →
    (hp : ∀ t ∈ ts, t.paramsBelow args.length = true) → (ofTys T args ts hw hp).length = ts.length
  | [], _, _ => rfl
  | _ :: ts, _, _ => by simp [ofTys, length_ofTys T args ts]

/-- What inference reads besides the body: the type table, the `k` globals before this one by name and by position,
and the function's own type variables. -/
structure Cx (k : Nat) where
  T : List TypeDecl
  table : TableOk T
  prelude : prelude.length ≤ T.length
  sigs : String → Option (Fin k × Sig)
  /-- The signature of each global before this one, by position; `none` where a constant failed. -/
  sigAt : Fin k → Option Sig
  sigs_at : ∀ n i sig, sigs n = some (i, sig) → sigAt i = some sig
  rigid : List String

variable {k : Nat}

abbrev Scope := List (String × ITy)
abbrev TE (k : Nat) := Typed.Expr (Elab.Ref k) ITy

/-- The type a reference has at its type arguments, as inference reads it: a built-in's, or a global's signature with
its type variables replaced. -/
abbrev refTy (cx : Cx k) : Elab.Ref k → List SurfaceTy → SurfaceTy → Prop := Typed.refO cx.T cx.sigAt

/-- The typing of an inferred expression at `t` where `sc` binds its variables, as every substitution `σ` settles
them. -/
abbrev Typing (cx : Cx k) (σ : List (Nat × ITy)) (sc : Scope) (x : TE k) (t : ITy) : Prop :=
  Typed.HasTy cx.T (refTy cx) (scS σ sc) (x.map (Sg σ)) (Sg σ t)

/-- An inferred expression: its type, what `Typed.Expr.Shaped` asks, and its typing in every refinement of `s`. -/
structure ExprRes (cx : Cx k) (sc : Scope) (s : St) where
  x : TE k
  t : ITy
  shaped : x.Shaped cx.T
  typed : Holds s.sub fun σ => Typing cx σ sc x t

def ExprRes.lift {cx : Cx k} {sc : Scope} {a b : St} (h : Ext a.sub b.sub) (r : ExprRes cx sc a) : ExprRes cx sc b :=
  { r with typed := r.typed.mono h }

/-- A global or built-in by name: its value, its type at fresh type arguments, and its parameter labels, as many as a
function type it has takes. -/
structure GlobalRes (cx : Cx k) (sc : Scope) (s : St) where
  res : ExprRes cx sc s
  labels : Option (List (Option String))
  arity : ∀ ls, labels = some ls → ∃ ys, res.t = .app .fn ys ∧ ys.length = ls.length + 1

def globalValue (cx : Cx k) (sc : Scope) (pos : At) (n : String) (s : St) : IM s (GlobalRes cx sc) :=
  if let some p := Prim.byName? n then
    let f := freshMany p.sig.tvars.length s
    have hw := Ty.within_mono cx.prelude _ (Prim.ty_ok p).1
    have hp : p.ty.paramsBelow f.val.1.length = true := by rw [f.val.2]; exact (Prim.ty_ok p).2.1
    pure ⟨f.st, f.ext, ⟨⟨.mk pos (.global (.prim p) f.val.1), ofTy cx.T f.val.1 p.ty hw hp, trivial,
      fun s' _ => surfOf_ofTy cx.T f.val.1 s'.pairs p.ty hw hp⟩, some p.labels, fun ls hls => by
        cases hls
        refine ⟨_, rfl, ?_⟩
        rw [List.length_cons, length_ofTys, List.length_map, Prim.labels, List.length_map]⟩⟩
  else match hs : cx.sigs n with
  | none => fail pos s!"unknown global {n}"
  | some (i, sig) =>
    let f := freshMany sig.tvars.length s
    let o := instantiate (sig.tvars.zip f.val.1) sig.ty f.st
    pure ⟨o.st, f.ext.trans o.ext, ⟨⟨.mk pos (.global (.global i) f.val.1), o.val, trivial, fun s' _ =>
      ⟨sig, cx.sigs_at n i sig hs, by
        have := instantiate_inst (sig.tvars.zip f.val.1) s'.pairs sig.ty f.st
        rw [List.zip_map_right]
        exact this⟩⟩, sig.labels, fun ls hls => by
        obtain ⟨ps, r, hty, hl⟩ := sig.labelsOk ls hls
        let v : String → Option ITy := fun n => some (match (sig.tvars.zip f.val.1).lookup n with
          | some t => t
          | none => rigid n)
        refine ⟨(ofSurface v r (ofSurfaces v ps f.st).st).val :: (ofSurfaces v ps f.st).val, ?_, ?_⟩
        · show (ofSurface v sig.ty f.st).val = _
          rw [hty]; rfl
        · rw [List.length_cons, length_ofSurfaces, hl]⟩⟩

/-- The table's declaration named `n`, with what the table guarantees its fields. -/
def tableDecl (cx : Cx k) (n : String) : Option {d : TypeDecl // d.FieldsOk cx.T ∧ cx.T.find? (·.name == n) = some d} :=
  if h : (cx.T.find? (·.name == n)).isSome then
    some ⟨(cx.T.find? (·.name == n)).get h, cx.table.fields _ (List.mem_of_find?_eq_some (Option.some_get h).symm),
      (Option.some_get h).symm⟩
  else none

theorem boolDecl_fieldsOk (T : List TypeDecl) : Elab.boolDecl.FieldsOk T := by
  simp [TypeDecl.FieldsOk, Elab.boolDecl]

/-- A variant at fresh type arguments, found by name as `Typed.ctorFields` finds it: the type it builds, its fields'
labels and types, and the declaration and variant they come from. -/
structure VariantAt (cx : Cx k) (type variant : String) where
  ty : ITy
  fields : List (Option String × ITy)
  decl : TypeDecl
  alt : Alt Ty
  targs : List ITy
  found : Typed.Found cx.T type decl
  hv : decl.variants.find? (·.name == variant) = some alt
  len : fields.length = alt.fields.length
  hty : ty = con decl.name targs
  hargs : targs.length = decl.params.length
  typed : ∀ σ, surfOfs? cx.T (targs.map (Sg σ)) alt.tys = some (fields.map fun f => Sg σ f.2)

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

theorem VariantAt.variantOf {cx : Cx k} {type variant : String} (r : VariantAt cx type variant)
    (σ : List (Nat × ITy)) :
    Typed.VariantOf cx.T type variant (r.targs.map (Sg σ)) (Sg σ r.ty) (r.fields.map fun f => Sg σ f.2) :=
  ⟨r.decl, r.alt, r.found, r.hv, by simp [r.hargs], by rw [r.hty, Sg_con], r.typed σ⟩

theorem VariantAt.recordOf {cx : Cx k} {type variant : String} (r : VariantAt cx type variant)
    (h : r.decl.variants.length = 1) (σ : List (Nat × ITy)) :
    Typed.RecordOf cx.T type variant (r.targs.map (Sg σ)) (Sg σ r.ty) (r.fields.map fun f => Sg σ f.2) := by
  have hv := List.mem_of_find?_eq_some r.hv
  have hname : r.alt.name = variant := by simpa using List.find?_some r.hv
  refine ⟨r.decl, r.alt, r.found, ?_, hname, by simp [r.hargs], by rw [r.hty, Sg_con], r.typed σ⟩
  match hd : r.decl.variants, h, hv with
  | [w], _, hw => simp only [List.mem_singleton] at hw; rw [hw]

/-- A variant at fresh type arguments: the type it builds, and its fields' labels and types. -/
def variantType (cx : Cx k) (pos : At) (type variant : String) (s : St) : IM s fun _ => VariantAt cx type variant := do
  let ⟨d, hd, hfound⟩ ← (if hb : type = Elab.boolDecl.name then
      pure ⟨Elab.boolDecl, boolDecl_fieldsOk _, .inl ⟨hb, rfl⟩⟩
    else
      match h : cx.T.find? (·.name == type) with
      | none => fail pos s!"unknown type {type}"
      | some d => pure ⟨d, cx.table.fields d (List.mem_of_find?_eq_some h), .inr ⟨hb, h⟩⟩ :
    Except Failure {d : TypeDecl // d.FieldsOk cx.T ∧ Typed.Found cx.T type d})
  match hv : d.variants.find? (·.name == variant) with
  | none => fail pos s!"{d.name} has no variant {variant}"
  | some v =>
    let f := freshMany d.params.length s
    let ok := hd v (List.mem_of_find?_eq_some hv)
    have hfs : ∀ fd ∈ v.fields, fd.ty.within cx.T.length = true ∧ fd.ty.paramsBelow f.val.1.length = true :=
      fun fd hf => ⟨(ok fd hf).1, by rw [f.val.2]; exact (ok fd hf).2.1⟩
    let fields : List (Option String × ITy) :=
      v.fields.attach.map fun ⟨fd, hf⟩ => (fd.label, ofTy cx.T f.val.1 fd.ty (hfs fd hf).1 (hfs fd hf).2)
    have typed : ∀ σ, surfOfs? cx.T (f.val.1.map (Sg σ)) v.tys = some (fields.map fun x => Sg σ x.2) := fun σ => by
      have key : ∀ (fs : List (Field Ty)) (hfs : ∀ fd ∈ fs, fd.ty.within cx.T.length = true ∧
          fd.ty.paramsBelow f.val.1.length = true),
          surfOfs? cx.T (f.val.1.map (Sg σ)) (fs.map Field.ty) =
            some ((fs.attach.map fun ⟨fd, hf⟩ => (fd.label, ofTy cx.T f.val.1 fd.ty (hfs fd hf).1
              (hfs fd hf).2)).map fun x => Sg σ x.2) := by
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons fd fs ih =>
          have h1 := surfOf_ofTy cx.T f.val.1 σ fd.ty (hfs fd List.mem_cons_self).1 (hfs fd List.mem_cons_self).2
          have h2 := ih fun x hx => hfs x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, surfOfs?, h1, h2, List.attach_cons, List.map_map, Function.comp_def]
          simp
      exact key v.fields hfs
    pure ⟨f.st, f.ext, ⟨con d.name f.val.1, fields, d, v, f.val.1, hfound, hv, by simp [fields], rfl, f.val.2, typed⟩⟩

def lookupScope (sc : Scope) (pos : At) (n : String) : Except Failure {t : ITy // sc.lookup n = some t} :=
  if h : (sc.lookup n).isSome then pure ⟨(sc.lookup n).get h, by simp⟩
  else fail pos s!"unbound variable {n}"

/-- A pattern inferred against `t`: the scope it binds, what `Typed.Pat.Shaped` asks, and its typing in every
refinement of `s`. -/
structure PatRes (cx : Cx k) (t : ITy) (s : St) where
  p : Typed.Pat
  bs : Scope
  shaped : p.Shaped cx.T
  typed : Holds s.sub fun σ => Typed.PatTy cx.T (Sg σ t) p (scS σ bs)

def PatRes.lift {cx : Cx k} {t : ITy} {a b : St} (h : Ext a.sub b.sub) (r : PatRes cx t a) : PatRes cx t b :=
  { r with typed := r.typed.mono h }

/-- Patterns inferred against `ts`, one each. -/
structure PatsRes (cx : Cx k) (ts : List ITy) (s : St) where
  ps : List Typed.Pat
  bs : Scope
  shaped : Typed.Pat.Shapeds cx.T ps
  len : ps.length = ts.length
  typed : Holds s.sub fun σ => Typed.PatsTy cx.T (ts.map (Sg σ)) ps (scS σ bs)

def PatsRes.lift {cx : Cx k} {ts : List ITy} {a b : St} (h : Ext a.sub b.sub) (r : PatsRes cx ts a) :
    PatsRes cx ts b :=
  { r with typed := r.typed.mono h }

mutual
def inferPat (cx : Cx k) (t : ITy) (s : St) : Surface.Pat → IM s (PatRes cx t)
  | .mk pos node => match node with
    | .discard _ => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos .discard, [], trivial, Holds.all _ fun _ => rfl⟩⟩
    | .var n => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos (.var n), [(n, t)], trivial, Holds.all _ fun _ => rfl⟩⟩
    | .int text => do
      let ⟨s1, e1, ⟨h⟩⟩ ← unifyAt pos intT t s
      pure ⟨s1, e1, ⟨.mk pos (.int text), [], trivial, fun s' e => ⟨by rw [← h s' e]; simp [intT], rfl⟩⟩⟩
    | .str text => do
      let ⟨s1, e1, ⟨h⟩⟩ ← unifyAt pos strT t s
      pure ⟨s1, e1, ⟨.mk pos (.str text), [], trivial, fun s' e => ⟨by rw [← h s' e]; simp [strT], rfl⟩⟩⟩
    | .as p n => do
      let ⟨s1, e1, r⟩ ← inferPat cx t s p
      pure ⟨s1, e1, ⟨.mk pos (.as r.p n), r.bs ++ [(n, t)], r.shaped, fun s' e =>
        ⟨scS s'.pairs r.bs, r.typed s' e, by simp⟩⟩⟩
    | .tuple items => do
      let f := freshMany items.length s
      let ⟨s2, e2, ⟨h⟩⟩ ← unifyAt pos (.app .tuple f.val.1) t f.st
      let ⟨s3, e3, r⟩ ← inferPats cx pos s2 f.val.1 items
      pure ⟨s3, f.ext.trans (e2.trans e3), ⟨.mk pos (.tuple r.ps), r.bs, r.shaped, fun s' e =>
        ⟨f.val.1.map (Sg s'.pairs), by rw [← h s' (e3.trans e), Sg_tuple], r.typed s' e⟩⟩⟩
    | .ctor type variant args spread => do
      let ⟨s1, e1, r⟩ ← variantType cx pos type variant s
      let ⟨s2, e2, ⟨h⟩⟩ ← unifyAt pos r.ty t s1
      let placed := args.attach.map fun x => ({ pos := x.1.pos, label := x.1.label, value := x } : Placed _)
      let ⟨slots, hsl⟩ ← Elab.place pos s!"pattern {variant}" (r.fields.map (·.1)) [] placed [] spread
      let ⟨s3, e3, fr⟩ ← inferFields cx pos args s2 (slots.zip r.fields)
      have hzip : (slots.zip r.fields).map (·.2.2) = r.fields.map (·.2) := by
        have := List.map_snd_zip (l₁ := slots) (l₂ := r.fields) (by simp [hsl])
        rw [show (fun x : Option {a // a ∈ args} × (Option String × ITy) => x.2.2) = (fun y => y.2) ∘ Prod.snd from rfl,
          ← List.map_map, this]
      pure ⟨s3, e1.trans (e2.trans e3), ⟨.mk pos (.ctor type variant fr.ps), fr.bs,
        ⟨fun hb => ⟨r.alt.fields, r.ctorFields hb,
          by rw [fr.len, List.length_map, List.length_zip, hsl, List.length_map, r.len, Nat.min_self]⟩, fr.shaped⟩,
        fun s' e => ⟨r.targs.map (Sg s'.pairs), r.fields.map fun f => Sg s'.pairs f.2,
          h s' (e3.trans e) ▸ r.variantOf s'.pairs, by
            have hts : List.map (Sg s'.pairs) (List.map (·.2.2) (slots.zip r.fields)) =
                r.fields.map fun f => Sg s'.pairs f.2 := by rw [hzip, List.map_map]; rfl
            have := fr.typed s' e
            dsimp only at this
            rw [hts] at this
            exact this⟩⟩⟩
termination_by p => (sizeOf p, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferPats (cx : Cx k) (pos : At) (s : St) : (ts : List ITy) → (ps : List Surface.Pat) → IM s (PatsRes cx ts)
  | t :: ts, p :: ps => do
    let ⟨s1, e1, r⟩ ← inferPat cx t s p
    let ⟨s2, e2, rs⟩ ← inferPats cx pos s1 ts ps
    pure ⟨s2, e1.trans e2, ⟨r.p :: rs.ps, r.bs ++ rs.bs, ⟨r.shaped, rs.shaped⟩, by simp [rs.len], fun s' e =>
      ⟨scS s'.pairs r.bs, scS s'.pairs rs.bs, r.typed s' (e2.trans e), rs.typed s' e, by simp⟩⟩⟩
  | [], [] => pure ⟨s, Unify.Ext.refl _, ⟨[], [], trivial, rfl, Holds.all _ fun _ => rfl⟩⟩
  | _, _ => fail pos "a tuple pattern has a pattern per item"
termination_by _ ps => (sizeOf ps, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferFields (cx : Cx k) (pos : At) (args : List Surface.PatArg) (s : St) :
    (rest : List (Option {a // a ∈ args} × (Option String × ITy))) → IM s (PatsRes cx (rest.map (·.2.2)))
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], [], trivial, rfl, Holds.all _ fun _ => rfl⟩⟩
  | (slot, (_, ft)) :: rest => do
    let ⟨s1, e1, r⟩ ← (match slot with
      | some ⟨.pattern _ p, hp⟩ =>
        have := List.sizeOf_lt_of_mem hp
        inferPat cx ft s p
      | some ⟨.shorthand p l, _⟩ => pure ⟨s, Unify.Ext.refl _, ⟨.mk p (.var l), [(l, ft)], trivial, Holds.all _ fun _ => rfl⟩⟩
      | none => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos .discard, [], trivial, Holds.all _ fun _ => rfl⟩⟩ :
      IM s (PatRes cx ft))
    let ⟨s2, e2, rs⟩ ← inferFields cx pos args s1 rest
    pure ⟨s2, e1.trans e2, ⟨r.p :: rs.ps, r.bs ++ rs.bs, ⟨r.shaped, rs.shaped⟩, by simp [rs.len], fun s' e =>
      ⟨scS s'.pairs r.bs, scS s'.pairs rs.bs, r.typed s' (e2.trans e), rs.typed s' e, by simp⟩⟩⟩
termination_by rest => (sizeOf args, rest.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp_all; omega)
    | (apply Prod.Lex.right; simp)
end

end Tazuna.Ir.Infer
