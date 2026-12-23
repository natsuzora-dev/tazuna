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

open Surface (SurfaceTy)
open Elab (E Failure Argument Sig)
open Unify (ITy Head Subst Ext)
open Typed (Sc surfOf? surfOfs?)

mutual
/-- A type of the table as Gleam sees it, its parameters replaced by `args`: a kept function is its function type. -/
def ofTy (args : List ITy) : (t : Ty) → t.paramsBelow args.length = true → ITy
  | .int, _ => intT
  | .str, _ => strT
  | .bool, _ => boolT
  | .list t, hp => con "List" [ofTy args t (by simpa [Ty.paramsBelow] using hp)]
  | .adt n as, hp => con n.text (ofTys args as (by simp only [Ty.paramsBelow] at hp; exact Ty.paramsBelows_iff.1 hp))
  | .dsl .closure [u], hp => ofTy args u (by simpa [Ty.paramsBelow] using hp)
  | .dsl .requestClosure [u], hp => ofTy args u (by simpa [Ty.paramsBelow] using hp)
  | .dsl k as, hp => con (DslModule.tazuna.name ++ "." ++ k.name) (ofTys args as (by simpa [Ty.paramsBelow] using hp))
  | .bag a, hp => con Opaque.bag.type.qualified [ofTy args a (by simpa [Ty.paramsBelow] using hp)]
  | .table k v, hp =>
    con Opaque.table.type.qualified [ofTy args k (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.1),
      ofTy args v (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.2)]
  | .point .day, _ => con Opaque.date.type.qualified []
  | .point .ms, _ => con Opaque.instant.type.qualified []
  | .span, _ => con Opaque.duration.type.qualified []
  | .id, _ => con Opaque.id.type.qualified []
  | .tuple ts, hp => .app .tuple (ofTys args ts (by simpa [Ty.paramsBelow] using hp))
  | .fn ps r, hp =>
    fnT (ofTys args ps (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact Ty.paramsBelows_iff.1 hp.1))
      (ofTy args r (by simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.2))
  | .param k, hp => args[k]'(by simpa [Ty.paramsBelow] using hp)
def ofTys (args : List ITy) : (ts : List Ty) → (∀ t ∈ ts, t.paramsBelow args.length = true) → List ITy
  | [], _ => []
  | t :: ts, hp => ofTy args t (hp t List.mem_cons_self) :: ofTys args ts (fun u hu => hp u (List.mem_cons_of_mem _ hu))
end

mutual
theorem surfOf_ofTy (args : List ITy) (σ : List (Nat × ITy)) : (t : Ty) →
    (hp : t.paramsBelow args.length = true) →
    surfOf? (args.map (Sg σ)) t = some (Sg σ (ofTy args t hp))
  | .int, _ | .str, _ | .bool, _ | .point .day, _ | .point .ms, _ | .span, _ | .id, _ => by
    simp [surfOf?, ofTy, intT, strT, boolT]
  | .list t, hp => by
    have := surfOf_ofTy args σ t (by simpa [Ty.paramsBelow] using hp)
    simp [surfOf?, ofTy, this]
  | .bag t, hp => by
    have := surfOf_ofTy args σ t (by simpa [Ty.paramsBelow] using hp)
    simp [surfOf?, ofTy, this]
  | .table k v, hp => by
    simp only [Ty.paramsBelow, Bool.and_eq_true] at hp
    have h1 := surfOf_ofTy args σ k hp.1
    have h2 := surfOf_ofTy args σ v hp.2
    simp [surfOf?, ofTy, h1, h2]
  | .adt i as, hp => by
    have hp' := hp
    simp only [Ty.paramsBelow] at hp'
    have h := surfOfs_ofTys args σ as (Ty.paramsBelows_iff.1 hp')
    simp [surfOf?, ofTy, h]
  | .dsl .closure [u], hp => by
    simp only [surfOf?, ofTy]; exact surfOf_ofTy args σ u _
  | .dsl .requestClosure [u], hp => by
    simp only [surfOf?, ofTy]; exact surfOf_ofTy args σ u _
  | .dsl .closure [], hp | .dsl .requestClosure [], hp => by simp [surfOf?, ofTy, surfOfs?, ofTys]
  | .dsl .closure (a :: b :: as), hp | .dsl .requestClosure (a :: b :: as), hp => by
    have h := surfOfs_ofTys args σ (a :: b :: as) (by simpa [Ty.paramsBelow] using hp)
    simp only [surfOf?, ofTy]; rw [h]; simp
  | .dsl .spec as, hp | .dsl .service as, hp | .dsl .command as, hp | .dsl .query as, hp
  | .dsl .ownCommand as, hp | .dsl .ownQuery as, hp
  | .dsl .callers as, hp | .dsl .machine as, hp | .dsl .lateness as, hp | .dsl .reaction as, hp
  | .dsl .external as, hp | .dsl .externalCommand as, hp | .dsl .externalQuery as, hp
  | .dsl .topic as, hp | .dsl .declared as, hp | .dsl .request as, hp | .dsl .subscription as, hp
  | .dsl .model as, hp | .dsl .scope as, hp | .dsl .values as, hp | .dsl .valuesFor as, hp
  | .dsl .budgets as, hp | .dsl .bounds as, hp | .dsl .bound as, hp
  | .dsl .deadline as, hp
  | .dsl .fresh as, hp | .dsl .anyService as, hp | .dsl .timers as, hp
  | .dsl .inputKind as, hp | .dsl .explore as, hp | .dsl .search as, hp | .dsl .rule as, hp => by
    have h := surfOfs_ofTys args σ as (by simpa [Ty.paramsBelow] using hp)
    simp only [surfOf?, ofTy]; rw [h]; simp
  | .tuple ts, hp => by
    have h := surfOfs_ofTys args σ ts (by simpa [Ty.paramsBelow] using hp)
    simp only [surfOf?, ofTy]; rw [h]; simp
  | .fn ps r, hp => by
    have hp' := hp
    simp only [Ty.paramsBelow, Bool.and_eq_true] at hp'
    have h1 := surfOfs_ofTys args σ ps (Ty.paramsBelows_iff.1 hp'.1)
    have h2 := surfOf_ofTy args σ r hp'.2
    simp only [surfOf?, ofTy]; rw [h1, h2]; simp
  | .param k, hp => by
    have hk : k < args.length := by simpa [Ty.paramsBelow] using hp
    simp [surfOf?, ofTy, List.getElem?_eq_getElem hk]
theorem surfOfs_ofTys (args : List ITy) (σ : List (Nat × ITy)) : (ts : List Ty) →
    (hp : ∀ t ∈ ts, t.paramsBelow args.length = true) →
    surfOfs? (args.map (Sg σ)) ts = some ((ofTys args ts hp).map (Sg σ))
  | [], _ => rfl
  | t :: ts, hp => by
    have h1 := surfOf_ofTy args σ t (hp t List.mem_cons_self)
    have h2 := surfOfs_ofTys args σ ts
      (fun u hu => hp u (List.mem_cons_of_mem _ hu))
    simp [surfOfs?, ofTys, h1, h2]
end

theorem length_ofTys (args : List ITy) : (ts : List Ty) → 
    (hp : ∀ t ∈ ts, t.paramsBelow args.length = true) → (ofTys args ts hp).length = ts.length
  | [], _ => rfl
  | _ :: ts, _ => by simp [ofTys, length_ofTys args ts]

theorem wf_con {T : TypeTable} {rg : List String} {n : String} {ts : List ITy}
    (hn : Elab.conArity T n = some ts.length) (hs : ∀ t ∈ ts, t.Wf (Wp T rg)) : (con n ts).Wf (Wp T rg) :=
  ⟨hn, (Unify.ITy.wfs_iff ts).2 hs⟩

mutual
theorem wf_ofTy {T : TypeTable} {rg : List String} {args : List ITy}
    (ha : ∀ a ∈ args, a.Wf (Wp T rg)) : (t : Ty) → 
    (hp : t.paramsBelow args.length = true) → t.declOk T.decl = true → t.surfOk = true →
    (ofTy args t hp).Wf (Wp T rg)
  | .int, _, _, _ => wf_con (by simp [Elab.conArity]) (by simp)
  | .str, _, _, _ => wf_con (by simp [Elab.conArity]) (by simp)
  | .bool, _, _, _ => wf_con (by simp [Elab.conArity]) (by simp)
  | .list t, hp, hd, hs => by
    simp only [ofTy]
    exact wf_con (by simp [Elab.conArity]) (by
      simp only [List.mem_singleton, forall_eq]
      exact wf_ofTy ha t _ (by simpa [Ty.declOk] using hd) (by simpa [Ty.surfOk] using hs))
  | .bag t, hp, hd, hs => by
    simp only [ofTy]
    exact wf_con (Elab.conArity_opaque (m := 1) (by decide) (by decide)) (by
      simp only [List.mem_singleton, forall_eq]
      exact wf_ofTy ha t _ (by simpa [Ty.declOk] using hd) (by simpa [Ty.surfOk] using hs))
  | .table k v, hp, hd, hs => by
    simp only [Ty.declOk, Ty.surfOk, Bool.and_eq_true] at hd hs
    simp only [ofTy]
    exact wf_con (Elab.conArity_opaque (m := 2) (by decide) (by decide)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨wf_ofTy ha k _ hd.1 hs.1, wf_ofTy ha v _ hd.2 hs.2⟩)
  | .point .day, _, _, _ => wf_con (Elab.conArity_opaque (m := 0) (by decide) (by decide)) (by simp)
  | .point .ms, _, _, _ => wf_con (Elab.conArity_opaque (m := 0) (by decide) (by decide)) (by simp)
  | .span, _, _, _ => wf_con (Elab.conArity_opaque (m := 0) (by decide) (by decide)) (by simp)
  | .id, _, _, _ => wf_con (Elab.conArity_opaque (m := 0) (by decide) (by decide)) (by simp)
  | .adt i as, hp, hd, hs => by
    obtain ⟨⟨d, hdi, hl⟩, hds⟩ := Ty.declOk_adt.1 hd
    simp only [ofTy]
    exact wf_con (by rw [length_ofTys, hl]; exact Elab.conArity_decl hdi)
      (wf_ofTys ha as _ hds (by simpa [Ty.surfOk] using hs))
  | .dsl .closure _, _, _, hs | .dsl .requestClosure _, _, _, hs => by simp [Ty.surfOk, Dsl.kept] at hs
  | .dsl .spec as, hp, hd, hs | .dsl .service as, hp, hd, hs | .dsl .command as, hp, hd, hs | .dsl .query as, hp, hd, hs
  | .dsl .ownCommand as, hp, hd, hs | .dsl .ownQuery as, hp, hd, hs
  | .dsl .callers as, hp, hd, hs | .dsl .machine as, hp, hd, hs | .dsl .lateness as, hp, hd, hs | .dsl .reaction as, hp, hd, hs
  | .dsl .external as, hp, hd, hs | .dsl .externalCommand as, hp, hd, hs | .dsl .externalQuery as, hp, hd, hs
  | .dsl .topic as, hp, hd, hs | .dsl .declared as, hp, hd, hs | .dsl .request as, hp, hd, hs | .dsl .subscription as, hp, hd, hs
  | .dsl .model as, hp, hd, hs | .dsl .scope as, hp, hd, hs | .dsl .values as, hp, hd, hs | .dsl .valuesFor as, hp, hd, hs
  | .dsl .budgets as, hp, hd, hs | .dsl .bounds as, hp, hd, hs | .dsl .bound as, hp, hd, hs
  | .dsl .deadline as, hp, hd, hs
  | .dsl .fresh as, hp, hd, hs | .dsl .anyService as, hp, hd, hs | .dsl .timers as, hp, hd, hs
  | .dsl .inputKind as, hp, hd, hs | .dsl .explore as, hp, hd, hs | .dsl .search as, hp, hd, hs | .dsl .rule as, hp, hd, hs => by
    simp only [Ty.surfOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Ty.surfOks_iff] at hs
    simp only [Ty.declOk, Ty.declOks_iff] at hd
    simp only [ofTy]
    exact wf_con (by rw [length_ofTys, hs.1.2]; exact Elab.conArity_dsl hs.1.1) (wf_ofTys ha as _ hd hs.2)
  | .tuple ts, hp, hd, hs => by
    simp only [ofTy]
    exact ⟨trivial, (Unify.ITy.wfs_iff _).2 (wf_ofTys ha ts _ (by simpa [Ty.declOk] using hd)
      (by simpa [Ty.surfOk] using hs))⟩
  | .fn ps r, hp, hd, hs => by
    simp only [Ty.declOk, Ty.surfOk, Bool.and_eq_true, Ty.declOks_iff] at hd hs
    simp only [ofTy]
    exact ⟨trivial, wf_ofTy ha r _ hd.2 hs.2, (Unify.ITy.wfs_iff _).2 (wf_ofTysP ha ps _ hd.1 hs.1)⟩
  | .param k, hp, _, _ => by
    simp only [ofTy]
    exact ha _ (List.getElem_mem _)
termination_by t => sizeOf t
decreasing_by all_goals first | omega | (simp; done) | (simp; omega)
theorem wf_ofTys {T : TypeTable} {rg : List String} {args : List ITy}
    (ha : ∀ a ∈ args, a.Wf (Wp T rg)) : (ts : List Ty) → 
    (hp : ∀ t ∈ ts, t.paramsBelow args.length = true) → (∀ t ∈ ts, t.declOk T.decl = true) →
    (∀ t ∈ ts, t.surfOk = true) → ∀ u ∈ ofTys args ts hp, u.Wf (Wp T rg)
  | [], _, _, _ => fun _ h => nomatch h
  | t :: ts, hp, hd, hs => fun u hu => by
    simp only [ofTys, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact wf_ofTy ha t _ (hd t List.mem_cons_self) (hs t List.mem_cons_self)
    · exact wf_ofTys ha ts _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (fun x hx => hs x (List.mem_cons_of_mem _ hx)) u hu
termination_by ts => sizeOf ts
decreasing_by all_goals first | omega | (simp; done) | (simp; omega)
theorem wf_ofTysP {T : TypeTable} {rg : List String} {args : List ITy}
    (ha : ∀ a ∈ args, a.Wf (Wp T rg)) : (ps : List Ty) → 
    (hp : ∀ t ∈ ps, t.paramsBelow args.length = true) → (∀ t ∈ ps, t.declOk T.decl = true) →
    Ty.paramsSurfOk ps = true → ∀ u ∈ ofTys args ps hp, u.Wf (Wp T rg)
  | [], _, _, _ => fun _ h => nomatch h
  | p :: ps, hp, hd, hs => fun u hu => by
    have hs' := Ty.paramsSurfOk_iff.1 hs
    simp only [ofTys, List.mem_cons] at hu
    rcases hu with rfl | hu
    · rcases hs' p List.mem_cons_self with h | ⟨k, w, hpk, hk, hw'⟩
      · exact wf_ofTy ha p _ (hd p List.mem_cons_self) h
      · have hdw : w.declOk T.decl = true := by simpa [hpk, Ty.declOk] using hd _ List.mem_cons_self
        subst hpk
        cases k <;> simp only [Dsl.kept, Bool.false_eq_true] at hk <;> simp only [ofTy] <;>
          exact wf_ofTy ha w _ hdw hw'
    · exact wf_ofTysP ha ps _ (fun x hx => hd x (List.mem_cons_of_mem _ hx))
        (Ty.paramsSurfOk_iff.2 fun x hx => hs' x (List.mem_cons_of_mem _ hx)) u hu
termination_by ps => sizeOf ps
decreasing_by all_goals first | omega | (simp; done) | (simp; omega) | (subst_vars; simp; omega)
end

structure Cx (W : NodeRef → Prop) (k : Nat) where
  T : TypeTable
  table : TableOk T
  sigs : String → Option (Fin k × Sig)
  /-- The signature of each global before this one, by position; `none` where a constant failed. -/
  sigAt : Fin k → Option Sig
  sigs_at : ∀ n i sig, sigs n = some (i, sig) → sigAt i = some sig
  sigsOk : ∀ i sig, sigAt i = some sig → Elab.WfTy T (· ∈ sig.tvars) false sig.ty
  rigid : List String

variable {W : NodeRef → Prop} {k : Nat}

abbrev Cx.P (cx : Cx W k) : Head → Nat → Prop := Wp cx.T cx.rigid

abbrev Locals := List (String × ITy)
abbrev TE (W : NodeRef → Prop) (k : Nat) := Typed.Expr (RefIn W) (Elab.Ref k) ITy

def ScWf (cx : Cx W k) (sc : Locals) : Prop := ∀ p ∈ sc, p.2.Wf cx.P

theorem ScWf.append {cx : Cx W k} {a b : Locals} (ha : ScWf cx a) (hb : ScWf cx b) : ScWf cx (a ++ b) :=
  fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)

theorem ScWf.cons {cx : Cx W k} {n : String} {t : ITy} {sc : Locals} (ht : t.Wf cx.P) (h : ScWf cx sc) :
    ScWf cx ((n, t) :: sc) := fun p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ ht) (h p)

theorem ScWf.lookup {cx : Cx W k} {sc : Locals} (h : ScWf cx sc) {n : String} {t : ITy} (hl : sc.lookup n = some t) :
    t.Wf cx.P := by
  induction sc with
  | nil => cases hl
  | cons q sc ih =>
    obtain ⟨m, u⟩ := q
    simp only [List.lookup] at hl
    split at hl
    · cases hl; exact h _ List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) hl

abbrev refTy (cx : Cx W k) : Elab.Ref k → List SurfaceTy → SurfaceTy → Prop := Typed.refO cx.sigAt

abbrev Typing (cx : Cx W k) (σ : List (Nat × ITy)) (sc : Locals) (x : TE W k) (t : ITy) : Prop :=
  Typed.HasTy cx.T (refTy cx) (scS σ sc) (x.map (Sg σ)) (Sg σ t)

structure ExprRes (cx : Cx W k) (sc : Locals) (s : St cx.P) where
  x : TE W k
  t : ITy
  typed : Holds s.sub fun σ => Typing cx σ sc x t
  twf : t.Wf cx.P
  xwf : x.AllTys (ITy.Wf cx.P)

def ExprRes.lift {cx : Cx W k} {sc : Locals} {a b : St cx.P} (h : Ext a.sub b.sub) (r : ExprRes cx sc a) :
    ExprRes cx sc b :=
  { r with typed := r.typed.mono h }

structure GlobalRes (cx : Cx W k) (sc : Locals) (s : St cx.P) where
  res : ExprRes cx sc s
  labels : Option (List (Option String))
  arity : ∀ ls, labels = some ls → ∃ ys, res.t = .app .fn ys ∧ ys.length = ls.length + 1

def globalValue (cx : Cx W k) (sc : Locals) (pos : RefIn W) (n : String) (s : St cx.P) : IM W s (GlobalRes cx sc) :=
  if let some p := Prim.byName? n then
    let f := freshMany p.sig.tvars.length s
    have hp : p.ty.paramsBelow f.val.1.length = true := by rw [f.val.2]; exact (Prim.ty_ok p).2.1
    pure ⟨f.st, f.ext, ⟨⟨.mk pos (.global (.prim p) f.val.1), ofTy f.val.1 p.ty hp,
      fun s' _ => ⟨by rw [List.length_map, f.val.2], surfOf_ofTy f.val.1 s'.pairs p.ty hp⟩,
      wf_ofTy (wfs_freshMany _ s) p.ty hp
        (Ty.declOk_mono cx.T.decl_of_only p.ty (Prim.ty_ok p).2.2.2) (Prim.ty_surfOk p),
        wfs_freshMany _ s⟩, some p.labels, fun ls hls => by
        cases hls
        refine ⟨_, rfl, ?_⟩
        rw [List.length_cons, length_ofTys, List.length_map, Prim.labels, List.length_map]⟩⟩
  else match hs : cx.sigs n with
  | none => fail pos s!"unknown global {n}"
  | some (i, sig) =>
    let f := freshMany sig.tvars.length s
    let o := instantiate (sig.tvars.zip f.val.1) sig.ty f.st
    pure ⟨o.st, f.ext.trans o.ext, ⟨⟨.mk pos (.global (.global i) f.val.1), o.val, fun s' _ =>
      ⟨sig, cx.sigs_at n i sig hs, by rw [List.length_map, f.val.2], by
        have := instantiate_inst (sig.tvars.zip f.val.1) s'.pairs sig.ty f.st
        rw [List.zip_map_right]
        exact this⟩,
      wf_instantiate f.val.2.symm (wfs_freshMany _ s) f.st (cx.sigsOk i sig (cx.sigs_at n i sig hs)),
      wfs_freshMany _ s⟩, sig.labels, fun ls hls => by
        obtain ⟨ps, r, hty, hl⟩ := sig.labelsOk ls hls
        let v : String → Option ITy := fun n => some (match (sig.tvars.zip f.val.1).lookup n with
          | some t => t
          | none => rigid n)
        refine ⟨(ofSurface v r (ofSurfaces v ps f.st).st).val :: (ofSurfaces v ps f.st).val, ?_, ?_⟩
        · show (ofSurface v sig.ty f.st).val = _
          rw [hty]; rfl
        · rw [List.length_cons, length_ofSurfaces, hl]⟩⟩

def tableDecl (cx : Cx W k) (n : String) : Option {d : TypeDecl // d.FieldsOk cx.T ∧ cx.T.declNamed n = some d} :=
  match h : cx.T.declNamed n with
  | some d => some ⟨d, have ⟨_, _, hd⟩ := TypeTable.declNamed_eq_some.1 h; cx.table.fields hd, rfl⟩
  | none => none

theorem boolDecl_fieldsOk (T : TypeTable) : Elab.boolDecl.FieldsOk T := by
  simp [TypeDecl.FieldsOk, Elab.boolDecl]

structure VariantAt (cx : Cx W k) (type variant : String) where
  ty : ITy
  fields : List (Option String × ITy)
  decl : TypeDecl
  alt : Alt Ty
  targs : List ITy
  found : Typed.Found cx.T type decl
  hv : decl.variants.find? (·.name == variant) = some alt
  len : fields.length = alt.fields.length
  hty : ty = con type targs
  hargs : targs.length = decl.params.length
  typed : ∀ σ, surfOfs? (targs.map (Sg σ)) alt.tys = some (fields.map fun f => Sg σ f.2)
  tywf : ty.Wf cx.P
  fieldswf : ∀ f ∈ fields, f.2.Wf cx.P

theorem VariantAt.variantOf {cx : Cx W k} {type variant : String} (r : VariantAt cx type variant)
    (σ : List (Nat × ITy)) :
    Typed.VariantOf cx.T type variant (r.targs.map (Sg σ)) (Sg σ r.ty) (r.fields.map fun f => Sg σ f.2) :=
  ⟨r.decl, r.alt, r.found, r.hv, by simp [r.hargs], by rw [r.hty, Sg_con], r.typed σ⟩

theorem VariantAt.recordOf {cx : Cx W k} {type variant : String} (r : VariantAt cx type variant)
    (h : r.decl.variants.length = 1) (σ : List (Nat × ITy)) :
    Typed.RecordOf cx.T type variant (r.targs.map (Sg σ)) (Sg σ r.ty) (r.fields.map fun f => Sg σ f.2) := by
  have hv := List.mem_of_find?_eq_some r.hv
  have hname : r.alt.name = variant := by simpa using List.find?_some r.hv
  refine ⟨r.decl, r.alt, r.found, ?_, hname, by simp [r.hargs], by rw [r.hty, Sg_con], r.typed σ⟩
  match hd : r.decl.variants, h, hv with
  | [w], _, hw => simp only [List.mem_singleton] at hw; rw [hw]

def variantType (cx : Cx W k) (pos : RefIn W) (type variant : String) (s : St cx.P) :
    IM W s fun _ => VariantAt cx type variant := do
  let ⟨d, hd, hfound⟩ ← (if hb : type = Elab.boolName then
      pure ⟨Elab.boolDecl, boolDecl_fieldsOk _, .inl ⟨hb, rfl⟩⟩
    else
      match h : cx.T.declNamed type with
      | none => fail pos s!"unknown type {type}"
      | some d => pure ⟨d, have ⟨_, _, hd⟩ := TypeTable.declNamed_eq_some.1 h; cx.table.fields hd, .inr ⟨hb, h⟩⟩ :
    Except (Failure W) {d : TypeDecl // d.FieldsOk cx.T ∧ Typed.Found cx.T type d})
  match hv : d.variants.find? (·.name == variant) with
  | none => fail pos s!"{type} has no variant {variant}"
  | some v =>
    let f := freshMany d.params.length s
    let ok := hd v (List.mem_of_find?_eq_some hv)
    have hfs : ∀ fd ∈ v.fields, fd.ty.paramsBelow f.val.1.length = true := by
      rw [f.val.2]
      rcases hfound with ⟨_, rfl⟩ | ⟨_, hfd⟩
      · intro fd hf
        have := List.mem_of_find?_eq_some hv
        simp only [Elab.boolDecl, List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl <;> cases hf
      · obtain ⟨_, _, hd⟩ := TypeTable.declNamed_eq_some.1 hfd
        exact TypeDecl.paramsBelow_iff.1 (TypeTable.decl_params hd) v (List.mem_of_find?_eq_some hv)
    let fields : List (Option String × ITy) :=
      v.fields.attach.map fun ⟨fd, hf⟩ => (fd.label, ofTy f.val.1 fd.ty (hfs fd hf))
    have typed : ∀ σ, surfOfs? (f.val.1.map (Sg σ)) v.tys = some (fields.map fun x => Sg σ x.2) := fun σ => by
      have key : ∀ (fs : List (Field Ty)) (hfs : ∀ fd ∈ fs, fd.ty.paramsBelow f.val.1.length = true),
          surfOfs? (f.val.1.map (Sg σ)) (fs.map Field.ty) =
            some ((fs.attach.map fun ⟨fd, hf⟩ => (fd.label, ofTy f.val.1 fd.ty (hfs fd hf))).map fun x => Sg σ x.2) := by
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons fd fs ih =>
          have h1 := surfOf_ofTy f.val.1 σ fd.ty (hfs fd List.mem_cons_self)
          have h2 := ih fun x hx => hfs x (List.mem_cons_of_mem _ hx)
          simp only [List.map_cons, surfOfs?, h1, h2, List.attach_cons, List.map_map, Function.comp_def]
          simp
      exact key v.fields hfs
    have tywf : (con type f.val.1).Wf cx.P := wf_con (by
        rw [f.val.2]
        rcases hfound with ⟨rfl, rfl⟩ | ⟨_, hfd⟩
        · simp [Elab.conArity, Elab.boolDecl, Elab.boolName]
        · obtain ⟨_, rfl, hdi⟩ := TypeTable.declNamed_eq_some.1 hfd
          exact Elab.conArity_decl hdi) (wfs_freshMany _ s)
    have fieldswf : ∀ x ∈ fields, x.2.Wf cx.P := fun x hx => by
      obtain ⟨⟨fd, hf⟩, -, rfl⟩ := List.mem_map.1 hx
      exact wf_ofTy (wfs_freshMany _ s) fd.ty _ (ok fd hf).2.1 (ok fd hf).2.2.1
    pure ⟨f.st, f.ext, ⟨con type f.val.1, fields, d, v, f.val.1, hfound, hv, by simp [fields], rfl, f.val.2, typed,
      tywf, fieldswf⟩⟩

def lookupScope (sc : Locals) (pos : RefIn W) (n : String) : Except (Failure W) {t : ITy // sc.lookup n = some t} :=
  if h : (sc.lookup n).isSome then pure ⟨(sc.lookup n).get h, by simp⟩
  else fail pos s!"unbound variable {n}"

structure PatRes (cx : Cx W k) (t : ITy) (s : St cx.P) where
  p : Typed.Pat (RefIn W)
  bs : Locals
  typed : Holds s.sub fun σ => Typed.PatTy cx.T (Sg σ t) p (scS σ bs)
  bswf : ScWf cx bs

def PatRes.lift {cx : Cx W k} {t : ITy} {a b : St cx.P} (h : Ext a.sub b.sub) (r : PatRes cx t a) : PatRes cx t b :=
  { r with typed := r.typed.mono h }

structure PatsRes (cx : Cx W k) (ts : List ITy) (s : St cx.P) where
  ps : List (Typed.Pat (RefIn W))
  bs : Locals
  len : ps.length = ts.length
  typed : Holds s.sub fun σ => Typed.PatsTy cx.T (ts.map (Sg σ)) ps (scS σ bs)
  bswf : ScWf cx bs

def PatsRes.lift {cx : Cx W k} {ts : List ITy} {a b : St cx.P} (h : Ext a.sub b.sub) (r : PatsRes cx ts a) :
    PatsRes cx ts b :=
  { r with typed := r.typed.mono h }

theorem wf_intT {cx : Cx W k} : intT.Wf cx.P := wf_con (by simp [Elab.conArity]) (by simp)
theorem wf_strT {cx : Cx W k} : strT.Wf cx.P := wf_con (by simp [Elab.conArity]) (by simp)
theorem wf_boolT {cx : Cx W k} : boolT.Wf cx.P := wf_con (by simp [Elab.conArity]) (by simp)

mutual
def inferPat (cx : Cx W k) (t : ITy) (ht : t.Wf cx.P) (s : St cx.P) : Surface.Pat (RefIn W) → IM W s (PatRes cx t)
  | .mk pos node => match node with
    | .discard _ => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos .discard, [], Holds.all _ fun _ => rfl, fun _ h => nomatch h⟩⟩
    | .var n => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos (.var n), [(n, t)], Holds.all _ fun _ => rfl,
        ScWf.cons ht fun _ h => nomatch h⟩⟩
    | .int text => do
      let ⟨s1, e1, ⟨h⟩⟩ ← unifyAt pos intT t wf_intT ht s
      pure ⟨s1, e1, ⟨.mk pos (.int text), [], fun s' e => ⟨by rw [← h s' e]; simp [intT], rfl⟩, fun _ h => nomatch h⟩⟩
    | .str text => do
      let ⟨s1, e1, ⟨h⟩⟩ ← unifyAt pos strT t wf_strT ht s
      pure ⟨s1, e1, ⟨.mk pos (.str text), [], fun s' e => ⟨by rw [← h s' e]; simp [strT], rfl⟩, fun _ h => nomatch h⟩⟩
    | .as p n => do
      let ⟨s1, e1, r⟩ ← inferPat cx t ht s p
      pure ⟨s1, e1, ⟨.mk pos (.as r.p n), r.bs ++ [(n, t)], fun s' e =>
        ⟨scS s'.pairs r.bs, r.typed s' e, by simp⟩, r.bswf.append (ScWf.cons ht fun _ h => nomatch h)⟩⟩
    | .tuple items => do
      let f := freshMany items.length s
      let ⟨s2, e2, ⟨h⟩⟩ ← unifyAt pos (.app .tuple f.val.1) t
        ⟨trivial, (Unify.ITy.wfs_iff _).2 (wfs_freshMany _ s)⟩ ht f.st
      let ⟨s3, e3, r⟩ ← inferPats cx pos s2 f.val.1 (wfs_freshMany _ s) items
      pure ⟨s3, f.ext.trans (e2.trans e3), ⟨.mk pos (.tuple r.ps), r.bs, fun s' e =>
        ⟨f.val.1.map (Sg s'.pairs), by rw [← h s' (e3.trans e), Sg_tuple], r.typed s' e⟩, r.bswf⟩⟩
    | .ctor type variant args spread => do
      let ⟨s1, e1, r⟩ ← variantType cx pos type variant s
      let ⟨s2, e2, ⟨h⟩⟩ ← unifyAt pos r.ty t r.tywf ht s1
      let placed := args.attach.map fun x => ({ pos := x.1.pos, label := x.1.label, value := x } : Argument W _)
      let ⟨slots, hsl⟩ ← Elab.arrange pos s!"pattern {variant}" (r.fields.map (·.1)) [] placed [] spread
      let ⟨s3, e3, fr⟩ ← inferFields cx pos args s2 (slots.zip r.fields) (fun x hx => r.fieldswf _ (List.of_mem_zip hx).2)
      have hzip : (slots.zip r.fields).map (·.2.2) = r.fields.map (·.2) := by
        have := List.map_snd_zip (l₁ := slots) (l₂ := r.fields) (by simp [hsl])
        rw [show (fun x : Option {a // a ∈ args} × (Option String × ITy) => x.2.2) = (fun y => y.2) ∘ Prod.snd from rfl,
          ← List.map_map, this]
      pure ⟨s3, e1.trans (e2.trans e3), ⟨.mk pos (.ctor type variant fr.ps), fr.bs, fun s' e => ⟨r.targs.map (Sg s'.pairs), r.fields.map fun f => Sg s'.pairs f.2,
          h s' (e3.trans e) ▸ r.variantOf s'.pairs, by
            have hts : List.map (Sg s'.pairs) (List.map (·.2.2) (slots.zip r.fields)) =
                r.fields.map fun f => Sg s'.pairs f.2 := by rw [hzip, List.map_map]; rfl
            have := fr.typed s' e
            dsimp only at this
            rw [hts] at this
            exact this⟩, fr.bswf⟩⟩
termination_by p => (sizeOf p, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferPats (cx : Cx W k) (pos : RefIn W) (s : St cx.P) : (ts : List ITy) → (∀ t ∈ ts, t.Wf cx.P) →
    (ps : List (Surface.Pat (RefIn W))) → IM W s (PatsRes cx ts)
  | t :: ts, hts, p :: ps => do
    let ⟨s1, e1, r⟩ ← inferPat cx t (hts t List.mem_cons_self) s p
    let ⟨s2, e2, rs⟩ ← inferPats cx pos s1 ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) ps
    pure ⟨s2, e1.trans e2, ⟨r.p :: rs.ps, r.bs ++ rs.bs, by simp [rs.len], fun s' e =>
      ⟨scS s'.pairs r.bs, scS s'.pairs rs.bs, r.typed s' (e2.trans e), rs.typed s' e, by simp⟩, r.bswf.append rs.bswf⟩⟩
  | [], _, [] => pure ⟨s, Unify.Ext.refl _, ⟨[], [], rfl, Holds.all _ fun _ => rfl, fun _ h => nomatch h⟩⟩
  | _, _, _ => fail pos "a tuple pattern has a pattern per item"
termination_by _ _ ps => (sizeOf ps, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferFields (cx : Cx W k) (pos : RefIn W) (args : List (Surface.PatArg (RefIn W))) (s : St cx.P) :
    (rest : List (Option {a // a ∈ args} × (Option String × ITy))) → (∀ x ∈ rest, x.2.2.Wf cx.P) →
      IM W s (PatsRes cx (rest.map (·.2.2)))
  | [], _ => pure ⟨s, Unify.Ext.refl _, ⟨[], [], rfl, Holds.all _ fun _ => rfl, fun _ h => nomatch h⟩⟩
  | (slot, (l, ft)) :: rest, hrest => do
    have hft : ft.Wf cx.P := hrest (slot, (l, ft)) List.mem_cons_self
    let ⟨s1, e1, r⟩ ← (match slot with
      | some ⟨.pattern _ p, hp⟩ =>
        have := List.sizeOf_lt_of_mem hp
        inferPat cx ft hft s p
      | some ⟨.shorthand p l, _⟩ => pure ⟨s, Unify.Ext.refl _, ⟨.mk p (.var l), [(l, ft)], Holds.all _ fun _ => rfl,
          ScWf.cons hft fun _ h => nomatch h⟩⟩
      | none => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos .discard, [], Holds.all _ fun _ => rfl, fun _ h => nomatch h⟩⟩ :
      IM W s (PatRes cx ft))
    let ⟨s2, e2, rs⟩ ← inferFields cx pos args s1 rest fun x hx => hrest x (List.mem_cons_of_mem _ hx)
    pure ⟨s2, e1.trans e2, ⟨r.p :: rs.ps, r.bs ++ rs.bs, by simp [rs.len], fun s' e =>
      ⟨scS s'.pairs r.bs, scS s'.pairs rs.bs, r.typed s' (e2.trans e), rs.typed s' e, by simp⟩, r.bswf.append rs.bswf⟩⟩
termination_by rest => (sizeOf args, rest.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp_all; omega)
    | (apply Prod.Lex.right; simp)
end

end Tazuna.Ir.Infer
