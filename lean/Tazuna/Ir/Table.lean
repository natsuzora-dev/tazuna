import Tazuna.Ir.Resolve
import Tazuna.Ir.TextBy

/-! What the type table guarantees the types read from it: each declaration's field types name declared types of the
table and only the declaration's own parameters, and each built-in's type names prelude types and only its own type
variables. So a field or built-in type instantiated at as many arguments as there are parameters leaves none open. -/

namespace Tazuna.Ir

/-- The declaration's field types name declared types within a table of `n` and only its own parameters. -/
def TypeDecl.FieldsOk (n : Nat) (d : TypeDecl) : Prop :=
  ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.within n = true ∧ f.ty.paramsBelow d.params.length = true

def TableOk (T : List TypeDecl) : Prop := ∀ d ∈ T, d.FieldsOk T.length

theorem prelude_table : TableOk prelude := by
  have h : prelude.all (fun d => d.variants.all fun v => v.fields.all fun f =>
      f.ty.within prelude.length && f.ty.paramsBelow d.params.length) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  exact h

theorem Prim.ty_ok (p : Prim) : p.ty.within prelude.length = true ∧ p.ty.paramsBelow p.sig.tvars.length = true := by
  cases p <;> decide

theorem TypeDecl.accessor_mem {d : TypeDecl} {label : String} {k : Nat} {ft : Ty} (h : d.accessor label = some (k, ft)) :
    ∃ v ∈ d.variants, ∃ f ∈ v.fields, f.ty = ft := by
  unfold TypeDecl.accessor at h
  split at h
  · cases h
  · rename_i v vs hv
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k', -, f, hf, h⟩ := h
    split at h
    · cases h
      exact ⟨v, by rw [hv]; exact List.mem_cons_self, f, List.mem_of_getElem? hf, rfl⟩
    · cases h

theorem mapM_except_mem {α β ε : Type} {f : α → Except ε β} :
    (xs : List α) → {ys : List β} → xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h, y, hy => by
    simp [List.mapM_nil, pure, Except.pure] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok z =>
      cases hxs : xs.mapM f with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok zs =>
        simp [hx, hxs, bind, Except.bind, pure, Except.pure] at h
        subst h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, hx⟩
        · obtain ⟨x', hx', e⟩ := mapM_except_mem xs hxs y hy
          exact ⟨x', List.mem_cons_of_mem _ hx', e⟩

/-- What `Ty.within` and `Ty.paramsBelow` ask of a type a table and its parameters can write. -/
abbrev Ty.Written (n m : Nat) (t : Ty) : Prop := t.within n = true ∧ t.paramsBelow m = true

theorem opaqueTy_written {n m : Nat} {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
    (ha : ∀ a ∈ args, a.Written n m) : t.Written n m := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, -, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.Written, Ty.paramsBelow, Ty.within]
  · simp only at hm
    split at hm
    · cases hm
      exact ⟨Ty.within_dsl.2 fun a h => (ha a h).1, by simpa [Ty.paramsBelow] using fun a h => (ha a h).2⟩
    · cases hm

theorem typeIndex_lt {T : List TypeDecl} {name : String} {i : Nat} (h : Elab.typeIndex T name = some i) :
    i < T.length := by
  unfold Elab.typeIndex at h
  exact (List.findIdx?_eq_some_iff_getElem.1 h).1

theorem mem_of_lookup {β : Type} {n : String} {u : β} : {σ : List (String × β)} → σ.lookup n = some u → (n, u) ∈ σ
  | [], h => by simp at h
  | (k, v) :: σ, h => by
    by_cases hk : n = k
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · simp [List.lookup, show (n == k) = false from by simpa using hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A type `toTy` reads with a table whose declarations are well formed and parameters bound to written types is
written. -/
theorem toTy_written {T : List TypeDecl} (hT : TableOk T) {σ : List (String × Ty)} {m : Nat}
    (hσ : ∀ p ∈ σ, p.2.Written T.length m) : (s : Surface.SurfaceTy) → {t : Ty} → Elab.toTy T σ s = .ok t →
    t.Written T.length m := by
  intro s
  induction s using Elab.toTy.induct σ with
  | case1 | case2 | case3 =>
    intro t h; simp [Elab.toTy, pure, Except.pure] at h; subst h; simp [Ty.Written, Ty.within, Ty.paramsBelow]
  | case4 u ih =>
    intro t h
    rw [Elab.toTy] at h
    cases hx : Elab.toTy T σ u <;> simp [hx, bind, Except.bind, pure, Except.pure] at h
    subst h
    simpa [Ty.Written, Ty.within, Ty.paramsBelow] using ih hx
  | case5 n args h1 h2 h3 h4 ih =>
    intro t h
    rw [Elab.toTy.eq_5 T σ n args h1 h2 h3 h4] at h
    cases hx : args.attach.mapM (fun x => Elab.toTy T σ x.1) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok tys =>
      have hw : ∀ a ∈ tys, a.Written T.length m := fun a ha => by
        obtain ⟨⟨x, hx'⟩, -, e⟩ := mapM_except_mem _ hx a ha
        exact ih x hx' e
      simp only [hx, bind, Except.bind] at h
      split at h
      · rename_i u hu
        simp [pure, Except.pure] at h; subst h; exact opaqueTy_written hu hw
      · cases hi : Elab.typeIndex T n with
        | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
        | some i =>
          simp only [hi] at h
          cases hd : T[i]? with
          | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
          | some d =>
            simp only [hd] at h
            split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · simp [pure, Except.pure] at h
              subst h
              have hdm : d ∈ T := List.mem_of_getElem? hd
              have hvs : Ty.withinss T.length d.variants = true := Ty.withinss_iff.2 fun v hv u hu => by
                obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
                exact (hT d hdm v hv f hf).1
              refine ⟨?_, ?_⟩
              · simp only [Ty.within, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨⟨typeIndex_lt hi, Ty.withins_iff.2 fun a ha => (hw a ha).1⟩,
                  Ty.withinss_inst (fun a ha => (hw a ha).1) d.variants hvs⟩
              · simpa [Ty.paramsBelow] using fun a ha => (hw a ha).2
  | case6 ps r ihp ihr =>
    intro t h
    rw [Elab.toTy] at h
    cases hx : ps.attach.mapM (fun x => Elab.toTy T σ x.1) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok tys =>
      cases hr : Elab.toTy T σ r with
      | error e => simp [hx, hr, bind, Except.bind] at h
      | ok rt =>
        simp [hx, hr, bind, Except.bind, pure, Except.pure] at h
        subst h
        have hw : ∀ a ∈ tys, a.Written T.length m := fun a ha => by
          obtain ⟨⟨x, hx'⟩, -, e⟩ := mapM_except_mem _ hx a ha
          exact ihp x hx' e
        have hrw := ihr hr
        simp only [Ty.Written, Ty.within, Ty.paramsBelow, Bool.and_eq_true, Ty.withins_iff, Ty.paramsBelows_iff]
        exact ⟨⟨fun a ha => (hw a ha).1, hrw.1⟩, fun a ha => (hw a ha).2, hrw.2⟩
  | case7 ts ih =>
    intro t h
    rw [Elab.toTy] at h
    cases hx : ts.attach.mapM (fun x => Elab.toTy T σ x.1) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok tys =>
      simp [hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      have hw : ∀ a ∈ tys, a.Written T.length m := fun a ha => by
        obtain ⟨⟨x, hx'⟩, -, e⟩ := mapM_except_mem _ hx a ha
        exact ih x hx' e
      simp only [Ty.Written, Ty.within, Ty.paramsBelow, Ty.withins_iff, Ty.paramsBelows_iff]
      exact ⟨fun a ha => (hw a ha).1, fun a ha => (hw a ha).2⟩
  | case8 n u hl =>
    intro t h
    rw [Elab.toTy] at h
    simp [hl, pure, Except.pure] at h; subst h
    exact hσ (n, u) (mem_of_lookup hl)
  | case9 n hl =>
    intro t h
    rw [Elab.toTy] at h
    simp [hl, throw, throwThe, MonadExceptOf.throw] at h
  | case10 =>
    intro t h
    rw [Elab.toTy] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h

end Tazuna.Ir
