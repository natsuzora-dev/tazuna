import Tazuna.Ir.Resolve
import Tazuna.Ir.TyRequests
import Tazuna.Ir.TyDecl
import Tazuna.Ir.TyErase

namespace Tazuna.Ir

def TypeDecl.FieldsOk (T : TypeTable) (d : TypeDecl) : Prop :=
  ∀ v ∈ d.variants, ∀ f ∈ v.fields,
    f.ty.requestsOk = true ∧ f.ty.declOk T.decl = true ∧ f.ty.surfOk = true ∧ f.ty.keptFree = true

/-- What loading checks of a spec's table beyond what every table holds (`TypeTable`): each field type is well
formed, and the table lacks the name a service's layout adds. -/
structure TableOk (T : TypeTable) : Prop where
  declared : ∀ d ∈ T.declarations, d.decl.FieldsOk T
  noPending : T.has .pending = false

/-- The prelude's declarations, in every table. -/
def PreludeTy.only : TypeName → Option TypeDecl
  | .prelude p => some p.decl
  | .declared _ => none

theorem TypeTable.decl_of_only (T : TypeTable) : ∀ n d, PreludeTy.only n = some d → T.decl n = some d
  | .prelude _, _, h => h

theorem PreludeTy.fieldsOk (T : TypeTable) (p : PreludeTy) : p.decl.FieldsOk T := by
  have h : p.decl.variants.all (fun v => v.fields.all fun f =>
      f.ty.requestsOk && (f.ty.declOk PreludeTy.only && (f.ty.surfOk && f.ty.keptFree))) = true := by cases p <;> decide
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  exact fun v hv f hf => have ⟨h1, h2, h3, h4⟩ := h v hv f hf; ⟨h1, Ty.declOk_mono T.decl_of_only _ h2, h3, h4⟩

theorem TableOk.fields {T : TypeTable} (hT : TableOk T) : {n : TypeName} → {d : TypeDecl} → T.decl n = some d →
    d.FieldsOk T
  | .prelude p, _, h => by cases h; exact p.fieldsOk T
  | .declared _, _, h => hT.declared _ (TypeTable.mem_of_lookup h)

theorem emptyTable_ok : TableOk TypeTable.empty := ⟨nofun, rfl⟩

theorem Prim.ty_ok (p : Prim) : p.ty.within (fun _ => false) = true ∧ p.ty.paramsBelow p.sig.tvars.length = true ∧
    p.ty.requestsOk = true ∧ p.ty.declOk PreludeTy.only = true := by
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

abbrev Ty.Written (N : DeclaredName → Bool) (m : Nat) (t : Ty) : Prop := t.within N = true ∧ t.paramsBelow m = true

theorem opaqueTy_written {n : DeclaredName → Bool} {m : Nat} {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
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

theorem opaqueTy_requestsOk {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
    (ha : ∀ a ∈ args, a.requestsOk = true) : t.requestsOk = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, ⟨-, hk⟩, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.requestsOk]
  · simp only at hm
    split at hm
    · cases hm
      have hne : k ≠ .requestClosure := by rintro rfl; simp [Dsl.kept] at hk
      simp only [Ty.requestsOk, Bool.and_eq_true, Bool.or_eq_true, Ty.requestsOks_iff]
      exact ⟨Or.inl (by simpa using hne), ha⟩
    · cases hm


theorem mem_of_lookup {β : Type} {n : String} {u : β} : {σ : List (String × β)} → σ.lookup n = some u → (n, u) ∈ σ
  | [], h => by simp at h
  | (k, v) :: σ, h => by
    by_cases hk : n = k
    · subst hk; simp at h; subst h; exact List.mem_cons_self
    · simp [List.lookup, show (n == k) = false from by simpa using hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

structure ToTyClosed (T : TypeTable) (P : Ty → Prop) : Prop where
  int : P .int
  str : P .str
  bool : P .bool
  list : ∀ t, P t → P (.list t)
  opaqueTy : ∀ name args t, opaqueTy? name args = some t → (∀ a ∈ args, P a) → P t
  adt : ∀ n d args, T.decl n = some d → args.length = d.params.length → (∀ a ∈ args, P a) → P (.adt n args)
  fn : ∀ ps r, (∀ p ∈ ps, P p) → P r → P (.fn ps r)
  tuple : ∀ ts, (∀ t ∈ ts, P t) → P (.tuple ts)

theorem toTy_closed {T : TypeTable} {P : Ty → Prop} (hP : ToTyClosed T P) {σ : List (String × Ty)}
    (hσ : ∀ p ∈ σ, P p.2) : (s : Surface.SurfaceTy) → {t : Ty} → Elab.toTy T σ s = .ok t → P t := by
  intro s
  induction s using Elab.toTy.induct σ with
  | case1 => intro t h; simp [Elab.toTy, pure, Except.pure] at h; subst h; exact hP.int
  | case2 => intro t h; simp [Elab.toTy, pure, Except.pure] at h; subst h; exact hP.str
  | case3 => intro t h; simp [Elab.toTy, pure, Except.pure] at h; subst h; exact hP.bool
  | case4 u ih =>
    intro t h
    rw [Elab.toTy] at h
    cases hx : Elab.toTy T σ u <;> simp [hx, bind, Except.bind, pure, Except.pure] at h
    subst h
    exact hP.list _ (ih hx)
  | case5 n args h1 h2 h3 h4 ih =>
    intro t h
    rw [Elab.toTy.eq_5 T σ n args h1 h2 h3 h4] at h
    cases hx : args.attach.mapM (fun x => Elab.toTy T σ x.1) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok tys =>
      have hw : ∀ a ∈ tys, P a := fun a ha => by
        obtain ⟨⟨x, hx'⟩, -, e⟩ := mapM_except_mem _ hx a ha
        exact ih x hx' e
      simp only [hx, bind, Except.bind] at h
      unfold Elab.conTy at h
      simp only [bind, Except.bind] at h
      split at h
      · rename_i u hu
        simp [pure, Except.pure] at h; subst h; exact hP.opaqueTy _ _ _ hu hw
      · cases hi : T.named n with
        | none => simp [hi, throw, throwThe, MonadExceptOf.throw] at h
        | some i =>
          simp only [hi] at h
          cases hd : T.decl i with
          | none => simp [hd, throw, throwThe, MonadExceptOf.throw] at h
          | some d =>
            simp only [hd] at h
            split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · rename_i hn
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hn
              simp [pure, Except.pure] at h
              subst h
              exact hP.adt i d tys hd hn.symm hw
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
        exact hP.fn _ _ (fun a ha => by
          obtain ⟨⟨x, hx'⟩, -, e⟩ := mapM_except_mem _ hx a ha
          exact ihp x hx' e) (ihr hr)
  | case7 ts ih =>
    intro t h
    rw [Elab.toTy] at h
    cases hx : ts.attach.mapM (fun x => Elab.toTy T σ x.1) with
    | error e => simp [hx, bind, Except.bind] at h
    | ok tys =>
      simp [hx, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact hP.tuple _ fun a ha => by
        obtain ⟨⟨x, hx'⟩, -, e⟩ := mapM_except_mem _ hx a ha
        exact ih x hx' e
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

theorem requestsOk_closed (T : TypeTable) : ToTyClosed T (·.requestsOk = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.requestsOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_requestsOk hu hw
  adt _ _ _ _ _ hw := by simpa [Ty.requestsOk] using hw
  fn _ _ hp hr := by simp only [Ty.requestsOk, Bool.and_eq_true, Ty.requestsOks_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.requestsOk] using h

theorem toTy_written {T : TypeTable} {σ : List (String × Ty)} {m : Nat}
    (hσ : ∀ p ∈ σ, p.2.Written T.has m) : (s : Surface.SurfaceTy) → {t : Ty} → Elab.toTy T σ s = .ok t →
    t.Written T.has m :=
  toTy_closed (P := Ty.Written T.has m) {
    int := ⟨rfl, rfl⟩, str := ⟨rfl, rfl⟩, bool := ⟨rfl, rfl⟩
    list := fun _ h => by simpa [Ty.Written, Ty.paramsBelow] using h
    opaqueTy := fun _ _ _ hu hw => opaqueTy_written hu hw
    adt := fun _ _ _ hd _ hw => ⟨Ty.within_adt.2 ⟨by rw [← TypeTable.decl_isSome, hd]; rfl, fun a ha => (hw a ha).1⟩,
      by simpa [Ty.paramsBelow] using fun a ha => (hw a ha).2⟩
    fn := fun _ _ hp hr => ⟨Ty.within_fn.2 ⟨fun a ha => (hp a ha).1, hr.1⟩,
      by simpa [Ty.paramsBelow] using ⟨fun a ha => (hp a ha).2, hr.2⟩⟩
    tuple := fun _ h => ⟨Ty.within_tuple.2 fun a ha => (h a ha).1, by simpa [Ty.paramsBelow] using fun a ha => (h a ha).2⟩ }
    hσ

theorem opaqueTy_paramsBelow {m : Nat} {name : String} {args : List Ty} {t : Ty}
    (h : opaqueTy? name args = some t) (ha : ∀ a ∈ args, a.paramsBelow m = true) : t.paramsBelow m = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, -, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.paramsBelow]
  · simp only at hm
    split at hm
    · cases hm
      simpa [Ty.paramsBelow] using ha
    · cases hm

theorem below_closed (T : TypeTable) (m : Nat) :
    ToTyClosed T (·.paramsBelow m = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.paramsBelow] using h
  opaqueTy _ _ _ hu hw := opaqueTy_paramsBelow hu hw
  adt _ _ _ _ _ hw := by simpa [Ty.paramsBelow] using hw
  fn _ _ hp hr := by simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.paramsBelow] using h

theorem opaqueTy_declOk {T : TypeName → Option TypeDecl} {name : String} {args : List Ty} {t : Ty}
    (h : opaqueTy? name args = some t) (ha : ∀ a ∈ args, a.declOk T = true) : t.declOk T = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, -, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.declOk]
  · simp only at hm
    split at hm
    · cases hm
      simpa [Ty.declOk] using ha
    · cases hm

theorem decl_closed (T : TypeTable) : ToTyClosed T (·.declOk T.decl = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.declOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_declOk hu hw
  adt _ d _ hd hl hw := Ty.declOk_adt.2 ⟨⟨d, hd, hl⟩, hw⟩
  fn _ _ hp hr := by simp only [Ty.declOk, Bool.and_eq_true, Ty.declOks_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.declOk] using h

theorem ok_closed (T : TypeTable) (g : Bool) : ToTyClosed T (Ty.Ok T g) where
  int := ⟨rfl, rfl, fun _ => rfl⟩
  str := ⟨rfl, rfl, fun _ => rfl⟩
  bool := ⟨rfl, rfl, fun _ => rfl⟩
  list t h := ⟨(requestsOk_closed T).list t h.requests, (decl_closed T).list t h.decl,
    fun hg => (below_closed T 0).list t (h.below hg)⟩
  opaqueTy n a t hu hw := ⟨(requestsOk_closed T).opaqueTy n a t hu fun x hx => (hw x hx).requests,
    (decl_closed T).opaqueTy n a t hu fun x hx => (hw x hx).decl,
    fun hg => (below_closed T 0).opaqueTy n a t hu fun x hx => (hw x hx).below hg⟩
  adt n d a hd hl hw := ⟨(requestsOk_closed T).adt n d a hd hl fun x hx => (hw x hx).requests,
    (decl_closed T).adt n d a hd hl fun x hx => (hw x hx).decl,
    fun hg => (below_closed T 0).adt n d a hd hl fun x hx => (hw x hx).below hg⟩
  fn ps r hp hr := ⟨(requestsOk_closed T).fn ps r (fun x hx => (hp x hx).requests) hr.requests,
    (decl_closed T).fn ps r (fun x hx => (hp x hx).decl) hr.decl,
    fun hg => (below_closed T 0).fn ps r (fun x hx => (hp x hx).below hg) (hr.below hg)⟩
  tuple ts h := ⟨(requestsOk_closed T).tuple ts fun x hx => (h x hx).requests,
    (decl_closed T).tuple ts fun x hx => (h x hx).decl,
    fun hg => (below_closed T 0).tuple ts fun x hx => (h x hx).below hg⟩

theorem opaqueTy_surfOk {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
    (ha : ∀ a ∈ args, a.surfOk = true) : t.surfOk = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, ⟨-, hk⟩, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.surfOk]
  · simp only at hm
    split at hm
    · rename_i hl
      cases hm
      simp only [Bool.not_eq_true'] at hk
      simp only [beq_iff_eq] at hl
      simpa [Ty.surfOk, hk, hl] using ha
    · cases hm

theorem surfOk_closed (T : TypeTable) : ToTyClosed T (·.surfOk = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.surfOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_surfOk hu hw
  adt _ _ _ _ _ hw := by simpa [Ty.surfOk] using hw
  fn ps _ hp hr := by
    simp only [Ty.surfOk, Bool.and_eq_true, Ty.paramsSurfOk_iff]
    exact ⟨fun p hpm => .inl (hp p hpm), hr⟩
  tuple _ h := by simpa [Ty.surfOk] using h

end Tazuna.Ir
