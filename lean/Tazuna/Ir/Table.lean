import Tazuna.Ir.Resolve
import Tazuna.Ir.TextBy
import Tazuna.Ir.TyEffects
import Tazuna.Ir.TyAdts
import Tazuna.Ir.TyDecl
import Tazuna.Ir.TyErase

/-! What the type table guarantees the types read from it: each declaration's field types name declared types of the
table and only the declaration's own parameters, and each built-in's type names prelude types and only its own type
variables. So a field or built-in type instantiated at as many arguments as there are parameters leaves none open. -/

namespace Tazuna.Ir

/-- The declaration's field types name declared types of `T` and only its own parameters, hold no `EffectClosure`
(`Ty.effectsOk`), their custom types' variants are told apart (`Ty.adtsOk`), each is its declaration's at its
arguments (`Ty.declOk`), inference can write each (`Ty.surfOk`), and none holds a kept function (`Ty.keptFree`). -/
def TypeDecl.FieldsOk (T : List TypeDecl) (d : TypeDecl) : Prop :=
  ∀ v ∈ d.variants, ∀ f ∈ v.fields,
    f.ty.within T.length = true ∧ f.ty.paramsBelow d.params.length = true ∧ f.ty.effectsOk = true ∧
      f.ty.adtsOk (labelIn T) = true ∧ f.ty.declOk T = true ∧ f.ty.surfOk = true ∧ f.ty.keptFree = true

/-- The declaration's variants have distinct names and atoms, and each variant a wire key per field. -/
def TypeDecl.Distinct (d : TypeDecl) : Prop :=
  (d.variants.map (·.name)).Nodup ∧ (d.variants.map (atomName ·.name)).Nodup ∧
    ∀ v ∈ d.variants, (labelKeys v.labels).Nodup

/-- What the loader guarantees its type table: well-formed declarations, the first of them `Nil`. -/
structure TableOk (T : List TypeDecl) : Prop where
  fields : ∀ d ∈ T, d.FieldsOk T
  distinct : ∀ d ∈ T, d.Distinct
  nil : T[0]? = some PreludeTy.nil.decl
  /-- A type's text names its declaration: the names are distinct, and each but the prelude's is a qualified Gleam
  name neither built in nor owned by tazuna. -/
  names : (T.map (·.name)).Nodup
  named : ∀ d ∈ T, d ∈ prelude ∨
    (Elab.qualifiedName d.name = true ∧ Elab.ownedByTazuna d.name = false ∧ Elab.builtinName d.name = false)

theorem prelude_table : TableOk prelude := by
  have h : prelude.all (fun d => d.variants.all fun v => v.fields.all fun f =>
      f.ty.within prelude.length && (f.ty.paramsBelow d.params.length && (f.ty.effectsOk &&
        (f.ty.adtsOk (labelIn prelude) && (f.ty.declOk prelude && (f.ty.surfOk && f.ty.keptFree)))))) = true := by decide
  have hd : prelude.all (fun d => decide (d.variants.map (·.name)).Nodup && decide (d.variants.map (atomName ·.name)).Nodup &&
      d.variants.all fun v => decide (labelKeys v.labels).Nodup) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h hd
  exact ⟨h, fun d hm => ⟨(hd d hm).1.1, (hd d hm).1.2, (hd d hm).2⟩, rfl, by decide, fun d hd => .inl hd⟩

theorem Prim.ty_ok (p : Prim) : p.ty.within prelude.length = true ∧ p.ty.paramsBelow p.sig.tvars.length = true ∧
    p.ty.effectsOk = true ∧ p.ty.adtsOk (labelIn prelude) = true ∧ p.ty.declOk prelude = true := by
  cases p <;> decide

theorem Prim.surfaceTy_ok (p : Prim) : p.surfaceTy.within prelude.length = true ∧
    p.surfaceTy.paramsBelow p.sig.tvars.length = true ∧ p.surfaceTy.declOk prelude = true := by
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

theorem opaqueTy_within {n : Nat} {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
    (ha : ∀ a ∈ args, a.within n = true) : t.within n = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, -, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.within]
  · simp only at hm
    split at hm
    · cases hm
      exact Ty.within_dsl.2 ha
    · cases hm

theorem opaqueTy_effectsOk {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
    (ha : ∀ a ∈ args, a.effectsOk = true) : t.effectsOk = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, ⟨-, hk⟩, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.effectsOk]
  · simp only at hm
    split at hm
    · cases hm
      have hne : k ≠ .effectClosure := by rintro rfl; simp [Dsl.kept] at hk
      simp only [Ty.effectsOk, Bool.and_eq_true, Bool.or_eq_true, Ty.effectsOks_iff]
      exact ⟨Or.inl (by simpa using hne), ha⟩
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

/-- A property of types that holds of what `toTy` builds from types that have it: of the types it writes itself, of
the opaque types `opaqueTy?` makes, and of a declared type of the table at arguments that have it. -/
structure ToTyClosed (T : List TypeDecl) (P : Ty → Prop) : Prop where
  int : P .int
  str : P .str
  bool : P .bool
  list : ∀ t, P t → P (.list t)
  opaqueTy : ∀ name args t, opaqueTy? name args = some t → (∀ a ∈ args, P a) → P t
  adt : ∀ n i d args, Elab.typeIndex T n = some i → T[i]? = some d → args.length = d.params.length → (∀ a ∈ args, P a) →
    P (.adt i args (d.alts args))
  fn : ∀ ps r, (∀ p ∈ ps, P p) → P r → P (.fn ps r)
  tuple : ∀ ts, (∀ t ∈ ts, P t) → P (.tuple ts)

/-- `toTy` with type variables bound to types that have a closed property gives a type that has it. -/
theorem toTy_closed {T : List TypeDecl} {P : Ty → Prop} (hP : ToTyClosed T P) {σ : List (String × Ty)}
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
            · rename_i hn
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hn
              simp [pure, Except.pure] at h
              subst h
              exact hP.adt n i d tys hi hd hn.2.symm hw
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

theorem TableOk.alts_within {T : List TypeDecl} (hT : TableOk T) {i : Nat} {d : TypeDecl} (hd : T[i]? = some d)
    {args : List Ty} (ha : ∀ a ∈ args, a.within T.length = true) :
    ∀ v ∈ d.alts args, ∀ u ∈ v.tys, u.within T.length = true := by
  have hvs : Ty.withinss T.length d.variants = true := Ty.withinss_iff.2 fun v hv u hu => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact (hT.fields d (List.mem_of_getElem? hd) v hv f hf).1
  exact Ty.withinss_iff.1 (Ty.withinss_inst ha d.variants hvs)

/-- `Ty.within` of the table's length is closed under `toTy`. -/
theorem TableOk.within_closed {T : List TypeDecl} (hT : TableOk T) : ToTyClosed T (·.within T.length = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa using h
  opaqueTy _ _ _ hu hw := opaqueTy_within hu hw
  adt _ i _ _ hi hd _ hw := Ty.within_adt.2 ⟨typeIndex_lt hi, hw, hT.alts_within hd hw⟩
  fn _ _ hp hr := Ty.within_fn.2 ⟨hp, hr⟩
  tuple _ h := Ty.within_tuple.2 h


theorem TableOk.alts_effectsOk {T : List TypeDecl} (hT : TableOk T) {i : Nat} {d : TypeDecl} (hd : T[i]? = some d)
    {args : List Ty} (ha : ∀ a ∈ args, a.effectsOk = true) :
    ∀ v ∈ d.alts args, ∀ u ∈ v.tys, u.effectsOk = true := by
  have hvs : Ty.effectsOkss d.variants = true := Ty.effectsOkss_iff.2 fun v hv u hu => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact (hT.fields d (List.mem_of_getElem? hd) v hv f hf).2.2.1
  exact Ty.effectsOkss_iff.1 (Ty.effectsOkss_inst ha d.variants hvs)

/-- `Ty.effectsOk` is closed under `toTy`: no type it writes keeps an effect function. -/
theorem TableOk.effectsOk_closed {T : List TypeDecl} (hT : TableOk T) : ToTyClosed T (·.effectsOk = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.effectsOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_effectsOk hu hw
  adt _ _ _ _ _ hd _ hw := by
    simp only [Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff, Ty.effectsOkss_iff]
    exact ⟨hw, hT.alts_effectsOk hd hw⟩
  fn _ _ hp hr := by simp only [Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.effectsOk] using h

/-- A type `toTy` reads with a table whose declarations are well formed and parameters bound to written types is
written. -/
theorem toTy_written {T : List TypeDecl} (hT : TableOk T) {σ : List (String × Ty)} {m : Nat}
    (hσ : ∀ p ∈ σ, p.2.Written T.length m) : (s : Surface.SurfaceTy) → {t : Ty} → Elab.toTy T σ s = .ok t →
    t.Written T.length m :=
  toTy_closed (P := Ty.Written T.length m) {
    int := ⟨rfl, rfl⟩, str := ⟨rfl, rfl⟩, bool := ⟨rfl, rfl⟩
    list := fun _ h => by simpa [Ty.Written, Ty.paramsBelow] using h
    opaqueTy := fun _ _ _ hu hw => opaqueTy_written hu hw
    adt := fun _ i d _ hi hd hl hw => ⟨Ty.within_adt.2 ⟨typeIndex_lt hi, fun a ha => (hw a ha).1,
        hT.alts_within hd fun a ha => (hw a ha).1⟩, by
      simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff]
      refine ⟨fun a ha => (hw a ha).2, Ty.paramsBelowss_inst (fun a ha => (hw a ha).2) _ ?_⟩
      rw [hl, Ty.paramsBelowss_iff]
      intro v hv u hu
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
      exact (hT.fields d (List.mem_of_getElem? hd) v hv f hf).2.1⟩
    fn := fun _ _ hp hr => ⟨Ty.within_fn.2 ⟨fun a ha => (hp a ha).1, hr.1⟩,
      by simpa [Ty.paramsBelow] using ⟨fun a ha => (hp a ha).2, hr.2⟩⟩
    tuple := fun _ h => ⟨Ty.within_tuple.2 fun a ha => (h a ha).1, by simpa [Ty.paramsBelow] using fun a ha => (h a ha).2⟩ }
    hσ

theorem opaqueTy_adtsOk {L : String → Bool} {name : String} {args : List Ty} {t : Ty}
    (h : opaqueTy? name args = some t) (ha : ∀ a ∈ args, a.adtsOk L = true) : t.adtsOk L = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, -, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.adtsOk]
  · simp only at hm
    split at hm
    · cases hm
      simpa [Ty.adtsOk] using ha
    · cases hm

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

/-- The declaration at `i` of a well-formed table gives its types variants told apart. -/
theorem TableOk.altsOk {T : List TypeDecl} (hT : TableOk T) {i : Nat} {d : TypeDecl} (hd : T[i]? = some d)
    (args : List Ty) : Ty.altsOk (labelIn T) i (d.alts args) = true := by
  rw [TypeDecl.alts, Ty.altsOk_shape (Ty.instss_shape args d.variants)]
  have hm := List.mem_of_getElem? hd
  obtain ⟨hn, ha, hk⟩ := hT.distinct d hm
  simp only [Ty.altsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.all_eq_true]
  refine ⟨⟨⟨?_, hn⟩, ha⟩, fun v hv => ⟨hk v hv, fun l hl x hx => ?_⟩⟩
  · by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [show PreludeTy.nil.index = 0 from rfl, hT.nil] at hd
      cases hd
      decide
    · simp [hi]
  · subst hx
    obtain ⟨f, hf, he⟩ := List.mem_map.1 hl
    exact List.any_eq_true.2 ⟨d, hm, List.any_eq_true.2 ⟨v, hv, List.any_eq_true.2 ⟨f, hf, by simp [he]⟩⟩⟩

/-- `Ty.adtsOk` of the table's labels is closed under `toTy`. -/
theorem TableOk.adts_closed {T : List TypeDecl} (hT : TableOk T) : ToTyClosed T (·.adtsOk (labelIn T) = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.adtsOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_adtsOk hu hw
  adt _ _ d args _ hd _ hw := by
    refine Ty.adtsOk_adt.2 ⟨hT.altsOk hd args, hw, Ty.adtsOkss_iff.1 (Ty.adtsOkss_inst hw _ (Ty.adtsOkss_iff.2 ?_))⟩
    intro v hv u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact (hT.fields d (List.mem_of_getElem? hd) v hv f hf).2.2.2.1
  fn _ _ hp hr := by simp only [Ty.adtsOk, Bool.and_eq_true, Ty.adtsOks_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.adtsOk] using h

/-- `Ty.paramsBelow m` is closed under `toTy`: a declared type's variants hold only its arguments' parameters. -/
theorem TableOk.below_closed {T : List TypeDecl} (hT : TableOk T) (m : Nat) :
    ToTyClosed T (·.paramsBelow m = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.paramsBelow] using h
  opaqueTy _ _ _ hu hw := opaqueTy_paramsBelow hu hw
  adt _ _ d _ _ hd hl hw := by
    simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff]
    refine ⟨hw, Ty.paramsBelowss_inst hw _ ?_⟩
    rw [hl, Ty.paramsBelowss_iff]
    intro v hv u hu
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hu
    exact (hT.fields d (List.mem_of_getElem? hd) v hv f hf).2.1
  fn _ _ hp hr := by simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.paramsBelow] using h

/-- Everything `Ty.Ok` asks is closed under `toTy`. -/
theorem TableOk.ok_closed {T : List TypeDecl} (hT : TableOk T) (g : Bool) : ToTyClosed T (Ty.Ok T g) where
  int := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  str := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  bool := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  list t h := ⟨hT.within_closed.list t h.1, hT.effectsOk_closed.list t h.2.1, hT.adts_closed.list t h.2.2.1,
    fun hg => (hT.below_closed 0).list t (h.2.2.2 hg)⟩
  opaqueTy n a t hu hw := ⟨hT.within_closed.opaqueTy n a t hu fun x hx => (hw x hx).1,
    hT.effectsOk_closed.opaqueTy n a t hu fun x hx => (hw x hx).2.1,
    hT.adts_closed.opaqueTy n a t hu fun x hx => (hw x hx).2.2.1,
    fun hg => (hT.below_closed 0).opaqueTy n a t hu fun x hx => (hw x hx).2.2.2 hg⟩
  adt n i d a hi hd hl hw := ⟨hT.within_closed.adt n i d a hi hd hl fun x hx => (hw x hx).1,
    hT.effectsOk_closed.adt n i d a hi hd hl fun x hx => (hw x hx).2.1,
    hT.adts_closed.adt n i d a hi hd hl fun x hx => (hw x hx).2.2.1,
    fun hg => (hT.below_closed 0).adt n i d a hi hd hl fun x hx => (hw x hx).2.2.2 hg⟩
  fn ps r hp hr := ⟨hT.within_closed.fn ps r (fun x hx => (hp x hx).1) hr.1,
    hT.effectsOk_closed.fn ps r (fun x hx => (hp x hx).2.1) hr.2.1,
    hT.adts_closed.fn ps r (fun x hx => (hp x hx).2.2.1) hr.2.2.1,
    fun hg => (hT.below_closed 0).fn ps r (fun x hx => (hp x hx).2.2.2 hg) (hr.2.2.2 hg)⟩
  tuple ts h := ⟨hT.within_closed.tuple ts fun x hx => (h x hx).1,
    hT.effectsOk_closed.tuple ts fun x hx => (h x hx).2.1,
    hT.adts_closed.tuple ts fun x hx => (h x hx).2.2.1,
    fun hg => (hT.below_closed 0).tuple ts fun x hx => (h x hx).2.2.2 hg⟩

theorem TableOk.paramsOk {T : List TypeDecl} (hT : TableOk T) : Ty.ParamsOk T :=
  fun _ d hd v hv f hf => (hT.fields d (List.mem_of_getElem? hd) v hv f hf).2.1

theorem TableOk.declFields {T : List TypeDecl} (hT : TableOk T) :
    ∀ (i : Nat) (d : TypeDecl), T[i]? = some d → ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.declOk T = true :=
  fun _ d hd v hv f hf => (hT.fields d (List.mem_of_getElem? hd) v hv f hf).2.2.2.2.1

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

/-- What `toTy` builds inference can write, where the type variables are such. -/
theorem surfOk_closed (T : List TypeDecl) : ToTyClosed T (·.surfOk = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.surfOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_surfOk hu hw
  adt _ _ _ _ _ _ _ hw := by simpa [Ty.surfOk] using hw
  fn ps _ hp hr := by
    simp only [Ty.surfOk, Bool.and_eq_true, Ty.paramsSurfOk_iff]
    exact ⟨fun p hpm => .inl (hp p hpm), hr⟩
  tuple _ h := by simpa [Ty.surfOk] using h

theorem opaqueTy_declOk {T : List TypeDecl} {name : String} {args : List Ty} {t : Ty}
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

/-- `Ty.declOk` is closed under `toTy`: a declared type it builds has its declaration's variants. -/
theorem decl_closed (T : List TypeDecl) : ToTyClosed T (·.declOk T = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.declOk] using h
  opaqueTy _ _ _ hu hw := opaqueTy_declOk hu hw
  adt _ _ d _ _ hd hl hw := Ty.declOk_adt.2 ⟨⟨d, hd, hl, rfl⟩, hw⟩
  fn _ _ hp hr := by simp only [Ty.declOk, Bool.and_eq_true, Ty.declOks_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.declOk] using h

/-- What the elaborator keeps of every type it builds: `Ty.Ok`, and each custom type it holds is its declaration's at
its arguments (`Ty.declOk`). -/
abbrev Ty.OkD (T : List TypeDecl) (ground : Bool) (t : Ty) : Prop := Ty.Ok T ground t ∧ t.declOk T = true

theorem TableOk.okD_closed {T : List TypeDecl} (hT : TableOk T) (g : Bool) : ToTyClosed T (Ty.OkD T g) where
  int := ⟨(hT.ok_closed g).int, rfl⟩
  str := ⟨(hT.ok_closed g).str, rfl⟩
  bool := ⟨(hT.ok_closed g).bool, rfl⟩
  list t h := ⟨(hT.ok_closed g).list t h.1, (decl_closed T).list t h.2⟩
  opaqueTy n a t hu hw := ⟨(hT.ok_closed g).opaqueTy n a t hu fun x hx => (hw x hx).1,
    (decl_closed T).opaqueTy n a t hu fun x hx => (hw x hx).2⟩
  adt n i d a hi hd hl hw := ⟨(hT.ok_closed g).adt n i d a hi hd hl fun x hx => (hw x hx).1,
    (decl_closed T).adt n i d a hi hd hl fun x hx => (hw x hx).2⟩
  fn ps r hp hr := ⟨(hT.ok_closed g).fn ps r (fun x hx => (hp x hx).1) hr.1,
    (decl_closed T).fn ps r (fun x hx => (hp x hx).2) hr.2⟩
  tuple ts h := ⟨(hT.ok_closed g).tuple ts fun x hx => (h x hx).1, (decl_closed T).tuple ts fun x hx => (h x hx).2⟩

end Tazuna.Ir
