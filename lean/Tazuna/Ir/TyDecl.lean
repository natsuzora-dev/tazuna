import Tazuna.Ir.TyWithin

/-! What every custom type the elaborator builds keeps from its declaration: the variants the declaration gives its
arguments, as many arguments as the declaration has parameters. A pattern or a record update reads the variants off
the type, so they have the fields the inferred node has one entry per. -/

namespace Tazuna.Ir

namespace Ty

theorem samess_eq {vs ws : List (Alt Ty)} (h : (Ty.samess vs ws).isSome = true) : vs = ws := by
  obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 h; exact e

mutual
/-- Whether each custom type `t` holds outside its variants has, at the table `T`, the variants its declaration gives
its arguments, and as many arguments as the declaration has parameters. -/
def declOk (T : List TypeDecl) : Ty → Bool
  | .adt i a vs => (match T[i]? with
      | some d => a.length == d.params.length && (Ty.samess vs (d.alts a)).isSome
      | none => false) && declOks T a
  | .list t | .bag t => declOk T t
  | .table k v => declOk T k && declOk T v
  | .tuple ts | .dsl _ ts => declOks T ts
  | .fn ps r => declOks T ps && declOk T r
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def declOks (T : List TypeDecl) : List Ty → Bool
  | [] => true
  | t :: ts => declOk T t && declOks T ts
end

variable {T : List TypeDecl}

@[simp] theorem declOks_iff : {ts : List Ty} → declOks T ts = true ↔ ∀ t ∈ ts, declOk T t = true
  | [] => by simp [declOks]
  | t :: ts => by simp [declOks, declOks_iff]

theorem declOk_adt {i : Nat} {a : List Ty} {vs : List (Alt Ty)} : declOk T (.adt i a vs) = true ↔
    (∃ d, T[i]? = some d ∧ a.length = d.params.length ∧ vs = d.alts a) ∧ ∀ u ∈ a, declOk T u = true := by
  simp only [declOk, Bool.and_eq_true, declOks_iff]
  constructor
  · rintro ⟨h, ha⟩
    refine ⟨?_, ha⟩
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨d, hd, h.1, samess_eq h.2⟩
    · cases h
  · rintro ⟨⟨d, hd, hl, rfl⟩, ha⟩
    refine ⟨?_, ha⟩
    simp only [hd, hl, beq_self_eq_true, Ty_samess_self, Bool.and_self]

mutual
theorem declOk_mono {T' : List TypeDecl} (hT : T <+: T') : (t : Ty) → declOk T t = true → declOk T' t = true
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h | .bag t, h => by simp only [declOk] at h ⊢; exact declOk_mono hT t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [declOk] at h ⊢; exact declOks_mono hT ts h
  | .fn ps r, h => by
    simp only [declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOks_mono hT ps h.1, declOk_mono hT r h.2⟩
  | .table k v, h => by
    simp only [declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_mono hT k h.1, declOk_mono hT v h.2⟩
  | .adt i a vs, h => by
    have ⟨⟨d, hd, hl, he⟩, _⟩ := declOk_adt.1 h
    simp only [declOk, Bool.and_eq_true] at h ⊢
    refine ⟨?_, declOks_mono hT a h.2⟩
    obtain ⟨t, rfl⟩ := hT
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1, hd]
    subst he
    simp [hl, Ty_samess_self]
theorem declOks_mono {T' : List TypeDecl} (hT : T <+: T') : (ts : List Ty) → declOks T ts = true →
    declOks T' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declOks, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_mono hT t h.1, declOks_mono hT ts h.2⟩
end

theorem getElem?_insts {args : List Ty} : {ts : List Ty} → {k : Nat} → (insts args ts)[k]? = ts[k]?.map (inst args)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, k + 1 => by simp only [insts, List.getElem?_cons_succ]; exact getElem?_insts (ts := ts)

theorem length_insts {args : List Ty} : {ts : List Ty} → (insts args ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [insts, length_insts (ts := ts)]

mutual
/-- Instantiating twice is instantiating once at the instantiated arguments, when the type's parameters are below the
first arguments' count. -/
theorem inst_inst (args a : List Ty) : (t : Ty) → paramsBelow a.length t = true →
    inst args (inst a t) = inst (insts args a) t
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, h => by
    simp only [paramsBelow, decide_eq_true_eq] at h
    simp [inst, List.getElem?_eq_getElem h, getElem?_insts]
  | .list t, h => by simp only [inst, paramsBelow] at h ⊢; rw [inst_inst args a t h]
  | .bag t, h => by simp only [inst, paramsBelow] at h ⊢; rw [inst_inst args a t h]
  | .tuple ts, h => by simp only [inst, paramsBelow] at h ⊢; rw [insts_insts args a ts h]
  | .dsl _ ts, h => by simp only [inst, paramsBelow] at h ⊢; rw [insts_insts args a ts h]
  | .fn ps r, h => by
    simp only [inst, paramsBelow, Bool.and_eq_true] at h ⊢
    rw [insts_insts args a ps h.1, inst_inst args a r h.2]
  | .adt _ ts vs, h => by
    simp only [inst, paramsBelow, Bool.and_eq_true] at h ⊢
    rw [insts_insts args a ts h.1, instss_instss args a vs h.2]
  | .table k v, h => by
    simp only [inst, paramsBelow, Bool.and_eq_true] at h ⊢
    rw [inst_inst args a k h.1, inst_inst args a v h.2]
theorem insts_insts (args a : List Ty) : (ts : List Ty) → paramsBelows a.length ts = true →
    insts args (insts a ts) = insts (insts args a) ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, paramsBelows, Bool.and_eq_true] at h ⊢
    rw [inst_inst args a t h.1, insts_insts args a ts h.2]
theorem instss_instss (args a : List Ty) : (vs : List (Alt Ty)) → paramsBelowss a.length vs = true →
    instss args (instss a vs) = instss (insts args a) vs
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [instss, paramsBelowss, Bool.and_eq_true] at h ⊢
    rw [instFields_instFields args a fs h.1, instss_instss args a vs h.2]
theorem instFields_instFields (args a : List Ty) : (fs : List (Field Ty)) → paramsBelowFields a.length fs = true →
    instFields args (instFields a fs) = instFields (insts args a) fs
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [instFields, paramsBelowFields, Bool.and_eq_true] at h ⊢
    rw [inst_inst args a t h.1, instFields_instFields args a fs h.2]
end

/-- What `declOk` needs of the table to survive instantiation: each declaration's field types hold only its
parameters. -/
abbrev ParamsOk (T : List TypeDecl) : Prop :=
  ∀ (i : Nat) (d : TypeDecl), T[i]? = some d → ∀ v ∈ d.variants, ∀ f ∈ v.fields,
    f.ty.paramsBelow d.params.length = true

theorem alts_inst {d : TypeDecl} (hd : ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.paramsBelow d.params.length = true)
    {args a : List Ty} (hl : a.length = d.params.length) : instss args (d.alts a) = d.alts (insts args a) := by
  unfold TypeDecl.alts
  rw [instss_instss args a d.variants (paramsBelowss_iff.2 fun v hv t ht => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht
    exact hl ▸ hd v hv f hf)]

mutual
theorem declOk_inst (hT : ParamsOk T) {args : List Ty} (ha : ∀ a ∈ args, declOk T a = true) : (t : Ty) →
    declOk T t = true → declOk T (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, declOk] at h ⊢; exact declOk_inst hT ha t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [inst, declOk] at h ⊢; exact declOks_inst hT ha ts h
  | .fn ps r, h => by
    simp only [inst, declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOks_inst hT ha ps h.1, declOk_inst hT ha r h.2⟩
  | .table k v, h => by
    simp only [inst, declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_inst hT ha k h.1, declOk_inst hT ha v h.2⟩
  | .adt i a vs, h => by
    have ⟨⟨d, hd, hl, he⟩, _⟩ := declOk_adt.1 h
    have hrest : declOks T a = true := by simp only [declOk, Bool.and_eq_true] at h; exact h.2
    simp only [inst]
    refine declOk_adt.2 ⟨⟨d, hd, by rw [length_insts, hl], ?_⟩, declOks_iff.1 (declOks_inst hT ha a hrest)⟩
    rw [he, alts_inst (hT i d hd) hl]
theorem declOks_inst (hT : ParamsOk T) {args : List Ty} (ha : ∀ a ∈ args, declOk T a = true) : (ts : List Ty) →
    declOks T ts = true → declOks T (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, declOks, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_inst hT ha t h.1, declOks_inst hT ha ts h.2⟩
end

theorem mem_instss_tys {args : List Ty} : {vs : List (Alt Ty)} → ∀ w ∈ instss args vs, ∀ u ∈ w.tys,
    ∃ v ∈ vs, ∃ f ∈ v.fields, u = inst args f.ty
  | [], _, hw, _, _ => by cases hw
  | ⟨n, fs⟩ :: vs, w, hw, u, hu => by
    simp only [instss, List.mem_cons] at hw
    rcases hw with rfl | hw
    · have : ∀ fs : List (Field Ty), ∀ u ∈ (instFields args fs).map Field.ty, ∃ f ∈ fs, u = inst args f.ty := by
        intro fs; induction fs with
        | nil => intro u hu; cases hu
        | cons f fs ih =>
          obtain ⟨l, t⟩ := f
          intro u hu
          simp only [instFields, List.map_cons, List.mem_cons] at hu
          rcases hu with rfl | hu
          · exact ⟨⟨l, t⟩, List.mem_cons_self, rfl⟩
          · obtain ⟨f, hf, e⟩ := ih u hu; exact ⟨f, List.mem_cons_of_mem _ hf, e⟩
      obtain ⟨f, hf, e⟩ := this fs u hu
      exact ⟨⟨n, fs⟩, List.mem_cons_self, f, hf, e⟩
    · obtain ⟨v, hv, f, hf, e⟩ := mem_instss_tys w hw u hu
      exact ⟨v, List.mem_cons_of_mem _ hv, f, hf, e⟩

/-- A field type of a custom type that keeps its declaration's variants keeps theirs, when the table's field types do. -/
theorem declOk_field (hT : ParamsOk T)
    (hf : ∀ (i : Nat) (d : TypeDecl), T[i]? = some d → ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.declOk T = true) {i : Nat} {a : List Ty}
    {vs : List (Alt Ty)} (h : declOk T (.adt i a vs) = true) : ∀ w ∈ vs, ∀ u ∈ w.tys, declOk T u = true := by
  intro w hw u hu
  have ⟨⟨d, hd, _, he⟩, ha⟩ := declOk_adt.1 h
  subst he
  obtain ⟨v, hv, f, hfm, rfl⟩ := mem_instss_tys w hw u hu
  exact declOk_inst hT ha f.ty (hf i d hd v hv f hfm)

end Ty

end Tazuna.Ir
