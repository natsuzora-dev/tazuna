import Tazuna.Ir.TyWithin
import Tazuna.Ir.TyRequests

/-! Every declared type a type names is a declaration of the table applied to as many arguments as it has parameters
(`declOk`), and instantiating a declaration's variants composes, a field of an instantiated variant being a field of
the declaration instantiated. -/

namespace Tazuna.Ir

namespace Ty

mutual
/-- Whether every declared type `t` names is a declaration of `T` with as many arguments as it has parameters. -/
def declOk (T : TypeName → Option TypeDecl) : Ty → Bool
  | .adt i a => ((T i).any fun d => a.length == d.params.length) && declOks T a
  | .list t | .bag t => declOk T t
  | .table k v => declOk T k && declOk T v
  | .tuple ts | .dsl _ ts => declOks T ts
  | .fn ps r => declOks T ps && declOk T r
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def declOks (T : TypeName → Option TypeDecl) : List Ty → Bool
  | [] => true
  | t :: ts => declOk T t && declOks T ts
end

section
variable {T : TypeName → Option TypeDecl}

@[simp] theorem declOks_iff : {ts : List Ty} → declOks T ts = true ↔ ∀ t ∈ ts, declOk T t = true
  | [] => by simp [declOks]
  | t :: ts => by simp [declOks, declOks_iff]

theorem declOk_adt {n : TypeName} {a : List Ty} : declOk T (.adt n a) = true ↔
    (∃ d, T n = some d ∧ a.length = d.params.length) ∧ ∀ u ∈ a, declOk T u = true := by
  simp only [declOk, Bool.and_eq_true, declOks_iff, Option.any_eq_true, beq_iff_eq]

mutual
theorem declOk_mono {T' : TypeName → Option TypeDecl} (hT : ∀ n d, T n = some d → T' n = some d) : (t : Ty) → declOk T t = true → declOk T' t = true
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h | .bag t, h => by simp only [declOk] at h ⊢; exact declOk_mono hT t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [declOk] at h ⊢; exact declOks_mono hT ts h
  | .fn ps r, h => by
    simp only [declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOks_mono hT ps h.1, declOk_mono hT r h.2⟩
  | .table k v, h => by
    simp only [declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_mono hT k h.1, declOk_mono hT v h.2⟩
  | .adt i a, h => by
    obtain ⟨⟨d, hd, hl⟩, ha⟩ := declOk_adt.1 h
    exact declOk_adt.2 ⟨⟨d, hT i d hd, hl⟩, fun u hu => declOk_mono hT u (ha u hu)⟩
theorem declOks_mono {T' : TypeName → Option TypeDecl} (hT : ∀ n d, T n = some d → T' n = some d) : (ts : List Ty) → declOks T ts = true →
    declOks T' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [declOks, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_mono hT t h.1, declOks_mono hT ts h.2⟩
end

mutual
theorem declOk_inst {args : List Ty} (ha : ∀ a ∈ args, declOk T a = true) : (t : Ty) → declOk T t = true →
    declOk T (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, declOk] at h ⊢; exact declOk_inst ha t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [inst, declOk] at h ⊢; exact declOks_inst ha ts h
  | .fn ps r, h => by
    simp only [inst, declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOks_inst ha ps h.1, declOk_inst ha r h.2⟩
  | .table k v, h => by
    simp only [inst, declOk, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_inst ha k h.1, declOk_inst ha v h.2⟩
  | .adt i a, h => by
    obtain ⟨⟨d, hd, hl⟩, ha'⟩ := declOk_adt.1 h
    simp only [inst]
    exact declOk_adt.2 ⟨⟨d, hd, by rw [TyAlg.insts_eq_map, List.length_map, hl]⟩, fun u hu => by
      rw [TyAlg.insts_eq_map] at hu
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      exact declOk_inst ha u' (ha' u' hu')⟩
theorem declOks_inst {args : List Ty} (ha : ∀ a ∈ args, declOk T a = true) : (ts : List Ty) →
    declOks T ts = true → declOks T (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, declOks, Bool.and_eq_true] at h ⊢
    exact ⟨declOk_inst ha t h.1, declOks_inst ha ts h.2⟩
end

end

theorem getElem?_insts {args : List Ty} : {ts : List Ty} → {k : Nat} → (insts args ts)[k]? = ts[k]?.map (inst args)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ts, k + 1 => by simp only [insts, List.getElem?_cons_succ]; exact getElem?_insts (ts := ts)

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

end Ty

/-- A declaration read at no arguments has its own variants. -/
theorem TypeDecl.alts_nil (d : TypeDecl) : d.alts [] = d.variants := Ty.instss_nil d.variants

/-- A type's declaration names only types of the table. -/
theorem TypeTable.decl_within {T : TypeTable} : {n : TypeName} → {d : TypeDecl} → T.decl n = some d →
    ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.within T.has = true
  | .prelude p, _, h => by
    cases h
    have : p.decl.within (fun _ => false) = true := by cases p <;> decide
    exact TypeDecl.within_iff.1 (TypeDecl.within_mono (fun _ h => absurd h (by decide)) this)
  | .declared _, _, h => TypeDecl.within_iff.1 (Declaration.within_of_ordered T.ordered _ (TypeTable.mem_of_lookup h))

/-- A declared type at arguments within the table has its fields within the table. -/
theorem TypeDecl.altsAt_within {T : TypeTable} {n : TypeName} {args : List Ty} (h : ∀ t ∈ args, t.within T.has = true) :
    ∀ a ∈ TypeDecl.altsAt T n args, ∀ u ∈ a.tys, u.within T.has = true := by
  intro a hm u hu
  rcases TypeDecl.altsAt_cases T n args with ⟨d, hd, ha⟩ | ⟨-, ha⟩ <;> rw [ha] at hm
  · obtain ⟨v, hv, f, hf, rfl⟩ := Ty.mem_instss_tys a hm u hu
    exact Ty.within_inst h _ (TypeTable.decl_within hd v hv f hf)
  · cases hm

mutual
/-- A type that names each declared type at its arity names only declarations of the table. -/
theorem Ty.within_of_declOk {T : TypeTable} : (t : Ty) → t.declOk T.decl = true → t.within T.has = true
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h | .bag t, h => by simp only [Ty.declOk, Ty.within] at h ⊢; exact Ty.within_of_declOk t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [Ty.declOk, Ty.within] at h ⊢; exact Ty.withins_of_declOks ts h
  | .fn ps r, h => by
    simp only [Ty.declOk, Ty.within, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.withins_of_declOks ps h.1, Ty.within_of_declOk r h.2⟩
  | .table k v, h => by
    simp only [Ty.declOk, Ty.within, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.within_of_declOk k h.1, Ty.within_of_declOk v h.2⟩
  | .adt i a, h => by
    obtain ⟨⟨d, hd, -⟩, ha⟩ := Ty.declOk_adt.1 h
    simp only [Ty.within, Bool.and_eq_true, Ty.withins_iff]
    exact ⟨by rw [← TypeTable.decl_isSome, hd]; rfl, fun u hu => Ty.within_of_declOk u (ha u hu)⟩
theorem Ty.withins_of_declOks {T : TypeTable} : (ts : List Ty) → Ty.declOks T.decl ts = true →
    Ty.withins T.has ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.declOks, Ty.withins, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.within_of_declOk t h.1, Ty.withins_of_declOks ts h.2⟩
end

/-- A type the elaborator writes: every declared type it names is in the table at its arity (so the type is within the
table, `Ty.Ok.within`), a kept request function keeps one, and a ground type names no parameter. -/
structure Ty.Ok (T : TypeTable) (ground : Bool) (t : Ty) : Prop where
  requests : t.requestsOk = true
  decl : t.declOk T.decl = true
  below : ground = true → t.paramsBelow 0 = true

theorem Ty.Ok.within {T : TypeTable} {g : Bool} {t : Ty} (h : Ty.Ok T g t) : t.within T.has = true :=
  Ty.within_of_declOk t h.decl

end Tazuna.Ir
