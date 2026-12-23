import Tazuna.Ir.Ty

namespace Tazuna.Ir

/-- Whether `N` holds the name, a prelude type's being in every table. -/
def TypeName.within (N : DeclaredName → Bool) : TypeName → Bool
  | .prelude _ => true
  | .declared n => N n

@[simp] theorem TypeName.within_prelude {N : DeclaredName → Bool} {p : PreludeTy} : (TypeName.prelude p).within N = true := rfl
@[simp] theorem TypeName.within_declared {N : DeclaredName → Bool} {n : DeclaredName} : (TypeName.declared n).within N = N n := rfl

theorem TypeName.within_mono {N M : DeclaredName → Bool} (h : ∀ n, N n = true → M n = true) :
    {n : TypeName} → n.within N = true → n.within M = true
  | .prelude _, _ => rfl
  | .declared n, hn => h n hn

namespace Ty

mutual
/-- Whether `N` holds each declared type `t` names. A prelude type is in every table. -/
def within (N : DeclaredName → Bool) : Ty → Bool
  | .adt n ts => n.within N && withins N ts
  | .list t | .bag t => within N t
  | .tuple ts | .dsl _ ts => withins N ts
  | .fn ps r => withins N ps && within N r
  | .table k v => within N k && within N v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def withins (N : DeclaredName → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => within N t && withins N ts
end

variable {N : DeclaredName → Bool}

@[simp] theorem withins_iff : {ts : List Ty} → withins N ts = true ↔ ∀ t ∈ ts, within N t = true
  | [] => by simp [withins]
  | t :: ts => by simp [withins, withins_iff]

@[simp] theorem within_adt {n : TypeName} {ts : List Ty} :
    within N (.adt n ts) = true ↔ n.within N = true ∧ ∀ t ∈ ts, within N t = true := by
  simp [within]

@[simp] theorem within_tuple {ts : List Ty} : within N (.tuple ts) = true ↔ ∀ t ∈ ts, within N t = true := by
  simp [within]

@[simp] theorem within_dsl {k : Dsl} {ts : List Ty} : within N (.dsl k ts) = true ↔ ∀ t ∈ ts, within N t = true := by
  simp [within]

@[simp] theorem within_fn {ps : List Ty} {r : Ty} :
    within N (.fn ps r) = true ↔ (∀ t ∈ ps, within N t = true) ∧ within N r = true := by
  simp [within]

@[simp] theorem within_list {t : Ty} : within N (.list t) = within N t := by simp [within]
@[simp] theorem within_bag {t : Ty} : within N (.bag t) = within N t := by simp [within]

@[simp] theorem within_table {k v : Ty} : within N (.table k v) = true ↔ within N k = true ∧ within N v = true := by
  simp [within]

@[simp] theorem within_int : within N .int = true := rfl
@[simp] theorem within_str : within N .str = true := rfl
@[simp] theorem within_bool : within N .bool = true := rfl
@[simp] theorem within_param {k : Nat} : within N (.param k) = true := rfl
@[simp] theorem within_point {u : TimeUnit} : within N (.point u) = true := rfl
@[simp] theorem within_span : within N .span = true := rfl
@[simp] theorem within_id : within N .id = true := rfl

mutual
theorem within_inst {args : List Ty} (ha : ∀ a ∈ args, within N a = true) : (t : Ty) → within N t = true →
    within N (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, _ => by
    simp only [inst]
    cases h : args[k]? with
    | none => rfl
    | some a => exact ha a (List.mem_of_getElem? h)
  | .list t, h | .bag t, h => by simp only [inst, within] at h ⊢; exact within_inst ha t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [inst, within] at h ⊢; exact withins_inst ha ts h
  | .fn ps r, h => by
    simp only [inst, within, Bool.and_eq_true] at h ⊢
    exact ⟨withins_inst ha ps h.1, within_inst ha r h.2⟩
  | .adt n ts, h => by
    simp only [inst, within, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, withins_inst ha ts h.2⟩
  | .table k v, h => by
    simp only [inst, within, Bool.and_eq_true] at h ⊢
    exact ⟨within_inst ha k h.1, within_inst ha v h.2⟩
theorem withins_inst {args : List Ty} (ha : ∀ a ∈ args, within N a = true) : (ts : List Ty) → withins N ts = true →
    withins N (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, withins, Bool.and_eq_true] at h ⊢
    exact ⟨within_inst ha t h.1, withins_inst ha ts h.2⟩
end

mutual
theorem within_mono {M : DeclaredName → Bool} (hm : ∀ k, N k = true → M k = true) : (t : Ty) → within N t = true → within M t = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ | .param _, _ => rfl
  | .list t, h | .bag t, h => by simp only [within] at h ⊢; exact within_mono hm t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [within] at h ⊢; exact withins_mono hm ts h
  | .fn ps r, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨withins_mono hm ps h.1, within_mono hm r h.2⟩
  | .adt n ts, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨TypeName.within_mono hm h.1, withins_mono hm ts h.2⟩
  | .table k v, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨within_mono hm k h.1, within_mono hm v h.2⟩
theorem withins_mono {M : DeclaredName → Bool} (hm : ∀ k, N k = true → M k = true) : (ts : List Ty) → withins N ts = true → withins M ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [withins, Bool.and_eq_true] at h ⊢
    exact ⟨within_mono hm t h.1, withins_mono hm ts h.2⟩
end

section
variable {n : Nat}

mutual
def paramsBelow (n : Nat) : Ty → Bool
  | .adt _ ts => paramsBelows n ts
  | .tuple ts | .dsl _ ts => paramsBelows n ts
  | .list t | .bag t => paramsBelow n t
  | .fn ps r => paramsBelows n ps && paramsBelow n r
  | .table k v => paramsBelow n k && paramsBelow n v
  | .param k => decide (k < n)
  | .int | .str | .bool | .point _ | .span | .id => true
def paramsBelows (n : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => paramsBelow n t && paramsBelows n ts
end

@[simp] theorem paramsBelows_iff : {ts : List Ty} → paramsBelows n ts = true ↔ ∀ t ∈ ts, paramsBelow n t = true
  | [] => by simp [paramsBelows]
  | t :: ts => by simp [paramsBelows, paramsBelows_iff]

mutual
theorem paramsBelow_inst {args : List Ty} (ha : ∀ a ∈ args, paramsBelow n a = true) : (t : Ty) →
    paramsBelow args.length t = true → paramsBelow n (inst args t) = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .param k, h => by
    simp only [paramsBelow, decide_eq_true_eq] at h
    simp only [inst, List.getElem?_eq_getElem h, Option.getD_some]
    exact ha _ (List.getElem_mem h)
  | .list t, h | .bag t, h => by simp only [inst, paramsBelow] at h ⊢; exact paramsBelow_inst ha t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [inst, paramsBelow] at h ⊢; exact paramsBelows_inst ha ts h
  | .fn ps r, h => by
    simp only [inst, paramsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨paramsBelows_inst ha ps h.1, paramsBelow_inst ha r h.2⟩
  | .adt _ ts, h => by
    simp only [inst, paramsBelow] at h ⊢
    exact paramsBelows_inst ha ts h
  | .table k v, h => by
    simp only [inst, paramsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨paramsBelow_inst ha k h.1, paramsBelow_inst ha v h.2⟩
theorem paramsBelows_inst {args : List Ty} (ha : ∀ a ∈ args, paramsBelow n a = true) : (ts : List Ty) →
    paramsBelows args.length ts = true → paramsBelows n (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, paramsBelows, Bool.and_eq_true] at h ⊢
    exact ⟨paramsBelow_inst ha t h.1, paramsBelows_inst ha ts h.2⟩
end

end

end Ty

section
variable {N : DeclaredName → Bool}

theorem Ty.within_nil : Ty.nil.within N = true := by simp [Ty.nil]

theorem Ty.within_result {a e : Ty} : (Ty.result a e).within N = true ↔ a.within N = true ∧ e.within N = true := by
  simp [Ty.result]
theorem Ty.within_option {a : Ty} : (Ty.option a).within N = a.within N := by
  simp [Ty.within, Ty.withins, Ty.option]
theorem Ty.within_next {s : Ty} : (Ty.next s).within N = s.within N := by
  simp [Ty.within, Ty.withins, Ty.next]
theorem Ty.within_timer {s : Ty} : (Ty.timer s).within N = s.within N := by
  simp [Ty.within, Ty.withins, Ty.timer]
theorem Ty.within_applyContext {d : Ty} : (Ty.applyContext d).within N = d.within N := by
  simp [Ty.within, Ty.withins, Ty.applyContext]
theorem Ty.within_reactionContext {d : Ty} : (Ty.reactionContext d).within N = d.within N := by
  simp [Ty.within, Ty.withins, Ty.reactionContext]
theorem Ty.within_commandContext {d c i : Ty} : (Ty.commandContext d c i).within N = true ↔
    d.within N = true ∧ c.within N = true ∧ i.within N = true := by
  simp [Ty.commandContext]
theorem Ty.within_queryContext {d c i : Ty} : (Ty.queryContext d c i).within N = true ↔
    d.within N = true ∧ c.within N = true ∧ i.within N = true := by
  simp [Ty.queryContext]
theorem Ty.within_ownCommandContext {d i : Ty} : (Ty.ownCommandContext d i).within N = true ↔
    d.within N = true ∧ i.within N = true := by
  simp [Ty.ownCommandContext]
theorem Ty.within_ownQueryContext {d i : Ty} : (Ty.ownQueryContext d i).within N = true ↔
    d.within N = true ∧ i.within N = true := by
  simp [Ty.ownQueryContext]
theorem Ty.within_machineContext {d k s : Ty} : (Ty.machineContext d k s).within N = true ↔
    d.within N = true ∧ k.within N = true ∧ s.within N = true := by
  simp [Ty.machineContext]
theorem Ty.within_timerContext {d k s : Ty} : (Ty.timerContext d k s).within N = true ↔
    d.within N = true ∧ k.within N = true ∧ s.within N = true := by
  simp [Ty.timerContext]
theorem Ty.within_after {d c i : Ty} : (Ty.after d c i).within N = true ↔
    d.within N = true ∧ c.within N = true ∧ i.within N = true := by
  simp [Ty.after]
theorem Ty.within_ownAfter {d i : Ty} : (Ty.ownAfter d i).within N = true ↔ d.within N = true ∧ i.within N = true := by
  simp [Ty.ownAfter]

end

namespace Ty

mutual
theorem inst_nil : (t : Ty) → inst [] t = t
  | .int | .str | .bool | .point _ | .span | .id | .param _ => rfl
  | .list t | .bag t => by simp only [inst]; rw [inst_nil t]
  | .tuple ts | .dsl _ ts | .adt _ ts => by simp only [inst]; rw [insts_nil ts]
  | .fn ps r => by simp only [inst]; rw [insts_nil ps, inst_nil r]
  | .table k v => by simp only [inst]; rw [inst_nil k, inst_nil v]
theorem insts_nil : (ts : List Ty) → insts [] ts = ts
  | [] => rfl
  | t :: ts => by simp only [insts]; rw [inst_nil t, insts_nil ts]
end

theorem instFields_nil : (fs : List (Field Ty)) → instFields [] fs = fs
  | [] => rfl
  | ⟨_, t⟩ :: fs => by simp only [instFields]; rw [inst_nil t, instFields_nil fs]

theorem instss_nil : (vs : List (Alt Ty)) → instss [] vs = vs
  | [] => rfl
  | ⟨_, fs⟩ :: vs => by simp only [instss]; rw [instFields_nil fs, instss_nil vs]

end Ty

/-- Whether `N` holds each declared type the declaration's fields name. -/
def TypeDecl.within (N : DeclaredName → Bool) (d : TypeDecl) : Bool := d.variants.all fun v => v.fields.all (·.ty.within N)

theorem TypeDecl.within_iff {N : DeclaredName → Bool} {d : TypeDecl} :
    d.within N = true ↔ ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.within N = true := by
  simp [TypeDecl.within]

theorem TypeDecl.within_mono {N M : DeclaredName → Bool} (h : ∀ n, N n = true → M n = true)
    {d : TypeDecl} (hd : d.within N = true) : d.within M = true :=
  TypeDecl.within_iff.2 fun v hv f hf => Ty.within_mono h _ (TypeDecl.within_iff.1 hd v hv f hf)

/-- Each field names only the declaration's own parameters. -/
def TypeDecl.paramsBelow (d : TypeDecl) : Bool :=
  d.variants.all fun v => v.fields.all (·.ty.paramsBelow d.params.length)

theorem TypeDecl.paramsBelow_iff {d : TypeDecl} :
    d.paramsBelow = true ↔ ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.paramsBelow d.params.length = true := by
  simp [paramsBelow]

namespace Ty

mutual
/-- Whether a type names no parameter. -/
def noParam : Ty → Bool
  | .param _ => false
  | .list t | .bag t => noParam t
  | .tuple ts | .dsl _ ts | .adt _ ts => noParams ts
  | .fn ps r => noParams ps && noParam r
  | .table k v => noParam k && noParam v
  | .int | .str | .bool | .point _ | .span | .id => true
def noParams : List Ty → Bool
  | [] => true
  | t :: ts => noParam t && noParams ts
end

mutual
theorem inst_noParam (args : List Ty) : (t : Ty) → t.noParam = true → t.inst args = t
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ => rfl
  | .list t, h | .bag t, h => by simp only [noParam] at h; simp only [inst, inst_noParam args t h]
  | .tuple ts, h | .dsl _ ts, h | .adt _ ts, h => by simp only [noParam] at h; simp only [inst, insts_noParam args ts h]
  | .fn ps r, h => by
    simp only [noParam, Bool.and_eq_true] at h; simp only [inst, insts_noParam args ps h.1, inst_noParam args r h.2]
  | .table k v, h => by
    simp only [noParam, Bool.and_eq_true] at h; simp only [inst, inst_noParam args k h.1, inst_noParam args v h.2]
theorem insts_noParam (args : List Ty) : (ts : List Ty) → noParams ts = true → insts args ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [noParams, Bool.and_eq_true] at h; simp only [insts, inst_noParam args t h.1, insts_noParam args ts h.2]
end

theorem noParams_iff : {ts : List Ty} → noParams ts = true ↔ ∀ t ∈ ts, t.noParam = true
  | [] => by simp [noParams]
  | t :: ts => by simp [noParams, noParams_iff]

end Ty

/-- Whether no field of the declaration names a parameter: its variants are the same at every argument
(`TypeDecl.instss_noParam`), so a run reads them without instantiating. -/
def TypeDecl.noParam (d : TypeDecl) : Bool := d.variants.all fun v => v.fields.all (·.ty.noParam)

theorem TypeDecl.instss_noParam {vs : List (Alt Ty)} (args : List Ty)
    (h : ∀ v ∈ vs, ∀ f ∈ v.fields, f.ty.noParam = true) : Ty.instss args vs = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨n, fs⟩ := v
    have hfs : Ty.instFields args fs = fs := by
      have hf : ∀ f ∈ fs, f.ty.noParam = true := h ⟨n, fs⟩ List.mem_cons_self
      clear h ih
      induction fs with
      | nil => rfl
      | cons f fs ihf =>
        obtain ⟨l, t⟩ := f
        simp only [Ty.instFields, Ty.inst_noParam args t (hf ⟨l, t⟩ List.mem_cons_self),
          ihf fun g hg => hf g (List.mem_cons_of_mem _ hg)]
    simp only [Ty.instss, hfs, ih fun w hw => h w (List.mem_cons_of_mem _ hw)]

theorem Ty.instss_names (args : List Ty) : (vs : List (Alt Ty)) → (Ty.instss args vs).map (·.name) = vs.map (·.name)
  | [] => rfl
  | ⟨_, _⟩ :: vs => by simp only [Ty.instss, List.map_cons, Ty.instss_names args vs]

theorem Ty.instss_labels (args : List Ty) : (vs : List (Alt Ty)) →
    (Ty.instss args vs).map (·.labels) = vs.map (·.labels)
  | [] => rfl
  | ⟨n, fs⟩ :: vs => by
    have hf : ∀ fs : List (Field Ty), (Ty.instFields args fs).map Field.label = fs.map Field.label := by
      intro fs; induction fs with
      | nil => rfl
      | cons f fs ih => obtain ⟨_, _⟩ := f; simp [Ty.instFields, ih]
    simp [Ty.instss, Alt.labels, hf, Ty.instss_labels args vs]

end Tazuna.Ir
