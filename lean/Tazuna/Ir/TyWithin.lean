import Tazuna.Ir.Ty

namespace Tazuna.Ir

/-- Whether `N` holds the name, a prelude type's being in every table. -/
def TypeName.among (N : DeclaredName → Bool) : TypeName → Bool
  | .prelude _ => true
  | .declared n => N n

@[simp] theorem TypeName.among_prelude {N : DeclaredName → Bool} {p : PreludeTy} : (TypeName.prelude p).among N = true := rfl
@[simp] theorem TypeName.among_declared {N : DeclaredName → Bool} {n : DeclaredName} : (TypeName.declared n).among N = N n := rfl

theorem TypeName.among_mono {N M : DeclaredName → Bool} (h : ∀ n, N n = true → M n = true) :
    {n : TypeName} → n.among N = true → n.among M = true
  | .prelude _, _ => rfl
  | .declared n, hn => h n hn

namespace Ty

mutual
/-- Whether `N` holds each declared type `t` names. A prelude type is in every table. -/
def within (n : DeclaredName → Bool) : Ty → Bool
  | .adt i ts => i.among n && withins n ts
  | .list t | .bag t => within n t
  | .tuple ts | .dsl _ ts => withins n ts
  | .fn ps r => withins n ps && within n r
  | .table k v => within n k && within n v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def withins (n : DeclaredName → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => within n t && withins n ts
end

variable {n : DeclaredName → Bool}

@[simp] theorem withins_iff : {ts : List Ty} → withins n ts = true ↔ ∀ t ∈ ts, within n t = true
  | [] => by simp [withins]
  | t :: ts => by simp [withins, withins_iff]

@[simp] theorem within_adt {i : TypeName} {ts : List Ty} :
    within n (.adt i ts) = true ↔ i.among n = true ∧ ∀ t ∈ ts, within n t = true := by
  simp [within]

@[simp] theorem within_tuple {ts : List Ty} : within n (.tuple ts) = true ↔ ∀ t ∈ ts, within n t = true := by
  simp [within]

@[simp] theorem within_dsl {k : Dsl} {ts : List Ty} : within n (.dsl k ts) = true ↔ ∀ t ∈ ts, within n t = true := by
  simp [within]

@[simp] theorem within_fn {ps : List Ty} {r : Ty} :
    within n (.fn ps r) = true ↔ (∀ t ∈ ps, within n t = true) ∧ within n r = true := by
  simp [within]

@[simp] theorem within_list {t : Ty} : within n (.list t) = within n t := by simp [within]
@[simp] theorem within_bag {t : Ty} : within n (.bag t) = within n t := by simp [within]

@[simp] theorem within_table {k v : Ty} : within n (.table k v) = true ↔ within n k = true ∧ within n v = true := by
  simp [within]

@[simp] theorem within_int : within n .int = true := rfl
@[simp] theorem within_str : within n .str = true := rfl
@[simp] theorem within_bool : within n .bool = true := rfl
@[simp] theorem within_param {k : Nat} : within n (.param k) = true := rfl
@[simp] theorem within_point {u : TimeUnit} : within n (.point u) = true := rfl
@[simp] theorem within_span : within n .span = true := rfl
@[simp] theorem within_id : within n .id = true := rfl

mutual
theorem within_inst {args : List Ty} (ha : ∀ a ∈ args, within n a = true) : (t : Ty) → within n t = true →
    within n (inst args t) = true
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
  | .adt i ts, h => by
    simp only [inst, within, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, withins_inst ha ts h.2⟩
  | .table k v, h => by
    simp only [inst, within, Bool.and_eq_true] at h ⊢
    exact ⟨within_inst ha k h.1, within_inst ha v h.2⟩
theorem withins_inst {args : List Ty} (ha : ∀ a ∈ args, within n a = true) : (ts : List Ty) → withins n ts = true →
    withins n (insts args ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [insts, withins, Bool.and_eq_true] at h ⊢
    exact ⟨within_inst ha t h.1, withins_inst ha ts h.2⟩
end

mutual
theorem within_mono {m : DeclaredName → Bool} (hm : ∀ k, n k = true → m k = true) : (t : Ty) → within n t = true → within m t = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ | .param _, _ => rfl
  | .list t, h | .bag t, h => by simp only [within] at h ⊢; exact within_mono hm t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [within] at h ⊢; exact withins_mono hm ts h
  | .fn ps r, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨withins_mono hm ps h.1, within_mono hm r h.2⟩
  | .adt i ts, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨TypeName.among_mono hm h.1, withins_mono hm ts h.2⟩
  | .table k v, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨within_mono hm k h.1, within_mono hm v h.2⟩
theorem withins_mono {m : DeclaredName → Bool} (hm : ∀ k, n k = true → m k = true) : (ts : List Ty) → withins n ts = true → withins m ts = true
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
variable {n : DeclaredName → Bool}

theorem Ty.within_nil : Ty.nil.within n = true := by simp [Ty.nil]

theorem Ty.within_result {a e : Ty} : (Ty.result a e).within n = true ↔ a.within n = true ∧ e.within n = true := by
  simp [Ty.result]
theorem Ty.within_option {a : Ty} : (Ty.option a).within n = a.within n := by
  simp [Ty.within, Ty.withins, Ty.option]
theorem Ty.within_next {s : Ty} : (Ty.next s).within n = s.within n := by
  simp [Ty.within, Ty.withins, Ty.next]
theorem Ty.within_timer {s : Ty} : (Ty.timer s).within n = s.within n := by
  simp [Ty.within, Ty.withins, Ty.timer]
theorem Ty.within_applyContext {d : Ty} : (Ty.applyContext d).within n = d.within n := by
  simp [Ty.within, Ty.withins, Ty.applyContext]
theorem Ty.within_reactionContext {d : Ty} : (Ty.reactionContext d).within n = d.within n := by
  simp [Ty.within, Ty.withins, Ty.reactionContext]
theorem Ty.within_commandContext {d c i : Ty} : (Ty.commandContext d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.commandContext]
theorem Ty.within_queryContext {d c i : Ty} : (Ty.queryContext d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.queryContext]
theorem Ty.within_ownCommandContext {d i : Ty} : (Ty.ownCommandContext d i).within n = true ↔
    d.within n = true ∧ i.within n = true := by
  simp [Ty.ownCommandContext]
theorem Ty.within_ownQueryContext {d i : Ty} : (Ty.ownQueryContext d i).within n = true ↔
    d.within n = true ∧ i.within n = true := by
  simp [Ty.ownQueryContext]
theorem Ty.within_machineContext {d k s : Ty} : (Ty.machineContext d k s).within n = true ↔
    d.within n = true ∧ k.within n = true ∧ s.within n = true := by
  simp [Ty.machineContext]
theorem Ty.within_timerContext {d k s : Ty} : (Ty.timerContext d k s).within n = true ↔
    d.within n = true ∧ k.within n = true ∧ s.within n = true := by
  simp [Ty.timerContext]
theorem Ty.within_after {d c i : Ty} : (Ty.after d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.after]
theorem Ty.within_ownAfter {d i : Ty} : (Ty.ownAfter d i).within n = true ↔ d.within n = true ∧ i.within n = true := by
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

structure Declaration where
  name : DeclaredName
  decl : TypeDecl

namespace Declaration

/-- `N` with the name of `d`. -/
def adding (N : DeclaredName → Bool) (d : Declaration) : DeclaredName → Bool := fun n => N n || d.name == n

/-- After declarations with the names `N`, each of the list has a new name and its fields name only types before it, so no
type contains itself and the declarations' meanings build one after another. -/
def Ordered (N : DeclaredName → Bool) : List Declaration → Prop
  | [] => True
  | d :: ds => N d.name = false ∧ d.decl.within N = true ∧ Ordered (d.adding N) ds

/-- Whether a declaration of the list has the name. -/
def among (l : List Declaration) (n : DeclaredName) : Bool := l.any (·.name == n)

theorem among_append {l : List Declaration} {d : Declaration} : among (l ++ [d]) = d.adding (among l) := by
  funext n; simp [among, adding]

theorem adding_among {N : DeclaredName → Bool} {d : Declaration} {ds : List Declaration} (n : DeclaredName) :
    (N n || among (d :: ds) n) = (d.adding N n || among ds n) := by
  simp [among, adding, Bool.or_assoc]

theorem _root_.Tazuna.Ir.TypeDecl.within_mono {N M : DeclaredName → Bool} (h : ∀ n, N n = true → M n = true)
    {d : TypeDecl} (hd : d.within N = true) : d.within M = true :=
  TypeDecl.within_iff.2 fun v hv f hf => Ty.within_mono h _ (TypeDecl.within_iff.1 hd v hv f hf)

theorem within_of_ordered' {N : DeclaredName → Bool} : {l : List Declaration} → Ordered N l →
    ∀ d ∈ l, d.decl.within (fun n => N n || among l n) = true
  | e :: l, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact TypeDecl.within_mono (fun n hn => by simp [hn]) h.2.1
    · exact TypeDecl.within_mono (fun n hn => by rw [adding_among]; exact hn) (within_of_ordered' h.2.2 d hd)

/-- Each declaration's fields name only types of the list. -/
theorem within_of_ordered {l : List Declaration} (h : Ordered (fun _ => false) l) :
    ∀ d ∈ l, d.decl.within (among l) = true := fun d hd => by simpa using within_of_ordered' h d hd

theorem ordered_append' {d : Declaration} : {N : DeclaredName → Bool} → {l : List Declaration} → Ordered N l →
    (N d.name || among l d.name) = false → d.decl.within (fun n => N n || among l n) = true → Ordered N (l ++ [d])
  | N, [], _, hf, hd => by simpa [Ordered, among] using And.intro hf hd
  | N, e :: l, h, hf, hd => ⟨h.1, h.2.1, ordered_append' h.2.2 (by rwa [adding_among] at hf)
      (TypeDecl.within_mono (fun n hn => by rwa [adding_among] at hn) hd)⟩

theorem ordered_append {l : List Declaration} (h : Ordered (fun _ => false) l) {d : Declaration}
    (hf : among l d.name = false) (hd : d.decl.within (among l) = true) : Ordered (fun _ => false) (l ++ [d]) :=
  ordered_append' h (by simpa using hf) (by simpa using hd)

/-- The declaration of the name `n` among `l`. -/
def find (l : List Declaration) (n : DeclaredName) : Option TypeDecl := (l.find? (·.name == n)).map (·.decl)

theorem find_append {l : List Declaration} {d : Declaration} (hf : among l d.name = false) (n : DeclaredName) :
    find (l ++ [d]) n = if d.name == n then some d.decl else find l n := by
  simp only [find, List.find?_append]
  by_cases h : d.name = n
  · subst h
    have : l.find? (·.name == d.name) = none := by simpa [among] using hf
    simp [this]
  · simp [h]

theorem find_of_mem' {N : DeclaredName → Bool} : {l : List Declaration} → Ordered N l → ∀ d ∈ l, N d.name = false ∧
    find l d.name = some d.decl
  | e :: l, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨h.1, by simp [find]⟩
    · obtain ⟨hn, hd⟩ := find_of_mem' h.2.2 d hd
      simp only [adding, Bool.or_eq_false_iff] at hn
      refine ⟨hn.1, ?_⟩
      simp only [find, List.find?_cons, hn.2] at hd ⊢; exact hd

theorem find_of_mem {l : List Declaration} (h : Ordered (fun _ => false) l) {d : Declaration} (hd : d ∈ l) :
    find l d.name = some d.decl := (find_of_mem' h d hd).2

end Declaration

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

/-- The wire keys of a variant's fields: a labelled field's label, a positional field's place. -/
def labelKeys (ls : List (Option String)) : List String :=
  ls.zipIdx.map fun
    | (some l, _) => l
    | (none, k) => toString k

/-- A declaration's variants have distinct names and distinct atoms, and each variant's fields distinct labels: a
value's wire form and the canonical order of its values rest on it. A table holds it of each declaration
(`TypeTable.distinct`), checked once when the declaration is added. -/
def TypeDecl.Distinct (d : TypeDecl) : Prop :=
  (d.variants.map (·.name)).Nodup ∧ (d.variants.map (atomName ·.name)).Nodup ∧
    ∀ v ∈ d.variants, (labelKeys v.labels).Nodup

instance (d : TypeDecl) : Decidable d.Distinct := by unfold TypeDecl.Distinct; infer_instance

/-- A declaration a table with the names `N` can be extended by, with what the table holds of each, checked once when it
is made (`TypeTable.push`): its name is new, and its fields name only types the table has. -/
structure CheckedDecl (N : DeclaredName → Bool) extends Declaration where
  fresh : N name = false
  distinct : decl.Distinct
  params : decl.paramsBelow = true
  within : decl.within N = true

theorem Char.isUpper_of_isDigit {c : Char} (h : c.isDigit = true) : c.isUpper = false := by
  simp only [Char.isDigit, Char.isUpper, Bool.and_eq_true, decide_eq_true_eq] at *
  rw [Bool.eq_false_iff]; intro h2; simp only [decide_eq_true_eq] at h2
  rcases h with ⟨h1, h3⟩; rcases h2 with ⟨h4, h5⟩
  revert h1 h3 h4 h5; simp only [UInt32.le_iff_toNat_le]; simp; omega

theorem toString_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h := congrArg String.toList h
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at h
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), h, Nat.ofDigitChars_ten_toDigits]

theorem digits_isDigit (k : Nat) : ∀ c ∈ (toString k).toList, c.isDigit = true := by
  intro c hc
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem atomName_go_lower : (b : Bool) → (l r : List Char) → (∀ c ∈ l, c.isUpper = false) →
    atomName.go b (l ++ r) = l ++ atomName.go (b && l.isEmpty) r
  | b, [], r, _ => by simp
  | b, c :: l, r, h => by
    simp only [List.cons_append, atomName.go, h c List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_cons, Bool.and_false]
    rw [atomName_go_lower false l r (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

/-- Two lists that agree from a character on agree before it, where neither holds it before. -/
theorem append_sep {c : Char} : (l l' r r' : List Char) → c ∉ l → c ∉ l' → l ++ c :: r = l' ++ c :: r' → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], x :: l', _, _, _, h', h => by simp at h; exact absurd (h.1 ▸ List.mem_cons_self) h'
  | x :: l, [], _, _, h, _, e => by simp at e; exact absurd (e.1 ▸ List.mem_cons_self) h
  | x :: l, y :: l', r, r', h, h', e => by
    simp only [List.cons_append, List.cons.injEq] at e
    rw [e.1, append_sep l l' r r' (fun hm => h (List.mem_cons_of_mem _ hm)) (fun hm => h' (List.mem_cons_of_mem _ hm)) e.2]

theorem under_not_digit (k : Nat) : '_' ∉ (toString k).toList := fun h => by
  have := digits_isDigit k _ h; revert this; decide

/-- The name `P<k>_<n>`: distinct for distinct `k` (`indexedName_inj`), and so is its atom (`atomName_indexedName_inj`),
whatever `n` is. -/
def indexedName (k : Nat) (n : String) : String := "P" ++ toString k ++ "_" ++ n

theorem indexedName_toList (k : Nat) (n : String) : (indexedName k n).toList = 'P' :: (toString k).toList ++ '_' :: n.toList := by
  simp [indexedName, String.toList_append]

theorem indexedName_inj {k k' : Nat} {n n' : String} (h : indexedName k n = indexedName k' n') : k = k' := by
  have h := congrArg String.toList h
  rw [indexedName_toList, indexedName_toList, List.cons_append, List.cons_append, List.cons.injEq] at h
  exact toString_inj (String.toList_inj.1 (append_sep _ _ _ _ (under_not_digit k) (under_not_digit k') h.2))

theorem atom_indexedName (k : Nat) (n : String) :
    atomName (indexedName k n) = String.ofList ('p' :: (toString k).toList ++ '_' :: atomName.go false n.toList) := by
  rw [atomName, indexedName_toList, List.cons_append]
  congr 1
  simp only [atomName.go, show 'P'.isUpper = true by decide, ↓reduceIte]
  rw [atomName_go_lower false _ _ (fun c hc => Char.isUpper_of_isDigit (digits_isDigit k c hc))]
  simp [atomName.go, show '_'.isUpper = false by decide, show 'P'.toLower = 'p' by decide]

theorem atom_indexedName_inj {k k' : Nat} {n n' : String} (h : atomName (indexedName k n) = atomName (indexedName k' n')) : k = k' := by
  rw [atom_indexedName, atom_indexedName] at h
  have h := congrArg String.toList h
  simp only [String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h
  exact toString_inj (String.toList_inj.1 (append_sep _ _ _ _ (under_not_digit k) (under_not_digit k') h))

theorem mem_mapIdx' {α β : Type} {g : Nat → α → β} {l : List α} {b : β} (h : b ∈ l.mapIdx g) :
    ∃ i a, a ∈ l ∧ b = g i a := by
  rw [List.mem_mapIdx] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, l[i], List.getElem_mem hi, rfl⟩

theorem nodup_mapIdx {α β : Type} : {g : Nat → α → β} → (∀ i j a b, g i a = g j b → i = j) → (l : List α) →
    (l.mapIdx g).Nodup
  | _, _, [] => List.nodup_nil
  | g, hg, a :: l => by
    rw [List.mapIdx_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_mapIdx (fun i j a b h => by have := hg _ _ _ _ h; omega) l⟩
    obtain ⟨i, b, -, e⟩ := mem_mapIdx' hm
    have := hg _ _ _ _ e; omega

theorem map_mapIdx' {α β γ : Type} (g : Nat → α → β) (f : β → γ) : (l : List α) →
    (l.mapIdx g).map f = l.mapIdx fun i a => f (g i a)
  | [] => rfl
  | a :: l => by simp [List.mapIdx_cons, map_mapIdx' _ f l]

theorem labelKeys_none (n : Nat) : labelKeys (List.replicate n none) = (List.range n).map toString := by
  apply List.ext_getElem <;> simp [labelKeys]

end Tazuna.Ir
