import Tazuna.Ir.Ty

namespace Tazuna.Ir

namespace Ty

mutual
/-- Whether every declared type `t` names has its index within `n`. With `n` the type table's length, a line can name
each of them. -/
def within (n : Nat) : Ty → Bool
  | .adt i ts => decide (i < n) && withins n ts
  | .list t | .bag t => within n t
  | .tuple ts | .dsl _ ts => withins n ts
  | .fn ps r => withins n ps && within n r
  | .table k v => within n k && within n v
  | .int | .str | .bool | .param _ | .point _ | .span | .id => true
def withins (n : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => within n t && withins n ts
end

def withinFields (n : Nat) : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => within n t && withinFields n fs

def withinss (n : Nat) : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => withinFields n fs && withinss n vs

variable {n : Nat}

@[simp] theorem withins_iff : {ts : List Ty} → withins n ts = true ↔ ∀ t ∈ ts, within n t = true
  | [] => by simp [withins]
  | t :: ts => by simp [withins, withins_iff]

@[simp] theorem within_adt {i : Nat} {ts : List Ty} :
    within n (.adt i ts) = true ↔ i < n ∧ ∀ t ∈ ts, within n t = true := by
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
theorem within_mono {m : Nat} (hm : n ≤ m) : (t : Ty) → within n t = true → within m t = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .span, _ | .id, _ | .param _, _ => rfl
  | .list t, h | .bag t, h => by simp only [within] at h ⊢; exact within_mono hm t h
  | .tuple ts, h | .dsl _ ts, h => by simp only [within] at h ⊢; exact withins_mono hm ts h
  | .fn ps r, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨withins_mono hm ps h.1, within_mono hm r h.2⟩
  | .adt i ts, h => by
    simp only [within, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨by omega, withins_mono hm ts h.2⟩
  | .table k v, h => by
    simp only [within, Bool.and_eq_true] at h ⊢
    exact ⟨within_mono hm k h.1, within_mono hm v h.2⟩
theorem withins_mono {m : Nat} (hm : n ≤ m) : (ts : List Ty) → withins n ts = true → withins m ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [withins, Bool.and_eq_true] at h ⊢
    exact ⟨within_mono hm t h.1, withins_mono hm ts h.2⟩
end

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

def paramsBelowFields (n : Nat) : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => paramsBelow n t && paramsBelowFields n fs

def paramsBelowss (n : Nat) : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs⟩ :: vs => paramsBelowFields n fs && paramsBelowss n vs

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

end Ty

theorem Ty.within_result_args {n : Nat} {a e : Ty} (h : (Ty.result a e).within n = true) :
    a.within n = true ∧ e.within n = true := by
  simp only [Ty.result, Ty.within_adt] at h
  exact ⟨h.2 a (by simp), h.2 e (by simp)⟩

abbrev PreludeIn (n : Nat) : Prop := prelude.length ≤ n

section
variable {n : Nat} (hn : PreludeIn n)
include hn

theorem PreludeIn.lt {i : Nat} (hi : i < prelude.length) : i < n := Nat.lt_of_lt_of_le hi hn

theorem Ty.within_nil : Ty.nil.within n = true := by simp [Ty.nil, hn.lt (show 0 < prelude.length by decide)]

theorem Ty.within_result {a e : Ty} : (Ty.result a e).within n = true ↔ a.within n = true ∧ e.within n = true := by
  simp [Ty.result, hn.lt (show 1 < prelude.length by decide)]
theorem Ty.within_option {a : Ty} : (Ty.option a).within n = a.within n := by
  simp [Ty.within, Ty.withins, Ty.option, hn.lt (show 2 < prelude.length by decide)]
theorem Ty.within_next {s : Ty} : (Ty.next s).within n = s.within n := by
  simp [Ty.within, Ty.withins, Ty.next, hn.lt (show 5 < prelude.length by decide)]
theorem Ty.within_timer {s : Ty} : (Ty.timer s).within n = s.within n := by
  simp [Ty.within, Ty.withins, Ty.timer, hn.lt (show 6 < prelude.length by decide)]
theorem Ty.within_applyContext {d : Ty} : (Ty.applyContext d).within n = d.within n := by
  simp [Ty.within, Ty.withins, Ty.applyContext, hn.lt (show 12 < prelude.length by decide)]
theorem Ty.within_reactionContext {d : Ty} : (Ty.reactionContext d).within n = d.within n := by
  simp [Ty.within, Ty.withins, Ty.reactionContext, hn.lt (show 8 < prelude.length by decide)]
theorem Ty.within_commandContext {d c i : Ty} : (Ty.commandContext d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.commandContext, hn.lt (show 4 < prelude.length by decide)]
theorem Ty.within_queryContext {d c i : Ty} : (Ty.queryContext d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.queryContext, hn.lt (show 9 < prelude.length by decide)]
theorem Ty.within_ownCommandContext {d i : Ty} : (Ty.ownCommandContext d i).within n = true ↔
    d.within n = true ∧ i.within n = true := by
  simp [Ty.ownCommandContext, hn.lt (show 11 < prelude.length by decide)]
theorem Ty.within_ownQueryContext {d i : Ty} : (Ty.ownQueryContext d i).within n = true ↔
    d.within n = true ∧ i.within n = true := by
  simp [Ty.ownQueryContext, hn.lt (show 14 < prelude.length by decide)]
theorem Ty.within_machineContext {d k s : Ty} : (Ty.machineContext d k s).within n = true ↔
    d.within n = true ∧ k.within n = true ∧ s.within n = true := by
  simp [Ty.machineContext, hn.lt (show 7 < prelude.length by decide)]
theorem Ty.within_timerContext {d k s : Ty} : (Ty.timerContext d k s).within n = true ↔
    d.within n = true ∧ k.within n = true ∧ s.within n = true := by
  simp [Ty.timerContext, hn.lt (show 13 < prelude.length by decide)]
theorem Ty.within_after {d c i : Ty} : (Ty.after d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.after, hn.lt (show 16 < prelude.length by decide)]
theorem Ty.within_ownAfter {d i : Ty} : (Ty.ownAfter d i).within n = true ↔ d.within n = true ∧ i.within n = true := by
  simp [Ty.ownAfter, hn.lt (show 15 < prelude.length by decide)]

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

/-- Whether the declaration's fields name only declarations before the `i`-th, where it sits in an ordered table. -/
def TypeDecl.namesBelow (d : TypeDecl) (i : Nat) : Bool := d.variants.all fun v => v.fields.all (·.ty.within i)

/-- Each declaration's fields name only declarations before it, so the declarations' meanings build in table order. -/
def TypeDecl.Ordered (T : List TypeDecl) : Prop :=
  ∀ (i : Nat) (d : TypeDecl), T[i]? = some d → ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.within i = true

theorem TypeDecl.namesBelow_iff {d : TypeDecl} {i : Nat} :
    d.namesBelow i = true ↔ ∀ v ∈ d.variants, ∀ f ∈ v.fields, f.ty.within i = true := by
  simp [namesBelow]

/-- The table as types mean it: the prelude's declarations are wired in at their indices (GHC's wired-in types,
OCaml's `Predef`). A table starts with them (`TypeTable.preludeFirst`, `wired_of_prefix`); the meaning reads them from
the constant so that a prelude type's carrier reduces by definition at any table: `Ty.ok x : (Ty.result a e).den T`
is the term `.inl (x, ())` for every `T`. -/
def TypeDecl.wired (T : List TypeDecl) : List TypeDecl := prelude ++ T.drop prelude.length

theorem TypeDecl.wired_of_prefix {T : List TypeDecl} (h : prelude <+: T) : TypeDecl.wired T = T := by
  obtain ⟨R, rfl⟩ := h
  simp [wired]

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
(`instss_noParam`), so a run reads them without instantiating. -/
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

/-- The variants of the declaration `o` read at index `i` at the arguments `args`: one that names a declaration at or
after `i` has none, and no declaration has none. -/
def TypeDecl.altsOf (i : Nat) (args : List Ty) : Option TypeDecl → List (Alt Ty)
  | some d => if d.namesBelow i then d.alts args else []
  | none => []

@[simp] theorem TypeDecl.altsOf_some (i : Nat) (args : List Ty) (d : TypeDecl) :
    TypeDecl.altsOf i args (some d) = if d.namesBelow i then d.alts args else [] := rfl

@[simp] theorem TypeDecl.altsOf_none (i : Nat) (args : List Ty) : TypeDecl.altsOf i args none = [] := rfl

/-- The variants of the `i`-th declaration of `W` at the arguments `args`, the declaration read against the
declarations before it: one that names a later declaration has none, and an index out of `W` has none. -/
def TypeDecl.altsIn (W : List TypeDecl) (i : Nat) (args : List Ty) : List (Alt Ty) :=
  TypeDecl.altsOf i args W[i]?

theorem TypeDecl.length_le_wired {T : List TypeDecl} : T.length ≤ (TypeDecl.wired T).length := by
  simp [wired]; omega

/-- Pushing a declaration extends the table as types mean it: by the declaration, unless its index is the prelude's. -/
theorem TypeDecl.wired_append_singleton (T : List TypeDecl) (d : TypeDecl) :
    TypeDecl.wired (T ++ [d]) = TypeDecl.wired T ++ [d].drop (prelude.length - T.length) := by
  rw [wired, wired, List.drop_append, List.append_assoc]

theorem TypeDecl.wired_push (T : List TypeDecl) (d : TypeDecl) : ∃ R, TypeDecl.wired (T ++ [d]) = TypeDecl.wired T ++ R :=
  ⟨_, wired_append_singleton T d⟩

theorem TypeDecl.altsIn_append {W : List TypeDecl} (R : List TypeDecl) {i : Nat} (hi : i < W.length) (args : List Ty) :
    TypeDecl.altsIn (W ++ R) i args = TypeDecl.altsIn W i args := by
  simp [altsIn, List.getElem?_append_left hi]

/-- A declaration that names itself or a later one, stripped of its variants: what the meaning reads of it at index
`n` (`altsOf`). -/
def TypeDecl.clip (n : Nat) (d : TypeDecl) : TypeDecl := if d.namesBelow n then d else { d with variants := [] }

theorem TypeDecl.namesBelow_clip (n : Nat) (d : TypeDecl) : (TypeDecl.clip n d).namesBelow n = true := by
  unfold clip; split
  · assumption
  · simp [namesBelow]

theorem TypeDecl.altsOf_clip (n : Nat) (args : List Ty) (d : TypeDecl) :
    TypeDecl.altsOf n args (some (TypeDecl.clip n d)) = TypeDecl.altsOf n args (some d) := by
  simp only [altsOf_some, clip]
  split <;> simp_all [TypeDecl.alts, Ty.instss]

theorem TypeDecl.ordered_append_clip {T : List TypeDecl} (hT : TypeDecl.Ordered T) (d : TypeDecl) :
    TypeDecl.Ordered (T ++ [TypeDecl.clip T.length d]) := by
  intro i e he
  rcases Nat.lt_or_ge i T.length with hi | hi
  · rw [List.getElem?_append_left hi] at he; exact hT i e he
  · rw [List.getElem?_append_right hi] at he
    obtain rfl : i = T.length := by
      have := (List.getElem?_eq_some_iff.1 he).1; simp at this; omega
    simp at he; subst he
    exact namesBelow_iff.1 (namesBelow_clip _ d)

/-- Whether each declaration names only the ones before it, as one check (`ordered_of_allBelow`). -/
def TypeDecl.allBelow (l : List TypeDecl) : Bool := (List.range l.length).all fun i => l[i]?.all (·.namesBelow i)

theorem TypeDecl.ordered_of_allBelow {l : List TypeDecl} (h : TypeDecl.allBelow l = true) : TypeDecl.Ordered l := by
  intro i d hd v hv f hf
  have hi := (List.getElem?_eq_some_iff.1 hd).1
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  simp only [hd, Option.all_some] at this
  exact namesBelow_iff.1 this v hv f hf

theorem Ty.instss_names (args : List Ty) : (vs : List (Alt Ty)) → (Ty.instss args vs).map (·.name) = vs.map (·.name)
  | [] => rfl
  | ⟨_, _⟩ :: vs => by simp only [Ty.instss, List.map_cons, Ty.instss_names args vs]

-- A field without a label is keyed by its position, as Gleam writes it.
set_option linter.tazuna.silentDefault false in
def labelKeys (ls : List (Option String)) : List String :=
  ls.zipIdx.map fun (l, k) => l.getD (toString k)

/-- A declaration's variants have distinct names and distinct atoms, and each variant's fields distinct labels: a
value's wire form and the canonical order of its values rest on it. Gleam's naming rules give it to every declaration
a spec writes; a table holds it of each declaration (`TypeTable.distinct`), checked once when the declaration is added. -/
def TypeDecl.Distinct (d : TypeDecl) : Prop :=
  (d.variants.map (·.name)).Nodup ∧ (d.variants.map (atomName ·.name)).Nodup ∧
    ∀ v ∈ d.variants, (labelKeys v.labels).Nodup

instance (d : TypeDecl) : Decidable d.Distinct := by unfold TypeDecl.Distinct; infer_instance

/-- A declaration with what every table holds of each declaration on its own (`TypeDecl.Distinct`), checked once when
it is made: what a table is extended by (`TypeTable.push`), as Lean's kernel and rustc check a declaration when they add
it. -/
structure CheckedDecl where
  decl : TypeDecl
  distinct : decl.Distinct

instance : Coe CheckedDecl TypeDecl := ⟨CheckedDecl.decl⟩

theorem TypeDecl.distinct_clip (n : Nat) {d : TypeDecl} (h : d.Distinct) : (TypeDecl.clip n d).Distinct := by
  unfold clip; split
  · exact h
  · simp [Distinct]

/-! Names distinct by an index, for declarations the engine makes (the pending declaration's variants). -/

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
