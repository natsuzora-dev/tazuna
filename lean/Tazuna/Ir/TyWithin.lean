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

theorem PreludeIn.lt {i : Nat} (hi : i < 17) : i < n := Nat.lt_of_lt_of_le hi hn

theorem Ty.within_nil : Ty.nil.within n = true := by simp [Ty.nil, hn.lt (show 0 < 17 by decide)]

theorem Ty.within_result {a e : Ty} : (Ty.result a e).within n = true ↔ a.within n = true ∧ e.within n = true := by
  simp [Ty.result, hn.lt (show 1 < 17 by decide)]
theorem Ty.within_option {a : Ty} : (Ty.option a).within n = a.within n := by
  simp [Ty.within, Ty.withins, Ty.option, hn.lt (show 2 < 17 by decide)]
theorem Ty.within_next {s : Ty} : (Ty.next s).within n = s.within n := by
  simp [Ty.within, Ty.withins, Ty.next, hn.lt (show 5 < 17 by decide)]
theorem Ty.within_timer {s : Ty} : (Ty.timer s).within n = s.within n := by
  simp [Ty.within, Ty.withins, Ty.timer, hn.lt (show 6 < 17 by decide)]
theorem Ty.within_applyContext {d : Ty} : (Ty.applyContext d).within n = d.within n := by
  simp [Ty.within, Ty.withins, Ty.applyContext, hn.lt (show 12 < 17 by decide)]
theorem Ty.within_reactionContext {d : Ty} : (Ty.reactionContext d).within n = d.within n := by
  simp [Ty.within, Ty.withins, Ty.reactionContext, hn.lt (show 8 < 17 by decide)]
theorem Ty.within_commandContext {d c i : Ty} : (Ty.commandContext d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.commandContext, hn.lt (show 4 < 17 by decide)]
theorem Ty.within_queryContext {d c i : Ty} : (Ty.queryContext d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.queryContext, hn.lt (show 9 < 17 by decide)]
theorem Ty.within_ownCommandContext {d i : Ty} : (Ty.ownCommandContext d i).within n = true ↔
    d.within n = true ∧ i.within n = true := by
  simp [Ty.ownCommandContext, hn.lt (show 11 < 17 by decide)]
theorem Ty.within_ownQueryContext {d i : Ty} : (Ty.ownQueryContext d i).within n = true ↔
    d.within n = true ∧ i.within n = true := by
  simp [Ty.ownQueryContext, hn.lt (show 14 < 17 by decide)]
theorem Ty.within_machineContext {d k s : Ty} : (Ty.machineContext d k s).within n = true ↔
    d.within n = true ∧ k.within n = true ∧ s.within n = true := by
  simp [Ty.machineContext, hn.lt (show 7 < 17 by decide)]
theorem Ty.within_timerContext {d k s : Ty} : (Ty.timerContext d k s).within n = true ↔
    d.within n = true ∧ k.within n = true ∧ s.within n = true := by
  simp [Ty.timerContext, hn.lt (show 13 < 17 by decide)]
theorem Ty.within_after {d c i : Ty} : (Ty.after d c i).within n = true ↔
    d.within n = true ∧ c.within n = true ∧ i.within n = true := by
  simp [Ty.after, hn.lt (show 16 < 17 by decide)]
theorem Ty.within_ownAfter {d i : Ty} : (Ty.ownAfter d i).within n = true ↔ d.within n = true ∧ i.within n = true := by
  simp [Ty.ownAfter, hn.lt (show 15 < 17 by decide)]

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
OCaml's `Predef`), so what a prelude type means needs no fact about the table; a checked table starts with them
(`wired_of_prefix`). -/
def TypeDecl.wired (T : List TypeDecl) : List TypeDecl := prelude ++ T.drop prelude.length

theorem TypeDecl.wired_of_prefix {T : List TypeDecl} (h : prelude <+: T) : TypeDecl.wired T = T := by
  obtain ⟨R, rfl⟩ := h
  simp [wired]

/-- The `i`-th declaration of `wired T` (`wiredGet_eq`), read without building it. -/
def TypeDecl.wiredGet (T : List TypeDecl) (i : Nat) : Option TypeDecl :=
  if i < prelude.length then prelude[i]? else T[i]?

theorem TypeDecl.wiredGet_eq (T : List TypeDecl) (i : Nat) : TypeDecl.wiredGet T i = (TypeDecl.wired T)[i]? := by
  unfold wiredGet wired
  split
  · rename_i h; exact (List.getElem?_append_left h).symm
  · rename_i h
    rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_drop]
    congr 1; omega

theorem TypeDecl.wired_lt {T : List TypeDecl} {i : Nat} (hi : i < prelude.length) : (TypeDecl.wired T)[i]? = prelude[i]? :=
  List.getElem?_append_left hi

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

/-- Whether no field of the declaration names a parameter: its meaning reads no argument. -/
def TypeDecl.noParam (d : TypeDecl) : Bool := d.variants.all fun v => v.fields.all (·.ty.noParam)

/-- A declaration's variants at `args`, as `alts`, but the declaration's own when it names no parameter: a run reads a
declared type's variants at every value it walks, and most declarations have no parameters. -/
def TypeDecl.altsRun (d : TypeDecl) (args : List Ty) : List (Alt Ty) :=
  if d.noParam then d.variants else d.alts args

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

theorem TypeDecl.altsRun_eq (d : TypeDecl) (args : List Ty) : d.altsRun args = d.alts args := by
  unfold altsRun
  split
  · rename_i h
    exact (instss_noParam args (by simpa [TypeDecl.noParam] using h)).symm
  · rfl

/-- The variants of the declaration `o` read at index `i` at the arguments `args`: one that names a declaration at or
after `i` has none, and no declaration has none. -/
def TypeDecl.altsOf (i : Nat) (args : List Ty) : Option TypeDecl → List (Alt Ty)
  | some d => if d.namesBelow i then d.altsRun args else []
  | none => []

@[simp] theorem TypeDecl.altsOf_some (i : Nat) (args : List Ty) (d : TypeDecl) :
    TypeDecl.altsOf i args (some d) = if d.namesBelow i then d.alts args else [] := by
  simp only [altsOf, altsRun_eq]

@[simp] theorem TypeDecl.altsOf_none (i : Nat) (args : List Ty) : TypeDecl.altsOf i args none = [] := rfl

/-- The variants of the `i`-th declaration of `W` at the arguments `args`, the declaration read against the
declarations before it: one that names a later declaration has none, and an index out of `W` has none. -/
def TypeDecl.altsIn (W : List TypeDecl) (i : Nat) (args : List Ty) : List (Alt Ty) :=
  TypeDecl.altsOf i args W[i]?

/-- The variants of the `i`-th declared type at the arguments `args`, as the table's meaning reads them
(`TypeDecl.wired`, `TypeDecl.altsIn`). In a checked table that is every declaration's own variants
(`altsAt_of_ordered`). -/
abbrev TypeDecl.altsAt (T : List TypeDecl) (i : Nat) (args : List Ty) : List (Alt Ty) :=
  TypeDecl.altsOf i args (TypeDecl.wiredGet T i)

theorem TypeDecl.altsAt_eq_altsIn (T : List TypeDecl) (i : Nat) (args : List Ty) :
    TypeDecl.altsAt T i args = TypeDecl.altsIn (TypeDecl.wired T) i args := by
  rw [altsAt, altsIn, wiredGet_eq]

theorem TypeDecl.altsAt_of_ordered {T : List TypeDecl} (hT : TypeDecl.Ordered T) (hp : prelude <+: T) {i : Nat}
    {d : TypeDecl} (hd : T[i]? = some d) (args : List Ty) : TypeDecl.altsAt T i args = d.alts args := by
  simp [altsAt_eq_altsIn, altsIn, wired_of_prefix hp, hd, namesBelow_iff.2 (hT i d hd)]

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

/-- A pushed declaration changes no earlier declaration's variants. -/
theorem TypeDecl.altsAt_push {T : List TypeDecl} (d : TypeDecl) {i : Nat} (hi : i < T.length) (args : List Ty) :
    TypeDecl.altsAt (T ++ [d]) i args = TypeDecl.altsAt T i args := by
  obtain ⟨R, e⟩ := wired_push T d
  simp only [altsAt_eq_altsIn, e]; exact altsIn_append R (Nat.lt_of_lt_of_le hi length_le_wired) args

/-- Restriction: a declared type's variants before a push are those after it, or none (the pushed index and the
indices past it name no declaration before it). -/
theorem TypeDecl.altsAt_pull {T : List TypeDecl} (d : TypeDecl) (i : Nat) (args : List Ty) :
    TypeDecl.altsAt T i args = TypeDecl.altsAt (T ++ [d]) i args ∨ TypeDecl.altsAt T i args = [] := by
  obtain ⟨R, e⟩ := wired_push T d
  simp only [altsAt_eq_altsIn, e]
  by_cases hi : i < (wired T).length
  · exact .inl (altsIn_append R hi args).symm
  · exact .inr (by simp [altsIn, List.getElem?_eq_none (Nat.le_of_not_lt hi)])

theorem TypeDecl.mem_altsAt_pull {T : List TypeDecl} (d : TypeDecl) {i : Nat} {args : List Ty} {a : Alt Ty}
    (h : a ∈ TypeDecl.altsAt T i args) : a ∈ TypeDecl.altsAt (T ++ [d]) i args := by
  rcases altsAt_pull d i args with e | e
  · exact e ▸ h
  · rw [e] at h; cases h

/-- The pushed declaration's variants, read against the table before it. -/
theorem TypeDecl.altsAt_push_last {T : List TypeDecl} (hp : prelude <+: T) (d : TypeDecl) (args : List Ty) :
    TypeDecl.altsAt (T ++ [d]) T.length args = if d.namesBelow T.length then d.alts args else [] := by
  rw [altsAt_eq_altsIn, wired_of_prefix (hp.trans (List.prefix_append _ _))]; simp [altsIn]

/-- A prelude type's variants are the prelude's, whatever the table. -/
theorem TypeDecl.altsAt_prelude (T : List TypeDecl) {i : Nat} (hi : i < prelude.length) (args : List Ty) :
    TypeDecl.altsAt T i args = (prelude[i]'hi).alts args := by
  have hb : ∀ (j : Nat) (h : j < prelude.length), (prelude[j]'h).namesBelow j = true := by decide
  simp [altsAt_eq_altsIn, altsIn, wired_lt hi, List.getElem?_eq_getElem hi, hb i hi]

/-! Each prelude type's variants at its arguments, whatever the table: the meaning wires the prelude in. -/

section
variable (T : List TypeDecl) (a e d c i k : Ty)

@[simp] theorem TypeDecl.altsAt_nil : TypeDecl.altsAt T 0 [] = [⟨"Nil", []⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_result : TypeDecl.altsAt T 1 [a, e] = [⟨"Ok", [⟨none, a⟩]⟩, ⟨"Error", [⟨none, e⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_option : TypeDecl.altsAt T 2 [a] = [⟨"Some", [⟨none, a⟩]⟩, ⟨"None", []⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_pickError : TypeDecl.altsAt T 3 [] = [⟨"Empty", []⟩, ⟨"Tie", []⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_commandContext : TypeDecl.altsAt T 4 [d, c, i] = [⟨"CommandContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_next : TypeDecl.altsAt T 5 [a] = [⟨"Stay", []⟩, ⟨"Enter", [⟨none, a⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_timer : TypeDecl.altsAt T 6 [a] = [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", a⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_machineContext : TypeDecl.altsAt T 7 [d, k, a] = [⟨"MachineContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", a⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_reactionContext : TypeDecl.altsAt T 8 [d] = [⟨"ReactionContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_queryContext : TypeDecl.altsAt T 9 [d, c, i] = [⟨"QueryContext", [⟨some "data", d⟩, ⟨some "caller", c⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_ownCommandContext : TypeDecl.altsAt T 11 [d, i] = [⟨"OwnCommandContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩, ⟨some "fresh", .dsl .fresh []⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_applyContext : TypeDecl.altsAt T 12 [d] = [⟨"ApplyContext", [⟨some "data", d⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_timerContext : TypeDecl.altsAt T 13 [d, k, a] = [⟨"TimerContext", [⟨some "data", d⟩, ⟨some "key", k⟩, ⟨some "state", a⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_ownQueryContext : TypeDecl.altsAt T 14 [d, i] = [⟨"OwnQueryContext", [⟨some "data", d⟩, ⟨some "payload", i⟩, ⟨some "now", .point .ms⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_ownAfter : TypeDecl.altsAt T 15 [d, i] = [⟨"OwnAfter", [⟨some "ctx", Ty.ownCommandContext d i⟩, ⟨some "data", d⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl
@[simp] theorem TypeDecl.altsAt_after : TypeDecl.altsAt T 16 [d, c, i] = [⟨"After", [⟨some "ctx", Ty.commandContext d c i⟩, ⟨some "data", d⟩]⟩] := by
  rw [TypeDecl.altsAt_prelude T (by decide)]; rfl

end

end Tazuna.Ir
