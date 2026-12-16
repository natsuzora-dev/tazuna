import Tazuna.Semantics.Order

namespace Tazuna.Ir

variable {T : TypeTable}

/-! Predicates on types that read declared types through their variants: each is a fold (`TyAlg`) read through its
table memo, so `TyAlg.foldBy_adt` states a declared type's case and `TyAlg.foldBy_push` its weakening for all of them. -/

/-- Whether each value of the type is a plain value: the type holds no function and no `tazuna` type, `Fresh`
included. -/
def Ty.isPlain (T : TypeTable) (t : Ty) : Bool := Ty.plainAlg.foldBy T.plain t

/-- A variant's wire keys, one per field. None when two fields share a key. -/
def Alt.keys? (a : Alt Ty) : Option (List String) :=
  let keys := labelKeys a.labels
  if keys.Nodup then some keys else none

theorem labelKeys_length (ls : List (Option String)) : (labelKeys ls).length = ls.length := by simp [labelKeys]

theorem Alt.keys?_eq {a : Alt Ty} {keys : List String} :
    a.keys? = some keys ↔ keys = labelKeys a.labels ∧ keys.length = a.fields.length ∧ keys.Nodup := by
  simp only [Alt.keys?]
  split
  · rename_i h; constructor
    · rintro ⟨⟩; exact ⟨rfl, by simp [labelKeys_length], h⟩
    · rintro ⟨rfl, -⟩; rfl
  · rename_i h; simp only [reduceCtorEq, false_iff]; rintro ⟨rfl, -, h'⟩; exact h h'

/-- Whether values of the type have a wire encoding (`Ty.encodesAlg`). -/
def Ty.encodes (T : TypeTable) (t : Ty) : Bool := Ty.encodesAlg.foldBy T.encodes t

/-- Whether values of the type order by their SMT encoding: a declared type has one variant, or no variant with
fields. -/
def Ty.orderable (T : TypeTable) (t : Ty) : Bool := Ty.orderableAlg.foldBy T.orderable t

/-- Whether a table's key may have the type: it holds no list, bag, table, function, type parameter or `tazuna` type. -/
def Ty.isKeyable (T : TypeTable) (t : Ty) : Bool := (Ty.keyableAlg.foldBy T.keyable t).1

/-- Whether every table the type holds has a keyable key. -/
def Ty.keysKeyable (T : TypeTable) (t : Ty) : Bool := (Ty.keyableAlg.foldBy T.keyable t).2

/-- Whether the type has an SMT sort. -/
def Ty.sorted (T : TypeTable) (t : Ty) : Bool := Ty.sortedAlg.foldBy T.sorted t

def Ty.isPlains (T : TypeTable) (ts : List Ty) : Bool := Ty.isPlain T (.tuple ts)
def Ty.sorteds (T : TypeTable) (ts : List Ty) : Bool := Ty.sorted T (.tuple ts)
def Ty.keysKeyables (T : TypeTable) (ts : List Ty) : Bool := Ty.keysKeyable T (.tuple ts)

section
variable {ts : List Ty} {i : Nat} {args : List Ty} {t k v r : Ty} {ps : List Ty} {n : Nat} {u : TimeUnit} {d : Dsl}

@[simp] theorem Ty.isPlain_int : Ty.isPlain T .int = true := rfl
@[simp] theorem Ty.isPlain_str : Ty.isPlain T .str = true := rfl
@[simp] theorem Ty.isPlain_bool : Ty.isPlain T .bool = true := rfl
@[simp] theorem Ty.isPlain_param : Ty.isPlain T (.param n) = true := rfl
@[simp] theorem Ty.isPlain_point : Ty.isPlain T (.point u) = true := rfl
@[simp] theorem Ty.isPlain_span : Ty.isPlain T .span = true := rfl
@[simp] theorem Ty.isPlain_id : Ty.isPlain T .id = true := rfl
@[simp] theorem Ty.isPlain_list : Ty.isPlain T (.list t) = Ty.isPlain T t := rfl
@[simp] theorem Ty.isPlain_bag : Ty.isPlain T (.bag t) = Ty.isPlain T t := rfl
@[simp] theorem Ty.isPlain_table : Ty.isPlain T (.table k v) = (Ty.isPlain T k && Ty.isPlain T v) := rfl
@[simp] theorem Ty.isPlain_fn : Ty.isPlain T (.fn ps r) = false := rfl
@[simp] theorem Ty.isPlain_dsl : Ty.isPlain T (.dsl d ts) = false := rfl

@[simp] theorem Ty.encodes_int : Ty.encodes T .int = true := rfl
@[simp] theorem Ty.encodes_str : Ty.encodes T .str = true := rfl
@[simp] theorem Ty.encodes_bool : Ty.encodes T .bool = true := rfl
@[simp] theorem Ty.encodes_param : Ty.encodes T (.param n) = false := rfl
@[simp] theorem Ty.encodes_point : Ty.encodes T (.point u) = true := rfl
@[simp] theorem Ty.encodes_span : Ty.encodes T .span = true := rfl
@[simp] theorem Ty.encodes_id : Ty.encodes T .id = true := rfl
@[simp] theorem Ty.encodes_list : Ty.encodes T (.list t) = Ty.encodes T t := rfl
@[simp] theorem Ty.encodes_bag : Ty.encodes T (.bag t) = Ty.encodes T t := rfl
@[simp] theorem Ty.encodes_table : Ty.encodes T (.table k v) = (Ty.encodes T k && Ty.encodes T v) := rfl
@[simp] theorem Ty.encodes_fn : Ty.encodes T (.fn ps r) = false := rfl
@[simp] theorem Ty.encodes_dsl : Ty.encodes T (.dsl d ts) = false := rfl

@[simp] theorem Ty.orderable_int : Ty.orderable T .int = true := rfl
@[simp] theorem Ty.orderable_str : Ty.orderable T .str = true := rfl
@[simp] theorem Ty.orderable_bool : Ty.orderable T .bool = true := rfl
@[simp] theorem Ty.orderable_param : Ty.orderable T (.param n) = false := rfl
@[simp] theorem Ty.orderable_point : Ty.orderable T (.point u) = true := rfl
@[simp] theorem Ty.orderable_span : Ty.orderable T .span = true := rfl
@[simp] theorem Ty.orderable_id : Ty.orderable T .id = true := rfl
@[simp] theorem Ty.orderable_list : Ty.orderable T (.list t) = false := rfl
@[simp] theorem Ty.orderable_bag : Ty.orderable T (.bag t) = false := rfl
@[simp] theorem Ty.orderable_table : Ty.orderable T (.table k v) = false := rfl
@[simp] theorem Ty.orderable_fn : Ty.orderable T (.fn ps r) = false := rfl
@[simp] theorem Ty.orderable_dsl : Ty.orderable T (.dsl d ts) = false := rfl

@[simp] theorem Ty.isKeyable_int : Ty.isKeyable T .int = true := rfl
@[simp] theorem Ty.isKeyable_str : Ty.isKeyable T .str = true := rfl
@[simp] theorem Ty.isKeyable_bool : Ty.isKeyable T .bool = true := rfl
@[simp] theorem Ty.isKeyable_param : Ty.isKeyable T (.param n) = false := rfl
@[simp] theorem Ty.isKeyable_point : Ty.isKeyable T (.point u) = true := rfl
@[simp] theorem Ty.isKeyable_span : Ty.isKeyable T .span = true := rfl
@[simp] theorem Ty.isKeyable_id : Ty.isKeyable T .id = true := rfl
@[simp] theorem Ty.isKeyable_list : Ty.isKeyable T (.list t) = false := rfl
@[simp] theorem Ty.isKeyable_bag : Ty.isKeyable T (.bag t) = false := rfl
@[simp] theorem Ty.isKeyable_table : Ty.isKeyable T (.table k v) = false := rfl
@[simp] theorem Ty.isKeyable_fn : Ty.isKeyable T (.fn ps r) = false := rfl
@[simp] theorem Ty.isKeyable_dsl : Ty.isKeyable T (.dsl d ts) = false := rfl

@[simp] theorem Ty.keysKeyable_int : Ty.keysKeyable T .int = true := rfl
@[simp] theorem Ty.keysKeyable_str : Ty.keysKeyable T .str = true := rfl
@[simp] theorem Ty.keysKeyable_bool : Ty.keysKeyable T .bool = true := rfl
@[simp] theorem Ty.keysKeyable_param : Ty.keysKeyable T (.param n) = true := rfl
@[simp] theorem Ty.keysKeyable_point : Ty.keysKeyable T (.point u) = true := rfl
@[simp] theorem Ty.keysKeyable_span : Ty.keysKeyable T .span = true := rfl
@[simp] theorem Ty.keysKeyable_id : Ty.keysKeyable T .id = true := rfl
@[simp] theorem Ty.keysKeyable_list : Ty.keysKeyable T (.list t) = Ty.keysKeyable T t := rfl
@[simp] theorem Ty.keysKeyable_bag : Ty.keysKeyable T (.bag t) = Ty.keysKeyable T t := rfl
@[simp] theorem Ty.keysKeyable_table : Ty.keysKeyable T (.table k v) = (Ty.isKeyable T k && Ty.keysKeyable T v) := rfl
@[simp] theorem Ty.keysKeyable_fn : Ty.keysKeyable T (.fn ps r) = true := rfl
@[simp] theorem Ty.keysKeyable_dsl : Ty.keysKeyable T (.dsl d ts) = true := rfl

@[simp] theorem Ty.sorted_int : Ty.sorted T .int = true := rfl
@[simp] theorem Ty.sorted_str : Ty.sorted T .str = true := rfl
@[simp] theorem Ty.sorted_bool : Ty.sorted T .bool = true := rfl
@[simp] theorem Ty.sorted_param : Ty.sorted T (.param n) = false := rfl
@[simp] theorem Ty.sorted_point : Ty.sorted T (.point u) = true := rfl
@[simp] theorem Ty.sorted_span : Ty.sorted T .span = true := rfl
@[simp] theorem Ty.sorted_id : Ty.sorted T .id = true := rfl
@[simp] theorem Ty.sorted_list : Ty.sorted T (.list t) = Ty.sorted T t := rfl
@[simp] theorem Ty.sorted_bag : Ty.sorted T (.bag t) = Ty.sorted T t := rfl
@[simp] theorem Ty.sorted_table : Ty.sorted T (.table k v) = (Ty.sorted T k && Ty.sorted T v) := rfl
@[simp] theorem Ty.sorted_fn : Ty.sorted T (.fn ps r) = false := rfl
@[simp] theorem Ty.sorted_request : Ty.sorted T (.dsl .request [t]) = Ty.sorted T t := rfl

@[simp] theorem Ty.sorted_fresh : Ty.sorted T (.dsl .fresh ts) = true := rfl
@[simp] theorem Ty.sorted_rule : Ty.sorted T (.dsl .rule ts) = true := rfl

theorem Ty.sorted_dsl (h : ∀ e, d = .request → ts ≠ [e]) : Ty.sorted T (.dsl d ts) = (d == .fresh || d == .rule) := by
  simp only [Ty.sorted]; rw [TyAlg.foldBy_dsl T.sorted d ts]; simp only [Ty.sortedAlg]
  split
  · rename_i e he; simp only [List.map_eq_singleton_iff] at he; obtain ⟨e', rfl, -⟩ := he; exact absurd rfl (h e' rfl)
  · rfl

@[simp] theorem Ty.isPlain_tuple : Ty.isPlain T (.tuple ts) = Ty.isPlains T ts := rfl
@[simp] theorem Ty.isPlains_nil : Ty.isPlains T [] = true := rfl
@[simp] theorem Ty.isPlains_cons : Ty.isPlains T (t :: ts) = (Ty.isPlain T t && Ty.isPlains T ts) := rfl
theorem Ty.isPlains_iff : Ty.isPlains T ts = true ↔ ∀ t ∈ ts, Ty.isPlain T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]
@[simp] theorem Ty.isPlain_adt :
    Ty.isPlain T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.isPlain T) := by
  simp only [Ty.isPlain]; rw [TyAlg.foldBy_adt T.plain i args]; simp [Ty.plainAlg, Function.comp_def, Ty.isPlain]
@[simp] theorem Ty.encodes_tuple : Ty.encodes T (.tuple ts) = ts.all (Ty.encodes T) := by
  simp only [Ty.encodes]; rw [TyAlg.foldBy_tuple T.encodes ts]; simp [Ty.encodesAlg, Function.comp_def]; rfl
theorem Ty.encodes_adt :
    Ty.encodes T (.adt i args) = (decide ((TypeDecl.altsAt T i args).map (·.name)).Nodup &&
      (TypeDecl.altsAt T i args).all fun a => a.keys?.isSome && a.tys.all (Ty.encodes T)) := by
  simp only [Ty.encodes]; rw [TyAlg.foldBy_adt T.encodes i args]; simp [Ty.encodesAlg, Function.comp_def, Alt.keys?, apply_ite (f := Option.isSome), Ty.encodes]
@[simp] theorem Ty.orderable_tuple : Ty.orderable T (.tuple ts) = ts.all (Ty.orderable T) := by
  simp only [Ty.orderable]; rw [TyAlg.foldBy_tuple T.orderable ts]; simp [Ty.orderableAlg, Function.comp_def]; rfl
theorem Ty.orderable_adt : Ty.orderable T (.adt i args) =
    if (TypeDecl.altsAt T i args).length = 1 then (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.orderable T)
    else (TypeDecl.altsAt T i args).all (·.fields.isEmpty) := by
  simp only [Ty.orderable]; rw [TyAlg.foldBy_adt T.orderable i args]; simp [Ty.orderableAlg, Function.comp_def, Ty.orderable]
@[simp] theorem Ty.isKeyable_tuple : Ty.isKeyable T (.tuple ts) = ts.all (Ty.isKeyable T) := by
  simp only [Ty.isKeyable]; rw [TyAlg.foldBy_tuple T.keyable ts]; simp [Ty.keyableAlg, Function.comp_def]; rfl
@[simp] theorem Ty.isKeyable_adt :
    Ty.isKeyable T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.isKeyable T) := by
  simp only [Ty.isKeyable]; rw [TyAlg.foldBy_adt T.keyable i args]; simp [Ty.keyableAlg, Function.comp_def, Ty.isKeyable]
@[simp] theorem Ty.keysKeyable_tuple : Ty.keysKeyable T (.tuple ts) = Ty.keysKeyables T ts := rfl
@[simp] theorem Ty.keysKeyables_nil : Ty.keysKeyables T [] = true := rfl
@[simp] theorem Ty.keysKeyables_cons : Ty.keysKeyables T (t :: ts) = (Ty.keysKeyable T t && Ty.keysKeyables T ts) := rfl
theorem Ty.keysKeyables_iff : Ty.keysKeyables T ts = true ↔ ∀ t ∈ ts, Ty.keysKeyable T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]
@[simp] theorem Ty.keysKeyable_adt :
    Ty.keysKeyable T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.keysKeyable T) := by
  simp only [Ty.keysKeyable]; rw [TyAlg.foldBy_adt T.keyable i args]; simp [Ty.keyableAlg, Function.comp_def, Ty.keysKeyable]
@[simp] theorem Ty.sorted_tuple : Ty.sorted T (.tuple ts) = Ty.sorteds T ts := rfl
@[simp] theorem Ty.sorteds_nil : Ty.sorteds T [] = true := rfl
@[simp] theorem Ty.sorteds_cons : Ty.sorteds T (t :: ts) = (Ty.sorted T t && Ty.sorteds T ts) := rfl
theorem Ty.sorteds_iff : Ty.sorteds T ts = true ↔ ∀ t ∈ ts, Ty.sorted T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]
@[simp] theorem Ty.sorted_adt :
    Ty.sorted T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.sorted T) := by
  simp only [Ty.sorted]; rw [TyAlg.foldBy_adt T.sorted i args]; simp [Ty.sortedAlg, Function.comp_def, Ty.sorted]

end

/-! Weakening: pushing a declaration keeps each predicate of a type within the table before it (`altsAt_push`; the
pushed declaration's index is not one such a type names). Restriction: a predicate that asks something of every
variant holds before a push of any type it holds of after it (`mem_altsAt_pull`). -/
section push
variable (d : CheckedDecl T.size)

theorem Ty.sorted_push {t : Ty} (h : t.within T.size = true) : Ty.sorted (T.push d) t = Ty.sorted T t :=
  TyAlg.foldBy_push d _ _ h

theorem Ty.keysKeyable_push {t : Ty} (h : t.within T.size = true) : Ty.keysKeyable (T.push d) t = Ty.keysKeyable T t :=
  congrArg Prod.snd (TyAlg.foldBy_push d _ _ h)

theorem Ty.sorted_pull : (t : Ty) → Ty.sorted (T.push d) t = true → Ty.sorted T t = true
  | .tuple ts, h => by
    simp only [Ty.sorted_tuple, Ty.sorteds_iff] at h ⊢
    exact fun t ht => Ty.sorted_pull t (h t ht)
  | .adt i a, h => by
    simp only [Ty.sorted_adt, List.all_eq_true] at h ⊢
    exact fun v hv t ht => Ty.sorted_pull t (h v (TypeDecl.mem_altsAt_pull d hv) t ht)
  | .list t, h | .bag t, h => by simp only [Ty.sorted_list, Ty.sorted_bag] at h ⊢; exact Ty.sorted_pull t h
  | .table k v, h => by
    rw [Ty.sorted_table, Bool.and_eq_true] at h ⊢; exact ⟨Ty.sorted_pull k h.1, Ty.sorted_pull v h.2⟩
  | .dsl k a, h => by
    by_cases hk : ∃ e, k = .request ∧ a = [e]
    · obtain ⟨e, rfl, rfl⟩ := hk
      rw [Ty.sorted_request] at h ⊢; exact Ty.sorted_pull e h
    · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩] at h ⊢; exact h
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .param _, h | .fn .., h => by simp at h
termination_by t => t.size T

theorem Ty.sorteds_pull {ts : List Ty} (h : Ty.sorteds (T.push d) ts = true) : Ty.sorteds T ts = true :=
  Ty.sorted_pull d (.tuple ts) h

theorem Ty.isStructureFree_pull : (t : Ty) → Ty.isStructureFree (T.push d) t = true → Ty.isStructureFree T t = true
  | .tuple ts, h => by
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_iff] at h ⊢
    exact fun t ht => Ty.isStructureFree_pull t (h t ht)
  | .adt i a, h => by
    have h := Ty.isStructureFree_adt_iff.1 h
    exact Ty.isStructureFree_adt_iff.2 fun v hv t ht => Ty.isStructureFree_pull t (h v (TypeDecl.mem_altsAt_pull d hv) t ht)
  | .list t, h | .bag t, h => by simp only [Ty.isStructureFree_list, Ty.isStructureFree_bag] at h ⊢; exact Ty.isStructureFree_pull t h
  | .table k v, h => by
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.isStructureFree_pull k h.1, Ty.isStructureFree_pull v h.2⟩
  | .fn ps r, h => by
    simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_iff, Bool.and_eq_true] at h ⊢
    exact ⟨fun t ht => Ty.isStructureFree_pull t (h.1 t ht), Ty.isStructureFree_pull r h.2⟩
  | .dsl k a, h => by simpa using h
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ | .param _, _ => rfl
termination_by t => t.size T

theorem Ty.isStructureFree_push {t : Ty} (hw : t.within T.size = true) (h : Ty.isStructureFree T t = true) :
    Ty.isStructureFree (T.push d) t = true :=
  (TyAlg.foldBy_push d _ _ hw).trans h

/-- A key's fields within the table before a push are sorted and structure-free after it when they are before it. -/
theorem Ty.keyFields_push {fs : List Ty} (hw : ∀ t ∈ fs, t.within T.size = true)
    (h : Ty.sorteds T fs = true ∧ (Ty.tuple fs).isStructureFree T = true) :
    Ty.sorteds (T.push d) fs = true ∧ (Ty.tuple fs).isStructureFree (T.push d) = true :=
  ⟨(Ty.sorted_push d (Ty.within_tuple.2 hw)).trans h.1, Ty.isStructureFree_push d (Ty.within_tuple.2 hw) h.2⟩

end push

theorem Ty.isKeyable_of_orderable : (t : Ty) → t.orderable T = true → t.isKeyable T = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => by simp
  | .tuple ts, h => by
    simp only [Ty.orderable_tuple, Ty.isKeyable_tuple, List.all_eq_true] at h ⊢
    exact fun t ht => Ty.isKeyable_of_orderable t (h t ht)
  | .adt i args, h => by
    rw [Ty.orderable_adt] at h
    simp only [Ty.isKeyable_adt, List.all_eq_true]
    intro a ha t ht
    split at h
    · simp only [List.all_eq_true] at h
      exact Ty.isKeyable_of_orderable t (h a ha t ht)
    · simp only [List.all_eq_true, List.isEmpty_iff] at h
      have : a.tys = [] := by simp [Alt.tys, h a ha]
      simp [this] at ht
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp at h
termination_by t => t.size T

theorem comparable_of_isKeyable : (t : Ty) → t.isKeyable T = true → t.comparable T = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => by
    simp only [Ty.isKeyable_tuple, List.all_eq_true] at h
    exact Ty.comparables_iff.2 fun t ht => comparable_of_isKeyable t (h t ht)
  | .adt i args, h => by
    simp only [Ty.isKeyable_adt, List.all_eq_true] at h
    exact Ty.comparable_adt_iff.2 fun a ha t ht => comparable_of_isKeyable t (h a ha t ht)
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp at h
termination_by t => t.size T

/-- A machine key's check (`orderable`) gives the canonical order on it. -/
theorem comparable_of_orderable (t : Ty) (h : t.orderable T = true) : t.comparable T = true :=
  comparable_of_isKeyable t (Ty.isKeyable_of_orderable t h)

theorem Ty.comparable_of_sorted : (t : Ty) → t.sorted T = true → t.isStructureFree T = true → t.comparable T = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn .., h, _ => by simp at h
  | .list t, h, hd | .bag t, h, hd =>
    Ty.comparable_of_sorted t (by simpa using h) (by simpa using hd)
  | .table k v, h, hd => by
    simp only [Ty.sorted_table, Bool.and_eq_true, Ty.isStructureFree_table] at h hd
    simp [Ty.comparable_of_sorted k h.1 hd.1, Ty.comparable_of_sorted v h.2 hd.2]
  | .tuple ts, h, hd => by
    simp only [Ty.sorted_tuple, Ty.sorteds_iff, Ty.isStructureFree_tuple, Ty.isStructureFrees_iff] at h hd
    exact Ty.comparables_iff.2 fun t ht => Ty.comparable_of_sorted t (h t ht) (hd t ht)
  | .adt i args, h, hd => by
    simp only [Ty.sorted_adt, List.all_eq_true] at h
    have hd := Ty.isStructureFree_adt_iff.1 hd
    exact Ty.comparable_adt_iff.2 fun a ha t ht => Ty.comparable_of_sorted t (h a ha t ht) (hd a ha t ht)
  | .dsl k _, _, hd => by simpa using hd
termination_by t => t.size T

/-- Whether a value of the type has an SMT value: the type has a sort and is structure-free. -/
def Ty.embeddable (T : TypeTable) (t : Ty) : Bool := t.sorted T && t.isStructureFree T

theorem sorted_of_embeddable (t : Ty) (h : t.embeddable T = true) : t.sorted T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true] at h; exact h.1
theorem isStructureFree_of_embeddable (t : Ty) (h : t.embeddable T = true) : t.isStructureFree T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true] at h; exact h.2
theorem embeddable_of_sorted (t : Ty) (hs : t.sorted T = true) (hd : t.isStructureFree T = true) :
    t.embeddable T = true := by
  simp [Ty.embeddable, hs, hd]

theorem Ty.embeddable_table {k v : Ty} : (Ty.table k v).embeddable T = (k.embeddable T && v.embeddable T) := by
  simp only [Ty.embeddable, Ty.sorted_table, Ty.isStructureFree_table]
  cases k.sorted T <;> cases v.sorted T <;> simp
theorem Ty.embeddable_dsl {k : Dsl} {ts : List Ty} : (Ty.dsl k ts).embeddable T = (k == .fresh) := by
  simp only [Ty.embeddable, Ty.isStructureFree_dsl]
  by_cases hk : ∃ e, k = .request ∧ ts = [e]
  · obtain ⟨e, rfl, rfl⟩ := hk; simp
  · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩]; cases k <;> rfl
theorem Ty.embeddable_adt {i : Nat} {args : List Ty} : (Ty.adt i args).embeddable T = true ↔
    ∀ a ∈ TypeDecl.altsAt T i args, ∀ t ∈ a.tys, t.embeddable T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true, Ty.sorted_adt, List.all_eq_true, Ty.isStructureFree_adt_iff]
  exact ⟨fun h a ha t ht => ⟨h.1 a ha t ht, h.2 a ha t ht⟩,
    fun h => ⟨fun a ha t ht => (h a ha t ht).1, fun a ha t ht => (h a ha t ht).2⟩⟩

theorem Ty.embeddable_tuple {ts : List Ty} : (Ty.tuple ts).embeddable T = true ↔ ∀ t ∈ ts, t.embeddable T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true, Ty.sorted_tuple, Ty.sorteds_iff, Ty.isStructureFree_tuple,
    Ty.isStructureFrees_iff]
  exact ⟨fun h t ht => ⟨h.1 t ht, h.2 t ht⟩, fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩⟩

theorem Ty.embeddable_push (d : CheckedDecl T.size) {t : Ty} (h : t.within T.size = true) :
    Ty.embeddable (T.push d) t = Ty.embeddable T t := by
  rw [Ty.embeddable, Ty.embeddable, Ty.sorted_push d h, Ty.isStructureFree_eq_fold, Ty.isStructureFree_eq_fold,
    Ty.structureFreeAlg.fold_push d h]

theorem comparable_of_embeddable (t : Ty) (h : t.embeddable T = true) : t.comparable T = true :=
  Ty.comparable_of_sorted t (sorted_of_embeddable t h) (isStructureFree_of_embeddable t h)

theorem isFn_of_isPlain : (t : Ty) → t.isPlain T = true → t.isFn = false
  | .fn .., h => by simp at h
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .dsl .., _ | .span, _ | .bool, _ => rfl

theorem isPlain_of_orderable : (t : Ty) → t.orderable T = true → t.isPlain T = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => by simp
  | .tuple ts, h => by
    simp only [Ty.orderable_tuple, Ty.isPlain_tuple, Ty.isPlains_iff, List.all_eq_true] at h ⊢
    exact fun t ht => isPlain_of_orderable t (h t ht)
  | .adt i args, h => by
    rw [Ty.orderable_adt] at h
    simp only [Ty.isPlain_adt, List.all_eq_true]
    intro a ha t ht
    split at h
    · simp only [List.all_eq_true] at h
      exact isPlain_of_orderable t (h a ha t ht)
    · simp only [List.all_eq_true, List.isEmpty_iff] at h
      have : a.tys = [] := by simp [Alt.tys, h a ha]
      simp [this] at ht
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp at h
termination_by t => t.size T

theorem keysKeyable_of_isKeyable : (t : Ty) → t.isKeyable T = true → t.keysKeyable T = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => by simp
  | .tuple ts, hp => by
    simp only [Ty.isKeyable_tuple, Ty.keysKeyable_tuple, Ty.keysKeyables_iff, List.all_eq_true] at hp ⊢
    exact fun t ht => keysKeyable_of_isKeyable t (hp t ht)
  | .adt i args, hp => by
    simp only [Ty.isKeyable_adt, Ty.keysKeyable_adt, List.all_eq_true] at hp ⊢
    exact fun a ha t ht => keysKeyable_of_isKeyable t (hp a ha t ht)
  | .list _, hp | .bag _, hp | .table .., hp | .fn .., hp | .param _, hp | .dsl .., hp => by simp at hp
termination_by t => t.size T

theorem Ty.isStructureFree_of_comparable : (t : Ty) → t.comparable T = true → t.isStructureFree T = true
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .id, _ | .span, _ => rfl
  | .list t, h | .bag t, h => Ty.isStructureFree_of_comparable t h
  | .table k v, h => by
    simp only [Ty.comparable_table, Ty.isStructureFree_table, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.isStructureFree_of_comparable k h.1, Ty.isStructureFree_of_comparable v h.2⟩
  | .tuple ts, h => by
    simp only [Ty.comparable_tuple, Ty.comparables_iff, Ty.isStructureFree_tuple, Ty.isStructureFrees_iff] at h ⊢
    exact fun t ht => Ty.isStructureFree_of_comparable t (h t ht)
  | .adt i args, h => by
    have h := Ty.comparable_adt_iff.1 h
    exact Ty.isStructureFree_adt_iff.2 fun a ha t ht => Ty.isStructureFree_of_comparable t (h a ha t ht)
  | .fn .., h => by simp at h
  | .dsl _ _, h => h
termination_by t => t.size T

end Tazuna.Ir
