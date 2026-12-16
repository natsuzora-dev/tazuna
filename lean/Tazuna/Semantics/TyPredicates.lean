import Tazuna.Semantics.Order

/-! Predicates on types that read declared types through their variants (`TypeDecl.altsAt`). Each is one function
recursing on `Ty.size`; `_tuple` and `_adt` lemmas state a tuple's and a declared type's case through `List.all`. -/

namespace Tazuna.Ir

variable {T : TypeTable}

/-- Whether each value of the type is a plain value: the type holds no function and no `tazuna` type, `Fresh`
included. -/
def Ty.isPlain (T : TypeTable) : Ty → Bool
  | .int | .str | .param _ | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.isPlain T t
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => Ty.isPlain T t
  | .fn .. | .dsl .. => false
  | .adt i args => (TypeDecl.altsAt T i args).attach.all fun ⟨a, _⟩ => a.tys.attach.all fun ⟨t, _⟩ => Ty.isPlain T t
  | .table k v => Ty.isPlain T k && Ty.isPlain T v
termination_by t => t.size T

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

def Ty.encodes (T : TypeTable) : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.encodes T t
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => Ty.encodes T t
  | .adt i args =>
    if i = PreludeTy.nil.index then (match TypeDecl.altsAt T i args with
      | [⟨_, []⟩] => true
      | _ => false)
    else decide ((TypeDecl.altsAt T i args).map (·.name)).Nodup &&
      (TypeDecl.altsAt T i args).attach.all fun ⟨a, _⟩ => a.keys?.isSome && a.tys.attach.all fun ⟨t, _⟩ => Ty.encodes T t
  | .table k v => Ty.encodes T k && Ty.encodes T v
  | .fn .. | .param _ | .dsl .. => false
termination_by t => t.size T

/-- Whether values of the type order by their SMT encoding: a declared type has one variant, or no variant with
fields. -/
def Ty.orderable (T : TypeTable) : Ty → Bool
  | .int | .point _ | .str | .id | .span | .bool => true
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => Ty.orderable T t
  | .adt i args =>
    if (TypeDecl.altsAt T i args).length = 1 then
      (TypeDecl.altsAt T i args).attach.all fun ⟨a, _⟩ => a.tys.attach.all fun ⟨t, _⟩ => Ty.orderable T t
    else (TypeDecl.altsAt T i args).all (·.fields.isEmpty)
  | _ => false
termination_by t => t.size T

/-- Whether a table's key may have the type: it holds no list, bag, table, function, type parameter or `tazuna` type. -/
def Ty.isKeyable (T : TypeTable) : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => Ty.isKeyable T t
  | .adt i args => (TypeDecl.altsAt T i args).attach.all fun ⟨a, _⟩ => a.tys.attach.all fun ⟨t, _⟩ => Ty.isKeyable T t
  | _ => false
termination_by t => t.size T

def Ty.keysKeyable (T : TypeTable) : Ty → Bool
  | .list t | .bag t => Ty.keysKeyable T t
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => Ty.keysKeyable T t
  | .adt i args =>
    (TypeDecl.altsAt T i args).attach.all fun ⟨a, _⟩ => a.tys.attach.all fun ⟨t, _⟩ => Ty.keysKeyable T t
  | .table k v => Ty.isKeyable T k && Ty.keysKeyable T v
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => true
termination_by t => t.size T

/-- Whether the type has an SMT sort. -/
def Ty.sorted (T : TypeTable) : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .param _ | .fn .. => false
  | .list t | .bag t => Ty.sorted T t
  | .tuple ts => ts.attach.all fun ⟨t, _⟩ => Ty.sorted T t
  | .adt i args => (TypeDecl.altsAt T i args).attach.all fun ⟨a, _⟩ => a.tys.attach.all fun ⟨t, _⟩ => Ty.sorted T t
  | .table k v => Ty.sorted T k && Ty.sorted T v
  | .dsl .request [e] => Ty.sorted T e
  | .dsl k _ => k == .fresh || k == .rule
termination_by t => t.size T

def Ty.isPlains (T : TypeTable) (ts : List Ty) : Bool := ts.all (Ty.isPlain T)
def Ty.sorteds (T : TypeTable) (ts : List Ty) : Bool := ts.all (Ty.sorted T)
def Ty.keysKeyables (T : TypeTable) (ts : List Ty) : Bool := ts.all (Ty.keysKeyable T)

section
variable {ts : List Ty} {i : Nat} {args : List Ty}

@[simp] theorem Ty.isPlain_tuple : Ty.isPlain T (.tuple ts) = Ty.isPlains T ts := by rw [Ty.isPlain]; simp [Ty.isPlains]
@[simp] theorem Ty.isPlain_adt :
    Ty.isPlain T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.isPlain T) := by
  rw [Ty.isPlain]; simp
@[simp] theorem Ty.encodes_tuple : Ty.encodes T (.tuple ts) = ts.all (Ty.encodes T) := by rw [Ty.encodes]; simp
theorem Ty.encodes_adt (hi : i ≠ PreludeTy.nil.index) :
    Ty.encodes T (.adt i args) = (decide ((TypeDecl.altsAt T i args).map (·.name)).Nodup &&
      (TypeDecl.altsAt T i args).all fun a => a.keys?.isSome && a.tys.all (Ty.encodes T)) := by
  rw [Ty.encodes]; simp [hi]
@[simp] theorem Ty.orderable_tuple : Ty.orderable T (.tuple ts) = ts.all (Ty.orderable T) := by rw [Ty.orderable]; simp
theorem Ty.orderable_adt : Ty.orderable T (.adt i args) =
    if (TypeDecl.altsAt T i args).length = 1 then (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.orderable T)
    else (TypeDecl.altsAt T i args).all (·.fields.isEmpty) := by
  rw [Ty.orderable]; simp
@[simp] theorem Ty.isKeyable_tuple : Ty.isKeyable T (.tuple ts) = ts.all (Ty.isKeyable T) := by rw [Ty.isKeyable]; simp
@[simp] theorem Ty.isKeyable_adt :
    Ty.isKeyable T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.isKeyable T) := by
  rw [Ty.isKeyable]; simp
@[simp] theorem Ty.keysKeyable_tuple : Ty.keysKeyable T (.tuple ts) = Ty.keysKeyables T ts := by
  rw [Ty.keysKeyable]; simp [Ty.keysKeyables]
@[simp] theorem Ty.keysKeyable_adt :
    Ty.keysKeyable T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.keysKeyable T) := by
  rw [Ty.keysKeyable]; simp
@[simp] theorem Ty.sorted_tuple : Ty.sorted T (.tuple ts) = Ty.sorteds T ts := by rw [Ty.sorted]; simp [Ty.sorteds]
@[simp] theorem Ty.sorted_adt :
    Ty.sorted T (.adt i args) = (TypeDecl.altsAt T i args).all fun a => a.tys.all (Ty.sorted T) := by
  rw [Ty.sorted]; simp

end

/-! Weakening: pushing a declaration keeps each predicate of a type within the table before it (`altsAt_push`; the
pushed declaration's index is not one such a type names). Restriction: a predicate that asks something of every
variant holds before a push of any type it holds of after it (`mem_altsAt_pull`). -/
section push
variable (d : CheckedDecl)

theorem Ty.sorted_push : (t : Ty) → t.within T.size = true → Ty.sorted (T.push d) t = Ty.sorted T t
  | .tuple ts, h => by
    have hw := Ty.within_tuple.1 h
    simp only [Ty.sorted_tuple, Ty.sorteds]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun t ht => by rw [Ty.sorted_push t (hw t ht)]
  | .adt i a, h => by
    simp only [Ty.sorted_adt, TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 a]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun v hv => forall₂_congr fun t ht => by
      rw [Ty.sorted_push t (TypeDecl.altsAt_within h v hv t ht)]
  | .list t, h | .bag t, h => by
    rw [Ty.sorted, Ty.sorted, Ty.sorted_push t (by simpa using h)]
  | .table k v, h => by
    have hw := Ty.within_table.1 h
    rw [Ty.sorted, Ty.sorted, Ty.sorted_push k hw.1, Ty.sorted_push v hw.2]
  | .dsl k a, h => by
    cases k <;> (try cases a) <;> (try rename_i t ts; cases ts) <;> simp only [Ty.sorted]
    exact Ty.sorted_push _ (by simpa [Ty.within] using h)
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ | .param _, _ | .fn .., _ => by
    simp only [Ty.sorted]
termination_by t => t.size T

theorem Ty.isKeyable_push : (t : Ty) → t.within T.size = true → Ty.isKeyable (T.push d) t = Ty.isKeyable T t
  | .tuple ts, h => by
    have hw := Ty.within_tuple.1 h
    simp only [Ty.isKeyable_tuple]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun t ht => by rw [Ty.isKeyable_push t (hw t ht)]
  | .adt i a, h => by
    simp only [Ty.isKeyable_adt, TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 a]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun v hv => forall₂_congr fun t ht => by
      rw [Ty.isKeyable_push t (TypeDecl.altsAt_within h v hv t ht)]
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ | .param _, _ | .fn .., _ | .list _, _ | .bag _, _
  | .table .., _ | .dsl .., _ => by simp only [Ty.isKeyable]
termination_by t => t.size T

theorem Ty.keysKeyable_push : (t : Ty) → t.within T.size = true → Ty.keysKeyable (T.push d) t = Ty.keysKeyable T t
  | .tuple ts, h => by
    have hw := Ty.within_tuple.1 h
    simp only [Ty.keysKeyable_tuple, Ty.keysKeyables]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun t ht => by rw [Ty.keysKeyable_push t (hw t ht)]
  | .adt i a, h => by
    simp only [Ty.keysKeyable_adt, TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 a]
    rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
    exact forall₂_congr fun v hv => forall₂_congr fun t ht => by
      rw [Ty.keysKeyable_push t (TypeDecl.altsAt_within h v hv t ht)]
  | .list t, h | .bag t, h => by
    rw [Ty.keysKeyable, Ty.keysKeyable, Ty.keysKeyable_push t (by simpa using h)]
  | .table k v, h => by
    have hw := Ty.within_table.1 h
    rw [Ty.keysKeyable, Ty.keysKeyable, Ty.isKeyable_push d k hw.1, Ty.keysKeyable_push v hw.2]
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ | .param _, _ | .fn .., _ | .dsl .., _ => by
    simp only [Ty.keysKeyable]
termination_by t => t.size T

theorem Ty.sorted_pull : (t : Ty) → Ty.sorted (T.push d) t = true → Ty.sorted T t = true
  | .tuple ts, h => by
    simp only [Ty.sorted_tuple, Ty.sorteds, List.all_eq_true] at h ⊢
    exact fun t ht => Ty.sorted_pull t (h t ht)
  | .adt i a, h => by
    simp only [Ty.sorted_adt, List.all_eq_true] at h ⊢
    exact fun v hv t ht => Ty.sorted_pull t (h v (TypeDecl.mem_altsAt_pull d hv) t ht)
  | .list t, h | .bag t, h => by rw [Ty.sorted] at h ⊢; exact Ty.sorted_pull t h
  | .table k v, h => by
    rw [Ty.sorted, Bool.and_eq_true] at h ⊢; exact ⟨Ty.sorted_pull k h.1, Ty.sorted_pull v h.2⟩
  | .dsl k a, h => by
    cases k <;> (try cases a) <;> (try rename_i t ts; cases ts) <;> simp only [Ty.sorted] at h ⊢ <;> try exact h
    exact Ty.sorted_pull _ h
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => by simp only [Ty.sorted]
  | .param _, h | .fn .., h => by simp [Ty.sorted] at h
termination_by t => t.size T

theorem Ty.sorteds_pull {ts : List Ty} (h : Ty.sorteds (T.push d) ts = true) : Ty.sorteds T ts = true := by
  simp only [Ty.sorteds, List.all_eq_true] at h ⊢; exact fun t ht => Ty.sorted_pull d t (h t ht)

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

theorem Ty.isStructureFree_push : (t : Ty) → t.within T.size = true → Ty.isStructureFree T t = true →
    Ty.isStructureFree (T.push d) t = true
  | .tuple ts, hw, h => by
    simp only [Ty.isStructureFree_tuple, Ty.isStructureFrees_iff] at h ⊢
    exact fun t ht => Ty.isStructureFree_push t (Ty.within_tuple.1 hw t ht) (h t ht)
  | .adt i a, hw, h => by
    have h := Ty.isStructureFree_adt_iff.1 h
    refine Ty.isStructureFree_adt_iff.2 fun v hv t ht => ?_
    have hv : v ∈ TypeDecl.altsAt T i a := (TypeDecl.altsAt_push d (Ty.within_adt.1 hw).1 a) ▸ hv
    exact Ty.isStructureFree_push t (TypeDecl.altsAt_within hw v hv t ht) (h v hv t ht)
  | .list t, hw, h | .bag t, hw, h => by
    simp only [Ty.isStructureFree_list, Ty.isStructureFree_bag] at h ⊢
    exact Ty.isStructureFree_push t (by simpa using hw) h
  | .table k v, hw, h => by
    have hw := Ty.within_table.1 hw
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.isStructureFree_push k hw.1 h.1, Ty.isStructureFree_push v hw.2 h.2⟩
  | .fn ps r, hw, h => by
    have hw := Ty.within_fn.1 hw
    simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_iff, Bool.and_eq_true] at h ⊢
    exact ⟨fun t ht => Ty.isStructureFree_push t (hw.1 t ht) (h.1 t ht), Ty.isStructureFree_push r hw.2 h.2⟩
  | .dsl k a, _, h => by simpa using h
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ | .param _, _, _ => rfl
termination_by t => t.size T

/-- A key's fields within the table before a push are sorted and structure-free after it when they are before it. -/
theorem Ty.keyFields_push {fs : List Ty} (hw : ∀ t ∈ fs, t.within T.size = true)
    (h : Ty.sorteds T fs = true ∧ (Ty.tuple fs).isStructureFree T = true) :
    Ty.sorteds (T.push d) fs = true ∧ (Ty.tuple fs).isStructureFree (T.push d) = true := by
  refine ⟨?_, Ty.isStructureFree_push d _ (Ty.within_tuple.2 hw) h.2⟩
  have h1 := h.1
  simp only [Ty.sorteds, List.all_eq_true] at h1 ⊢
  exact fun t ht => (Ty.sorted_push d t (hw t ht)).trans (h1 t ht)

end push

theorem Ty.isKeyable_of_orderable : (t : Ty) → t.orderable T = true → t.isKeyable T = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => by simp [Ty.isKeyable]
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
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
termination_by t => t.size T

theorem comparable_of_isKeyable : (t : Ty) → t.isKeyable T = true → t.comparable T = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => by
    simp only [Ty.isKeyable_tuple, List.all_eq_true] at h
    exact Ty.comparable_tuple ▸ Ty.comparables_iff.2 fun t ht => comparable_of_isKeyable t (h t ht)
  | .adt i args, h => by
    simp only [Ty.isKeyable_adt, List.all_eq_true] at h
    exact Ty.comparable_adt_iff.2 fun a ha t ht => comparable_of_isKeyable t (h a ha t ht)
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.isKeyable] at h
termination_by t => t.size T

theorem Ty.comparable_of_sorted : (t : Ty) → t.sorted T = true → t.isStructureFree T = true → t.comparable T = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn .., h, _ => by simp [Ty.sorted] at h
  | .list t, h, hd | .bag t, h, hd =>
    Ty.comparable_of_sorted t (by simpa [Ty.sorted] using h) (by simpa using hd)
  | .table k v, h, hd => by
    simp only [Ty.sorted, Bool.and_eq_true, Ty.isStructureFree_table] at h hd
    simp [Ty.comparable_of_sorted k h.1 hd.1, Ty.comparable_of_sorted v h.2 hd.2]
  | .tuple ts, h, hd => by
    simp only [Ty.sorted_tuple, Ty.sorteds, List.all_eq_true, Ty.isStructureFree_tuple, Ty.isStructureFrees_iff] at h hd
    exact Ty.comparable_tuple ▸ Ty.comparables_iff.2 fun t ht => Ty.comparable_of_sorted t (h t ht) (hd t ht)
  | .adt i args, h, hd => by
    simp only [Ty.sorted_adt, List.all_eq_true] at h
    have hd := Ty.isStructureFree_adt_iff.1 hd
    exact Ty.comparable_adt_iff.2 fun a ha t ht => Ty.comparable_of_sorted t (h a ha t ht) (hd a ha t ht)
  | .dsl k _, _, hd => by simpa using hd
termination_by t => t.size T

/-- Whether a value of the type has an SMT value: the type has a sort and is structure-free. -/
def Ty.embeddable (T : TypeTable) (t : Ty) : Bool := t.sorted T && t.isStructureFree T
def Ty.embeddables (T : TypeTable) (ts : List Ty) : Bool := Ty.sorteds T ts && Ty.isStructureFrees T ts

theorem sorted_of_embeddable (t : Ty) (h : t.embeddable T = true) : t.sorted T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true] at h; exact h.1
theorem isStructureFree_of_embeddable (t : Ty) (h : t.embeddable T = true) : t.isStructureFree T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true] at h; exact h.2
theorem embeddable_of_sorted (t : Ty) (hs : t.sorted T = true) (hd : t.isStructureFree T = true) :
    t.embeddable T = true := by
  simp [Ty.embeddable, hs, hd]

theorem Ty.embeddable_table {k v : Ty} : (Ty.table k v).embeddable T = (k.embeddable T && v.embeddable T) := by
  simp only [Ty.embeddable, Ty.sorted, Ty.isStructureFree_table]
  cases k.sorted T <;> cases v.sorted T <;> simp
theorem Ty.embeddable_dsl {k : Dsl} {ts : List Ty} : (Ty.dsl k ts).embeddable T = (k == .fresh) := by
  cases k <;> (try cases ts) <;> (try rename_i t ts; cases ts) <;> simp [Ty.embeddable, Ty.sorted]
theorem Ty.embeddable_adt {i : Nat} {args : List Ty} : (Ty.adt i args).embeddable T = true ↔
    ∀ a ∈ TypeDecl.altsAt T i args, ∀ t ∈ a.tys, t.embeddable T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true, Ty.sorted_adt, List.all_eq_true, Ty.isStructureFree_adt_iff]
  exact ⟨fun h a ha t ht => ⟨h.1 a ha t ht, h.2 a ha t ht⟩,
    fun h => ⟨fun a ha t ht => (h a ha t ht).1, fun a ha t ht => (h a ha t ht).2⟩⟩

theorem Ty.embeddable_tuple {ts : List Ty} : (Ty.tuple ts).embeddable T = true ↔ ∀ t ∈ ts, t.embeddable T = true := by
  simp only [Ty.embeddable, Bool.and_eq_true, Ty.sorted_tuple, Ty.sorteds, List.all_eq_true, Ty.isStructureFree_tuple,
    Ty.isStructureFrees_iff]
  exact ⟨fun h t ht => ⟨h.1 t ht, h.2 t ht⟩, fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩⟩

theorem Ty.embeddable_push (d : CheckedDecl) {t : Ty} (h : t.within T.size = true) :
    Ty.embeddable (T.push d) t = Ty.embeddable T t := by
  rw [Ty.embeddable, Ty.embeddable, Ty.sorted_push d t h, Ty.isStructureFree_eq_fold, Ty.isStructureFree_eq_fold,
    Ty.structureFreeAlg.fold_push d h]

theorem comparable_of_embeddable (t : Ty) (h : t.embeddable T = true) : t.comparable T = true :=
  Ty.comparable_of_sorted t (sorted_of_embeddable t h) (isStructureFree_of_embeddable t h)

theorem isFn_of_isPlain : (t : Ty) → t.isPlain T = true → t.isFn = false
  | .fn .., h => by simp [Ty.isPlain] at h
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .dsl .., _ | .span, _ | .bool, _ => rfl

theorem isPlain_of_orderable : (t : Ty) → t.orderable T = true → t.isPlain T = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => by simp [Ty.isPlain]
  | .tuple ts, h => by
    simp only [Ty.orderable_tuple, Ty.isPlain_tuple, Ty.isPlains, List.all_eq_true] at h ⊢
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
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
termination_by t => t.size T

theorem keysKeyable_of_isKeyable : (t : Ty) → t.isKeyable T = true → t.keysKeyable T = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => by simp [Ty.keysKeyable]
  | .tuple ts, hp => by
    simp only [Ty.isKeyable_tuple, Ty.keysKeyable_tuple, Ty.keysKeyables, List.all_eq_true] at hp ⊢
    exact fun t ht => keysKeyable_of_isKeyable t (hp t ht)
  | .adt i args, hp => by
    simp only [Ty.isKeyable_adt, Ty.keysKeyable_adt, List.all_eq_true] at hp ⊢
    exact fun a ha t ht => keysKeyable_of_isKeyable t (hp a ha t ht)
  | .list _, hp | .bag _, hp | .table .., hp | .fn .., hp | .param _, hp | .dsl .., hp => by simp [Ty.isKeyable] at hp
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
