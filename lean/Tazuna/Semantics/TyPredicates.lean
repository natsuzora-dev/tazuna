import Tazuna.Semantics.Order

namespace Tazuna.Ir

mutual
/-- Whether each value of the type is a plain value: the type holds no function and no `tazuna` type, `Fresh`
included. -/
def Ty.isPlain : Ty → Bool
  | .int | .str | .param _ | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.isPlain t
  | .tuple ts => Ty.isPlains ts
  | .fn .. | .dsl .. => false
  | .adt _ _ vs => Ty.isPlainss vs
  | .table k v => Ty.isPlain k && Ty.isPlain v
def Ty.isPlains : List Ty → Bool
  | [] => true
  | t :: ts => Ty.isPlain t && Ty.isPlains ts
def Ty.isPlainss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.isPlainFields ts && Ty.isPlainss vs
def Ty.isPlainFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.isPlain t && Ty.isPlainFields ts
end

/-- A variant's wire keys, one per field. None when the labels do not match the fields one to one, two fields share a
key, or a key is `tag`, which carries the variant's name. -/
def Alt.keys? (a : Alt Ty) : Option (List String) :=
  let keys := labelKeys a.labels
  if keys.Nodup ∧ "tag" ∉ keys then some keys else none

theorem labelKeys_length (ls : List (Option String)) : (labelKeys ls).length = ls.length := by simp [labelKeys]

theorem Alt.keys?_eq {a : Alt Ty} {keys : List String} :
    a.keys? = some keys ↔ keys = labelKeys a.labels ∧ keys.length = a.fields.length ∧ keys.Nodup ∧ "tag" ∉ keys := by
  simp only [Alt.keys?]
  split
  · rename_i h; constructor
    · rintro ⟨⟩; exact ⟨rfl, by simp [labelKeys_length], h⟩
    · rintro ⟨rfl, -⟩; rfl
  · rename_i h; simp only [reduceCtorEq, false_iff]; rintro ⟨rfl, -, h'⟩; exact h h'

mutual
def Ty.encodes : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.encodes t
  | .tuple ts => Ty.encodess ts
  | .adt i _ vs =>
    if i = PreludeTy.nil.index then (match vs with
      | [⟨_, []⟩] => true
      | _ => false)
    else decide (vs.map (·.name)).Nodup && Ty.encodesAlts vs
  | .table k v => Ty.encodes k && Ty.encodes v
  | .fn .. | .param _ | .dsl .. => false
def Ty.encodess : List Ty → Bool
  | [] => true
  | t :: ts => Ty.encodes t && Ty.encodess ts
def Ty.encodesAlts : List (Alt Ty) → Bool
  | [] => true
  | ⟨n, fs⟩ :: vs => (Alt.keys? ⟨n, fs⟩).isSome && Ty.encodeFields fs && Ty.encodesAlts vs
def Ty.encodeFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.encodes t && Ty.encodeFields ts
end

mutual
def Ty.orderable : Ty → Bool
  | .int | .point _ | .str | .id | .span | .bool => true
  | .tuple ts => Ty.orderables ts
  | .adt _ _ [⟨_, fs⟩] => Ty.orderableFields fs
  | .adt _ _ vs => vs.all (·.fields.isEmpty)
  | _ => false
def Ty.orderables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.orderable t && Ty.orderables ts
def Ty.orderableFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: fs => Ty.orderable t && Ty.orderableFields fs
end

theorem Ty.orderableFields_iff : (fs : List (Field Ty)) → Ty.orderableFields fs = Ty.orderables (fs.map Field.ty)
  | [] => rfl
  | ⟨_, _⟩ :: fs => by simp [Ty.orderableFields, Ty.orderables, Ty.orderableFields_iff fs]

mutual
/-- Whether a table's key may have the type: it holds no list, bag, table, function, type parameter or `tazuna` type. -/
def Ty.isKeyable : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .tuple ts => Ty.isKeyables ts
  | .adt _ _ vs => Ty.isKeyabless vs
  | _ => false
def Ty.isKeyables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.isKeyable t && Ty.isKeyables ts
def Ty.isKeyabless : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.isKeyableFields ts && Ty.isKeyabless vs
def Ty.isKeyableFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.isKeyable t && Ty.isKeyableFields ts
end

mutual
/-- Whether every table the type holds has a keyable key. -/
def Ty.keysKeyable : Ty → Bool
  | .list t | .bag t => Ty.keysKeyable t
  | .tuple ts => Ty.keysKeyables ts
  | .adt _ _ vs => Ty.keysKeyabless vs
  | .table k v => Ty.isKeyable k && Ty.keysKeyable v
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => true
def Ty.keysKeyables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.keysKeyable t && Ty.keysKeyables ts
def Ty.keysKeyabless : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.keysKeyableFields ts && Ty.keysKeyabless vs
def Ty.keysKeyableFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.keysKeyable t && Ty.keysKeyableFields ts
end

mutual
theorem Ty.isKeyable_of_orderable : (t : Ty) → t.orderable = true → t.isKeyable = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => Ty.isKeyables_of_orderables ts h
  | .adt _ _ vs, h => by
    rcases vs with _ | ⟨⟨_, fs⟩, _ | ⟨⟨_, gs⟩, ws⟩⟩
    · rfl
    · simp only [Ty.orderable] at h
      simp [Ty.isKeyable, Ty.isKeyabless, Ty.isKeyableFields_of_orderableFields fs h]
    · simp only [Ty.orderable, List.all_cons, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      simp only [Ty.isKeyable, Ty.isKeyabless, Ty.isKeyableFields, Bool.true_and]
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        obtain ⟨_, wf⟩ := w
        obtain rfl : wf = [] := hw _ List.mem_cons_self
        exact ih fun x hx => hw x (by simp [hx])
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem Ty.isKeyables_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.isKeyables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.isKeyables, Ty.isKeyable_of_orderable t h.1, Ty.isKeyables_of_orderables ts h.2]
theorem Ty.isKeyableFields_of_orderableFields : (fs : List (Field Ty)) → Ty.orderableFields fs = true →
    Ty.isKeyableFields fs = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.orderableFields, Bool.and_eq_true] at h
    simp [Ty.isKeyableFields, Ty.isKeyable_of_orderable t h.1, Ty.isKeyableFields_of_orderableFields fs h.2]
end

mutual
theorem comparable_of_isKeyable : (t : Ty) → t.isKeyable = true → t.comparable = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => comparables_of_isKeyables ts h
  | .adt _ _ vs, h => comparabless_of_isKeyabless vs h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.isKeyable] at h
theorem comparables_of_isKeyables : (ts : List Ty) → Ty.isKeyables ts = true → Ty.comparables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isKeyables, Bool.and_eq_true] at h
    simp [Ty.comparables, comparable_of_isKeyable t h.1, comparables_of_isKeyables ts h.2]
theorem comparabless_of_isKeyabless : (vs : List (Alt Ty)) → Ty.isKeyabless vs = true → Ty.comparabless vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, h => by
    simp only [Ty.isKeyabless, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparableFields_of_isKeyableFields ts h.1, comparabless_of_isKeyabless vs h.2]
theorem comparableFields_of_isKeyableFields : (ts : List (Field Ty)) → Ty.isKeyableFields ts = true → Ty.comparableFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [Ty.isKeyableFields, Bool.and_eq_true] at h
    simp [Ty.comparableFields, comparable_of_isKeyable t h.1, comparableFields_of_isKeyableFields ts h.2]
end

mutual
def Ty.sorted : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .param _ | .fn .. => false
  | .list t | .bag t => Ty.sorted t
  | .tuple ts => Ty.sorteds ts
  | .adt _ _ vs => Ty.sortedss vs
  | .table k v => Ty.sorted k && Ty.sorted v
  | .dsl .request [e] => Ty.sorted e
  | .dsl k _ => k == .fresh || k == .rule
def Ty.sorteds : List Ty → Bool
  | [] => true
  | t :: ts => Ty.sorted t && Ty.sorteds ts
def Ty.sortedss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.sortedFields ts && Ty.sortedss vs
def Ty.sortedFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.sorted t && Ty.sortedFields ts
end

theorem Ty.sortedFields_iff : (fs : List (Field Ty)) → Ty.sortedFields fs = Ty.sorteds (fs.map Field.ty)
  | [] => rfl
  | ⟨_, _⟩ :: fs => by simp [Ty.sortedFields, Ty.sorteds, Ty.sortedFields_iff fs]

mutual
theorem Ty.comparable_of_sorted : (t : Ty) → t.sorted = true → t.isStructureFree = true → t.comparable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn .., h, _ => by simp [Ty.sorted] at h
  | .list t, h, hd | .bag t, h, hd =>
    Ty.comparable_of_sorted t (by simpa [Ty.sorted] using h) (by simpa [Ty.isStructureFree] using hd)
  | .table k v, h, hd => by
    simp only [Ty.sorted, Ty.isStructureFree, Bool.and_eq_true] at h hd
    simp [Ty.comparable, Ty.comparable_of_sorted k h.1 hd.1, Ty.comparable_of_sorted v h.2 hd.2]
  | .tuple ts, h, hd => Ty.comparables_of_sorteds ts h hd
  | .adt _ _ vs, h, hd => Ty.comparabless_of_sortedss vs h hd
  | .dsl k _, _, hd => by simpa [Ty.comparable, Ty.isStructureFree] using hd
theorem Ty.comparables_of_sorteds : (ts : List Ty) → Ty.sorteds ts = true → Ty.isStructureFrees ts = true →
    Ty.comparables ts = true
  | [], _, _ => rfl
  | t :: ts, h, hd => by
    simp only [Ty.sorteds, Ty.isStructureFrees, Bool.and_eq_true] at h hd
    simp [Ty.comparables, Ty.comparable_of_sorted t h.1 hd.1, Ty.comparables_of_sorteds ts h.2 hd.2]
theorem Ty.comparabless_of_sortedss : (vs : List (Alt Ty)) → Ty.sortedss vs = true → Ty.isStructureFreess vs = true →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ⟨_, ts⟩ :: vs, h, hd => by
    simp only [Ty.sortedss, Ty.isStructureFreess, Bool.and_eq_true] at h hd
    simp [Ty.comparabless, Ty.comparableFields_of_sortedFields ts h.1 hd.1, Ty.comparabless_of_sortedss vs h.2 hd.2]
theorem Ty.comparableFields_of_sortedFields : (ts : List (Field Ty)) → Ty.sortedFields ts = true → Ty.isStructureFreeFields ts = true →
    Ty.comparableFields ts = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, h, hd => by
    simp only [Ty.sortedFields, Ty.isStructureFreeFields, Bool.and_eq_true] at h hd
    simp [Ty.comparableFields, Ty.comparable_of_sorted t h.1 hd.1, Ty.comparableFields_of_sortedFields ts h.2 hd.2]
end

/-- Whether a value of the type has an SMT value: the type has a sort and is structure-free. -/
def Ty.embeddable (t : Ty) : Bool := t.sorted && t.isStructureFree
def Ty.embeddables (ts : List Ty) : Bool := Ty.sorteds ts && Ty.isStructureFrees ts
def Ty.embeddabless (vs : List (Alt Ty)) : Bool := Ty.sortedss vs && Ty.isStructureFreess vs
def Ty.embeddableFields (ts : List (Field Ty)) : Bool := Ty.sortedFields ts && Ty.isStructureFreeFields ts

theorem sorted_of_embeddable (t : Ty) (h : t.embeddable = true) : t.sorted = true := by
  simp only [Ty.embeddable, Bool.and_eq_true] at h; exact h.1
theorem isStructureFree_of_embeddable (t : Ty) (h : t.embeddable = true) : t.isStructureFree = true := by
  simp only [Ty.embeddable, Bool.and_eq_true] at h; exact h.2
theorem embeddable_of_sorted (t : Ty) (hs : t.sorted = true) (hd : t.isStructureFree = true) : t.embeddable = true := by
  simp [Ty.embeddable, hs, hd]

/-! How `embeddable` reads on each constructor, as the recursions over a type need it. -/
theorem Ty.embeddable_table {k v : Ty} : (Ty.table k v).embeddable = (k.embeddable && v.embeddable) := by
  simp only [Ty.embeddable, Ty.sorted, Ty.isStructureFree]; cases k.sorted <;> cases v.sorted <;> simp
theorem Ty.embeddable_dsl {k : Dsl} {ts : List Ty} : (Ty.dsl k ts).embeddable = (k == .fresh) := by
  cases k <;> (try cases ts) <;> (try rename_i t ts; cases ts) <;> simp [Ty.embeddable, Ty.sorted, Ty.isStructureFree]
theorem Ty.embeddables_cons {t : Ty} {ts : List Ty} :
    Ty.embeddables (t :: ts) = (t.embeddable && Ty.embeddables ts) := by
  simp only [Ty.embeddables, Ty.embeddable, Ty.sorteds, Ty.isStructureFrees]; cases t.sorted <;> cases Ty.sorteds ts <;> simp
theorem Ty.embeddabless_cons {a : Alt Ty} {vs : List (Alt Ty)} :
    Ty.embeddabless (a :: vs) = (Ty.embeddableFields a.fields && Ty.embeddabless vs) := by
  obtain ⟨_, fs⟩ := a
  simp only [Ty.embeddabless, Ty.embeddableFields, Ty.sortedss, Ty.isStructureFreess]
  cases Ty.sortedFields fs <;> cases Ty.sortedss vs <;> simp
theorem Ty.embeddableFields_cons {l : Option String} {t : Ty} {ts : List (Field Ty)} :
    Ty.embeddableFields (⟨l, t⟩ :: ts) = (t.embeddable && Ty.embeddableFields ts) := by
  simp only [Ty.embeddableFields, Ty.embeddable, Ty.sortedFields, Ty.isStructureFreeFields]
  cases t.sorted <;> cases Ty.sortedFields ts <;> simp

theorem comparable_of_embeddable (t : Ty) (h : t.embeddable = true) : t.comparable = true :=
  Ty.comparable_of_sorted t (sorted_of_embeddable t h) (isStructureFree_of_embeddable t h)
theorem comparableFields_of_embeddableFields (ts : List (Field Ty)) (h : Ty.embeddableFields ts = true) :
    Ty.comparableFields ts = true := by
  simp only [Ty.embeddableFields, Bool.and_eq_true] at h; exact Ty.comparableFields_of_sortedFields ts h.1 h.2

theorem isFn_of_isPlain : (t : Ty) → t.isPlain = true → t.isFn = false
  | .fn .., h => by simp [Ty.isPlain] at h
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .dsl .., _ | .span, _ | .bool, _ => rfl

theorem isPlainss_of_empty : (vs : List (Alt Ty)) → vs.all (·.fields.isEmpty) = true → Ty.isPlainss vs = true
  | [], _ => rfl
  | ⟨_, []⟩ :: vs, h => by simp only [List.all_cons, List.isEmpty_nil, Bool.true_and] at h; simp [Ty.isPlainss, Ty.isPlainFields, isPlainss_of_empty vs h]
  | ⟨_, _ :: _⟩ :: _, h => by simp at h

mutual
theorem isPlain_of_orderable : (t : Ty) → t.orderable = true → t.isPlain = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ => rfl
  | .tuple ts, h => isPlains_of_orderables ts h
  | .bool, _ => rfl
  | .adt _ _ [⟨_, fs⟩], h => by
    simp only [Ty.isPlain, Ty.isPlainss, isPlainFields_of_orderableFields fs h, Bool.and_true]
  | .adt _ _ [], _ => rfl
  | .adt _ _ (f :: g :: vs), h => isPlainss_of_empty _ h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem isPlains_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.isPlains ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.isPlains, isPlain_of_orderable t h.1, isPlains_of_orderables ts h.2]
theorem isPlainFields_of_orderableFields : (fs : List (Field Ty)) → Ty.orderableFields fs = true → Ty.isPlainFields fs = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.orderableFields, Bool.and_eq_true] at h
    simp [Ty.isPlainFields, isPlain_of_orderable t h.1, isPlainFields_of_orderableFields fs h.2]
end

mutual
theorem keysKeyable_of_isKeyable : (t : Ty) → t.isKeyable = true → t.keysKeyable = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, hp => by simp only [Ty.isKeyable, Ty.keysKeyable] at hp ⊢; exact keysKeyables_of_isKeyables ts hp
  | .adt _ _ vs, hp => by simp only [Ty.isKeyable, Ty.keysKeyable] at hp ⊢; exact keysKeyabless_of_isKeyabless vs hp
  | .list _, hp | .bag _, hp | .table .., hp | .fn .., hp | .param _, hp | .dsl .., hp => by simp [Ty.isKeyable] at hp
theorem keysKeyables_of_isKeyables : (ts : List Ty) → Ty.isKeyables ts = true → Ty.keysKeyables ts = true
  | [], _ => rfl
  | t :: ts, hp => by
    simp only [Ty.isKeyables, Ty.keysKeyables, Bool.and_eq_true] at hp ⊢
    exact ⟨keysKeyable_of_isKeyable t hp.1, keysKeyables_of_isKeyables ts hp.2⟩
theorem keysKeyabless_of_isKeyabless : (vs : List (Alt Ty)) → Ty.isKeyabless vs = true → Ty.keysKeyabless vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, hp => by
    simp only [Ty.isKeyabless, Ty.keysKeyabless, Bool.and_eq_true] at hp ⊢
    exact ⟨keysKeyableFields_of_isKeyableFields ts hp.1, keysKeyabless_of_isKeyabless vs hp.2⟩
theorem keysKeyableFields_of_isKeyableFields : (ts : List (Field Ty)) → Ty.isKeyableFields ts = true → Ty.keysKeyableFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, hp => by
    simp only [Ty.isKeyableFields, Ty.keysKeyableFields, Bool.and_eq_true] at hp ⊢
    exact ⟨keysKeyable_of_isKeyable t hp.1, keysKeyableFields_of_isKeyableFields ts hp.2⟩
end

mutual
theorem Ty.isStructureFree_of_comparable : (t : Ty) → t.comparable = true → t.isStructureFree = true
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .id, _ | .span, _ => rfl
  | .list t, h | .bag t, h => Ty.isStructureFree_of_comparable t h
  | .table k v, h => by
    simp only [Ty.comparable, Bool.and_eq_true] at h
    simp only [Ty.isStructureFree, Bool.and_eq_true]
    exact ⟨Ty.isStructureFree_of_comparable k h.1, Ty.isStructureFree_of_comparable v h.2⟩
  | .tuple ts, h => Ty.isStructureFrees_of_comparables ts h
  | .adt _ _ vs, h => Ty.isStructureFreess_of_comparabless vs h
  | .fn .., h => by simp [Ty.comparable] at h
  | .dsl _ _, h => h
theorem Ty.isStructureFrees_of_comparables : (ts : List Ty) → Ty.comparables ts = true → Ty.isStructureFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.comparables, Bool.and_eq_true] at h
    simp only [Ty.isStructureFrees, Bool.and_eq_true]
    exact ⟨Ty.isStructureFree_of_comparable t h.1, Ty.isStructureFrees_of_comparables ts h.2⟩
theorem Ty.isStructureFreess_of_comparabless : (vs : List (Alt Ty)) → Ty.comparabless vs = true → Ty.isStructureFreess vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, h => by
    simp only [Ty.comparabless, Bool.and_eq_true] at h
    simp only [Ty.isStructureFreess, Bool.and_eq_true]
    exact ⟨Ty.isStructureFreeFields_of_comparableFields ts h.1, Ty.isStructureFreess_of_comparabless vs h.2⟩
theorem Ty.isStructureFreeFields_of_comparableFields : (ts : List (Field Ty)) → Ty.comparableFields ts = true → Ty.isStructureFreeFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [Ty.comparableFields, Bool.and_eq_true] at h
    simp only [Ty.isStructureFreeFields, Bool.and_eq_true]
    exact ⟨Ty.isStructureFree_of_comparable t h.1, Ty.isStructureFreeFields_of_comparableFields ts h.2⟩
end


end Tazuna.Ir
