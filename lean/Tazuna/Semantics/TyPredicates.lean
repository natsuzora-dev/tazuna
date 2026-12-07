import Tazuna.Semantics.Order

namespace Tazuna.Ir

mutual
def Ty.wire : Ty → Bool
  | .int | .str | .param _ | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.wire t
  | .tuple ts => Ty.wires ts
  | .fn .. | .dsl .. => false
  | .adt _ _ vs => Ty.wiress vs
  | .table k v => Ty.wire k && Ty.wire v
def Ty.wires : List Ty → Bool
  | [] => true
  | t :: ts => Ty.wire t && Ty.wires ts
def Ty.wiress : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.wireFields ts && Ty.wiress vs
def Ty.wireFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.wire t && Ty.wireFields ts
end

-- A field without a label is keyed by its position, as Gleam writes it.
set_option linter.tazuna.silentDefault false in
def labelKeys (ls : List (Option String)) : List String :=
  ls.zipIdx.map fun (l, k) => l.getD (toString k)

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
def Ty.plain : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .tuple ts => Ty.plains ts
  | .adt _ _ vs => Ty.plainss vs
  | _ => false
def Ty.plains : List Ty → Bool
  | [] => true
  | t :: ts => Ty.plain t && Ty.plains ts
def Ty.plainss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.plainFields ts && Ty.plainss vs
def Ty.plainFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.plain t && Ty.plainFields ts
end

mutual
def Ty.plainKeys : Ty → Bool
  | .list t | .bag t => Ty.plainKeys t
  | .tuple ts => Ty.plainKeyss ts
  | .adt _ _ vs => Ty.plainKeysss vs
  | .table k v => Ty.plain k && Ty.plainKeys v
  | _ => true
def Ty.plainKeyss : List Ty → Bool
  | [] => true
  | t :: ts => Ty.plainKeys t && Ty.plainKeyss ts
def Ty.plainKeysss : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.plainKeyFields ts && Ty.plainKeysss vs
def Ty.plainKeyFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.plainKeys t && Ty.plainKeyFields ts
end

mutual
def Ty.embeddable : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .dsl k _ => k == .fresh
  | .adt _ _ vs => Ty.embeddabless vs
  | .tuple ts => Ty.embeddables ts
  | .list t | .bag t => Ty.embeddable t
  | .table k v => Ty.embeddable k && Ty.embeddable v
  | .fn .. | .param _ => false
def Ty.embeddables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.embeddable t && Ty.embeddables ts
def Ty.embeddabless : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.embeddableFields ts && Ty.embeddabless vs
def Ty.embeddableFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.embeddable t && Ty.embeddableFields ts
end

mutual
theorem Ty.plain_of_orderable : (t : Ty) → t.orderable = true → t.plain = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => Ty.plains_of_orderables ts h
  | .adt _ _ vs, h => by
    rcases vs with _ | ⟨⟨_, fs⟩, _ | ⟨⟨_, gs⟩, ws⟩⟩
    · rfl
    · simp only [Ty.orderable] at h
      simp [Ty.plain, Ty.plainss, Ty.plainFields_of_orderableFields fs h]
    · simp only [Ty.orderable, List.all_cons, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      simp only [Ty.plain, Ty.plainss, Ty.plainFields, Bool.true_and]
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        obtain ⟨_, wf⟩ := w
        obtain rfl : wf = [] := hw _ List.mem_cons_self
        exact ih fun x hx => hw x (by simp [hx])
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem Ty.plains_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.plains ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.plains, Ty.plain_of_orderable t h.1, Ty.plains_of_orderables ts h.2]
theorem Ty.plainFields_of_orderableFields : (fs : List (Field Ty)) → Ty.orderableFields fs = true →
    Ty.plainFields fs = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.orderableFields, Bool.and_eq_true] at h
    simp [Ty.plainFields, Ty.plain_of_orderable t h.1, Ty.plainFields_of_orderableFields fs h.2]
end

mutual
theorem comparable_of_plain : (t : Ty) → t.plain = true → t.comparable = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => comparables_of_plains ts h
  | .adt _ _ vs, h => comparabless_of_plainss vs h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.plain] at h
theorem comparables_of_plains : (ts : List Ty) → Ty.plains ts = true → Ty.comparables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.plains, Bool.and_eq_true] at h
    simp [Ty.comparables, comparable_of_plain t h.1, comparables_of_plains ts h.2]
theorem comparabless_of_plainss : (vs : List (Alt Ty)) → Ty.plainss vs = true → Ty.comparabless vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, h => by
    simp only [Ty.plainss, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparableFields_of_plainFields ts h.1, comparabless_of_plainss vs h.2]
theorem comparableFields_of_plainFields : (ts : List (Field Ty)) → Ty.plainFields ts = true → Ty.comparableFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [Ty.plainFields, Bool.and_eq_true] at h
    simp [Ty.comparableFields, comparable_of_plain t h.1, comparableFields_of_plainFields ts h.2]
end

mutual
theorem comparable_of_embeddable : (t : Ty) → t.embeddable = true → t.comparable = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => h
  | .adt _ _ vs, h => comparabless_of_embeddabless vs h
  | .tuple ts, h => comparables_of_embeddables ts h
  | .list t, h | .bag t, h => comparable_of_embeddable t h
  | .table k v, h => by
    simp only [Ty.embeddable, Bool.and_eq_true] at h
    simp [Ty.comparable, comparable_of_embeddable k h.1, comparable_of_embeddable v h.2]
  | .fn _ _, h | .param _, h => by simp [Ty.embeddable] at h
theorem comparables_of_embeddables : (ts : List Ty) → Ty.embeddables ts = true → Ty.comparables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.embeddables, Bool.and_eq_true] at h
    simp [Ty.comparables, comparable_of_embeddable t h.1, comparables_of_embeddables ts h.2]
theorem comparabless_of_embeddabless : (vs : List (Alt Ty)) → Ty.embeddabless vs = true → Ty.comparabless vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, h => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparableFields_of_embeddableFields ts h.1, comparabless_of_embeddabless vs h.2]
theorem comparableFields_of_embeddableFields : (ts : List (Field Ty)) → Ty.embeddableFields ts = true → Ty.comparableFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [Ty.embeddableFields, Bool.and_eq_true] at h
    simp [Ty.comparableFields, comparable_of_embeddable t h.1, comparableFields_of_embeddableFields ts h.2]
end

theorem isFn_of_wire : (t : Ty) → t.wire = true → t.isFn = false
  | .fn .., h => by simp [Ty.wire] at h
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .dsl .., _ | .span, _ | .bool, _ => rfl

theorem wiress_of_empty : (vs : List (Alt Ty)) → vs.all (·.fields.isEmpty) = true → Ty.wiress vs = true
  | [], _ => rfl
  | ⟨_, []⟩ :: vs, h => by simp only [List.all_cons, List.isEmpty_nil, Bool.true_and] at h; simp [Ty.wiress, Ty.wireFields, wiress_of_empty vs h]
  | ⟨_, _ :: _⟩ :: _, h => by simp at h

mutual
theorem wire_of_orderable : (t : Ty) → t.orderable = true → t.wire = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ => rfl
  | .tuple ts, h => wires_of_orderables ts h
  | .bool, _ => rfl
  | .adt _ _ [⟨_, fs⟩], h => by
    simp only [Ty.wire, Ty.wiress, wireFields_of_orderableFields fs h, Bool.and_true]
  | .adt _ _ [], _ => rfl
  | .adt _ _ (f :: g :: vs), h => wiress_of_empty _ h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem wires_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.wires ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.wires, wire_of_orderable t h.1, wires_of_orderables ts h.2]
theorem wireFields_of_orderableFields : (fs : List (Field Ty)) → Ty.orderableFields fs = true → Ty.wireFields fs = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.orderableFields, Bool.and_eq_true] at h
    simp [Ty.wireFields, wire_of_orderable t h.1, wireFields_of_orderableFields fs h.2]
end

theorem isData_of_embeddable : (t : Ty) → t.embeddable = true → t.isData = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => by simpa [Ty.embeddable, Ty.isData] using h
  | .adt _ _ vs, h => by simpa [Ty.embeddable, Ty.isData] using isDatass_of vs h
  | .tuple ts, h => by simpa [Ty.embeddable, Ty.isData] using isDatas_of ts h
  | .list t, h | .bag t, h => by simpa [Ty.embeddable, Ty.isData] using isData_of_embeddable t h
  | .table k w, h => by
    simp only [Ty.embeddable, Bool.and_eq_true] at h
    simp [Ty.isData, isData_of_embeddable k h.1, isData_of_embeddable w h.2]
  | .fn .., h | .param _, h => by simp [Ty.embeddable] at h
where
  isDatas_of : (ts : List Ty) → Ty.embeddables ts = true → Ty.isDatas ts = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [Ty.embeddables, Bool.and_eq_true] at h
      simp [Ty.isDatas, isData_of_embeddable t h.1, isDatas_of ts h.2]
  isDatass_of : (vs : List (Alt Ty)) → Ty.embeddabless vs = true → Ty.isDatass vs = true
    | [], _ => rfl
    | ⟨_, fs⟩ :: vs, h => by
      simp only [Ty.embeddabless, Bool.and_eq_true] at h
      simp [Ty.isDatass, isDataFields_of fs h.1, isDatass_of vs h.2]
  isDataFields_of : (fs : List (Field Ty)) → Ty.embeddableFields fs = true → Ty.isDataFields fs = true
    | [], _ => rfl
    | ⟨_, t⟩ :: fs, h => by
      simp only [Ty.embeddableFields, Bool.and_eq_true] at h
      simp [Ty.isDataFields, isData_of_embeddable t h.1, isDataFields_of fs h.2]

mutual
theorem plainKeys_of_plain : (t : Ty) → t.plain = true → t.plainKeys = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, hp => by simp only [Ty.plain, Ty.plainKeys] at hp ⊢; exact plainKeyss_of_plains ts hp
  | .adt _ _ vs, hp => by simp only [Ty.plain, Ty.plainKeys] at hp ⊢; exact plainKeysss_of_plainss vs hp
  | .list _, hp | .bag _, hp | .table .., hp | .fn .., hp | .param _, hp | .dsl .., hp => by simp [Ty.plain] at hp
theorem plainKeyss_of_plains : (ts : List Ty) → Ty.plains ts = true → Ty.plainKeyss ts = true
  | [], _ => rfl
  | t :: ts, hp => by
    simp only [Ty.plains, Ty.plainKeyss, Bool.and_eq_true] at hp ⊢
    exact ⟨plainKeys_of_plain t hp.1, plainKeyss_of_plains ts hp.2⟩
theorem plainKeysss_of_plainss : (vs : List (Alt Ty)) → Ty.plainss vs = true → Ty.plainKeysss vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, hp => by
    simp only [Ty.plainss, Ty.plainKeysss, Bool.and_eq_true] at hp ⊢
    exact ⟨plainKeyFields_of_plainFields ts hp.1, plainKeysss_of_plainss vs hp.2⟩
theorem plainKeyFields_of_plainFields : (ts : List (Field Ty)) → Ty.plainFields ts = true → Ty.plainKeyFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, hp => by
    simp only [Ty.plainFields, Ty.plainKeyFields, Bool.and_eq_true] at hp ⊢
    exact ⟨plainKeys_of_plain t hp.1, plainKeyFields_of_plainFields ts hp.2⟩
end

mutual
theorem Ty.isData_of_comparable : (t : Ty) → t.comparable = true → t.isData = true
  | .int, _ | .str, _ | .bool, _ | .param _, _ | .point _, _ | .id, _ | .span, _ => rfl
  | .list t, h | .bag t, h => Ty.isData_of_comparable t h
  | .table k v, h => by
    simp only [Ty.comparable, Bool.and_eq_true] at h
    simp only [Ty.isData, Bool.and_eq_true]
    exact ⟨Ty.isData_of_comparable k h.1, Ty.isData_of_comparable v h.2⟩
  | .tuple ts, h => Ty.isDatas_of_comparables ts h
  | .adt _ _ vs, h => Ty.isDatass_of_comparabless vs h
  | .fn .., h => by simp [Ty.comparable] at h
  | .dsl _ _, h => h
theorem Ty.isDatas_of_comparables : (ts : List Ty) → Ty.comparables ts = true → Ty.isDatas ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.comparables, Bool.and_eq_true] at h
    simp only [Ty.isDatas, Bool.and_eq_true]
    exact ⟨Ty.isData_of_comparable t h.1, Ty.isDatas_of_comparables ts h.2⟩
theorem Ty.isDatass_of_comparabless : (vs : List (Alt Ty)) → Ty.comparabless vs = true → Ty.isDatass vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, h => by
    simp only [Ty.comparabless, Bool.and_eq_true] at h
    simp only [Ty.isDatass, Bool.and_eq_true]
    exact ⟨Ty.isDataFields_of_comparableFields ts h.1, Ty.isDatass_of_comparabless vs h.2⟩
theorem Ty.isDataFields_of_comparableFields : (ts : List (Field Ty)) → Ty.comparableFields ts = true → Ty.isDataFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [Ty.comparableFields, Bool.and_eq_true] at h
    simp only [Ty.isDataFields, Bool.and_eq_true]
    exact ⟨Ty.isData_of_comparable t h.1, Ty.isDataFields_of_comparableFields ts h.2⟩
end

mutual
theorem comparable_of_data : (t : Ty) → t.isData = true → t.holdsFn = false → t.comparable = true
  | .int, _, _ | .str, _, _ | .bool, _, _ | .param _, _, _ | .point _, _, _ | .span, _, _ | .id, _, _ => rfl
  | .list t, hd, hf | .bag t, hd, hf => comparable_of_data t hd hf
  | .table k w, hd, hf => by
    simp only [Ty.isData, Ty.holdsFn, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparable, comparable_of_data k hd.1 hf.1, comparable_of_data w hd.2 hf.2, Bool.and_self]
  | .tuple ts, hd, hf => comparables_of_data ts hd hf
  | .adt _ _ vs, hd, hf => comparabless_of_data vs hd hf
  | .fn .., _, hf => by simp [Ty.holdsFn] at hf
  | .dsl k _, hd, _ => by simpa [Ty.isData, Ty.comparable] using hd
theorem comparables_of_data : (ts : List Ty) → Ty.isDatas ts = true → Ty.holdsFns ts = false → Ty.comparables ts = true
  | [], _, _ => rfl
  | t :: ts, hd, hf => by
    simp only [Ty.isDatas, Ty.holdsFns, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparables, comparable_of_data t hd.1 hf.1, comparables_of_data ts hd.2 hf.2, Bool.and_self]
theorem comparabless_of_data : (vs : List (Alt Ty)) → Ty.isDatass vs = true → Ty.holdsFnss vs = false →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ⟨_, ts⟩ :: vs, hd, hf => by
    simp only [Ty.isDatass, Ty.holdsFnss, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparabless, comparableFields_of_data ts hd.1 hf.1, comparabless_of_data vs hd.2 hf.2, Bool.and_self]
theorem comparableFields_of_data : (ts : List (Field Ty)) → Ty.isDataFields ts = true → Ty.holdsFnFields ts = false → Ty.comparableFields ts = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, hd, hf => by
    simp only [Ty.isDataFields, Ty.holdsFnFields, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparableFields, comparable_of_data t hd.1 hf.1, comparableFields_of_data ts hd.2 hf.2, Bool.and_self]
end

end Tazuna.Ir
