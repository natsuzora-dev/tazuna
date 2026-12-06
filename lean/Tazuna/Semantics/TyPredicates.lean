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
  | ⟨_, ts, _⟩ :: vs => Ty.wires ts && Ty.wiress vs
end

-- A field without a label is keyed by its position, as Gleam writes it.
set_option linter.tazuna.silentDefault false in
def fieldKeys (fs : List Field) : List String :=
  fs.zipIdx.map fun (f, k) => f.label.getD (toString k)

def writable (decl : List Variant) (k : Nat) (var : Variant) : Bool :=
  decl.findIdx? (·.name == var.name) == some k && (fieldKeys var.fields).Nodup && !(fieldKeys var.fields).contains "tag"

def variantKeys? (decl : List Variant) (k : Nat) : Option (String × List String) :=
  decl[k]?.bind fun var => if writable decl k var then some (var.name, fieldKeys var.fields) else none

theorem variantKeys?_eq {decl : List Variant} {k : Nat} {tag : String} {keys : List String} :
    variantKeys? decl k = some (tag, keys) ↔
      ∃ var, decl[k]? = some var ∧ writable decl k var = true ∧ tag = var.name ∧ keys = fieldKeys var.fields := by
  simp only [variantKeys?, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨var, hv, h⟩
    split at h
    · cases h; exact ⟨var, hv, ‹_›, rfl, rfl⟩
    · cases h
  · rintro ⟨var, hv, hw, rfl, rfl⟩; exact ⟨var, hv, by simp [hw]⟩

theorem variantKeys?_idx {decl : List Variant} {k : Nat} {tag : String} {keys : List String}
    (h : variantKeys? decl k = some (tag, keys)) : decl.findIdx? (·.name == tag) = some k := by
  obtain ⟨var, -, hw, rfl, -⟩ := variantKeys?_eq.1 h
  simp only [writable, Bool.and_eq_true, beq_iff_eq] at hw; exact hw.1.1

section
variable (T : List TypeDecl)

-- A type index past the table has no variants, so no variant passes.
set_option linter.tazuna.silentDefault false in
mutual
def Ty.encodes : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .list t | .bag t => Ty.encodes t
  | .tuple ts => Ty.encodess ts
  | .adt 0 _ _ => false
  | .adt 1 _ vs => match vs with
    | [⟨_, [], _⟩] => true
    | _ => false
  | .adt (i + 2) _ vs => Ty.encodesAlts (variantsAt T (i + 2)) 0 vs
  | .table k v => Ty.encodes k && Ty.encodes v
  | .fn .. | .param _ | .dsl .. => false
def Ty.encodess : List Ty → Bool
  | [] => true
  | t :: ts => Ty.encodes t && Ty.encodess ts
def Ty.encodesAlts (decl : List Variant) (k : Nat) : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, fs, _⟩ :: vs => (match variantKeys? decl k with
      | .some (_, keys) => keys.length == fs.length
      | .none => false) && Ty.encodess fs && Ty.encodesAlts decl (k + 1) vs
end

end

mutual
def Ty.orderable : Ty → Bool
  | .int | .point _ | .str | .id | .span | .bool => true
  | .tuple ts => Ty.orderables ts
  | .adt _ _ [⟨_, fs, _⟩] => Ty.orderables fs
  | .adt _ _ vs => vs.all (·.fields.isEmpty)
  | _ => false
def Ty.orderables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.orderable t && Ty.orderables ts
end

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
  | ⟨_, ts, _⟩ :: vs => Ty.plains ts && Ty.plainss vs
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
  | ⟨_, ts, _⟩ :: vs => Ty.plainKeyss ts && Ty.plainKeysss vs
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
  | ⟨_, ts, _⟩ :: vs => Ty.embeddables ts && Ty.embeddabless vs
end

mutual
theorem Ty.plain_of_orderable : (t : Ty) → t.orderable = true → t.plain = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => Ty.plains_of_orderables ts h
  | .adt _ _ vs, h => by
    rcases vs with _ | ⟨⟨_, fs, _⟩, _ | ⟨⟨_, gs, _⟩, ws⟩⟩
    · rfl
    · simp only [Ty.orderable] at h
      simp [Ty.plain, Ty.plainss, Ty.plains_of_orderables fs h]
    · simp only [Ty.orderable, List.all_cons, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
      obtain ⟨rfl, rfl, hw⟩ := h
      simp only [Ty.plain, Ty.plainss, Ty.plains, Bool.true_and]
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        obtain ⟨_, wf, _⟩ := w
        obtain rfl : wf = [] := hw _ List.mem_cons_self
        exact ih fun x hx => hw x (by simp [hx])
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem Ty.plains_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.plains ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.plains, Ty.plain_of_orderable t h.1, Ty.plains_of_orderables ts h.2]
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
  | ⟨_, ts, _⟩ :: vs, h => by
    simp only [Ty.plainss, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparables_of_plains ts h.1, comparabless_of_plainss vs h.2]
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
  | ⟨_, ts, _⟩ :: vs, h => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparables_of_embeddables ts h.1, comparabless_of_embeddabless vs h.2]
end

theorem isFn_of_wire : (t : Ty) → t.wire = true → t.isFn = false
  | .fn .., h => by simp [Ty.wire] at h
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .dsl .., _ | .span, _ | .bool, _ => rfl

theorem wiress_of_empty : (vs : List (Alt Ty)) → vs.all (·.fields.isEmpty) = true → Ty.wiress vs = true
  | [], _ => rfl
  | ⟨_, [], _⟩ :: vs, h => by simp only [List.all_cons, List.isEmpty_nil, Bool.true_and] at h; simp [Ty.wiress, Ty.wires, wiress_of_empty vs h]
  | ⟨_, _ :: _, _⟩ :: _, h => by simp at h

mutual
theorem wire_of_orderable : (t : Ty) → t.orderable = true → t.wire = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ => rfl
  | .tuple ts, h => wires_of_orderables ts h
  | .bool, _ => rfl
  | .adt _ _ [⟨_, fs, _⟩], h => by
    simp only [Ty.wire, Ty.wiress, wires_of_orderables fs h, Bool.and_true]
  | .adt _ _ [], _ => rfl
  | .adt _ _ (f :: g :: vs), h => wiress_of_empty _ h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem wires_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.wires ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.wires, wire_of_orderable t h.1, wires_of_orderables ts h.2]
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
    | ⟨_, ts, _⟩ :: vs, h => by
      simp only [Ty.embeddabless, Bool.and_eq_true] at h
      simp [Ty.isDatass, isDatas_of ts h.1, isDatass_of vs h.2]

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
  | ⟨_, ts, _⟩ :: vs, hp => by
    simp only [Ty.plainss, Ty.plainKeysss, Bool.and_eq_true] at hp ⊢
    exact ⟨plainKeyss_of_plains ts hp.1, plainKeysss_of_plainss vs hp.2⟩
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
  | ⟨_, ts, _⟩ :: vs, h => by
    simp only [Ty.comparabless, Bool.and_eq_true] at h
    simp only [Ty.isDatass, Bool.and_eq_true]
    exact ⟨Ty.isDatas_of_comparables ts h.1, Ty.isDatass_of_comparabless vs h.2⟩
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
  | ⟨_, ts, _⟩ :: vs, hd, hf => by
    simp only [Ty.isDatass, Ty.holdsFnss, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf
    simp only [Ty.comparabless, comparables_of_data ts hd.1 hf.1, comparabless_of_data vs hd.2 hf.2, Bool.and_self]
end

end Tazuna.Ir
