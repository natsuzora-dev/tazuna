import Tazuna.Semantics.TyPredicates

namespace Tazuna.Ir

mutual
def Ty.sorted : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .param _ | .fn .. => false
  | .list t | .bag t => Ty.sorted t
  | .tuple ts => Ty.sorteds ts
  | .adt _ _ vs => Ty.sortedss vs
  | .table k v => Ty.sorted k && Ty.sorted v
  | .dsl .effect [e] => Ty.sorted e
  | .dsl k _ => k == .fresh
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
def Ty.sortable : Ty → Bool
  | .fn ps r => Ty.sortables ps && Ty.sortable r
  | t => t.sorted
def Ty.sortables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.sortable t && Ty.sortables ts
end


mutual
/-- Whether SMT-LIB's `=` on codes is Gleam's `==`: the code of a value is unique, so no bag or table (whose slots
can hold the same items in another order), no list (whose free slots can sit anywhere and hold anything) and nothing
without a term. -/
def Ty.eqable : Ty → Bool
  | .int | .str | .point _ | .id | .dsl .fresh _ | .span | .bool => true
  | .tuple ts => Ty.eqables ts
  | .adt _ _ vs => Ty.eqabless vs
  | .list _ | .fn .. | .param _ | .bag _ | .table .. | .dsl _ _ => false
def Ty.eqables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.eqable t && Ty.eqables ts
def Ty.eqabless : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => Ty.eqableFields ts && Ty.eqabless vs
def Ty.eqableFields : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => Ty.eqable t && Ty.eqableFields ts
end

theorem Ty.eqableFields_iff : (fs : List (Field Ty)) → Ty.eqableFields fs = Ty.eqables (fs.map Field.ty)
  | [] => rfl
  | ⟨_, _⟩ :: fs => by simp [Ty.eqableFields, Ty.eqables, Ty.eqableFields_iff fs]

mutual
theorem Ty.comparable_of_sorted : (t : Ty) → t.sorted = true → t.isData = true → t.comparable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .param _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .fn .., h, _ => by simp [Ty.sorted] at h
  | .list t, h, hd | .bag t, h, hd =>
    Ty.comparable_of_sorted t (by simpa [Ty.sorted] using h) (by simpa [Ty.isData] using hd)
  | .table k v, h, hd => by
    simp only [Ty.sorted, Ty.isData, Bool.and_eq_true] at h hd
    simp [Ty.comparable, Ty.comparable_of_sorted k h.1 hd.1, Ty.comparable_of_sorted v h.2 hd.2]
  | .tuple ts, h, hd => Ty.comparables_of_sorteds ts h hd
  | .adt _ _ vs, h, hd => Ty.comparabless_of_sortedss vs h hd
  | .dsl k _, _, hd => by simpa [Ty.comparable, Ty.isData] using hd
theorem Ty.comparables_of_sorteds : (ts : List Ty) → Ty.sorteds ts = true → Ty.isDatas ts = true →
    Ty.comparables ts = true
  | [], _, _ => rfl
  | t :: ts, h, hd => by
    simp only [Ty.sorteds, Ty.isDatas, Bool.and_eq_true] at h hd
    simp [Ty.comparables, Ty.comparable_of_sorted t h.1 hd.1, Ty.comparables_of_sorteds ts h.2 hd.2]
theorem Ty.comparabless_of_sortedss : (vs : List (Alt Ty)) → Ty.sortedss vs = true → Ty.isDatass vs = true →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ⟨_, ts⟩ :: vs, h, hd => by
    simp only [Ty.sortedss, Ty.isDatass, Bool.and_eq_true] at h hd
    simp [Ty.comparabless, Ty.comparableFields_of_sortedFields ts h.1 hd.1, Ty.comparabless_of_sortedss vs h.2 hd.2]
theorem Ty.comparableFields_of_sortedFields : (ts : List (Field Ty)) → Ty.sortedFields ts = true → Ty.isDataFields ts = true →
    Ty.comparableFields ts = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, h, hd => by
    simp only [Ty.sortedFields, Ty.isDataFields, Bool.and_eq_true] at h hd
    simp [Ty.comparableFields, Ty.comparable_of_sorted t h.1 hd.1, Ty.comparableFields_of_sortedFields ts h.2 hd.2]
end

mutual
theorem sorted_of_embeddable : (t : Ty) → t.embeddable = true → t.sorted = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => by simp only [Ty.embeddable, beq_iff_eq] at h; subst h; rfl
  | .adt _ _ vs, h => sortedss_of_embeddabless vs h
  | .tuple ts, h => sorteds_of_embeddables ts h
  | .list t, h | .bag t, h => sorted_of_embeddable t h
  | .table k w, h => by
    simp only [Ty.embeddable, Bool.and_eq_true] at h
    simp [Ty.sorted, sorted_of_embeddable k h.1, sorted_of_embeddable w h.2]
  | .fn .., h | .param _, h => by simp [Ty.embeddable] at h
theorem sorteds_of_embeddables : (ts : List Ty) → Ty.embeddables ts = true → Ty.sorteds ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.embeddables, Bool.and_eq_true] at h
    simp [Ty.sorteds, sorted_of_embeddable t h.1, sorteds_of_embeddables ts h.2]
theorem sortedss_of_embeddabless : (vs : List (Alt Ty)) → Ty.embeddabless vs = true → Ty.sortedss vs = true
  | [], _ => rfl
  | ⟨_, ts⟩ :: vs, h => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at h
    simp [Ty.sortedss, sortedFields_of_embeddableFields ts h.1, sortedss_of_embeddabless vs h.2]
theorem sortedFields_of_embeddableFields : (ts : List (Field Ty)) → Ty.embeddableFields ts = true → Ty.sortedFields ts = true
  | [], _ => rfl
  | ⟨_, t⟩ :: ts, h => by
    simp only [Ty.embeddableFields, Bool.and_eq_true] at h
    simp [Ty.sortedFields, sorted_of_embeddable t h.1, sortedFields_of_embeddableFields ts h.2]
end

mutual
theorem embeddable_of_sorted : (t : Ty) → t.sorted = true → t.isData = true → t.embeddable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .dsl k _, _, h => by simpa [Ty.isData, Ty.embeddable] using h
  | .adt _ _ vs, hs, h => embeddabless_of_sorted vs hs h
  | .tuple ts, hs, h => embeddables_of_sorted ts hs h
  | .list t, hs, h | .bag t, hs, h => embeddable_of_sorted t hs h
  | .table k w, hs, h => by
    simp only [Ty.sorted, Ty.isData, Bool.and_eq_true] at hs h
    simp [Ty.embeddable, embeddable_of_sorted k hs.1 h.1, embeddable_of_sorted w hs.2 h.2]
  | .fn .., hs, _ | .param _, hs, _ => by simp [Ty.sorted] at hs
theorem embeddables_of_sorted : (ts : List Ty) → Ty.sorteds ts = true → Ty.isDatas ts = true → Ty.embeddables ts = true
  | [], _, _ => rfl
  | t :: ts, hs, h => by
    simp only [Ty.sorteds, Ty.isDatas, Bool.and_eq_true] at hs h
    simp [Ty.embeddables, embeddable_of_sorted t hs.1 h.1, embeddables_of_sorted ts hs.2 h.2]
theorem embeddabless_of_sorted : (vs : List (Alt Ty)) → Ty.sortedss vs = true → Ty.isDatass vs = true →
    Ty.embeddabless vs = true
  | [], _, _ => rfl
  | ⟨_, ts⟩ :: vs, hs, h => by
    simp only [Ty.sortedss, Ty.isDatass, Bool.and_eq_true] at hs h
    simp [Ty.embeddabless, embeddableFields_of_sorted ts hs.1 h.1, embeddabless_of_sorted vs hs.2 h.2]
theorem embeddableFields_of_sorted : (ts : List (Field Ty)) → Ty.sortedFields ts = true → Ty.isDataFields ts = true → Ty.embeddableFields ts = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, hs, h => by
    simp only [Ty.sortedFields, Ty.isDataFields, Bool.and_eq_true] at hs h
    simp [Ty.embeddableFields, embeddable_of_sorted t hs.1 h.1, embeddableFields_of_sorted ts hs.2 h.2]
end

theorem sortable_of_sorted : (t : Ty) → t.sorted = true → t.sortable = true
  | .fn .., h => by simp [Ty.sorted] at h
  | .int, h | .str, h | .point _, h | .id, h | .param _, h | .list _, h | .bag _, h | .tuple _, h | .adt .., h
  | .table .., h | .dsl .., h | .span, h | .bool, h => by simpa [Ty.sortable] using h

theorem sortable_of_embeddable (t : Ty) (h : t.embeddable = true) : t.sortable = true :=
  sortable_of_sorted t (sorted_of_embeddable t h)

mutual
theorem eqable_of_plain : (t : Ty) → t.embeddable = true → t.plain = true → t.eqable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .tuple ts, he, hp => by
    simp only [Ty.embeddable, Ty.plain, Ty.eqable] at he hp ⊢; exact eqables_of_plains ts he hp
  | .adt _ _ vs, he, hp => by
    simp only [Ty.embeddable, Ty.plain, Ty.eqable] at he hp ⊢; exact eqabless_of_plainss vs he hp
  | .list _, _, hp | .bag _, _, hp | .table .., _, hp | .fn .., _, hp | .param _, _, hp | .dsl .., _, hp => by
    simp [Ty.plain] at hp
theorem eqables_of_plains : (ts : List Ty) → Ty.embeddables ts = true → Ty.plains ts = true → Ty.eqables ts = true
  | [], _, _ => rfl
  | t :: ts, he, hp => by
    simp only [Ty.embeddables, Ty.plains, Ty.eqables, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqable_of_plain t he.1 hp.1, eqables_of_plains ts he.2 hp.2⟩
theorem eqabless_of_plainss : (vs : List (Alt Ty)) → Ty.embeddabless vs = true → Ty.plainss vs = true →
    Ty.eqabless vs = true
  | [], _, _ => rfl
  | ⟨_, ts⟩ :: vs, he, hp => by
    simp only [Ty.embeddabless, Ty.plainss, Ty.eqabless, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqableFields_of_plainFields ts he.1 hp.1, eqabless_of_plainss vs he.2 hp.2⟩
theorem eqableFields_of_plainFields : (ts : List (Field Ty)) → Ty.embeddableFields ts = true → Ty.plainFields ts = true → Ty.eqableFields ts = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, he, hp => by
    simp only [Ty.embeddableFields, Ty.plainFields, Ty.eqableFields, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqable_of_plain t he.1 hp.1, eqableFields_of_plainFields ts he.2 hp.2⟩
end

mutual
def Ty.siteAndHandleFree : Ty → Bool
  | .fn ps r => Ty.siteAndHandleFrees ps && Ty.siteAndHandleFree r
  | .dsl .closure _ | .dsl .externalQuery _ | .dsl .command _ | .dsl .query _ => false
  | _ => true
def Ty.siteAndHandleFrees : List Ty → Bool
  | [] => true
  | t :: ts => Ty.siteAndHandleFree t && Ty.siteAndHandleFrees ts
end

mutual
theorem siteAndHandleFree_of_data : (t : Ty) → t.isData = true → t.siteAndHandleFree = true
  | .fn ps r, h => by
    simp only [Ty.isData, Bool.and_eq_true] at h
    simp [Ty.siteAndHandleFree, siteAndHandleFrees_of_data ps h.1, siteAndHandleFree_of_data r h.2]
  | .dsl k _, h => by
    obtain rfl : k = .fresh := by simpa [Ty.isData] using h
    rfl
  | .int, _ | .str, _ | .point _, _ | .id, _ | .param _, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .span, _ | .bool, _ => rfl
theorem siteAndHandleFrees_of_data : (ts : List Ty) → Ty.isDatas ts = true → Ty.siteAndHandleFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isDatas, Bool.and_eq_true] at h
    simp [Ty.siteAndHandleFrees, siteAndHandleFree_of_data t h.1, siteAndHandleFrees_of_data ts h.2]
end

end Tazuna.Ir
