import Tazuna.Semantics.TyPredicates

/-! The predicates on types the encoder reads, and how they follow from check's (`Semantics/TyPredicates.lean`):
`embeddable` gives `sorted`, `sorted` gives `sortable` and, for data, `comparable` and `embeddable`; `embeddable` and
`plain` give `eqable`; data is `phFree`. -/

namespace Tazuna.Ir

mutual
/-- Whether the type has an SMT sort: data with no function or type variable inside, an effect
of such an event type, or a fresh-id source. The program's types include those of the spec's structure (lists of declarations, services);
those values are never coded, so they get no datatype. -/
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
def Ty.sortedss : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.sorteds ts && Ty.sortedss vs
end

mutual
/-- Whether every datatype of the type has an SMT sort: a function's parameters and result have theirs, any other
type has a sort. A function is coded by a Lean function, so it needs no sort of its own. -/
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
def Ty.eqabless : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.eqables ts && Ty.eqabless vs
end

mutual
/-- Data with a sort is comparable: a sort rules out functions and type variables, data rules out structure values. -/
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
theorem Ty.comparabless_of_sortedss : (vs : List (List Ty)) → Ty.sortedss vs = true → Ty.isDatass vs = true →
    Ty.comparabless vs = true
  | [], _, _ => rfl
  | ts :: vs, h, hd => by
    simp only [Ty.sortedss, Ty.isDatass, Bool.and_eq_true] at h hd
    simp [Ty.comparabless, Ty.comparables_of_sorteds ts h.1 hd.1, Ty.comparabless_of_sortedss vs h.2 hd.2]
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
theorem sortedss_of_embeddabless : (vs : List (List Ty)) → Ty.embeddabless vs = true → Ty.sortedss vs = true
  | [], _ => rfl
  | ts :: vs, h => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at h
    simp [Ty.sortedss, sorteds_of_embeddables ts h.1, sortedss_of_embeddabless vs h.2]
end

mutual
/-- Data with a sort holds no function, type variable or effect, so it embeds. -/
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
theorem embeddabless_of_sorted : (vs : List (List Ty)) → Ty.sortedss vs = true → Ty.isDatass vs = true →
    Ty.embeddabless vs = true
  | [], _, _ => rfl
  | ts :: vs, hs, h => by
    simp only [Ty.sortedss, Ty.isDatass, Bool.and_eq_true] at hs h
    simp [Ty.embeddabless, embeddables_of_sorted ts hs.1 h.1, embeddabless_of_sorted vs hs.2 h.2]
end

theorem sortable_of_sorted : (t : Ty) → t.sorted = true → t.sortable = true
  | .fn .., h => by simp [Ty.sorted] at h
  | .int, h | .str, h | .point _, h | .id, h | .param _, h | .list _, h | .bag _, h | .tuple _, h | .adt .., h
  | .table .., h | .dsl .., h | .span, h | .bool, h => by simpa [Ty.sortable] using h

theorem sortable_of_embeddable (t : Ty) (h : t.embeddable = true) : t.sortable = true :=
  sortable_of_sorted t (sorted_of_embeddable t h)

mutual
/-- A plain type with an SMT value compares by SMT-LIB's `=`. -/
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
theorem eqabless_of_plainss : (vs : List (List Ty)) → Ty.embeddabless vs = true → Ty.plainss vs = true →
    Ty.eqabless vs = true
  | [], _, _ => rfl
  | ts :: vs, he, hp => by
    simp only [Ty.embeddabless, Ty.plainss, Ty.eqabless, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqables_of_plains ts he.1 hp.1, eqabless_of_plainss vs he.2 hp.2⟩
end

mutual
/-- Whether a code's no-gap fact at the type reads no sites or handles: no kept function, handle of the program's or
function over those inside. -/
def Ty.phFree : Ty → Bool
  | .fn ps r => Ty.phFrees ps && Ty.phFree r
  | .dsl .closure _ | .dsl .externalQuery _ | .dsl .command _ | .dsl .query _ => false
  | _ => true
def Ty.phFrees : List Ty → Bool
  | [] => true
  | t :: ts => Ty.phFree t && Ty.phFrees ts
end

mutual
theorem phFree_of_data : (t : Ty) → t.isData = true → t.phFree = true
  | .fn ps r, h => by
    simp only [Ty.isData, Bool.and_eq_true] at h
    simp [Ty.phFree, phFrees_of_data ps h.1, phFree_of_data r h.2]
  | .dsl k _, h => by
    obtain rfl : k = .fresh := by simpa [Ty.isData] using h
    rfl
  | .int, _ | .str, _ | .point _, _ | .id, _ | .param _, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .span, _ | .bool, _ => rfl
theorem phFrees_of_data : (ts : List Ty) → Ty.isDatas ts = true → Ty.phFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isDatas, Bool.and_eq_true] at h
    simp [Ty.phFrees, phFree_of_data t h.1, phFrees_of_data ts h.2]
end

end Tazuna.Ir
