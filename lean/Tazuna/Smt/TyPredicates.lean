import Tazuna.Semantics.TyPredicates

namespace Tazuna.Ir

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

theorem sortable_of_sorted : (t : Ty) → t.sorted = true → t.sortable = true
  | .fn .., h => by simp [Ty.sorted] at h
  | .int, h | .str, h | .point _, h | .id, h | .param _, h | .list _, h | .bag _, h | .tuple _, h | .adt .., h
  | .table .., h | .dsl .., h | .span, h | .bool, h => by simpa [Ty.sortable] using h

theorem sortable_of_embeddable (t : Ty) (h : t.embeddable = true) : t.sortable = true :=
  sortable_of_sorted t (sorted_of_embeddable t h)

mutual
theorem eqable_of_isKeyable : (t : Ty) → t.embeddable = true → t.isKeyable = true → t.eqable = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .tuple ts, he, hp => by
    simp only [Ty.embeddable, Ty.isKeyable, Ty.eqable] at he hp ⊢; exact eqables_of_isKeyables ts he hp
  | .adt _ _ vs, he, hp => by
    simp only [Ty.embeddable, Ty.isKeyable, Ty.eqable] at he hp ⊢; exact eqabless_of_isKeyabless vs he hp
  | .list _, _, hp | .bag _, _, hp | .table .., _, hp | .fn .., _, hp | .param _, _, hp | .dsl .., _, hp => by
    simp [Ty.isKeyable] at hp
theorem eqables_of_isKeyables : (ts : List Ty) → Ty.embeddables ts = true → Ty.isKeyables ts = true → Ty.eqables ts = true
  | [], _, _ => rfl
  | t :: ts, he, hp => by
    simp only [Ty.embeddables_cons, Ty.isKeyables, Ty.eqables, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqable_of_isKeyable t he.1 hp.1, eqables_of_isKeyables ts he.2 hp.2⟩
theorem eqabless_of_isKeyabless : (vs : List (Alt Ty)) → Ty.embeddabless vs = true → Ty.isKeyabless vs = true →
    Ty.eqabless vs = true
  | [], _, _ => rfl
  | ⟨_, ts⟩ :: vs, he, hp => by
    simp only [Ty.embeddabless_cons, Ty.isKeyabless, Ty.eqabless, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqableFields_of_isKeyableFields ts he.1 hp.1, eqabless_of_isKeyabless vs he.2 hp.2⟩
theorem eqableFields_of_isKeyableFields : (ts : List (Field Ty)) → Ty.embeddableFields ts = true → Ty.isKeyableFields ts = true → Ty.eqableFields ts = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: ts, he, hp => by
    simp only [Ty.embeddableFields_cons, Ty.isKeyableFields, Ty.eqableFields, Bool.and_eq_true] at he hp ⊢
    exact ⟨eqable_of_isKeyable t he.1 hp.1, eqableFields_of_isKeyableFields ts he.2 hp.2⟩
end

mutual
def Ty.siteAndHandleFree : Ty → Bool
  | .fn ps r => Ty.siteAndHandleFrees ps && Ty.siteAndHandleFree r
  | .dsl .closure _ | .dsl .externalQuery _ | .dsl .command _ | .dsl .query _ | .dsl .ownCommand _ | .dsl .ownQuery _ => false
  | .dsl _ _ | .int | .str | .bool | .list _ | .tuple _ | .adt .. | .param _ | .bag _ | .table .. | .point _ | .span
  | .id => true
def Ty.siteAndHandleFrees : List Ty → Bool
  | [] => true
  | t :: ts => Ty.siteAndHandleFree t && Ty.siteAndHandleFrees ts
end

mutual
theorem siteAndHandleFree_of_isStructureFree : (t : Ty) → t.isStructureFree = true → t.siteAndHandleFree = true
  | .fn ps r, h => by
    simp only [Ty.isStructureFree, Bool.and_eq_true] at h
    simp [Ty.siteAndHandleFree, siteAndHandleFrees_of_isStructureFree ps h.1, siteAndHandleFree_of_isStructureFree r h.2]
  | .dsl k _, h => by
    obtain rfl : k = .fresh := by simpa [Ty.isStructureFree] using h
    rfl
  | .int, _ | .str, _ | .point _, _ | .id, _ | .param _, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .span, _ | .bool, _ => rfl
theorem siteAndHandleFrees_of_isStructureFree : (ts : List Ty) → Ty.isStructureFrees ts = true → Ty.siteAndHandleFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isStructureFrees, Bool.and_eq_true] at h
    simp [Ty.siteAndHandleFrees, siteAndHandleFree_of_isStructureFree t h.1, siteAndHandleFrees_of_isStructureFree ts h.2]
end

end Tazuna.Ir
