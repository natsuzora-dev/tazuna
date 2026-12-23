import Tazuna.Semantics.TyPredicates

namespace Tazuna.Ir

variable {T : TypeTable}

mutual
def Ty.sortable (T : TypeTable) : Ty → Bool
  | .fn ps r => Ty.sortables T ps && Ty.sortable T r
  | t => t.sorted T
def Ty.sortables (T : TypeTable) : List Ty → Bool
  | [] => true
  | t :: ts => Ty.sortable T t && Ty.sortables T ts
end

/-- Whether SMT-LIB's `=` on codes is Gleam's `==` (`Ty.eqableAlg`). -/
def Ty.eqable (T : TypeTable) (t : Ty) : Bool := Ty.eqableAlg.foldBy T.eqable t

def Ty.eqables (T : TypeTable) (ts : List Ty) : Bool := Ty.eqable T (.tuple ts)

section
variable {t k v r : Ty} {ts ps : List Ty} {n : Nat} {u : TimeUnit} {d : Dsl}
@[simp] theorem Ty.eqable_int : Ty.eqable T .int = true := rfl
@[simp] theorem Ty.eqable_str : Ty.eqable T .str = true := rfl
@[simp] theorem Ty.eqable_bool : Ty.eqable T .bool = true := rfl
@[simp] theorem Ty.eqable_point : Ty.eqable T (.point u) = true := rfl
@[simp] theorem Ty.eqable_span : Ty.eqable T .span = true := rfl
@[simp] theorem Ty.eqable_id : Ty.eqable T .id = true := rfl
@[simp] theorem Ty.eqable_list : Ty.eqable T (.list t) = false := rfl
@[simp] theorem Ty.eqable_bag : Ty.eqable T (.bag t) = false := rfl
@[simp] theorem Ty.eqable_table : Ty.eqable T (.table k v) = false := rfl
@[simp] theorem Ty.eqable_fn : Ty.eqable T (.fn ps r) = false := rfl
@[simp] theorem Ty.eqable_param : Ty.eqable T (.param n) = false := rfl
@[simp] theorem Ty.eqable_dsl : Ty.eqable T (.dsl d ts) = (d == .fresh) := rfl
@[simp] theorem Ty.eqable_tuple : Ty.eqable T (.tuple ts) = Ty.eqables T ts := rfl
@[simp] theorem Ty.eqables_nil : Ty.eqables T [] = true := rfl
@[simp] theorem Ty.eqables_cons : Ty.eqables T (t :: ts) = (Ty.eqable T t && Ty.eqables T ts) := rfl
theorem Ty.eqables_iff : Ty.eqables T ts = true ↔ ∀ t ∈ ts, Ty.eqable T t = true := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]
@[simp] theorem Ty.eqable_adt {m : TypeName} {args : List Ty} :
    Ty.eqable T (.adt m args) = (TypeDecl.altsAt T m args).all fun a => a.tys.all (Ty.eqable T) := by
  simp only [Ty.eqable]; rw [TyAlg.foldBy_adt T.eqable m args]; simp [Ty.eqableAlg, Function.comp_def, Ty.eqable]
end

theorem sortable_of_sorted : (t : Ty) → t.sorted T = true → t.sortable T = true
  | .fn .., h | .param _, h => by simp at h
  | .int, h | .str, h | .point _, h | .id, h | .list _, h | .bag _, h | .tuple _, h | .adt .., h
  | .table .., h | .dsl .., h | .span, h | .bool, h => by unfold Ty.sortable; exact h

theorem eqable_of_isKeyable : (t : Ty) → t.embeddable T = true → t.isKeyable T = true → t.eqable T = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .tuple ts, he, hp => by
    simp only [Ty.embeddable, Ty.sorted_tuple, Ty.sorteds_iff, Ty.isStructureFree_tuple, Ty.isStructureFrees_iff,
      Bool.and_eq_true, List.all_eq_true, Ty.isKeyable_tuple, Ty.eqable_tuple, Ty.eqables_iff] at he hp ⊢
    exact fun t ht => eqable_of_isKeyable t (embeddable_of_sorted t (he.1 t ht) (he.2 t ht)) (hp t ht)
  | .adt i args, he, hp => by
    have he := Ty.embeddable_adt.1 he
    simp only [Ty.isKeyable_adt, Ty.eqable_adt, List.all_eq_true] at hp ⊢
    exact fun a ha t ht => eqable_of_isKeyable t (he a ha t ht) (hp a ha t ht)
  | .list _, _, hp | .bag _, _, hp | .table .., _, hp | .fn .., _, hp | .param _, _, hp | .dsl .., _, hp => by
    simp at hp
termination_by t => t.size T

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
theorem siteAndHandleFree_of_isStructureFree : (t : Ty) → t.isStructureFree T = true → t.siteAndHandleFree = true
  | .fn ps r, h => by
    simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at h
    simp [Ty.siteAndHandleFree, siteAndHandleFrees_of_isStructureFree ps h.1, siteAndHandleFree_of_isStructureFree r h.2]
  | .dsl k _, h => by
    obtain rfl : k = .fresh := by simpa using h
    rfl
  | .int, _ | .str, _ | .point _, _ | .id, _ | .param _, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .span, _ | .bool, _ => rfl
theorem siteAndHandleFrees_of_isStructureFree : (ts : List Ty) → Ty.isStructureFrees T ts = true → Ty.siteAndHandleFrees ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.isStructureFrees_cons, Bool.and_eq_true] at h
    simp [Ty.siteAndHandleFrees, siteAndHandleFree_of_isStructureFree t h.1, siteAndHandleFrees_of_isStructureFree ts h.2]
end

end Tazuna.Ir
