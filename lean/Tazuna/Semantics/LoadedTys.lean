import Tazuna.Semantics.TyPredicates
import Tazuna.Ir.Table

/-! What a loaded type that check's rules accept holds without a check of its own: a ground structure-free type that holds no
function has an SMT sort, and a ground plain type has a wire form and the canonical order. -/

namespace Tazuna.Ir

variable {T : TypeTable}

theorem Ty.holdsFn_adt_false {n : TypeName} {args : List Ty} :
    Ty.holdsFn T (.adt n args) = false ↔ ∀ a ∈ TypeDecl.altsAt T n args, ∀ t ∈ a.tys, Ty.holdsFn T t = false := by
  simp

/-- In a checked table a field of a declared type applied at its arity to ground arguments is ground and names
declarations at their arity. -/
theorem TableOk.alts_ground (hT : TableOk T) {n : TypeName} {args : List Ty} (hd : Ty.declOk T.decl (.adt n args) = true)
    (hp : Ty.paramsBelow 0 (.adt n args) = true) :
    ∀ a ∈ TypeDecl.altsAt T n args, ∀ u ∈ a.tys, u.paramsBelow 0 = true ∧ u.declOk T.decl = true := by
  obtain ⟨⟨d, hdi, hl⟩, ha⟩ := Ty.declOk_adt.1 hd
  have hp' : ∀ a ∈ args, Ty.paramsBelow 0 a = true := Ty.paramsBelows_iff.1 (by simpa [Ty.paramsBelow] using hp)
  rw [TypeDecl.altsAt_of_decl hdi]
  intro a hm u hu
  obtain ⟨v, hv, f, hf, rfl⟩ := Ty.mem_instss_tys a hm u hu
  exact ⟨Ty.paramsBelow_inst hp' _ (hl ▸ TypeDecl.paramsBelow_iff.1 (TypeTable.decl_params hdi) v hv f hf),
    Ty.declOk_inst ha _ (hT.fields hdi v hv f hf).2.1⟩

section
variable (hT : TableOk T)
include hT

/-- A ground structure-free type that holds no function has an SMT sort. -/
theorem Ty.sorted_of_ground : (t : Ty) → t.isStructureFree T = true → t.holdsFn T = false → t.paramsBelow 0 = true →
    t.declOk T.decl = true → t.sorted T = true
  | .int, _, _, _, _ | .str, _, _, _, _ | .bool, _, _, _, _ | .point _, _, _, _, _ | .id, _, _, _, _
  | .span, _, _, _, _ => by simp
  | .param _, _, _, hp, _ => by simp [Ty.paramsBelow] at hp
  | .fn .., _, hf, _, _ => by simp at hf
  | .list t, hs, hf, hp, hd => by
    rw [Ty.sorted_list]
    exact Ty.sorted_of_ground t (by simpa using hs) (by simpa using hf) (by simpa [Ty.paramsBelow] using hp)
      (by simpa [Ty.declOk] using hd)
  | .bag t, hs, hf, hp, hd => by
    rw [Ty.sorted_bag]
    exact Ty.sorted_of_ground t (by simpa using hs) (by simpa using hf) (by simpa [Ty.paramsBelow] using hp)
      (by simpa [Ty.declOk] using hd)
  | .table k v, hs, hf, hp, hd => by
    simp only [Ty.isStructureFree_table, Ty.holdsFn_table, Ty.paramsBelow, Ty.declOk, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hs hf hp hd
    rw [Ty.sorted_table]
    simp [Ty.sorted_of_ground k hs.1 hf.1 hp.1 hd.1, Ty.sorted_of_ground v hs.2 hf.2 hp.2 hd.2]
  | .tuple ts, hs, hf, hp, hd => by
    have hs := Ty.isStructureFrees_iff.1 (by simpa using hs)
    have hf := Ty.holdsFns_eq_false.1 (by simpa using hf)
    simp only [Ty.paramsBelow, Ty.paramsBelows_iff, Ty.declOk, Ty.declOks_iff] at hp hd
    simp only [Ty.sorted_tuple, Ty.sorteds_iff]
    exact fun t ht => Ty.sorted_of_ground t (hs t ht) (hf t ht) (hp t ht) (hd t ht)
  | .adt i args, hs, hf, hp, hd => by
    have hs := Ty.isStructureFree_adt_iff.1 hs
    have hf := Ty.holdsFn_adt_false.1 hf
    have hg := hT.alts_ground hd hp
    simp only [Ty.sorted_adt, List.all_eq_true]
    exact fun a ha t ht => Ty.sorted_of_ground t (hs a ha t ht) (hf a ha t ht) (hg a ha t ht).1 (hg a ha t ht).2
  | .dsl k _, hs, _, _, _ => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at hs
    subst hs
    rfl
termination_by t => t.size T

theorem Ty.embeddable_of_ground {t : Ty} (hs : t.isStructureFree T = true) (hf : t.holdsFn T = false)
    (hp : t.paramsBelow 0 = true) (hd : t.declOk T.decl = true) : t.embeddable T = true :=
  embeddable_of_sorted t (Ty.sorted_of_ground hT t hs hf hp hd) hs

end

theorem Ty.isStructureFree_of_isPlain : (t : Ty) → t.isPlain T = true → t.isStructureFree T = true ∧ t.holdsFn T = false
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ | .param _, _ => ⟨rfl, rfl⟩
  | .fn .., h | .dsl .., h => by simp at h
  | .list t, h => by
    rw [Ty.isPlain_list] at h; simpa using Ty.isStructureFree_of_isPlain t h
  | .bag t, h => by
    rw [Ty.isPlain_bag] at h; simpa using Ty.isStructureFree_of_isPlain t h
  | .table k v, h => by
    rw [Ty.isPlain_table, Bool.and_eq_true] at h
    have hk := Ty.isStructureFree_of_isPlain k h.1
    have hv := Ty.isStructureFree_of_isPlain v h.2
    simp [hk.1, hk.2, hv.1, hv.2]
  | .tuple ts, h => by
    simp only [Ty.isPlain_tuple, Ty.isPlains_iff] at h
    exact ⟨Ty.isStructureFrees_iff.2 fun t ht => (Ty.isStructureFree_of_isPlain t (h t ht)).1,
      Ty.holdsFns_eq_false.2 fun t ht => (Ty.isStructureFree_of_isPlain t (h t ht)).2⟩
  | .adt i args, h => by
    simp only [Ty.isPlain_adt, List.all_eq_true] at h
    exact ⟨Ty.isStructureFree_adt_iff.2 fun a ha t ht => (Ty.isStructureFree_of_isPlain t (h a ha t ht)).1,
      Ty.holdsFn_adt_false.2 fun a ha t ht => (Ty.isStructureFree_of_isPlain t (h a ha t ht)).2⟩
termination_by t => t.size T

theorem Ty.embeddable_of_isPlain (hT : TableOk T) {t : Ty} (hw : t.isPlain T = true) (hp : t.paramsBelow 0 = true)
    (hd : t.declOk T.decl = true) : t.embeddable T = true :=
  Ty.embeddable_of_ground hT (Ty.isStructureFree_of_isPlain t hw).1 (Ty.isStructureFree_of_isPlain t hw).2 hp hd

/-- In a checked table a ground plain type that names declarations at their arity has a wire form. -/
theorem Ty.encodes_of_isPlain (hT : TableOk T) : (t : Ty) → t.isPlain T = true → t.paramsBelow 0 = true →
    t.declOk T.decl = true → t.encodes T = true
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ => by
    simp
  | .param _, _, hp, _ => by simp [Ty.paramsBelow] at hp
  | .fn .., h, _, _ | .dsl .., h, _, _ => by simp at h
  | .list t, h, hp, hd => by
    rw [Ty.isPlain_list] at h; rw [Ty.encodes_list]
    exact Ty.encodes_of_isPlain hT t h (by simpa [Ty.paramsBelow] using hp) (by simpa [Ty.declOk] using hd)
  | .bag t, h, hp, hd => by
    rw [Ty.isPlain_bag] at h; rw [Ty.encodes_bag]
    exact Ty.encodes_of_isPlain hT t h (by simpa [Ty.paramsBelow] using hp) (by simpa [Ty.declOk] using hd)
  | .table k v, h, hp, hd => by
    rw [Ty.isPlain_table, Bool.and_eq_true] at h
    simp only [Ty.paramsBelow, Ty.declOk, Bool.and_eq_true] at hp hd
    rw [Ty.encodes_table]
    simp [Ty.encodes_of_isPlain hT k h.1 hp.1 hd.1, Ty.encodes_of_isPlain hT v h.2 hp.2 hd.2]
  | .tuple ts, h, hp, hd => by
    simp only [Ty.isPlain_tuple, Ty.isPlains_iff] at h
    simp only [Ty.paramsBelow, Ty.paramsBelows_iff, Ty.declOk, Ty.declOks_iff] at hp hd
    simp only [Ty.encodes_tuple, List.all_eq_true]
    exact fun t ht => Ty.encodes_of_isPlain hT t (h t ht) (hp t ht) (hd t ht)
  | .adt i args, h, hp, hd => by
    simp only [Ty.isPlain_adt, List.all_eq_true] at h
    have hg := hT.alts_ground hd hp
    simp only [Ty.encodes_adt, List.all_eq_true]
    exact fun a ha t ht => Ty.encodes_of_isPlain hT t (h a ha t ht) (hg a ha t ht).1 (hg a ha t ht).2
termination_by t => t.size T

theorem Ty.isPlain_of_encodes : (t : Ty) → t.encodes T = true → t.isPlain T = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ => by simp
  | .param _, h | .fn .., h | .dsl .., h => by simp at h
  | .list t, h => by rw [Ty.encodes_list] at h; rw [Ty.isPlain_list]; exact Ty.isPlain_of_encodes t h
  | .bag t, h => by rw [Ty.encodes_bag] at h; rw [Ty.isPlain_bag]; exact Ty.isPlain_of_encodes t h
  | .table k v, h => by
    rw [Ty.encodes_table, Bool.and_eq_true] at h
    rw [Ty.isPlain_table]
    simp [Ty.isPlain_of_encodes k h.1, Ty.isPlain_of_encodes v h.2]
  | .tuple ts, h => by
    simp only [Ty.encodes_tuple, List.all_eq_true] at h
    simp only [Ty.isPlain_tuple, Ty.isPlains_iff]
    exact fun t ht => Ty.isPlain_of_encodes t (h t ht)
  | .adt i args, h => by
    simp only [Ty.isPlain_adt, List.all_eq_true]
    intro a ha t ht
    simp only [Ty.encodes_adt, List.all_eq_true] at h
    exact Ty.isPlain_of_encodes t (h a ha t ht)
termination_by t => t.size T

theorem Ty.sorted_of_encodes : (t : Ty) → t.encodes T = true → t.sorted T = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ => by simp
  | .param _, h | .fn .., h | .dsl .., h => by simp at h
  | .list t, h => by rw [Ty.encodes_list] at h; rw [Ty.sorted_list]; exact Ty.sorted_of_encodes t h
  | .bag t, h => by rw [Ty.encodes_bag] at h; rw [Ty.sorted_bag]; exact Ty.sorted_of_encodes t h
  | .table k v, h => by
    rw [Ty.encodes_table, Bool.and_eq_true] at h
    rw [Ty.sorted_table]
    simp [Ty.sorted_of_encodes k h.1, Ty.sorted_of_encodes v h.2]
  | .tuple ts, h => by
    simp only [Ty.encodes_tuple, List.all_eq_true] at h
    simp only [Ty.sorted_tuple, Ty.sorteds_iff]
    exact fun t ht => Ty.sorted_of_encodes t (h t ht)
  | .adt i args, h => by
    simp only [Ty.sorted_adt, List.all_eq_true]
    intro a ha t ht
    simp only [Ty.encodes_adt, List.all_eq_true] at h
    exact Ty.sorted_of_encodes t (h a ha t ht)
termination_by t => t.size T

theorem Ty.embeddable_of_encodes {t : Ty} (h : t.encodes T = true) : t.embeddable T = true :=
  embeddable_of_sorted t (Ty.sorted_of_encodes t h) (Ty.isStructureFree_of_isPlain t (Ty.isPlain_of_encodes t h)).1

end Tazuna.Ir
