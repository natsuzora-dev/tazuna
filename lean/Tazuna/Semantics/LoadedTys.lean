import Tazuna.Semantics.TyPredicates
import Tazuna.Ir.Table

/-! What a loaded type that check's rules accept holds without a check of its own: a ground structure-free type that holds no
function has an SMT sort, and a ground wire type whose variants are told apart (`Ty.adtsOk`) has a wire form and the
canonical order. -/

namespace Tazuna.Ir

variable {T : TypeTable}

theorem Ty.holdsFns_false {ts : List Ty} : Ty.holdsFns T ts = false ↔ ∀ t ∈ ts, Ty.holdsFn T t = false := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- A Bool fold whose declared types hold when some variant's field does. -/
theorem TyAlg.foldAlts_any {A : TyAlg Bool} (hA : ∀ vs, A.alts vs = vs.any (·.any _root_.id)) (vs : List (Alt Ty)) :
    A.foldAlts T vs = false ↔ ∀ a ∈ vs, ∀ t ∈ a.tys, A.fold T t = false := by
  simp only [TyAlg.foldAlts, TyAlg.interpAlts, hA]
  induction vs with
  | nil => simp [TyAlg.interpVariants]
  | cons v vs ih => simp [TyAlg.interpVariants, ih, TyAlg.interps_eq_map]

theorem Ty.holdsFn_adt_false {i : Nat} {args : List Ty} :
    Ty.holdsFn T (.adt i args) = false ↔ ∀ a ∈ TypeDecl.altsAt T i args, ∀ t ∈ a.tys, Ty.holdsFn T t = false := by
  rw [Ty.holdsFn_adt]; exact TyAlg.foldAlts_any (fun _ => rfl) _

/-- In a checked table every declared type's variants are told apart, whatever its index and arguments. -/
theorem TableOk.altsOk_at (hT : TableOk T.toList) (i : Nat) (args : List Ty) :
    Ty.altsOk (labelIn T.toList) i (TypeDecl.altsAt T i args) = true := by
  cases hd : T.toList[i]? with
  | some d => rw [hT.altsAt (by rw [← Array.getElem?_toList]; exact hd)]; exact hT.altsOk hd args
  | none =>
    have hi : i ≠ PreludeTy.nil.index := by
      rintro rfl; rw [show PreludeTy.nil.index = 0 from rfl, hT.nil] at hd; cases hd
    simp [TypeDecl.altsAt_eq_altsIn, TypeDecl.altsIn, TypeDecl.wired_of_prefix hT.preludeFirst, hd, Ty.altsOk, hi]

/-- In a checked table a field of a declared type applied at its arity to ground arguments is ground and names
declarations at their arity. -/
theorem TableOk.alts_ground (hT : TableOk T.toList) {i : Nat} {args : List Ty} (hd : Ty.declOk T.toList (.adt i args) = true)
    (hp : Ty.paramsBelow 0 (.adt i args) = true) :
    ∀ a ∈ TypeDecl.altsAt T i args, ∀ u ∈ a.tys, u.paramsBelow 0 = true ∧ u.declOk T.toList = true := by
  obtain ⟨⟨d, hdi, hl⟩, ha⟩ := Ty.declOk_adt.1 hd
  have hp' : ∀ a ∈ args, Ty.paramsBelow 0 a = true := Ty.paramsBelows_iff.1 (by simpa [Ty.paramsBelow] using hp)
  rw [hT.altsAt (by rw [← Array.getElem?_toList]; exact hdi)]
  intro a hm u hu
  obtain ⟨v, hv, f, hf, rfl⟩ := Ty.mem_instss_tys a hm u hu
  exact ⟨Ty.paramsBelow_inst hp' _ (hl ▸ hT.paramsOk i d hdi v hv f hf),
    Ty.declOk_inst ha _ (hT.declFields i d hdi v hv f hf)⟩

section
variable (hT : TableOk T.toList)
include hT

/-- A ground structure-free type that holds no function has an SMT sort. -/
theorem Ty.sorted_of_ground : (t : Ty) → t.isStructureFree T = true → t.holdsFn T = false → t.paramsBelow 0 = true →
    t.declOk T.toList = true → t.sorted T = true
  | .int, _, _, _, _ | .str, _, _, _, _ | .bool, _, _, _, _ | .point _, _, _, _, _ | .id, _, _, _, _
  | .span, _, _, _, _ => by simp [Ty.sorted]
  | .param _, _, _, hp, _ => by simp [Ty.paramsBelow] at hp
  | .fn .., _, hf, _, _ => by simp at hf
  | .list t, hs, hf, hp, hd => by
    rw [Ty.sorted]
    exact Ty.sorted_of_ground t (by simpa using hs) (by simpa using hf) (by simpa [Ty.paramsBelow] using hp)
      (by simpa [Ty.declOk] using hd)
  | .bag t, hs, hf, hp, hd => by
    rw [Ty.sorted]
    exact Ty.sorted_of_ground t (by simpa using hs) (by simpa using hf) (by simpa [Ty.paramsBelow] using hp)
      (by simpa [Ty.declOk] using hd)
  | .table k v, hs, hf, hp, hd => by
    simp only [Ty.isStructureFree_table, Ty.holdsFn_table, Ty.paramsBelow, Ty.declOk, Bool.and_eq_true,
      Bool.or_eq_false_iff] at hs hf hp hd
    rw [Ty.sorted]
    simp [Ty.sorted_of_ground k hs.1 hf.1 hp.1 hd.1, Ty.sorted_of_ground v hs.2 hf.2 hp.2 hd.2]
  | .tuple ts, hs, hf, hp, hd => by
    have hs := Ty.isStructureFrees_iff.1 (by simpa using hs)
    have hf := Ty.holdsFns_false.1 (by simpa using hf)
    simp only [Ty.paramsBelow, Ty.paramsBelows_iff, Ty.declOk, Ty.declOks_iff] at hp hd
    simp only [Ty.sorted_tuple, Ty.sorteds, List.all_eq_true]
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
    simp [Ty.sorted]
termination_by t => t.size T

theorem Ty.embeddable_of_ground {t : Ty} (hs : t.isStructureFree T = true) (hf : t.holdsFn T = false)
    (hp : t.paramsBelow 0 = true) (hd : t.declOk T.toList = true) : t.embeddable T = true :=
  embeddable_of_sorted t (Ty.sorted_of_ground hT t hs hf hp hd) hs

end

theorem Ty.isStructureFree_of_isPlain : (t : Ty) → t.isPlain T = true → t.isStructureFree T = true ∧ t.holdsFn T = false
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ | .param _, _ => ⟨rfl, rfl⟩
  | .fn .., h | .dsl .., h => by simp [Ty.isPlain] at h
  | .list t, h => by
    rw [Ty.isPlain] at h; simpa using Ty.isStructureFree_of_isPlain t h
  | .bag t, h => by
    rw [Ty.isPlain] at h; simpa using Ty.isStructureFree_of_isPlain t h
  | .table k v, h => by
    rw [Ty.isPlain, Bool.and_eq_true] at h
    have hk := Ty.isStructureFree_of_isPlain k h.1
    have hv := Ty.isStructureFree_of_isPlain v h.2
    simp [hk.1, hk.2, hv.1, hv.2]
  | .tuple ts, h => by
    simp only [Ty.isPlain_tuple, Ty.isPlains, List.all_eq_true] at h
    exact ⟨Ty.isStructureFrees_iff.2 fun t ht => (Ty.isStructureFree_of_isPlain t (h t ht)).1,
      Ty.holdsFns_false.2 fun t ht => (Ty.isStructureFree_of_isPlain t (h t ht)).2⟩
  | .adt i args, h => by
    simp only [Ty.isPlain_adt, List.all_eq_true] at h
    exact ⟨Ty.isStructureFree_adt_iff.2 fun a ha t ht => (Ty.isStructureFree_of_isPlain t (h a ha t ht)).1,
      Ty.holdsFn_adt_false.2 fun a ha t ht => (Ty.isStructureFree_of_isPlain t (h a ha t ht)).2⟩
termination_by t => t.size T

theorem Ty.embeddable_of_isPlain (hT : TableOk T.toList) {t : Ty} (hw : t.isPlain T = true) (hp : t.paramsBelow 0 = true)
    (hd : t.declOk T.toList = true) : t.embeddable T = true :=
  Ty.embeddable_of_ground hT (Ty.isStructureFree_of_isPlain t hw).1 (Ty.isStructureFree_of_isPlain t hw).2 hp hd

theorem Ty.atoms_of_altsOk {L : String → Bool} {i : Nat} {vs : List (Alt Ty)} (h : Ty.altsOk L i vs = true) :
    (vs.map (atomName ·.name)).Nodup := by
  simp only [Ty.altsOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

/-- In a checked table a plain type has the canonical order. -/
theorem Ty.ordered_of_isPlain (hT : TableOk T.toList) : (t : Ty) → t.isPlain T = true → t.ordered T = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ | .param _, _ => by simp [Ty.ordered]
  | .fn .., h | .dsl .., h => by simp [Ty.isPlain] at h
  | .list t, h => by rw [Ty.isPlain] at h; rw [Ty.ordered]; exact Ty.ordered_of_isPlain hT t h
  | .bag t, h => by rw [Ty.isPlain] at h; rw [Ty.ordered]; exact Ty.ordered_of_isPlain hT t h
  | .table k v, h => by
    rw [Ty.isPlain, Bool.and_eq_true] at h
    rw [Ty.ordered]
    simp [Ty.ordered_of_isPlain hT k h.1, Ty.ordered_of_isPlain hT v h.2]
  | .tuple ts, h => by
    simp only [Ty.isPlain_tuple, Ty.isPlains, List.all_eq_true] at h
    rw [Ty.ordered]
    simpa [List.all_eq_true] using fun t ht => Ty.ordered_of_isPlain hT t (h t ht)
  | .adt i args, h => by
    simp only [Ty.isPlain_adt, List.all_eq_true] at h
    rw [Ty.ordered]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨Ty.atoms_of_altsOk (hT.altsOk_at i args), fun ⟨a, ha⟩ _ ⟨t, ht⟩ _ => ?_⟩
    exact Ty.ordered_of_isPlain hT t (h a ha t ht)
termination_by t => t.size T

theorem Alt.keys_isSome {a : Alt Ty} (hk : (labelKeys a.labels).Nodup) : a.keys?.isSome = true := by
  simp [Alt.keys?, hk]

/-- In a checked table a ground plain type that names declarations at their arity has a wire form. -/
theorem Ty.encodes_of_isPlain (hT : TableOk T.toList) : (t : Ty) → t.isPlain T = true → t.paramsBelow 0 = true →
    t.declOk T.toList = true → t.encodes T = true
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ => by
    simp [Ty.encodes]
  | .param _, _, hp, _ => by simp [Ty.paramsBelow] at hp
  | .fn .., h, _, _ | .dsl .., h, _, _ => by simp [Ty.isPlain] at h
  | .list t, h, hp, hd => by
    rw [Ty.isPlain] at h; rw [Ty.encodes]
    exact Ty.encodes_of_isPlain hT t h (by simpa [Ty.paramsBelow] using hp) (by simpa [Ty.declOk] using hd)
  | .bag t, h, hp, hd => by
    rw [Ty.isPlain] at h; rw [Ty.encodes]
    exact Ty.encodes_of_isPlain hT t h (by simpa [Ty.paramsBelow] using hp) (by simpa [Ty.declOk] using hd)
  | .table k v, h, hp, hd => by
    rw [Ty.isPlain, Bool.and_eq_true] at h
    simp only [Ty.paramsBelow, Ty.declOk, Bool.and_eq_true] at hp hd
    rw [Ty.encodes]
    simp [Ty.encodes_of_isPlain hT k h.1 hp.1 hd.1, Ty.encodes_of_isPlain hT v h.2 hp.2 hd.2]
  | .tuple ts, h, hp, hd => by
    simp only [Ty.isPlain_tuple, Ty.isPlains, List.all_eq_true] at h
    simp only [Ty.paramsBelow, Ty.paramsBelows_iff, Ty.declOk, Ty.declOks_iff] at hp hd
    simp only [Ty.encodes_tuple, List.all_eq_true]
    exact fun t ht => Ty.encodes_of_isPlain hT t (h t ht) (hp t ht) (hd t ht)
  | .adt i args, h, hp, hd => by
    simp only [Ty.isPlain_adt, List.all_eq_true] at h
    have hg := hT.alts_ground hd hp
    have halts := hT.altsOk_at i args
    simp only [Ty.altsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at halts
    obtain ⟨⟨⟨hnil, hn⟩, -⟩, hks⟩ := halts
    by_cases hi : i = PreludeTy.nil.index
    · rw [Ty.encodes]
      simp only [hi, ite_true]
      rcases hnil with hnil | hnil
      · exact absurd hi hnil
      · subst hi
        revert hnil
        generalize TypeDecl.altsAt T PreludeTy.nil.index args = vs
        intro hnil
        match vs, hnil with
        | [⟨_, []⟩], _ => rfl
    · rw [Ty.encodes_adt hi]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨hn, fun a ha => ⟨Alt.keys_isSome (hks a ha).1,
        fun t ht => Ty.encodes_of_isPlain hT t (h a ha t ht) (hg a ha t ht).1 (hg a ha t ht).2⟩⟩
termination_by t => t.size T

theorem Ty.isPlain_of_encodes : (t : Ty) → t.encodes T = true → t.isPlain T = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ => by simp [Ty.isPlain]
  | .param _, h | .fn .., h | .dsl .., h => by simp [Ty.encodes] at h
  | .list t, h => by rw [Ty.encodes] at h; rw [Ty.isPlain]; exact Ty.isPlain_of_encodes t h
  | .bag t, h => by rw [Ty.encodes] at h; rw [Ty.isPlain]; exact Ty.isPlain_of_encodes t h
  | .table k v, h => by
    rw [Ty.encodes, Bool.and_eq_true] at h
    rw [Ty.isPlain]
    simp [Ty.isPlain_of_encodes k h.1, Ty.isPlain_of_encodes v h.2]
  | .tuple ts, h => by
    simp only [Ty.encodes_tuple, List.all_eq_true] at h
    simp only [Ty.isPlain_tuple, Ty.isPlains, List.all_eq_true]
    exact fun t ht => Ty.isPlain_of_encodes t (h t ht)
  | .adt i args, h => by
    simp only [Ty.isPlain_adt, List.all_eq_true]
    intro a ha t ht
    by_cases hi : i = PreludeTy.nil.index
    · rw [Ty.encodes] at h
      simp only [hi, ite_true] at h
      subst hi
      revert ha h
      generalize TypeDecl.altsAt T PreludeTy.nil.index args = vs
      intro h ha
      match vs, h, ha with
      | [⟨_, []⟩], _, ha =>
        obtain rfl := List.mem_singleton.1 ha; cases ht
    · rw [Ty.encodes_adt hi] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact Ty.isPlain_of_encodes t ((h.2 a ha).2 t ht)
termination_by t => t.size T

end Tazuna.Ir
