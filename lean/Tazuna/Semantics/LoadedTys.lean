import Tazuna.Semantics.TyPredicates

/-! What a loaded type that check's rules accept holds without a check of its own: a ground structure-free type that holds no
function has an SMT sort, and a ground wire type whose variants are told apart (`Ty.adtsOk`) and labelled by no `tag`
has a wire form and the canonical order. -/

namespace Tazuna.Ir

mutual
theorem Ty.sorted_of_ground : (t : Ty) → t.isStructureFree = true → t.holdsFn = false → t.paramsBelow 0 = true →
    t.sorted = true
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ => rfl
  | .param _, _, _, hp => by simp [Ty.paramsBelow] at hp
  | .fn .., _, hf, _ => by simp [Ty.holdsFn] at hf
  | .list t, hd, hf, hp | .bag t, hd, hf, hp =>
    Ty.sorted_of_ground t (by simpa [Ty.isStructureFree] using hd) (by simpa [Ty.holdsFn] using hf)
      (by simpa [Ty.paramsBelow] using hp)
  | .table k v, hd, hf, hp => by
    simp only [Ty.isStructureFree, Ty.holdsFn, Ty.paramsBelow, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf hp
    simp [Ty.sorted, Ty.sorted_of_ground k hd.1 hf.1 hp.1, Ty.sorted_of_ground v hd.2 hf.2 hp.2]
  | .tuple ts, hd, hf, hp => Ty.sorteds_of_ground ts hd hf (by simpa [Ty.paramsBelow] using hp)
  | .adt _ ts vs, hd, hf, hp => Ty.sortedss_of_ground vs hd hf (by
      simp only [Ty.paramsBelow, Bool.and_eq_true] at hp; exact hp.2)
  | .dsl k _, hd, _, _ => by
    simp only [Ty.isStructureFree, beq_iff_eq] at hd
    subst hd
    simp [Ty.sorted]
theorem Ty.sorteds_of_ground : (ts : List Ty) → Ty.isStructureFrees ts = true → Ty.holdsFns ts = false →
    Ty.paramsBelows 0 ts = true → Ty.sorteds ts = true
  | [], _, _, _ => rfl
  | t :: ts, hd, hf, hp => by
    simp only [Ty.isStructureFrees, Ty.holdsFns, Ty.paramsBelows, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf hp
    simp [Ty.sorteds, Ty.sorted_of_ground t hd.1 hf.1 hp.1, Ty.sorteds_of_ground ts hd.2 hf.2 hp.2]
theorem Ty.sortedss_of_ground : (vs : List (Alt Ty)) → Ty.isStructureFreess vs = true → Ty.holdsFnss vs = false →
    Ty.paramsBelowss 0 vs = true → Ty.sortedss vs = true
  | [], _, _, _ => rfl
  | ⟨_, fs⟩ :: vs, hd, hf, hp => by
    simp only [Ty.isStructureFreess, Ty.holdsFnss, Ty.paramsBelowss, Bool.and_eq_true, Bool.or_eq_false_iff] at hd hf hp
    simp [Ty.sortedss, Ty.sortedFields_of_ground fs hd.1 hf.1 hp.1, Ty.sortedss_of_ground vs hd.2 hf.2 hp.2]
theorem Ty.sortedFields_of_ground : (fs : List (Field Ty)) → Ty.isStructureFreeFields fs = true → Ty.holdsFnFields fs = false →
    Ty.paramsBelowFields 0 fs = true → Ty.sortedFields fs = true
  | [], _, _, _ => rfl
  | ⟨_, t⟩ :: fs, hd, hf, hp => by
    simp only [Ty.isStructureFreeFields, Ty.holdsFnFields, Ty.paramsBelowFields, Bool.and_eq_true, Bool.or_eq_false_iff]
      at hd hf hp
    simp [Ty.sortedFields, Ty.sorted_of_ground t hd.1 hf.1 hp.1, Ty.sortedFields_of_ground fs hd.2 hf.2 hp.2]
end

theorem Ty.embeddable_of_ground {t : Ty} (hd : t.isStructureFree = true) (hf : t.holdsFn = false) (hp : t.paramsBelow 0 = true) :
    t.embeddable = true :=
  embeddable_of_sorted t (Ty.sorted_of_ground t hd hf hp) hd

mutual
theorem Ty.isStructureFree_of_isPlain : (t : Ty) → t.isPlain = true → t.isStructureFree = true ∧ t.holdsFn = false
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ | .param _, _ => ⟨rfl, rfl⟩
  | .fn .., h | .dsl .., h => by simp [Ty.isPlain] at h
  | .list t, h | .bag t, h => by simpa [Ty.isStructureFree, Ty.holdsFn] using Ty.isStructureFree_of_isPlain t (by simpa [Ty.isPlain] using h)
  | .table k v, h => by
    simp only [Ty.isPlain, Bool.and_eq_true] at h
    have hk := Ty.isStructureFree_of_isPlain k h.1
    have hv := Ty.isStructureFree_of_isPlain v h.2
    simp [Ty.isStructureFree, Ty.holdsFn, hk.1, hk.2, hv.1, hv.2]
  | .tuple ts, h => Ty.isStructureFrees_of_isPlain ts h
  | .adt _ _ vs, h => Ty.isStructureFreess_of_isPlain vs h
theorem Ty.isStructureFrees_of_isPlain : (ts : List Ty) → Ty.isPlains ts = true → Ty.isStructureFrees ts = true ∧ Ty.holdsFns ts = false
  | [], _ => ⟨rfl, rfl⟩
  | t :: ts, h => by
    simp only [Ty.isPlains, Bool.and_eq_true] at h
    have h1 := Ty.isStructureFree_of_isPlain t h.1
    have h2 := Ty.isStructureFrees_of_isPlain ts h.2
    simp [Ty.isStructureFrees, Ty.holdsFns, h1.1, h1.2, h2.1, h2.2]
theorem Ty.isStructureFreess_of_isPlain : (vs : List (Alt Ty)) → Ty.isPlainss vs = true → Ty.isStructureFreess vs = true ∧ Ty.holdsFnss vs = false
  | [], _ => ⟨rfl, rfl⟩
  | ⟨_, fs⟩ :: vs, h => by
    simp only [Ty.isPlainss, Bool.and_eq_true] at h
    have h1 := Ty.isStructureFreeFields_of_isPlain fs h.1
    have h2 := Ty.isStructureFreess_of_isPlain vs h.2
    simp [Ty.isStructureFreess, Ty.holdsFnss, h1.1, h1.2, h2.1, h2.2]
theorem Ty.isStructureFreeFields_of_isPlain : (fs : List (Field Ty)) → Ty.isPlainFields fs = true →
    Ty.isStructureFreeFields fs = true ∧ Ty.holdsFnFields fs = false
  | [], _ => ⟨rfl, rfl⟩
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.isPlainFields, Bool.and_eq_true] at h
    have h1 := Ty.isStructureFree_of_isPlain t h.1
    have h2 := Ty.isStructureFreeFields_of_isPlain fs h.2
    simp [Ty.isStructureFreeFields, Ty.holdsFnFields, h1.1, h1.2, h2.1, h2.2]
end

theorem Ty.embeddable_of_isPlain {t : Ty} (hw : t.isPlain = true) (hp : t.paramsBelow 0 = true) : t.embeddable = true :=
  Ty.embeddable_of_ground (Ty.isStructureFree_of_isPlain t hw).1 (Ty.isStructureFree_of_isPlain t hw).2 hp

section
variable {L : String → Bool}

theorem Ty.atoms_of_altsOk {i : Nat} {vs : List (Alt Ty)} (h : Ty.altsOk L i vs = true) :
    (vs.map (atomName ·.name)).Nodup := by
  simp only [Ty.altsOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

mutual
theorem Ty.ordered_of_isPlain : (t : Ty) → t.isPlain = true → t.adtsOk L = true → t.ordered = true
  | .int, _, _ | .str, _, _ | .bool, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .param _, _, _ => rfl
  | .fn .., h, _ | .dsl .., h, _ => by simp [Ty.isPlain] at h
  | .list t, h, ha | .bag t, h, ha =>
    Ty.ordered_of_isPlain t (by simpa [Ty.isPlain] using h) (by simpa [Ty.adtsOk] using ha)
  | .table k v, h, ha => by
    simp only [Ty.isPlain, Ty.adtsOk, Bool.and_eq_true] at h ha
    simp [Ty.ordered, Ty.ordered_of_isPlain k h.1 ha.1, Ty.ordered_of_isPlain v h.2 ha.2]
  | .tuple ts, h, ha => Ty.ordereds_of_isPlain ts h (by simpa [Ty.adtsOk] using ha)
  | .adt i ts vs, h, ha => by
    simp only [Ty.adtsOk, Bool.and_eq_true] at ha
    simp only [Ty.ordered, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Ty.atoms_of_altsOk ha.1.1, Ty.orderedss_of_isPlain vs h ha.2⟩
theorem Ty.ordereds_of_isPlain : (ts : List Ty) → Ty.isPlains ts = true → Ty.adtsOks L ts = true → Ty.ordereds ts = true
  | [], _, _ => rfl
  | t :: ts, h, ha => by
    simp only [Ty.isPlains, Ty.adtsOks, Bool.and_eq_true] at h ha
    simp [Ty.ordereds, Ty.ordered_of_isPlain t h.1 ha.1, Ty.ordereds_of_isPlain ts h.2 ha.2]
theorem Ty.orderedss_of_isPlain : (vs : List (Alt Ty)) → Ty.isPlainss vs = true → Ty.adtsOkss L vs = true →
    Ty.orderedss vs = true
  | [], _, _ => rfl
  | ⟨_, fs⟩ :: vs, h, ha => by
    simp only [Ty.isPlainss, Ty.adtsOkss, Bool.and_eq_true] at h ha
    simp [Ty.orderedss, Ty.orderedFields_of_isPlain fs h.1 ha.1, Ty.orderedss_of_isPlain vs h.2 ha.2]
theorem Ty.orderedFields_of_isPlain : (fs : List (Field Ty)) → Ty.isPlainFields fs = true → Ty.adtsOkFields L fs = true →
    Ty.orderedFields fs = true
  | [], _, _ => rfl
  | ⟨_, t⟩ :: fs, h, ha => by
    simp only [Ty.isPlainFields, Ty.adtsOkFields, Bool.and_eq_true] at h ha
    simp [Ty.orderedFields, Ty.ordered_of_isPlain t h.1 ha.1, Ty.orderedFields_of_isPlain fs h.2 ha.2]
end

theorem toString_ne_tag (k : Nat) : toString k ≠ "tag" := by
  intro h
  have ht : 't' ∈ Nat.toDigits 10 k := by
    rw [← Nat.toList_repr]; change 't' ∈ (toString k).toList; rw [h]; decide
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) ht) (by decide)

/-- A variant whose wire keys are distinct and whose labels `L` holds, where `L` holds no `tag`, has its keys. -/
theorem Alt.keys_isSome (hL : ∀ l, L l = true → l ≠ "tag") {a : Alt Ty} (hk : (labelKeys a.labels).Nodup)
    (hl : a.labels.all (·.all L) = true) : a.keys?.isSome = true := by
  have htag : "tag" ∉ labelKeys a.labels := by
    simp only [labelKeys, List.mem_map, Prod.exists, not_exists, not_and]
    intro l k hm he
    cases l with
    | none => exact toString_ne_tag k he
    | some x =>
      have hx : L x = true := by
        simp only [List.all_eq_true, Option.all_eq_true] at hl
        exact hl _ (List.fst_mem_of_mem_zipIdx hm) x rfl
      exact hL x hx he
  simp [Alt.keys?, hk, htag]

mutual
theorem Ty.encodes_of_isPlain (hL : ∀ l, L l = true → l ≠ "tag") : (t : Ty) → t.isPlain = true → t.paramsBelow 0 = true →
    t.adtsOk L = true → t.encodes = true
  | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _ => rfl
  | .param _, _, hp, _ => by simp [Ty.paramsBelow] at hp
  | .fn .., h, _, _ | .dsl .., h, _, _ => by simp [Ty.isPlain] at h
  | .list t, h, hp, ha | .bag t, h, hp, ha =>
    Ty.encodes_of_isPlain hL t (by simpa [Ty.isPlain] using h) (by simpa [Ty.paramsBelow] using hp) (by simpa [Ty.adtsOk] using ha)
  | .table k v, h, hp, ha => by
    simp only [Ty.isPlain, Ty.paramsBelow, Ty.adtsOk, Bool.and_eq_true] at h hp ha
    simp [Ty.encodes, Ty.encodes_of_isPlain hL k h.1 hp.1 ha.1, Ty.encodes_of_isPlain hL v h.2 hp.2 ha.2]
  | .tuple ts, h, hp, ha => Ty.encodess_of_isPlain hL ts h (by simpa [Ty.paramsBelow] using hp) (by simpa [Ty.adtsOk] using ha)
  | .adt i ts vs, h, hp, ha => by
    simp only [Ty.adtsOk, Ty.paramsBelow, Bool.and_eq_true] at ha hp
    have halts := ha.1.1
    simp only [Ty.altsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at halts
    obtain ⟨⟨⟨hnil, hn⟩, -⟩, hks⟩ := halts
    simp only [Ty.encodes]
    split
    · rename_i hi
      rcases hnil with hnil | hnil
      · exact absurd hi hnil
      · match vs, hnil with
        | [⟨_, []⟩], _ => rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hn, Ty.encodesAlts_of_isPlain hL vs h hp.2 ha.2 fun a ha => ⟨(hks a ha).1, List.all_eq_true.2 (hks a ha).2⟩⟩
theorem Ty.encodess_of_isPlain (hL : ∀ l, L l = true → l ≠ "tag") : (ts : List Ty) → Ty.isPlains ts = true →
    Ty.paramsBelows 0 ts = true → Ty.adtsOks L ts = true → Ty.encodess ts = true
  | [], _, _, _ => rfl
  | t :: ts, h, hp, ha => by
    simp only [Ty.isPlains, Ty.paramsBelows, Ty.adtsOks, Bool.and_eq_true] at h hp ha
    simp [Ty.encodess, Ty.encodes_of_isPlain hL t h.1 hp.1 ha.1, Ty.encodess_of_isPlain hL ts h.2 hp.2 ha.2]
theorem Ty.encodesAlts_of_isPlain (hL : ∀ l, L l = true → l ≠ "tag") : (vs : List (Alt Ty)) → Ty.isPlainss vs = true →
    Ty.paramsBelowss 0 vs = true → Ty.adtsOkss L vs = true →
    (∀ a ∈ vs, (labelKeys a.labels).Nodup ∧ a.labels.all (·.all L) = true) → Ty.encodesAlts vs = true
  | [], _, _, _, _ => rfl
  | ⟨n, fs⟩ :: vs, h, hp, ha, hk => by
    simp only [Ty.isPlainss, Ty.paramsBelowss, Ty.adtsOkss, Bool.and_eq_true] at h hp ha
    have hks := hk ⟨n, fs⟩ List.mem_cons_self
    simp [Ty.encodesAlts, Alt.keys_isSome hL hks.1 hks.2, Ty.encodeFields_of_isPlain hL fs h.1 hp.1 ha.1,
      Ty.encodesAlts_of_isPlain hL vs h.2 hp.2 ha.2 fun a ha => hk a (List.mem_cons_of_mem _ ha)]
theorem Ty.encodeFields_of_isPlain (hL : ∀ l, L l = true → l ≠ "tag") : (fs : List (Field Ty)) →
    Ty.isPlainFields fs = true → Ty.paramsBelowFields 0 fs = true → Ty.adtsOkFields L fs = true →
    Ty.encodeFields fs = true
  | [], _, _, _ => rfl
  | ⟨_, t⟩ :: fs, h, hp, ha => by
    simp only [Ty.isPlainFields, Ty.paramsBelowFields, Ty.adtsOkFields, Bool.and_eq_true] at h hp ha
    simp [Ty.encodeFields, Ty.encodes_of_isPlain hL t h.1 hp.1 ha.1, Ty.encodeFields_of_isPlain hL fs h.2 hp.2 ha.2]
end

end

mutual
theorem Ty.isPlain_of_encodes : (t : Ty) → t.encodes = true → t.isPlain = true
  | .int, _ | .str, _ | .bool, _ | .point _, _ | .id, _ | .span, _ => rfl
  | .param _, h | .fn .., h | .dsl .., h => by simp [Ty.encodes] at h
  | .list t, h | .bag t, h => Ty.isPlain_of_encodes t (by simpa [Ty.encodes] using h)
  | .table k v, h => by
    simp only [Ty.encodes, Bool.and_eq_true] at h
    simp [Ty.isPlain, Ty.isPlain_of_encodes k h.1, Ty.isPlain_of_encodes v h.2]
  | .tuple ts, h => Ty.isPlains_of_encodess ts h
  | .adt i _ vs, h => by
    simp only [Ty.encodes] at h
    split at h
    · match vs, h with
      | [⟨_, []⟩], _ => rfl
    · simp only [Bool.and_eq_true] at h
      exact Ty.isPlainss_of_encodesAlts vs h.2
theorem Ty.isPlains_of_encodess : (ts : List Ty) → Ty.encodess ts = true → Ty.isPlains ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.encodess, Bool.and_eq_true] at h
    simp [Ty.isPlains, Ty.isPlain_of_encodes t h.1, Ty.isPlains_of_encodess ts h.2]
theorem Ty.isPlainss_of_encodesAlts : (vs : List (Alt Ty)) → Ty.encodesAlts vs = true → Ty.isPlainss vs = true
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at h
    simp [Ty.isPlainss, Ty.isPlainFields_of_encodeFields fs h.1.2, Ty.isPlainss_of_encodesAlts vs h.2]
theorem Ty.isPlainFields_of_encodeFields : (fs : List (Field Ty)) → Ty.encodeFields fs = true → Ty.isPlainFields fs = true
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.encodeFields, Bool.and_eq_true] at h
    simp [Ty.isPlainFields, Ty.isPlain_of_encodes t h.1, Ty.isPlainFields_of_encodeFields fs h.2]
end

end Tazuna.Ir
