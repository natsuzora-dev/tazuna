import Tazuna.Smt.Wf

namespace Tazuna.Smt

variable {S : Ir.Signatures} {T : Ir.TypeTable}

open Tazuna.Ir

def InTypeSort (L : Layout S) (t : Ty) (w : Val) : Prop :=
  t.isStructureFree T = true → ∀ dts σ, L.datatypes? T = some dts → L.sort? t = some σ → Val.InSort dts σ w

section
variable {L : Layout S} {dts : List Datatype}

theorem find_datatype (hd : L.datatypes? T = some dts) {t : Ty} {d n : Nat} (hf : L.find? t = some (d, n)) :
    ∃ D, L.datatype? L.requests.fields T (t, n) = some D ∧ dts[d]? = some D := by
  simp only [LayoutTypes.find?_eq, Option.map_eq_some_iff] at hf
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, he⟩ := hf
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨⟨hu⟩, -⟩ := Option.isSome_iff_exists.1 (by simpa using List.find?_some hfind :
    (Ty.same u t).isSome = true)
  subst hu
  have hget : L.types[j]? = some (u, m) := by simpa using List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hfind)
  have hall := mapM_isSome (L.datatype? L.requests.fields T) L.types
  rw [show L.types.mapM (L.datatype? L.requests.fields T) = L.datatypes? T from rfl, hd] at hall
  have hsome := List.all_eq_true.1 hall.symm _ (List.mem_of_getElem? hget)
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨D, hD, ?_⟩
  rw [mapM_getElem? hd j, hget, Option.bind_some, hD]

theorem inSort_ctor {d k : Nat} {D : Datatype} {fs : List SmtSort} {vs : List Val} (hD : dts[d]? = some D)
    (hk : D.ctors[k]? = some fs) (h : Val.InSorts dts fs vs) : Val.InSort dts (.dt d) (.ctor d k vs) := by
  simp only [Val.InSort, hD, Option.bind_some, hk, Option.some.injEq, true_and]
  exact ⟨fs, rfl, h⟩

theorem inSort_slots {d dt : Nat} {ss : List SmtSort} {sv : List (Bool × List Val)}
    (hD : dts[d]? = some ⟨[List.replicate sv.length (.dt dt)]⟩) (hT : dts[dt]? = some ⟨[.bool :: ss]⟩)
    (h : ∀ p ∈ sv, Val.InSorts dts ss p.2) : Val.InSort dts (.dt d) (slotsVal d dt sv) :=
  inSort_ctor hD rfl (go sv h)
where
  go : (sv : List (Bool × List Val)) → (∀ p ∈ sv, Val.InSorts dts ss p.2) →
      Val.InSorts dts (List.replicate sv.length (.dt dt)) (sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs))
    | [], _ => trivial
    | p :: sv, h => by
      simp only [List.length_cons, List.replicate_succ, List.map_cons, Val.InSorts]
      refine ⟨inSort_ctor hT rfl ?_, go sv fun q hq => h q (by simp [hq])⟩
      simp only [Val.InSorts, Val.InSort]
      exact ⟨trivial, h p (by simp)⟩

theorem coll_dts (hd : L.datatypes? T = some dts) {c : Ty} {item : List Ty} {d n : Nat} (hc : L.find? c = some (d, n))
    (hD : ∀ D, L.datatype? L.requests.fields T (c, n) = some D →
      ∃ s, L.sort? (.tuple (Ty.bool :: item)) = some s ∧ D = ⟨[List.replicate n s]⟩) :
    ∃ dt m ss, L.find? (.tuple (Ty.bool :: item)) = some (dt, m) ∧ item.mapM L.sort? = some ss ∧
      dts[d]? = some ⟨[List.replicate n (.dt dt)]⟩ ∧ dts[dt]? = some ⟨[.bool :: ss]⟩ := by
  obtain ⟨D, hD1, hD2⟩ := find_datatype hd hc
  obtain ⟨s, hs, rfl⟩ := hD D hD1
  simp only [LayoutTypes.sort?, Option.map_eq_some_iff] at hs
  obtain ⟨⟨dt, m⟩, hft, rfl⟩ := hs
  obtain ⟨E, hE1, hE2⟩ := find_datatype hd hft
  simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, List.mapM_cons, Option.bind_eq_some_iff,
    Option.some.injEq] at hE1
  obtain ⟨_, ⟨b, hb, ss, hss, rfl⟩, rfl⟩ := hE1
  have : b = .bool := by simpa [LayoutTypes.sort?] using hb.symm
  subst this
  exact ⟨dt, m, ss, hft, hss, hD2, hE2⟩

theorem fixSlots_length (fix : List Val → List Val) : (n : Nat) → (vals : List Val) → (fixSlots fix n vals).length = n
  | 0, _ => rfl
  | n + 1, vals => by simp [fixSlots, fixSlots_length fix n vals.tail]

theorem fixSlots_mem {fix : List Val → List Val} : {n : Nat} → {vals : List Val} → {p : Bool × List Val} →
    p ∈ fixSlots fix n vals → ∃ zs, p.2 = fix zs
  | 0, _, _, h => by simp [fixSlots] at h
  | n + 1, vals, p, h => by
    simp only [fixSlots, List.mem_cons] at h
    rcases h with rfl | h
    · split <;> exact ⟨_, rfl⟩
    · exact fixSlots_mem h

theorem sort?_dt {t : Ty} {σ : SmtSort} (hs : L.sort? t = some σ) (hi : t ≠ .int) (hdt : ∀ u, t ≠ .point u) (hstr : t ≠ .str)
    (hp : ∀ u, t ≠ .dsl .fresh u) (hb : t ≠ .bool) (hsp : t ≠ .span) (hr : ∀ u, t ≠ .dsl .rule u := by simp) :
    ∃ d n, L.find? t = some (d, n) ∧ σ = .dt d := by
  simp only [LayoutTypes.sort?, Ty.primSort?_none hi hdt hstr hp hb hsp hr, Option.map_eq_some_iff] at hs
  obtain ⟨⟨d, n⟩, hf, rfl⟩ := hs
  exact ⟨d, n, hf, rfl⟩

theorem intoSortsMem_inSorts : (ts : List Ty) → (f : (t : Ty) → t ∈ ts → Val → Val) →
    (∀ t (ht : t ∈ ts), t.isStructureFree T = true → ∀ z σ, L.sort? t = some σ → Val.InSort dts σ (f t ht z)) →
    Ty.isStructureFrees T ts = true → (vals : List Val) → (ss : List SmtSort) → ts.mapM L.sort? = some ss →
    Val.InSorts dts ss (intoSortsMem ts vals f)
  | [], _, _, _, _, ss, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; trivial
  | t :: ts, f, ih, hx, vals, ss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨s, hs, ss', hss, rfl⟩ := h
    simp only [Ty.isStructureFrees_cons, Bool.and_eq_true] at hx
    exact ⟨ih t List.mem_cons_self hx.1 _ s hs,
      intoSortsMem_inSorts ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) hx.2 _ ss' hss⟩

theorem intoSortAltsMem_inSorts : (vs : List (Alt Ty)) → (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Val) →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys), t.isStructureFree T = true → ∀ z σ, L.sort? t = some σ →
      Val.InSort dts σ (f a ha t ht z)) →
    Ty.isStructureFreess T vs = true → (k : Nat) → k < vs.length → (vals : List Val) → (fss : List (List SmtSort)) →
    vs.mapM (·.tys.mapM L.sort?) = some fss → ∃ ss, fss[k]? = some ss ∧ Val.InSorts dts ss (intoSortAltsMem vs k vals f)
  | [], _, _, _, _, hk, _, _, _ => by simp at hk
  | a :: vs, f, ih, hx, k, hk, vals, fss, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ss, hss, fss', hfss, rfl⟩ := h
    simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at hx
    cases k with
    | zero => exact ⟨ss, rfl, intoSortsMem_inSorts a.tys _ (ih a List.mem_cons_self) hx.1 vals ss hss⟩
    | succ k =>
      exact intoSortAltsMem_inSorts vs _ (fun b hb => ih b (List.mem_cons_of_mem _ hb)) hx.2 k (by simpa using hk)
        vals fss' hfss

/-- The datatype a layout gives a declared type: one constructor coding no value when the type has no variants, else
one per variant with its field sorts. -/
theorem datatype_adt {m : TypeName} {a : List Ty} {n : Nat} {D : Datatype} (h : L.datatype? L.requests.fields T (.adt m a, n) = some D) :
    (TypeDecl.altsAt T m a = [] ∧ D = ⟨[[]]⟩) ∨
      ∃ fss, TypeDecl.altsAt T m a ≠ [] ∧ (TypeDecl.altsAt T m a).mapM (·.tys.mapM L.sort?) = some fss ∧ D = ⟨fss⟩ := by
  simp only [LayoutTypes.datatype?] at h
  split at h
  · rename_i he; exact .inl ⟨he, (Option.some.inj h).symm⟩
  · rename_i hne
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨fss, hfss, rfl⟩ := h
    exact .inr ⟨fss, hne, hfss, rfl⟩

theorem adt_inSort {d : Nat} {D : Datatype} (hD2 : dts[d]? = some D) (vs : List (Alt Ty))
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Val)
    (ih : ∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys), t.isStructureFree T = true → ∀ z σ, L.sort? t = some σ →
      Val.InSort dts σ (f a ha t ht z))
    (hx : Ty.isStructureFreess T vs = true)
    (hD : (vs = [] ∧ D = ⟨[[]]⟩) ∨ ∃ fss, vs ≠ [] ∧ vs.mapM (·.tys.mapM L.sort?) = some fss ∧ D = ⟨fss⟩) (w : Val) :
    Val.InSort dts (.dt d) (match w with
      | .ctor _ k vals => if k < vs.length then .ctor d k (intoSortAltsMem vs k vals f)
        else .ctor d 0 (intoSortAltsMem vs 0 [] f)
      | _ => .ctor d 0 (intoSortAltsMem vs 0 [] f)) := by
  rcases hD with ⟨rfl, rfl⟩ | ⟨fss, hne, hfss, rfl⟩
  · have h0 : Val.InSort dts (.dt d) (.ctor d 0 (intoSortAltsMem [] 0 [] f)) := inSort_ctor hD2 rfl trivial
    split
    · split
      · simp_all
      · exact h0
    · exact h0
  · have hk : ∀ k vals, k < vs.length → Val.InSort dts (.dt d) (.ctor d k (intoSortAltsMem vs k vals f)) :=
      fun k vals hk => by
        obtain ⟨ss, hss, hin⟩ := intoSortAltsMem_inSorts vs f ih hx k hk vals fss hfss
        exact inSort_ctor hD2 hss hin
    match vs, f, ih, hx, hfss, hk, hne with
    | [], _, _, _, _, _, hne => exact absurd rfl hne
    | v :: vs, f, ih, hx, hfss, hk, _ =>
      split
      · split
        · exact hk _ _ (by assumption)
        · exact hk 0 [] (by simp)
      · exact hk 0 [] (by simp)

theorem intoSort_inSort (hd : L.datatypes? T = some dts) : (t : Ty) → t.isStructureFree T = true → (w : Val) →
    (σ : SmtSort) → L.sort? t = some σ → Val.InSort dts σ (intoSort L T t w)
  | .int, _, w, σ, hs => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    unfold intoSort; split <;> simp [Val.InSort]
  | .point _, _, w, σ, hs => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    unfold intoSort; split <;> simp [Val.InSort]
  | .span, _, w, σ, hs => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    unfold intoSort; split <;> simp [Val.InSort]
  | .dsl k a, hx, w, σ, hs => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at hx; subst hx
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    unfold intoSort; split <;> simp [Val.InSort]
  | .bool, _, w, σ, hs => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    unfold intoSort; split <;> simp [Val.InSort]
  | .str, _, w, σ, hs => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    unfold intoSort; split <;> trivial
  | .id, _, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    simp only [LayoutTypes.datatype?, Option.some.injEq] at hD1; subst hD1
    rw [intoSort]; simp only [hf]
    split
    · exact inSort_ctor hD2 rfl (by simp [Val.InSorts, Val.InSort])
    · exact inSort_ctor hD2 rfl (by simp [Val.InSorts, Val.InSort])
    · exact inSort_ctor hD2 rfl (by simp [Val.InSorts, Val.InSort])
  | .adt i a, hx, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    rw [intoSort]; simp only [hf]
    exact adt_inSort hD2 _ _ (fun _ _ t _ ht z σ hσ => intoSort_inSort hd t ht z σ hσ) (by simpa using hx)
      (datatype_adt hD1) w
  | .tuple ts, hx, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hD1
    obtain ⟨ss, hss, rfl⟩ := hD1
    rw [intoSort]; simp only [hf]
    exact inSort_ctor hD2 rfl (intoSortsMem_inSorts ts _ (fun t _ ht z σ hσ => intoSort_inSort hd t ht z σ hσ)
      (by simpa using hx) w.args ss hss)
  | .bag t, hx, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := coll_dts (item := [t]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    rw [intoSort]; simp only [LayoutTypes.coll?_of hf hft]
    refine inSort_slots (by rw [fixSlots_length]; exact hD) hT fun p hp => ?_
    obtain ⟨zs, hz⟩ := fixSlots_mem hp
    rw [hz]
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨s, hs', _, rfl, rfl⟩ := hss
    exact ⟨intoSort_inSort hd t (by simpa using hx) _ s hs', trivial⟩
  | .list t, hx, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := coll_dts (item := [t]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    rw [intoSort]; simp only [LayoutTypes.coll?_of hf hft]
    refine inSort_slots (by rw [fixSlots_length]; exact hD) hT fun p hp => ?_
    obtain ⟨zs, hz⟩ := fixSlots_mem hp
    rw [hz]
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨s, hs', _, rfl, rfl⟩ := hss
    exact ⟨intoSort_inSort hd t (by simpa using hx) _ s hs', trivial⟩
  | .table k v, hx, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := coll_dts (item := [k, v]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    rw [intoSort]; simp only [LayoutTypes.coll?_of hf hft]
    refine inSort_slots (by rw [fixSlots_length]; exact hD) hT fun p hp => ?_
    obtain ⟨zs, hz⟩ := fixSlots_mem hp
    rw [hz]
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨sk, hsk, _, ⟨sv, hsv, _, rfl, rfl⟩, rfl⟩ := hss
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at hx
    exact ⟨intoSort_inSort hd k hx.1 _ sk hsk, intoSort_inSort hd v hx.2 _ sv hsv, trivial⟩
  | .fn ps r, _, w, σ, hs | .param _, _, w, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, -⟩ := find_datatype hd hf
    simp [LayoutTypes.datatype?] at hD1
termination_by t => t.size T

theorem intoSorts_inSorts (hd : L.datatypes? T = some dts) (ts : List Ty) (hx : Ty.isStructureFrees T ts = true)
    (vals : List Val) (ss : List SmtSort) (h : ts.mapM L.sort? = some ss) : Val.InSorts dts ss (intoSorts L T ts vals) :=
  intoSortsMem_inSorts ts _ (fun t _ ht z σ hσ => intoSort_inSort hd t ht z σ hσ) hx vals ss h

theorem intoSort_inTypeSort (t : Ty) (w : Val) : InTypeSort (T := T) L t (intoSort L T t w) := fun hx _ σ hd hs => intoSort_inSort hd t hx w σ hs

theorem fill_mem {n : Nat} {item : List Val} {zs : List (List Val)} {sv : List (Bool × List Val)}
    (h : fillSlots n item zs = some sv) {p : Bool × List Val} (hp : p ∈ sv) : p.2 ∈ zs ∨ p.2 = item := by
  unfold fillSlots at h
  split at h
  · cases h
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hp
    rcases hp with ⟨z, hz, rfl⟩ | ⟨-, rfl⟩
    · exact .inl hz
    · exact .inr rfl
  · cases h

section
variable {T : Ir.Signatures}

theorem embedsMem_inSorts : (ts : List Ty) → (f : (t : Ty) → t ∈ ts → t.den T → Option Val) →
    (∀ t (ht : t ∈ ts), t.isStructureFree T = true → ∀ x w, f t ht x = some w → ∀ σ, L.sort? t = some σ →
      Val.InSort dts σ w) →
    Ty.isStructureFrees T ts = true → (x : Ty.dens T ts) → (vals : List Val) → embedsMem ts x f = some vals →
    (ss : List SmtSort) → ts.mapM L.sort? = some ss → Val.InSorts dts ss vals
  | [], _, _, _, _, vals, h, ss, hs => by
    simp only [embedsMem, Option.some.injEq] at h; subst h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hs; subst hs; trivial
  | t :: ts, f, ih, hx, (x, xs), vals, h, ss, hs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs
    obtain ⟨s, hs1, ss', hss, rfl⟩ := hs
    simp only [Ty.isStructureFrees_cons, Bool.and_eq_true] at hx
    simp only [embedsMem] at h
    obtain ⟨a, ha, h⟩ := bind_some.1 h
    obtain ⟨as, has, rfl⟩ := map_some.1 h
    exact ⟨ih t List.mem_cons_self hx.1 x a ha s hs1,
      embedsMem_inSorts ts _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) hx.2 xs as has ss' hss⟩

theorem embedAltsMem_inSort (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys), t.isStructureFree T = true → ∀ x w, f a ha t ht x = some w →
      ∀ σ, L.sort? t = some σ → Val.InSort dts σ w) →
    Ty.isStructureFreess T vs = true → (x : Ty.alts T vs) → (w : Val) → embedAltsMem d k vs x f = some w →
    (fss : List (List SmtSort)) → vs.mapM (·.tys.mapM L.sort?) = some fss →
    ∃ j vals ss, w = .ctor d (k + j) vals ∧ fss[j]? = some ss ∧ Val.InSorts dts ss vals
  | k, a :: _, f, ih, hx, .inl x, w, h, fss, hf => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf
    obtain ⟨ss, hss, fss', -, rfl⟩ := hf
    simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at hx
    simp only [embedAltsMem] at h
    obtain ⟨vals, hv, rfl⟩ := map_some.1 h
    exact ⟨0, vals, ss, rfl, rfl, embedsMem_inSorts a.tys _ (ih a List.mem_cons_self) hx.1 x vals hv ss hss⟩
  | k, _ :: vs, f, ih, hx, .inr y, w, h, fss, hf => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hf
    obtain ⟨_, -, fss', hfss, rfl⟩ := hf
    simp only [Ty.isStructureFreess_cons, Bool.and_eq_true] at hx
    simp only [embedAltsMem] at h
    obtain ⟨j, vals, ss, rfl, hss, hin⟩ :=
      embedAltsMem_inSort d (k + 1) vs _ (fun b hb => ih b (List.mem_cons_of_mem _ hb)) hx.2 y w h fss' hfss
    exact ⟨j + 1, vals, ss, by rw [Nat.add_assoc, Nat.add_comm 1 j], hss, hin⟩

theorem embedV_inSort (hd : L.datatypes? T = some dts) : (t : Ty) → t.isStructureFree T = true → (x : t.den T) →
    (w : Val) → embedV L t x = some w → (σ : SmtSort) → L.sort? t = some σ → Val.InSort dts σ w
  | .int, _, x, w, h, σ, hs | .point _, _, x, w, h, σ, hs | .span, _, x, w, h, σ, hs
  | .bool, _, x, w, h, σ, hs | .str, _, x, w, h, σ, hs => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    rw [embedV] at h; simp only [Option.some.injEq] at h; subst h; trivial
  | .dsl k a, hx, x, w, h, σ, hs => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at hx; subst hx
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs
    rw [embedV] at h; simp only [Option.some.injEq] at h; subst h; trivial
  | .id, _, x, w, h, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    simp only [LayoutTypes.datatype?, Option.some.injEq] at hD1; subst hD1
    rw [embedV] at h; simp only [hf, Option.map_some, Option.some.injEq] at h; subst h
    cases x with
    | fresh s i => exact inSort_ctor hD2 rfl (by simp [Val.InSorts, Val.InSort])
    | named s => exact inSort_ctor hD2 rfl (by simp [Val.InSorts, Val.InSort])
  | .adt i a, hx, x, w, h, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    rw [embedV] at h; simp only [hf] at h
    rcases datatype_adt hD1 with ⟨he, -⟩ | ⟨fss, -, hfss, rfl⟩
    · exact nomatch (he ▸ Adt.toAlts x : Ty.alts T [])
    · obtain ⟨j, vals, ss, rfl, hss, hin⟩ := embedAltsMem_inSort d 0 _ _
        (fun _ _ t _ ht y z hz σ hσ => embedV_inSort hd t ht y z hz σ hσ) (by simpa using hx) _ w h fss hfss
      exact inSort_ctor hD2 (by simpa using hss) hin
  | .tuple ts, hx, x, w, h, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hD1
    obtain ⟨ss, hss, rfl⟩ := hD1
    rw [embedV] at h; simp only [hf] at h
    obtain ⟨vals, hv, rfl⟩ := map_some.1 h
    exact inSort_ctor hD2 rfl (embedsMem_inSorts ts _ (fun t _ ht y z hz σ hσ => embedV_inSort hd t ht y z hz σ hσ)
      (by simpa using hx) x vals hv ss hss)
  | .bag t, hx, xs, w, h, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := coll_dts (item := [t]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨s, hs', _, rfl, rfl⟩ := hss
    have hxt : t.isStructureFree T = true := by simpa using hx
    rw [embedV] at h; simp only [LayoutTypes.coll?_of hf hft] at h
    obtain ⟨sv, h1, rfl⟩ := map_some.1 h
    obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
    refine inSort_slots (by rw [(occupied_fill n _ zs sv hsv).2]; exact hD) hT fun p hp => ?_
    rcases fill_mem hsv hp with hz | hz
    · obtain ⟨y, -, hy⟩ := forall2_mem_right (mapM_forall2 hzs) _ hz
      obtain ⟨z, hz', hz2⟩ := map_some.1 hy
      rw [← hz2]
      exact ⟨embedV_inSort hd t hxt y z hz' s hs', trivial⟩
    · rw [hz]; exact ⟨intoSort_inSort hd t hxt _ s hs', trivial⟩
  | .list t, hx, xs, w, h, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := coll_dts (item := [t]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨s, hs', _, rfl, rfl⟩ := hss
    have hxt : t.isStructureFree T = true := by simpa using hx
    rw [embedV] at h; simp only [LayoutTypes.coll?_of hf hft] at h
    obtain ⟨sv, h1, rfl⟩ := map_some.1 h
    obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
    refine inSort_slots (by rw [(occupied_fill n _ zs sv hsv).2]; exact hD) hT fun p hp => ?_
    rcases fill_mem hsv hp with hz | hz
    · obtain ⟨y, -, hy⟩ := forall2_mem_right (mapM_forall2 hzs) _ hz
      obtain ⟨z, hz', hz2⟩ := map_some.1 hy
      rw [← hz2]
      exact ⟨embedV_inSort hd t hxt y z hz' s hs', trivial⟩
    · rw [hz]; exact ⟨intoSort_inSort hd t hxt _ s hs', trivial⟩
  | .table k v, hx, x, w, h, σ, hs => by
    obtain ⟨d, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := coll_dts (item := [k, v]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hss
    obtain ⟨sk, hsk, _, ⟨sv', hsv', _, rfl, rfl⟩, rfl⟩ := hss
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at hx
    rw [embedV] at h; simp only [LayoutTypes.coll?_of hf hft] at h
    obtain ⟨sv, h1, rfl⟩ := map_some.1 h
    obtain ⟨zs, hzs, hsv⟩ := bind_some.1 h1
    refine inSort_slots (by rw [(occupied_fill n _ zs sv hsv).2]; exact hD) hT fun p hp => ?_
    rcases fill_mem hsv hp with hz | hz
    · obtain ⟨e, -, he⟩ := forall2_mem_right (mapM_forall2 hzs) _ hz
      obtain ⟨a, ha, he⟩ := bind_some.1 he
      obtain ⟨b, hb, he⟩ := map_some.1 he
      rw [← he]
      exact ⟨embedV_inSort hd k hx.1 _ a ha sk hsk, embedV_inSort hd v hx.2 _ b hb sv' hsv', trivial⟩
    · rw [hz]; exact ⟨intoSort_inSort hd k hx.1 _ sk hsk, intoSort_inSort hd v hx.2 _ sv' hsv', trivial⟩
  | .fn .., _, _, w, h, _, _ | .param _, _, _, w, h, _, _ => by simp [embedV] at h
termination_by t => t.size T

theorem embedV_inTypeSort {t : Ty} {x : t.den T} {w : Val} (h : embedV L t x = some w) : InTypeSort (T := T) L t w :=
  fun hx _ σ hd hs => embedV_inSort hd t hx x w h σ hs

end

theorem fixSlots_map (fix : List Val → List Val) (dt : Nat) : (sv : List (Bool × List Val)) →
    fixSlots fix sv.length (sv.map fun (b, vs) => .ctor dt 0 (.bool b :: vs)) = sv.map fun p => (p.1, fix p.2)
  | [] => rfl
  | p :: sv => by simp [fixSlots, fixSlots_map fix dt sv]

theorem intoSort_slots {fix : List Val → List Val} {d dt n : Nat} {sv : List (Bool × List Val)} (hn : sv.length = n) :
    slotsVal d dt (fixSlots fix n (slotsVal d dt sv).args) = slotsVal d dt (sv.map fun p => (p.1, fix p.2)) := by
  subst hn; simp only [slotsVal, Val.args]; rw [fixSlots_map]

set_option linter.tazuna.silentDefault false in

theorem collView_fix {fix : List Val → List Val} {d dt n w : Nat} {v : Val} {sv : List (Bool × List Val)}
    (h : collView d dt n w v = some sv) (hf : ∀ vs, (fix vs).length = w) :
    collView d dt n w (slotsVal d dt (fixSlots fix n v.args)) = some (sv.map fun p => (p.1, fix p.2)) := by
  obtain ⟨rfl, hn, -⟩ := collView_eq h
  rw [intoSort_slots hn, ← hn]
  have := collView_slots (d := d) (dt := dt) (w := w) (sv.map fun p => (p.1, fix p.2)) fun p hp => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; exact hf _
  simpa using this

theorem intoSortsMem_sorted : (ts : List Ty) → (f : (t : Ty) → t ∈ ts → Val → Val) →
    (r : (t : Ty) → t ∈ ts → Val → Prop) → (∀ t (ht : t ∈ ts) w, r t ht w → r t ht (f t ht w)) →
    (vals : List Val) → SortedVsMem ts vals r → SortedVsMem ts (intoSortsMem ts vals f) r
  | [], _, _, _, [], _ => trivial
  | t :: ts, _, _, ih, w :: ws, ⟨h1, h2⟩ =>
    ⟨ih t List.mem_cons_self w h1, intoSortsMem_sorted ts _ _ (fun u hu => ih u (List.mem_cons_of_mem _ hu)) ws h2⟩
  | [], _, _, _, _ :: _, h | _ :: _, _, _, _, [], h => h.elim

theorem intoSortAltsMem_sortedAlts (d : Nat) : (j : Nat) → (vs : List (Alt Ty)) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Val) →
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Prop) →
    (∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) w, r a ha t ht w → r a ha t ht (f a ha t ht w)) →
    (w : Val) → SortedAltsMem d j vs w r →
    vs ≠ [] → ∃ k vals, w = .ctor d k vals ∧ j ≤ k ∧ k < j + vs.length ∧
      SortedAltsMem d j vs (.ctor d k (intoSortAltsMem vs (k - j) vals f)) r
  | _, [], _, _, _, _, _, h => absurd rfl h
  | j, a :: vs, f, r, ih, _, ⟨k, vals, rfl, h⟩, _ => by
    rcases h with ⟨rfl, h⟩ | ⟨hne, h⟩
    · refine ⟨k, vals, rfl, Nat.le_refl k, by simp, ?_⟩
      simp only [Nat.sub_self, intoSortAltsMem]
      exact ⟨k, _, rfl, .inl ⟨rfl, intoSortsMem_sorted a.tys _ _ (ih a List.mem_cons_self) vals h⟩⟩
    · cases vs with
      | nil => exact absurd h.1 (by omega)
      | cons a' vs' =>
        obtain ⟨k', vals', e, hj, hk, h'⟩ := intoSortAltsMem_sortedAlts d (j + 1) (a' :: vs') _ _
          (fun b hb => ih b (List.mem_cons_of_mem _ hb)) _ h (by simp)
        cases e
        refine ⟨k, vals, rfl, by omega, by simp only [List.length_cons] at hk ⊢; omega, ?_⟩
        have e : k - j = (k - (j + 1)) + 1 := by omega
        rw [e]
        exact ⟨k, _, rfl, .inr ⟨hne, h'⟩⟩

theorem adt_sorted (d : Nat) (vs : List (Alt Ty)) (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Val)
    (r : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → Val → Prop)
    (ih : ∀ a (ha : a ∈ vs) t (ht : t ∈ a.tys) w, r a ha t ht w → r a ha t ht (f a ha t ht w))
    (w : Val) : SortedAltsMem d 0 vs w r →
    SortedAltsMem d 0 vs (match w with
      | .ctor _ k vals => if k < vs.length then .ctor d k (intoSortAltsMem vs k vals f)
        else .ctor d 0 (intoSortAltsMem vs 0 [] f)
      | _ => .ctor d 0 (intoSortAltsMem vs 0 [] f)) r := by
  intro h
  match vs, f, r, ih, h with
  | [], _, _, _, h =>
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, by simp [intoSortAltsMem]⟩
  | a :: vs, f, r, ih, h =>
    obtain ⟨k, vals, rfl, -, hk, h'⟩ := intoSortAltsMem_sortedAlts d 0 (a :: vs) f r ih w h (by simp)
    simp only [Nat.zero_add] at hk
    simp only [hk, ite_true]
    simpa using h'

set_option linter.tazuna.silentDefault false in
theorem intoSort_sorted : (t : Ty) → (w : Val) → Sorted L T t w → Sorted L T t (intoSort L T t w)
  | .int, _, h | .point _, _, h | .span, _, h => by
    rw [Sorted] at h ⊢; obtain ⟨n, rfl⟩ := h; rw [intoSort]; exact ⟨n, rfl⟩
  | .bool, _, h => by rw [Sorted] at h ⊢; obtain ⟨b, rfl⟩ := h; rw [intoSort]; exact ⟨b, rfl⟩
  | .str, _, h => by rw [Sorted] at h ⊢; obtain ⟨s, rfl⟩ := h; rw [intoSort]; exact ⟨s, rfl⟩
  | .id, _, h => by
    rw [Sorted] at h ⊢
    obtain ⟨d, n, hf, h⟩ := h
    refine ⟨d, n, hf, ?_⟩
    rcases h with ⟨m, i, rfl⟩ | ⟨s, rfl⟩
    · exact .inl ⟨m, i, by rw [intoSort]; simp [hf]⟩
    · exact .inr ⟨s, by rw [intoSort]; simp [hf]⟩
  | .adt i a, w, h => by
    rw [Sorted] at h ⊢
    obtain ⟨d, n, hf, h⟩ := h
    refine ⟨d, n, hf, ?_⟩
    rw [intoSort]; simp only [hf]
    exact adt_sorted d _ _ _ (fun _ _ t _ z hz => intoSort_sorted t z hz) w h
  | .tuple ts, _, h => by
    rw [Sorted] at h ⊢
    obtain ⟨d, n, vals, hf, rfl, h⟩ := h
    refine ⟨d, n, intoSortsMem ts vals (fun t _ z => intoSort L T t z), hf, by rw [intoSort]; simp [hf, Val.args], ?_⟩
    exact intoSortsMem_sorted ts _ _ (fun t _ z hz => intoSort_sorted t z hz) vals h
  | .bag t, w, h => by
    rw [Sorted] at h ⊢
    obtain ⟨d, n, dt, sv, hl, hc, h⟩ := h
    refine ⟨d, n, dt, sv.map fun p => (p.1, [intoSort L T t (p.2.headD default)]), hl, ?_, fun p hp' hb z hz => ?_⟩
    · rw [intoSort]; simp only [hl]
      exact collView_fix (fix := fun zs => [intoSort L T t (zs.headD default)]) hc (fun _ => rfl)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨-, -, hw⟩ := collView_eq hc
      match hq2 : q.2, hw q hq with
      | [z'], _ =>
        simp only [hq2, List.headD_cons, List.cons.injEq, and_true] at hz
        subst hz
        exact intoSort_sorted t z' (h q hq hb z' hq2)
  | .list t, w, h => by
    rw [Sorted] at h ⊢
    obtain ⟨d, n, dt, sv, hl, hc, h⟩ := h
    refine ⟨d, n, dt, sv.map fun p => (p.1, [intoSort L T t (p.2.headD default)]), hl, ?_, fun p hp' hb z hz => ?_⟩
    · rw [intoSort]; simp only [hl]
      exact collView_fix (fix := fun zs => [intoSort L T t (zs.headD default)]) hc (fun _ => rfl)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨-, -, hw⟩ := collView_eq hc
      match hq2 : q.2, hw q hq with
      | [z'], _ =>
        simp only [hq2, List.headD_cons, List.cons.injEq, and_true] at hz
        subst hz
        exact intoSort_sorted t z' (h q hq hb z' hq2)
  | .table k v, w, h => by
    rw [Sorted] at h ⊢
    obtain ⟨d, n, dt, sv, hl, hc, h⟩ := h
    refine ⟨d, n, dt, sv.map fun p => (p.1, [intoSort L T k (p.2.headD default), intoSort L T v (p.2.tail.headD default)]),
      hl, ?_, fun p hp' hb zk zv hz => ?_⟩
    · rw [intoSort]; simp only [hl]
      exact collView_fix (fix := fun zs => [intoSort L T k (zs.headD default), intoSort L T v (zs.tail.headD default)]) hc
        (fun _ => rfl)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨-, -, hw⟩ := collView_eq hc
      match hq2 : q.2, hw q hq with
      | [zk', zv'], _ =>
        simp only [hq2, List.headD_cons, List.tail_cons, List.cons.injEq, and_true] at hz
        obtain ⟨rfl, rfl⟩ := hz
        obtain ⟨h1, h2⟩ := h q hq hb zk' zv' hq2
        exact ⟨intoSort_sorted k zk' h1, intoSort_sorted v zv' h2⟩
  | .dsl k a, w, h => by
    cases k
    case fresh => rw [Sorted] at h ⊢; obtain ⟨n, rfl⟩ := h; rw [intoSort]; exact ⟨n, rfl⟩
    all_goals simp [Sorted] at h
  | .fn .., _, h | .param _, _, h => by simp [Sorted] at h
termination_by t => t.size T

theorem intoSorts_sorted (ts : List Ty) (vals : List Val) (h : SortedVs L T ts vals) :
    SortedVs L T ts (intoSorts L T ts vals) :=
  intoSortsMem_sorted ts _ _ (fun t _ z hz => intoSort_sorted t z hz) vals h

theorem Sorted_int (n : Int) : Sorted L T .int (.int n) := by
  simp only [Sorted]; exact ⟨n, rfl⟩

theorem inTypeSort_int {t : Ty} {n : Int} (h : Sorted L T t (.int n)) : InTypeSort (T := T) L t (.int n) := by
  intro _ _ σ _ hs
  cases t with
  | int | point _ | span => simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs; trivial
  | dsl k a =>
    cases k
    case fresh => simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs; trivial
    all_goals simp [Sorted] at h
  | adt i a =>
    rw [Sorted] at h
    obtain ⟨d, _, -, h⟩ := h
    have no : ∀ (vs : List (Alt Ty)) r, ¬ SortedAltsMem d 0 vs (.int n) r := fun vs r h => by
      cases vs <;> simp [SortedAltsMem] at h
    exact (no _ _ h).elim
  | str | bool => simp [Sorted] at h
  | id => rw [Sorted] at h; simp at h
  | tuple ts => rw [Sorted] at h; simp at h
  | bag u | list u => rw [Sorted] at h; simp [collView] at h
  | table k u => rw [Sorted] at h; simp [collView] at h
  | fn ps r | param k => simp [Sorted] at h

/-! ### Sorts under a pushed table

Pushing a declaration changes only the datatype of a type that names it (`datatype?_push`), so a value in the sort of a
type within the table before the push is in it after (`inSort_push`). -/

theorem datatype?_push (d : CheckedDecl T.has) {t : Ty} (h : t.within T.has = true) (n : Nat) :
    L.datatype? L.requests.fields (T.push d) (t, n) = L.datatype? L.requests.fields T (t, n) := by
  cases t with
  | adt i a => simp only [LayoutTypes.datatype?, TypeDecl.altsAt_push d (Ty.within_adt.1 h).1 a]
  | dsl k args => cases k <;> (try rcases args with _ | ⟨e, _ | _⟩) <;> rfl
  | _ => rfl

theorem datatype?_pull (d : CheckedDecl T.has) (t : Ty) (n : Nat) :
    (L.datatype? L.requests.fields (T.push d) (t, n)).isSome = true → (L.datatype? L.requests.fields T (t, n)).isSome = true := by
  cases t with
  | adt i a =>
    rcases TypeDecl.altsAt_pull (T := T) d i a with e | e
    · simp only [LayoutTypes.datatype?, e]; exact id
    · intro _; simp only [LayoutTypes.datatype?, e]; rfl
  | dsl k args => cases k <;> (try rcases args with _ | ⟨e, _ | _⟩) <;> exact id
  | _ => exact id

theorem datatypes?_pull (d : CheckedDecl T.has) {dts' : List Datatype} (h : L.datatypes? (T.push d) = some dts') :
    ∃ dts, L.datatypes? T = some dts := by
  have hall := mapM_isSome (L.datatype? L.requests.fields (T.push d)) L.types
  rw [show L.types.mapM (L.datatype? L.requests.fields (T.push d)) = L.datatypes? (T.push d) from rfl, h] at hall
  have hs : (L.datatypes? T).isSome = true := by
    rw [show L.datatypes? T = L.types.mapM (L.datatype? L.requests.fields T) from rfl, mapM_isSome, List.all_eq_true]
    intro x hx
    exact datatype?_pull d x.1 x.2 (List.all_eq_true.1 hall.symm x hx)
  exact Option.isSome_iff_exists.1 hs

theorem inSorts_imp {dts' : List Datatype} : {fs : List SmtSort} → {vs : List Val} →
    (∀ s ∈ fs, ∀ w, Val.InSort dts s w → Val.InSort dts' s w) → Val.InSorts dts fs vs → Val.InSorts dts' fs vs
  | [], [], _, _ => trivial
  | s :: fs, w :: vs, h, hv => by
    simp only [Val.InSorts] at hv ⊢
    exact ⟨h s List.mem_cons_self w hv.1, inSorts_imp (fun s hs => h s (List.mem_cons_of_mem _ hs)) hv.2⟩
  | [], _ :: _, _, hv | _ :: _, [], _, hv => by simp [Val.InSorts] at hv

theorem inSort_prim {dts' : List Datatype} {s : SmtSort} (hs : ∀ i, s ≠ .dt i) {w : Val} (h : Val.InSort dts s w) :
    Val.InSort dts' s w := by
  cases s with
  | dt i => exact absurd rfl (hs i)
  | _ => cases w <;> simp_all [Val.InSort]

theorem inSort_dt_congr {dts' : List Datatype} {i : Nat} {D : Datatype} (hD : dts[i]? = some D)
    (hD' : dts'[i]? = some D) (hf : ∀ (k : Nat) (fs : List SmtSort), D.ctors[k]? = some fs → ∀ s ∈ fs, ∀ w, Val.InSort dts s w → Val.InSort dts' s w)
    {w : Val} (h : Val.InSort dts (.dt i) w) : Val.InSort dts' (.dt i) w := by
  cases w with
  | ctor e k vs =>
    simp only [Val.InSort, hD, hD', Option.bind_some] at h ⊢
    obtain ⟨rfl, fs, hfs, hin⟩ := h
    exact ⟨rfl, fs, hfs, inSorts_imp (hf k fs hfs) hin⟩
  | _ => simp [Val.InSort] at h

theorem find_datatype_push (d : CheckedDecl T.has) {dts' : List Datatype} (hd : L.datatypes? T = some dts)
    (hd' : L.datatypes? (T.push d) = some dts') {t : Ty} (hw : t.within T.has = true) {i n : Nat}
    (hf : L.find? t = some (i, n)) : ∃ D, L.datatype? L.requests.fields T (t, n) = some D ∧ dts[i]? = some D ∧ dts'[i]? = some D := by
  obtain ⟨D, hD1, hD2⟩ := find_datatype hd hf
  obtain ⟨D', hD1', hD2'⟩ := find_datatype hd' hf
  rw [datatype?_push d hw, hD1] at hD1'
  cases hD1'
  exact ⟨D, hD1, hD2, hD2'⟩

theorem mem_mapM_sort {ts : List Ty} {ss : List SmtSort} (h : ts.mapM L.sort? = some ss) {s : SmtSort} (hs : s ∈ ss) :
    ∃ t ∈ ts, L.sort? t = some s :=
  forall2_mem_right (mapM_forall2 h) s hs

theorem inSort_push (d : CheckedDecl T.has) {dts' : List Datatype} (hd : L.datatypes? T = some dts)
    (hd' : L.datatypes? (T.push d) = some dts') : (t : Ty) → t.within T.has = true → t.isStructureFree T = true →
    (σ : SmtSort) → L.sort? t = some σ → (w : Val) → Val.InSort dts σ w → Val.InSort dts' σ w
  | .int, _, _, σ, hs, _, h | .point _, _, _, σ, hs, _, h | .span, _, _, σ, hs, _, h
  | .bool, _, _, σ, hs, _, h | .str, _, _, σ, hs, _, h => by
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs; exact inSort_prim (by simp) h
  | .dsl k a, _, hx, σ, hs, _, h => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at hx; subst hx
    simp only [LayoutTypes.sort?, Option.some.injEq] at hs; subst hs; exact inSort_prim (by simp) h
  | .id, hw, _, σ, hs, _, h => by
    obtain ⟨i, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2, hD2'⟩ := find_datatype_push d hd hd' hw hf
    simp only [LayoutTypes.datatype?, Option.some.injEq] at hD1; subst hD1
    refine inSort_dt_congr hD2 hD2' (fun k fs hk s hs w => inSort_prim ?_) h
    cases k with
    | zero => simp at hk; subst hk; simp at hs; rcases hs with rfl | rfl <;> simp
    | succ k => cases k <;> simp at hk; subst hk; simp at hs; subst hs; simp
  | .tuple ts, hw, hx, σ, hs, _, h => by
    obtain ⟨i, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2, hD2'⟩ := find_datatype_push d hd hd' hw hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hD1
    obtain ⟨ss, hss, rfl⟩ := hD1
    refine inSort_dt_congr hD2 hD2' (fun k fs hk s hs w hin => ?_) h
    cases k <;> simp at hk; subst hk
    obtain ⟨t, ht, hst⟩ := mem_mapM_sort hss hs
    exact inSort_push d hd hd' t (Ty.within_tuple.1 hw t ht) (Ty.isStructureFrees_iff.1 (by simpa using hx) t ht) s hst w hin
  | .adt i a, hw, hx, σ, hs, _, h => by
    obtain ⟨e, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, hD2, hD2'⟩ := find_datatype_push d hd hd' hw hf
    refine inSort_dt_congr hD2 hD2' (fun k fs hk s hs w hin => ?_) h
    rcases datatype_adt hD1 with ⟨-, rfl⟩ | ⟨fss, -, hfss, rfl⟩
    · cases k <;> simp at hk; subst hk; cases hs
    · obtain ⟨v, hv, hvs⟩ := forall2_mem_right (mapM_forall2 hfss) fs (List.mem_of_getElem? hk)
      obtain ⟨t, ht, hst⟩ := mem_mapM_sort hvs hs
      exact inSort_push d hd hd' t (TypeDecl.altsAt_within (Ty.within_adt.1 hw).2 v hv t ht)
        (Ty.isStructureFree_adt_iff.1 hx v hv t ht) s hst w hin
  | .bag t, hw, hx, σ, hs, _, h | .list t, hw, hx, σ, hs, _, h => by
    obtain ⟨e, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := fun (T' : TypeTable) (dts : List Datatype) (hd : L.datatypes? T' = some dts) =>
      coll_dts (T := T') (item := [t]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := hdt T dts hd
    obtain ⟨dt', m', ss', hft', hss', hD', hT'⟩ := hdt (T.push d) dts' hd'
    rw [hft] at hft'; cases hft'; rw [hss] at hss'; cases hss'
    refine inSort_dt_congr hD hD' (fun k fs hk s hs w hin => ?_) h
    cases k <;> simp at hk; subst hk
    obtain ⟨-, rfl⟩ := List.mem_replicate.1 hs
    refine inSort_dt_congr hT hT' (fun k fs hk s hs w hin => ?_) hin
    cases k <;> simp at hk; subst hk
    rcases List.mem_cons.1 hs with rfl | hs
    · exact inSort_prim (by simp) hin
    · obtain ⟨u, hu, hsu⟩ := mem_mapM_sort hss hs
      simp only [List.mem_singleton] at hu; subst hu
      exact inSort_push d hd hd' u (by simpa using hw) (by simpa using hx) s hsu w hin
  | .table k v, hw, hx, σ, hs, _, h => by
    obtain ⟨e, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := fun (T' : TypeTable) (dts : List Datatype) (hd : L.datatypes? T' = some dts) =>
      coll_dts (T := T') (item := [k, v]) hd hf fun D h => by
      simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      obtain ⟨s, hs, rfl⟩ := h; exact ⟨s, hs, rfl⟩
    obtain ⟨dt, m, ss, hft, hss, hD, hT⟩ := hdt T dts hd
    obtain ⟨dt', m', ss', hft', hss', hD', hT'⟩ := hdt (T.push d) dts' hd'
    rw [hft] at hft'; cases hft'; rw [hss] at hss'; cases hss'
    have hw' := Ty.within_table.1 hw
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at hx
    refine inSort_dt_congr hD hD' (fun j fs hj s hs w hin => ?_) h
    cases j <;> simp at hj; subst hj
    obtain ⟨-, rfl⟩ := List.mem_replicate.1 hs
    refine inSort_dt_congr hT hT' (fun j fs hj s hs w hin => ?_) hin
    cases j <;> simp at hj; subst hj
    rcases List.mem_cons.1 hs with rfl | hs
    · exact inSort_prim (by simp) hin
    · obtain ⟨u, hu, hsu⟩ := mem_mapM_sort hss hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact inSort_push d hd hd' u hw'.1 hx.1 s hsu w hin
      · exact inSort_push d hd hd' u hw'.2 hx.2 s hsu w hin
  | .fn .., _, _, σ, hs, _, _ | .param _, _, _, σ, hs, _, _ => by
    obtain ⟨i, n, hf, rfl⟩ := sort?_dt hs (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨D, hD1, -⟩ := find_datatype hd hf
    simp [LayoutTypes.datatype?] at hD1
termination_by t => t.size T

/-- `InTypeSort` of a type within `T` holds under `T.push d`. -/
theorem inTypeSort_push (d : CheckedDecl T.has) {t : Ty} (hw : t.within T.has = true) {w : Val}
    (h : InTypeSort (T := T) L t w) : InTypeSort (T := T.push d) L t w := by
  intro hx dts' σ hd' hs
  obtain ⟨dts, hd⟩ := datatypes?_pull d hd'
  have hx' : t.isStructureFree T = true := Ty.isStructureFree_pull (d := d) t hx
  exact inSort_push d hd hd' t hw hx' σ hs w (h hx' dts σ hd hs)

end

end Tazuna.Smt
