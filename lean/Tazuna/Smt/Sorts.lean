import Tazuna.Smt.Cti
import Tazuna.Smt.InternalDispatch
import Tazuna.Smt.Names
import Tazuna.Smt.CodeInjective
import Tazuna.Smt.Fire
import Tazuna.Smt.Decide
import Tazuna.Smt.Unsat
import Tazuna.Smt.Cover
import Tazuna.Smt.Unsat
import Tazuna.Smt.LayoutCovers

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {S : Signatures} {L : Layout S}

theorem datatype_of_find {dts : List Datatype} (hd : L.datatypes? T = some dts) {t : Ty} {x : Nat × Nat}
    (h : L.find? t = some x) : (L.datatype? L.requests.fields T (t, x.2)).isSome = true := by
  simp only [LayoutTypes.find?_eq, Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, rfl⟩ := h
  have hu := eq_of_same (by simpa using List.find?_some hfind)
  subst hu
  have hall := mapM_isSome (L.datatype? L.requests.fields T) L.types
  rw [show L.types.mapM (L.datatype? L.requests.fields T) = L.datatypes? T from rfl, hd] at hall
  exact List.all_eq_true.1 hall.symm _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hfind))

theorem sort?_found {t : Ty} (h : (L.sort? t).isSome = true) (hp : ∀ u, t ≠ .dsl .fresh u) (hi : t ≠ .int)
    (hdt : ∀ u, t ≠ .point u) (hs : t ≠ .str) (hb : t ≠ .bool) (hsp : t ≠ .span := by simp)
    (hr : ∀ u, t ≠ .dsl .rule u := by simp) : ∃ x, L.find? t = some x := by
  simp only [LayoutTypes.sort?, Ty.primSort?_none hi hdt hs hp hb hsp hr, Option.isSome_map] at h
  exact Option.isSome_iff_exists.1 h

theorem slotsView_free (dt : Nat) (zs : List Val) : (n : Nat) →
    slotsView dt zs.length (List.replicate n (.ctor dt 0 (.bool false :: zs))) = some (List.replicate n (false, zs))
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, slotsView, slotsView_free dt zs n]

theorem collView_free (d dt n : Nat) (zs : List Val) :
    collView d dt n zs.length (.ctor d 0 (List.replicate n (.ctor dt 0 (.bool false :: zs)))) =
      some (List.replicate n (false, zs)) := by
  simp [collView, slotsView_free]

theorem free_occupied {zs : List Val} {n : Nat} {p : Bool × List Val} (hp : p ∈ List.replicate n (false, zs))
    (h : p.1 = true) : False := by
  rw [(List.eq_of_mem_replicate hp)] at h
  cases h

variable {dts : List Datatype}

theorem sortedVsMem_exists : (ts : List Ty) → (r : (t : Ty) → t ∈ ts → Val → Prop) → (∀ t ht, ∃ w, r t ht w) →
    ∃ ws, SortedVsMem ts ws r
  | [], _, _ => ⟨[], by simp only [SortedVsMem]⟩
  | t :: ts, r, h => by
    obtain ⟨w, hw⟩ := h t List.mem_cons_self
    obtain ⟨ws, hws⟩ := sortedVsMem_exists ts (fun u hu => r u (List.mem_cons_of_mem _ hu))
      fun u hu => h u (List.mem_cons_of_mem _ hu)
    exact ⟨w :: ws, by simp only [SortedVsMem]; exact ⟨hw, hws⟩⟩

theorem sorted_exists (hd : L.datatypes? T = some dts) : (t : Ty) → (L.sort? t).isSome = true → t.isStructureFree T = true →
    ∃ w, Sorted L T t w
  | .int, _, _ | .point _, _, _ | .span, _, _ => ⟨.int 0, by simp only [Sorted]; exact ⟨0, rfl⟩⟩
  | .bool, _, _ => ⟨.bool false, by simp only [Sorted]; exact ⟨false, rfl⟩⟩
  | .str, _, _ => ⟨.str default, by simp only [Sorted]; exact ⟨default, rfl⟩⟩
  | .dsl k a, _, hx => by
    obtain rfl := sorted_dsl_isStructureFree hx
    exact ⟨.int 0, by simp only [Sorted]; exact ⟨0, rfl⟩⟩
  | .id, hs, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    exact ⟨.ctor d 1 [.str default], by simp only [Sorted]; exact ⟨d, n, hf, .inr ⟨default, rfl⟩⟩⟩
  | .adt i a, hs, hx => by
    obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := datatype_of_find hd hf
    cases hv : TypeDecl.altsAt T i a with
    | nil => exact ⟨.ctor d 0 [], by simp only [Sorted]; rw [hv]; exact ⟨d, n, hf, by simp [SortedAltsMem]⟩⟩
    | cons alt rest =>
      have halt : alt ∈ TypeDecl.altsAt T i a := hv ▸ List.mem_cons_self
      simp only [LayoutTypes.datatype?, hv, Option.pure_def, Option.bind_eq_bind, List.mapM_cons, Option.isSome_bind] at hdt
      have hsrts := (mapM_isSome_iff _ _).1 (Option.isSome_of_isSome_bind hdt)
      obtain ⟨ws, hws⟩ := sortedVsMem_exists alt.tys (fun t _ z => Sorted L T t z) fun t ht =>
        sorted_exists hd t (hsrts t ht) (Ty.isStructureFree_adt_iff.1 hx alt halt t ht)
      exact ⟨.ctor d 0 ws, by
        simp only [Sorted]; rw [hv]
        exact ⟨d, n, hf, by simp only [SortedAltsMem]; exact ⟨0, ws, rfl, .inl ⟨rfl, hws⟩⟩⟩⟩
  | .tuple ts, hs, hx => by
    obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := datatype_of_find hd hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.isSome_bind] at hdt
    have hsrts := (mapM_isSome_iff _ _).1 (by simpa using hdt)
    obtain ⟨ws, hws⟩ := sortedVsMem_exists ts (fun t _ z => Sorted L T t z) fun t ht =>
      sorted_exists hd t (hsrts t ht) (Ty.isStructureFrees_iff.1 (by simpa using hx) t ht)
    exact ⟨.ctor d 0 ws, by simp only [Sorted]; exact ⟨d, n, ws, hf, rfl, hws⟩⟩
  | .bag t, hs, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := datatype_of_find hd hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.isSome_bind] at hdt
    obtain ⟨⟨dt, m⟩, hft⟩ := sort?_found (t := .tuple [Ty.bool, t]) (by simpa using hdt) (by simp) (by simp) (by simp)
      (by simp) (by simp)
    exact ⟨_, by simp only [Sorted]; exact ⟨d, n, dt, _, LayoutTypes.coll?_of hf hft, collView_free d dt n [.int 0],
      fun _ hp h => (free_occupied hp h).elim⟩⟩
  | .list t, hs, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := datatype_of_find hd hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.isSome_bind] at hdt
    obtain ⟨⟨dt, m⟩, hft⟩ := sort?_found (t := .tuple [Ty.bool, t]) (by simpa using hdt) (by simp) (by simp) (by simp)
      (by simp) (by simp)
    exact ⟨_, by simp only [Sorted]; exact ⟨d, n, dt, _, LayoutTypes.coll?_of hf hft, collView_free d dt n [.int 0],
      fun _ hp h => (free_occupied hp h).elim⟩⟩
  | .table k v, hs, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    have hdt := datatype_of_find hd hf
    simp only [LayoutTypes.datatype?, Option.pure_def, Option.bind_eq_bind, Option.isSome_bind] at hdt
    obtain ⟨⟨dt, m⟩, hft⟩ := sort?_found (t := .tuple [Ty.bool, k, v]) (by simpa using hdt) (by simp) (by simp)
      (by simp) (by simp) (by simp)
    exact ⟨_, by simp only [Sorted]; exact ⟨d, n, dt, _, LayoutTypes.coll?_of hf hft, collView_free d dt n [.int 0, .int 0],
      fun _ hp h => (free_occupied hp h).elim⟩⟩
  | .fn .., hs, _ | .param _, hs, _ => by
    obtain ⟨x, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
    have := datatype_of_find hd hf
    simp [LayoutTypes.datatype?] at this
termination_by t => t.size T

theorem sortedVs_exists (hd : L.datatypes? T = some dts) (ts : List Ty) (hs : ∀ t ∈ ts, (L.sort? t).isSome = true)
    (hx : Ty.isStructureFrees T ts = true) : ∃ ws, SortedVs L T ts ws :=
  sortedVsMem_exists ts _ fun t ht => sorted_exists hd t (hs t ht) (Ty.isStructureFrees_iff.1 hx t ht)

theorem varSorted_exists (hL : SortedLayout L T) (hd : L.datatypes? T = some dts) {t : Ty} (hs : (L.sort? t).isSome = true)
    (ht : t.isStructureFree T = true ∨ ∃ e, t = .dsl .request [e]) :
    ∃ w, VarSorted L T t w ∧ ∀ dts' σ, L.datatypes? T = some dts' → L.sort? t = some σ → Val.InSort dts' σ w := by
  rcases ht with ht | ⟨e, rfl⟩
  · obtain ⟨w, hw⟩ := sorted_exists hd t hs ht
    exact ⟨intoSort L T t w, varSorted_of_sorted (intoSort_sorted t w hw), intoSort_inTypeSort t w ht⟩
  obtain ⟨⟨d, n⟩, hf⟩ := sort?_found hs (by simp) (by simp) (by simp) (by simp) (by simp)
  have hdt := datatype_of_find hd hf
  have hsrt : ∀ σ, L.sort? (.dsl .request [e]) = some σ → σ = .dt d := fun σ h => by
    obtain ⟨d', n', hf', rfl⟩ := sort?_dt h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    rw [hf] at hf'; cases hf'; rfl
  cases hfs : L.requests.fields e with
  | nil =>
    refine ⟨.ctor d 0 [], ⟨d, n, 0, [], hf, rfl, .inr ⟨hfs, rfl, rfl⟩⟩, fun dts' σ hd' hσ => ?_⟩
    rw [hsrt σ hσ]
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd' hf
    simp only [LayoutTypes.datatype?, hfs, Option.some.injEq] at hD1; subst hD1
    exact inSort_ctor hD2 rfl trivial
  | cons fs rest =>
    simp only [LayoutTypes.datatype?, hfs, Option.pure_def, Option.bind_eq_bind, List.mapM_cons] at hdt
    have hsrts := (mapM_isSome_iff _ _).1 (Option.isSome_of_isSome_bind (Option.isSome_of_isSome_bind hdt))
    have hStructureFree := (requestFields_sorted hL (e := e) (fs := fs) (by rw [hfs]; simp)).2
    have hStructureFrees : Ty.isStructureFrees T fs = true := by simpa using hStructureFree
    obtain ⟨ws, hws⟩ := sortedVs_exists hd fs hsrts hStructureFrees
    refine ⟨.ctor d 0 (intoSorts L T fs ws), ⟨d, n, 0, _, hf, rfl, .inl ⟨fs, by simp [hfs], intoSorts_sorted fs ws hws⟩⟩,
      fun dts' σ hd' hσ => ?_⟩
    rw [hsrt σ hσ]
    obtain ⟨D, hD1, hD2⟩ := find_datatype hd' hf
    simp only [LayoutTypes.datatype?, hfs, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at hD1
    obtain ⟨fss, hfss, rfl⟩ := hD1
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hfss
    obtain ⟨ss, hss, _, -, rfl⟩ := hfss
    exact inSort_ctor hD2 rfl (intoSorts_inSorts hd' fs hStructureFrees ws ss hss)

theorem sorts_inhabited (hL : SortedLayout L T) (hd : L.datatypes? T = some dts) {tys : List Ty} {vars : List SmtSort}
    (hv : tys.mapM L.sort? = some vars) (ht : ∀ t ∈ tys, t.isStructureFree T = true ∨ ∃ e, t = .dsl .request [e]) :
    SortsInhabited L T tys := by
  have hs := (mapM_isSome_iff L.sort? tys).1 (by simp [hv])
  have hw : ∀ n (h : n < tys.length), ∃ w, VarSorted L T tys[n] w ∧
      ∀ dts' σ, L.datatypes? T = some dts' → L.sort? tys[n] = some σ → Val.InSort dts' σ w := fun n h =>
    varSorted_exists hL hd (hs _ (List.getElem_mem h)) (ht _ (List.getElem_mem h))
  refine ⟨{ coverModel L T [] with vars := fun n => if h : n < tys.length then (hw n h).choose else .bool false },
    fun n h => ?_, layoutSorted_of (fun _ h => selectorSorted_coverModel L T [] h) fun n t hn dts' σ hd' hσ => ?_⟩
  · simp only [h, dite_true]
    exact (hw n h).choose_spec.1
  · obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hn
    simp only [h, dite_true]
    exact (hw n h).choose_spec.2 dts' σ hd' hσ


theorem stepAsk_sorts {T : Program} {P : List (AnySite T)} {W : NodeRef → Prop} {L : Layout T} {v : ServiceV T}
    [Runnable v] (chk : Checked P W v) {lf : LayoutFacts v}
    (hL : SortedLayout L lf.table) {senv : ServiceEnv L v lf} (coded : StateCoded L lf) {inp : SymInput lf senv.nT} :
    SortsInhabited L lf.table (stateTys v ++ inp.tys) := by
  obtain ⟨q, hq, -, -⟩ := questions_bound (chk := chk) (coded := coded) (inp := inp) rfl
  have ht := questions_tys rfl q hq
  rw [← ht]
  refine sorts_inhabited hL (questions_dts rfl q hq) (questions_vars rfl q hq) fun t ht' => .inl ?_
  rw [ht] at ht'
  rcases List.mem_append.1 ht' with ht' | ht'
  · exact stateTys_isStructureFree lf t ht'
  · exact lf.isStructureFree_push (inp.kind.tys_within t ht') (inp.kind.tys_isStructureFree chk.callerStructureFree t ht')
end

end Tazuna.Smt
