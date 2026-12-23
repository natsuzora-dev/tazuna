import Tazuna.Smt.Step
import Tazuna.Smt.LayoutCovers

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

namespace LayoutTypes
variable {T : TypeTable} {F : Ty → List (List Ty)}

theorem sort?_isSome_le {L L' : LayoutTypes} (h : Le L L') : (t : Ty) → (L.sort? t).isSome = true → (L'.sort? t).isSome = true
  | .int, _ | .str, _ | .point _, _ | .span, _ | .bool, _ => rfl
  | .dsl .fresh _, _ => rfl
  | .tuple _, hs | .adt _ _, hs | .id, hs | .list _, hs | .bag _, hs | .table _ _, hs | .fn _ _, hs
  | .param _, hs => by simp only [sort?, Option.isSome_map] at hs ⊢; exact isSome_le h hs
  | .dsl k a, hs => by
    cases k <;> first | rfl | (simp only [sort?, Option.isSome_map] at hs ⊢; exact isSome_le h hs)

/-- What `datatype?` needs of the layout `L` to declare `t`'s datatype under the table `T`: a sort for each field. -/
def DatatypeCondition (F : Ty → List (List Ty)) (L : LayoutTypes) (T : TypeTable) : Ty → Prop
  | .tuple ts => ∀ u ∈ ts, (L.sort? u).isSome = true
  | .adt i a => ∀ fs ∈ TypeDecl.altsAt T i a, ∀ u ∈ fs.tys, (L.sort? u).isSome = true
  | .id => True
  | .bag t | .list t => (L.sort? (.tuple [Ty.bool, t])).isSome = true
  | .table k w => (L.sort? (.tuple [Ty.bool, k, w])).isSome = true
  | .dsl .request [e] => ∀ fs ∈ F e, ∀ u ∈ fs, (L.sort? u).isSome = true
  | _ => False

theorem mapM_mapM_isSome {α β : Type} (f : α → Option β) (vs : List (List α)) :
    (vs.mapM (fun fs : List α => fs.mapM f)).isSome = true ↔ ∀ fs ∈ vs, ∀ u ∈ fs, (f u).isSome = true := by
  rw [mapM_isSome_iff]; exact forall₂_congr fun fs _ => mapM_isSome_iff f fs

theorem datatype_isSome_iff (F : Ty → List (List Ty)) (L : LayoutTypes) (t : Ty) (n : Nat) :
    (L.datatype? F T (t, n)).isSome = true ↔ L.DatatypeCondition F T t := by
  cases t with
  | tuple ts =>
    simp only [datatype?, DatatypeCondition]
    rw [← mapM_isSome_iff]; cases ts.mapM L.sort? <;> simp
  | adt i a =>
    simp only [datatype?, DatatypeCondition]
    cases hv : TypeDecl.altsAt T i a with
    | nil => simp
    | cons fs vs =>
      have e : ((fs :: vs).mapM (fun a : Alt Ty => a.tys.mapM L.sort?)).isSome = true ↔
          ∀ a ∈ fs :: vs, ∀ u ∈ a.tys, (L.sort? u).isSome = true := by
        rw [mapM_isSome_iff]; exact forall₂_congr fun a _ => mapM_isSome_iff L.sort? a.tys
      rw [← e]; dsimp only; cases (fs :: vs).mapM (fun a : Alt Ty => a.tys.mapM L.sort?) <;> rfl
  | id => simp [datatype?, DatatypeCondition]
  | bag t | list t => simp only [datatype?, DatatypeCondition]; cases L.sort? (.tuple [Ty.bool, t]) <;> simp
  | table k w => simp only [datatype?, DatatypeCondition]; cases L.sort? (.tuple [Ty.bool, k, w]) <;> simp
  | dsl k a =>
    cases k <;> try (simp [datatype?, DatatypeCondition]; done)
    match a with
    | [e] =>
      simp only [datatype?, DatatypeCondition]
      split
      · rename_i h; simp [h]
      · rw [← mapM_mapM_isSome]; cases (F e).mapM (fun fs : List Ty => fs.mapM L.sort?) <;> simp
    | [] | _ :: _ :: _ => simp [datatype?, DatatypeCondition]
  | int | span | str | bool | point _ | fn | param => simp [datatype?, DatatypeCondition]

theorem datatypeCondition_le {L L' : LayoutTypes} (h : Le L L') : (t : Ty) → L.DatatypeCondition F T t → L'.DatatypeCondition F T t
  | .tuple _, c => fun u hu => sort?_isSome_le h u (c u hu)
  | .adt _ _, c => fun fs hfs u hu => sort?_isSome_le h u (c fs hfs u hu)
  | .id, c => c
  | .bag _, c | .list _, c | .table _ _, c => sort?_isSome_le h _ c
  | .dsl .request [e], c => by
    simp only [DatatypeCondition] at c ⊢; exact fun fs hfs u hu => sort?_isSome_le h u (c fs hfs u hu)
  | .int, c | .str, c | .point _, c | .fn _ _, c | .param _, c | .span, c => c.elim
  | .dsl .fresh _, c => c.elim

theorem sort?_bool (L : LayoutTypes) : (L.sort? Ty.bool).isSome = true := rfl

def DatatypesOk (F : Ty → List (List Ty)) (L : LayoutTypes) (T : TypeTable) : Prop := ∀ p ∈ L.types, L.DatatypeCondition F T p.1

theorem datatypesOk_push {L : LayoutTypes} (h : DatatypesOk F L T) (t : Ty) (n : Nat) (ht : (L.push t n).DatatypeCondition F T t) :
    DatatypesOk F (L.push t n) T := by
  intro p hp
  unfold push at hp ht ⊢
  split at hp
  · rename_i hs; simp only [hs, ↓reduceDIte] at ht ⊢; exact h p hp
  · rename_i hs
    simp only [hs, Bool.false_eq_true, ↓reduceDIte] at ht ⊢
    rcases List.mem_append.1 hp with hp | hp
    · exact datatypeCondition_le (push_le L t n |> fun hl => by unfold push at hl; simpa [hs] using hl) _ (h p hp)
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

/-- A fact of each item that later layouts keep holds of every item after the fold adds them in turn. -/
theorem foldlMem_mem {α : Type} (P : α → LayoutTypes → Prop) (hP : ∀ x L L', Le L L' → P x L → P x L') :
    (xs : List α) → (f : (x : α) → x ∈ xs → LayoutTypes → LayoutTypes) → (∀ x h L, Le L (f x h L)) →
    (∀ x (h : x ∈ xs) L, P x (f x h L)) → ∀ L, ∀ x ∈ xs, P x (foldlMem xs L f)
  | [], _, _, _, _, _, h => nomatch h
  | y :: ys, f, hle, hx, L, x, hm => by
    show P x (foldlMem ys (f y List.mem_cons_self L) fun z h => f z (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hP _ _ _ (foldlMem_le ys _ (fun z _ L => hle z _ L) _) (hx _ _ L)
    · exact foldlMem_mem P hP ys _ (fun z _ L => hle z _ L) (fun z _ L => hx z _ L) _ x hm

section
variable {slots : Ty → Nat} {dsl : LayoutTypes → Dsl → List Ty → LayoutTypes} (ok : Ty → Prop)

theorem addTyWith_sort?
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true) (L : LayoutTypes)
    (t : Ty) (hok : ok t) (ht : t.sorted T = true) : ((addTyWith slots dsl T L t).sort? t).isSome = true := by
  cases t with
  | tuple => rw [addTyWith_tuple]; exact sort?_of_find _ ht (find?_push _ _ _)
  | adt => rw [addTyWith_adt]; exact sort?_of_find _ ht (find?_push _ _ _)
  | id | list | bag | table => rw [addTyWith]; exact sort?_of_find _ ht (find?_push _ _ _)
  | dsl k a =>
    by_cases hk : ∃ e, k = .request ∧ a = [e]
    · obtain ⟨e, rfl, rfl⟩ := hk
      rw [addTyWith]; exact sort?_of_find _ ht (hdsl L e hok)
    · rw [Ty.sorted_dsl fun e he ha => hk ⟨e, he, ha⟩] at ht
      cases k <;> first | rfl | simp at ht
  | int | span | str | bool | point _ => rfl
  | fn | param => simp at ht

/-- Each of the types `ts` added in turn has a sort in the result. -/
theorem foldlMem_sort? (hd : ∀ L k a, Le L (dsl L k a))
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true)
    (L : LayoutTypes) (ts : List Ty) :
    ∀ t ∈ ts, ok t → t.sorted T = true → ((foldlMem ts L fun u _ L => addTyWith slots dsl T L u).sort? t).isSome = true :=
  foldlMem_mem (fun t L => ok t → t.sorted T = true → (L.sort? t).isSome = true)
    (fun _ _ _ h hp ho hs => sort?_isSome_le h _ (hp ho hs)) ts _ (fun u _ L => addTyWith_le hd L u)
    (fun u _ L => addTyWith_sort? ok hdsl L u) L

structure OkClosed (T : TypeTable) : Prop where
  tuple : ∀ ts, ok (.tuple ts) → ∀ t ∈ ts, ok t
  adt : ∀ i a, ok (.adt i a) → ∀ fs ∈ TypeDecl.altsAt T i a, ∀ t ∈ fs.tys, ok t
  list : ∀ t, ok (.list t) → ok t
  bag : ∀ t, ok (.bag t) → ok t
  table : ∀ k w, ok (.table k w) → ok k ∧ ok w
  fn : ∀ ps r, ok (.fn ps r) → (∀ p ∈ ps, ok p) ∧ ok r

theorem sorted_slot {t : Ty} (ht : t.sorted T = true) : (Ty.tuple [Ty.bool, t]).sorted T = true := by
  simp [ht]

theorem sorted_slot2 {k w : Ty} (hk : k.sorted T = true) (hw : w.sorted T = true) :
    (Ty.tuple [Ty.bool, k, w]).sorted T = true := by
  simp [hk, hw]

variable (hc : OkClosed ok T) (hd : ∀ L k a, Le L (dsl L k a))
  (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true)
  (hds : ∀ L k a, DatatypesOk F L T → ok (.dsl k a) → (Ty.dsl k a).sortable T = true → DatatypesOk F (dsl L k a) T)
include hc hd hdsl hds

theorem addTyWith_dts : (L : LayoutTypes) → DatatypesOk F L T → (t : Ty) → ok t → t.sortable T = true →
    DatatypesOk F (addTyWith slots dsl T L t) T
  | L, h, .tuple ts, hok, ht => by
    have hs : ∀ u ∈ ts, u.sorted T = true := by simpa [Ty.sortable, Ty.sorteds_iff] using ht
    rw [addTyWith_tuple]
    have hf := foldlMem_inv (P := (DatatypesOk F · T)) ts L _
      (fun u hu L h => addTyWith_dts L h u (hc.tuple ts hok u hu) (sortable_of_sorted u (hs u hu))) h
    exact datatypesOk_push hf _ _ fun u hu => sort?_isSome_le (push_le _ _ _) u
      (foldlMem_sort? ok hd hdsl L ts u hu (hc.tuple ts hok u hu) (hs u hu))
  | L, h, .adt i a, hok, ht => by
    have hs : ∀ v ∈ TypeDecl.altsAt T i a, ∀ u ∈ v.tys, u.sorted T = true := by simpa [Ty.sortable] using ht
    rw [addTyWith_adt]
    have hf := foldlMem_inv (P := (DatatypesOk F · T)) _ L _ (fun v hv L h =>
      foldlMem_inv (P := (DatatypesOk F · T)) v.tys L _ (fun u hu L h =>
        addTyWith_dts L h u (hc.adt i a hok v hv u hu) (sortable_of_sorted u (hs v hv u hu))) h) h
    refine datatypesOk_push hf _ _ fun v hv u hu => sort?_isSome_le (push_le _ _ _) u ?_
    exact foldlMem_mem (fun v L => ∀ u ∈ v.tys, ok u → u.sorted T = true → (L.sort? u).isSome = true)
      (fun _ _ _ h hp u hu ho hs => sort?_isSome_le h _ (hp u hu ho hs)) _ _
      (fun v _ L => foldlMem_le v.tys _ (fun u _ L => addTyWith_le hd L u) L)
      (fun v _ L => foldlMem_sort? ok hd hdsl L v.tys) L v hv u hu (hc.adt i a hok v hv u hu) (hs v hv u hu)
  | L, h, .id, _, _ => by rw [addTyWith]; exact datatypesOk_push h _ _ trivial
  | L, h, .list t, hok, ht => by
    have hs : t.sorted T = true := by simpa [Ty.sortable] using ht
    have h1 := addTyWith_dts L h t (hc.list t hok) (sortable_of_sorted t hs)
    rw [addTyWith]
    refine datatypesOk_push (datatypesOk_push h1 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot hs) (isSome_le (push_le _ _ _) (find?_push _ _ _)))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl L u (hc.list u hok) hs)
  | L, h, .bag t, hok, ht => by
    have hs : t.sorted T = true := by simpa [Ty.sortable] using ht
    have h1 := addTyWith_dts L h t (hc.bag t hok) (sortable_of_sorted t hs)
    rw [addTyWith]
    refine datatypesOk_push (datatypesOk_push h1 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot hs) (isSome_le (push_le _ _ _) (find?_push _ _ _)))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl L u (hc.bag u hok) hs)
  | L, h, .table k w, hok, ht => by
    have hs : k.sorted T = true ∧ w.sorted T = true := by simpa [Ty.sortable] using ht
    have hk1 := addTyWith_dts L h k (hc.table k w hok).1 (sortable_of_sorted k hs.1)
    have hw1 := addTyWith_dts _ hk1 w (hc.table k w hok).2 (sortable_of_sorted w hs.2)
    rw [addTyWith]
    refine datatypesOk_push (datatypesOk_push hw1 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot2 hs.1 hs.2) (isSome_le (push_le _ _ _) (find?_push _ _ _)))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le ((addTyWith_le hd _ w).trans (push_le _ _ _)) _
        (addTyWith_sort? ok hdsl L u (hc.table u w hok).1 hs.1)
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl _ u (hc.table k u hok).2 hs.2)
  | L, h, .fn ps r, hok, ht => by
    simp only [Ty.sortable, Bool.and_eq_true] at ht
    rw [addTyWith_fn]
    exact addTyWith_dts _ (foldlMem_inv (P := (DatatypesOk F · T)) ps L _ (fun u hu L h =>
      addTyWith_dts L h u ((hc.fn ps r hok).1 u hu) (sortables_mem ht.1 u hu)) h) r (hc.fn ps r hok).2 ht.2
  | L, h, .dsl k a, hok, ht => by
    rw [addTyWith]; exact hds L k a h hok ht
  | _, h, .int, _, _ | _, h, .str, _, _ | _, h, .point _, _, _ | _, h, .param _, _, _ | _, h, .span, _, _
  | _, h, .bool, _, _ => by rw [addTyWith]; exact h
termination_by _ _ t => t.size T

theorem addTysWith_dts (L : LayoutTypes) (h : DatatypesOk F L T) (ts : List Ty) (ht : ∀ t ∈ ts, ok t ∧ t.sortable T = true) :
    DatatypesOk F (addTysWith slots dsl T L ts) T :=
  foldlMem_inv (P := (DatatypesOk F · T)) ts L _
    (fun u hu L h => addTyWith_dts ok hc hd hdsl hds L h u (ht u hu).1 (ht u hu).2) h

end

theorem isStructureFree_of_mem {ts : List Ty} (h : Ty.isStructureFrees T ts = true) : ∀ t ∈ ts, t.isStructureFree T = true :=
  Ty.isStructureFrees_iff.1 h

theorem okClosed_isStructureFree : OkClosed (fun t => t.isStructureFree T = true) T where
  tuple ts h t ht := by simp only [Ty.isStructureFree_tuple] at h; exact isStructureFree_of_mem h t ht
  adt i a h fs hfs t ht := Ty.isStructureFree_adt_iff.1 h fs hfs t ht
  list t h := by simpa using h
  bag t h := by simpa using h
  table k w h := by simpa using h
  fn ps r h := by simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at h; exact ⟨isStructureFree_of_mem h.1, h.2⟩

theorem okClosed_true : OkClosed (fun _ => True) T :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨fun _ _ => trivial, trivial⟩⟩

theorem fold_dts (slots : Ty → Nat) : (fss : List (List Ty)) → (∀ fs ∈ fss, ∀ t ∈ fs, t.isStructureFree T = true ∧ t.sorted T = true) →
    (L : LayoutTypes) → DatatypesOk F L T → DatatypesOk F (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L) T
  | [], _, _, h => h
  | fs :: fss, hf, L, h => fold_dts slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (addTysWith_dts (fun t => t.isStructureFree T = true) okClosed_isStructureFree (fun L _ _ => Le.refl L)
        (fun _ _ he => by simp at he) (fun _ _ _ h _ _ => h) L h fs
        fun t ht => ⟨(hf fs (by simp) t ht).1, sortable_of_sorted t (hf fs (by simp) t ht).2⟩)

theorem fold_sort? (slots : Ty → Nat) : (fss : List (List Ty)) → (L : LayoutTypes) → ∀ fs ∈ fss, ∀ t ∈ fs, t.isStructureFree T = true →
    t.sorted T = true → ((fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L).sort? t).isSome = true
  | [], _, _, h, _, _, _, _ => nomatch h
  | gs :: fss, L, fs, hm, t, ht, hd, hs => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sort?_isSome_le (fold_le slots T fss _) _ (foldlMem_sort? (fun t => t.isStructureFree T = true)
        (fun L _ _ => Le.refl L) (fun _ _ he => by simp at he) L fs t ht hd hs)
    · exact fold_sort? slots fss _ fs hm t ht hd hs

theorem addRequest_dts (slots : Ty → Nat) (L : LayoutTypes) (e : Ty) (h : DatatypesOk F L T)
    (hk : ∀ fs ∈ F e, ∀ t ∈ fs, t.isStructureFree T = true ∧ t.sorted T = true) :
    DatatypesOk F (addRequest slots F T L e) T := by
  refine datatypesOk_push (fold_dts slots _ hk L h) _ _ ?_
  exact fun fs hfs u hu => sort?_isSome_le (push_le _ _ _) u
    (fold_sort? slots _ L fs hfs u hu (hk fs hfs u hu).1 (hk fs hfs u hu).2)

theorem addTys_dts (slots : Ty → Nat) (L : LayoutTypes) (hL : L.types = [])
    (hk : ∀ e, ∀ fs ∈ F e, ∀ t ∈ fs, t.isStructureFree T = true ∧ t.sorted T = true) (ts : List Ty)
    (hts : ∀ t ∈ ts, t.sortable T = true) : DatatypesOk F (addTys slots F T L ts) T := by
  unfold addTys
  refine addTysWith_dts (fun _ => True) okClosed_true ?_ ?_ ?_ L (fun p hp => by simp [hL] at hp) ts
    fun t ht => ⟨trivial, hts t ht⟩
  · intro L' k a
    split
    · rename_i e; exact addRequest_le _ F T L' e
    · exact Le.refl L'
  · intro L' e _; exact find?_push _ _ _
  · intro L' k a h' _ _
    split
    · exact addRequest_dts _ L' _ h' (hk _)
    · exact h'

end LayoutTypes

/-- The service's layout declares every datatype under its layout table, which the step's script declares. -/
theorem datatypes_ofService {W : NodeRef → Prop} (c : CheckedSpec T W) {v : ServiceV T} (hv : v ∈ c.spec.services)
    (lf : LayoutFacts v) {bnd : BoundsV T Nat v.data} :
    ∃ dts, (Layout.ofService lf bnd).datatypes? lf.table = some dts := by
  have h := LayoutTypes.addTys_dts (F := (Layout.kindsOf lf).requestFields) (stepSlots v bnd (heldColls lf) (reachLits lf.uses v) (reachCaps v))
    {} rfl (fun e fs hfs t ht => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hfs
      have h := (sorted_ofService (bnd := bnd) c hv lf).requests _ (Layout.mem_requestsOf.1 hk)
      exact ⟨LayoutTypes.isStructureFree_of_mem (by simpa using h.2) t ht, Ty.sorteds_iff.1 h.1 t ht⟩)
    ((stepTys v ++ reachTys lf.uses v bnd ++ useTys lf (Layout.kindsOf lf)).filter (Ty.sortable lf.table))
    (fun t ht => (List.mem_filter.1 ht).2)
  exact Option.isSome_iff_exists.1 ((mapM_isSome_iff _ _).2 fun q hq => (LayoutTypes.datatype_isSome_iff _ _ q.1 q.2).2 (h q hq))

end Tazuna.Smt
