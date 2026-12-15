import Tazuna.Smt.Step
import Tazuna.Smt.LayoutCovers

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

variable {ks : Array Ir.DeclKey}

open Tazuna.Ir

namespace Layout

theorem sort?_isSome_le {L L' : Layout} (h : Le L L') : (t : Ty) → (L.sort? t).isSome = true → (L'.sort? t).isSome = true
  | .int, _ | .str, _ | .point _, _ | .span, _ | .bool, _ => rfl
  | .dsl .fresh _, _ => rfl
  | .tuple _, hs | .adt _ _ _, hs | .id, hs | .list _, hs | .bag _, hs | .table _ _, hs | .fn _ _, hs
  | .param _, hs => by simp only [sort?, Option.isSome_map] at hs ⊢; exact isSome_le h hs
  | .dsl k a, hs => by
    cases k <;> first | rfl | (simp only [sort?, Option.isSome_map] at hs ⊢; exact isSome_le h hs)

def DatatypeCondition (L : Layout) : Ty → Prop
  | .tuple ts => ∀ u ∈ ts, (L.sort? u).isSome = true
  | .adt _ _ vs => ∀ fs ∈ vs, ∀ u ∈ fs.tys, (L.sort? u).isSome = true
  | .id => True
  | .bag t | .list t => (L.sort? (.tuple [Ty.bool, t])).isSome = true
  | .table k w => (L.sort? (.tuple [Ty.bool, k, w])).isSome = true
  | .dsl .request [e] => ∀ fs ∈ L.requestFields e, ∀ u ∈ fs, (L.sort? u).isSome = true
  | _ => False

theorem mapM_mapM_isSome {α β : Type} (f : α → Option β) (vs : List (List α)) :
    (vs.mapM (fun fs : List α => fs.mapM f)).isSome = true ↔ ∀ fs ∈ vs, ∀ u ∈ fs, (f u).isSome = true := by
  rw [mapM_isSome_iff]; exact forall₂_congr fun fs _ => mapM_isSome_iff f fs

theorem datatype_isSome_iff (L : Layout) (t : Ty) (n : Nat) : (L.datatype? (t, n)).isSome = true ↔ L.DatatypeCondition t := by
  cases t with
  | tuple ts =>
    simp only [datatype?, DatatypeCondition]
    rw [← mapM_isSome_iff]; cases ts.mapM L.sort? <;> simp
  | adt i a vs =>
    cases vs with
    | nil => simp [datatype?, DatatypeCondition]
    | cons fs vs =>
      simp only [datatype?, DatatypeCondition]
      have e : ((fs :: vs).mapM (fun a : Alt Ty => a.tys.mapM L.sort?)).isSome = true ↔
          ∀ a ∈ fs :: vs, ∀ u ∈ a.tys, (L.sort? u).isSome = true := by
        rw [mapM_isSome_iff]; exact forall₂_congr fun a _ => mapM_isSome_iff L.sort? a.tys
      rw [← e]; cases (fs :: vs).mapM (fun a : Alt Ty => a.tys.mapM L.sort?) <;> simp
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
      · rw [← mapM_mapM_isSome]; cases (L.requestFields e).mapM (fun fs : List Ty => fs.mapM L.sort?) <;> simp
    | [] | _ :: _ :: _ => simp [datatype?, DatatypeCondition]
  | int | span | str | bool | point _ | fn | param => simp [datatype?, DatatypeCondition]

theorem datatypeCondition_le {L L' : Layout} (h : Le L L') : (t : Ty) → L.DatatypeCondition t → L'.DatatypeCondition t
  | .tuple _, c => fun u hu => sort?_isSome_le h u (c u hu)
  | .adt _ _ _, c => fun fs hfs u hu => sort?_isSome_le h u (c fs hfs u hu)
  | .id, c => c
  | .bag _, c | .list _, c | .table _ _, c => sort?_isSome_le h _ c
  | .dsl .request [e], c => by
    simp only [DatatypeCondition, requestFields_le h] at c ⊢; exact fun fs hfs u hu => sort?_isSome_le h u (c fs hfs u hu)
  | .int, c | .str, c | .point _, c | .fn _ _, c | .param _, c | .span, c => c.elim
  | .dsl .fresh _, c => c.elim

theorem sort?_of_find {L : Layout} : (t : Ty) → t.sorted = true → (L.find? t).isSome = true → (L.sort? t).isSome = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .dsl .fresh _, _, _ => rfl
  | .tuple _, _, hf | .adt _ _ _, _, hf | .id, _, hf | .list _, _, hf | .bag _, _, hf | .table _ _, _, hf
  | .fn _ _, _, hf | .param _, _, hf => by simpa only [sort?, Option.isSome_map] using hf
  | .dsl k a, _, hf => by cases k <;> first | rfl | simpa only [sort?, Option.isSome_map] using hf

theorem sort?_bool (L : Layout) : (L.sort? Ty.bool).isSome = true := rfl

def DatatypesOk (L : Layout) : Prop := ∀ p ∈ L.types, L.DatatypeCondition p.1

theorem datatypesOk_push {L : Layout} (h : DatatypesOk L) (t : Ty) (n : Nat) (ht : (L.push t n).DatatypeCondition t) : DatatypesOk (L.push t n) := by
  intro p hp
  unfold push at hp ht ⊢
  split at hp
  · rename_i hs; simp only [hs, ↓reduceDIte] at ht ⊢; exact h p hp
  · rename_i hs
    simp only [hs, Bool.false_eq_true, ↓reduceDIte] at ht ⊢
    rcases List.mem_append.1 hp with hp | hp
    · exact datatypeCondition_le (push_le L t n |> fun hl => by unfold push at hl; simpa [hs] using hl) _ (h p hp)
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

section
variable {slots : Ty → Nat} {dsl : Layout → Dsl → List Ty → Layout} (ok : Ty → Prop)

theorem addTyWith_sort?
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true) (L : Layout) (t : Ty) (hok : ok t) (ht : t.sorted = true) :
    ((addTyWith slots dsl L t).sort? t).isSome = true := by
  cases t with
  | tuple | adt _ _ _ | id | list | bag | table => exact sort?_of_find _ ht (find?_push _ _ _)
  | dsl k a =>
    cases k <;> try (simp [Ty.sorted] at ht; done)
    case fresh => rfl
    case rule => rfl
    case request =>
      match a with
      | [e] => exact sort?_of_find _ ht (hdsl L e hok)
      | [] | _ :: _ :: _ => simp [Ty.sorted] at ht
  | int | span | str | bool | point _ => rfl
  | fn | param => simp [Ty.sorted] at ht

theorem addTysWith_sort? (hd : ∀ L k a, Le L (dsl L k a))
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true) : (L : Layout) → (ts : List Ty) → ∀ t ∈ ts, ok t → t.sorted = true →
    ((addTysWith slots dsl L ts).sort? t).isSome = true
  | _, [], _, h, _, _ => nomatch h
  | L, u :: us, t, hm, hok, ht => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sort?_isSome_le (addTysWith_le hd _ us) _ (addTyWith_sort? ok hdsl L t hok ht)
    · exact addTysWith_sort? hd hdsl _ us t hm hok ht

theorem addTyssWith_sort? (hd : ∀ L k a, Le L (dsl L k a))
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true) : (L : Layout) → (vs : List (Alt Ty)) → ∀ fs ∈ vs, ∀ t ∈ fs.tys, ok t → t.sorted = true →
    ((addTyssWith slots dsl L vs).sort? t).isSome = true
  | _, [], _, h, _, _, _, _ => nomatch h
  | L, gs :: vs, fs, hm, t, ht, hok, hs => by
    rcases List.mem_cons.1 hm with rfl | hm
    · have := addTysWith_sort? (slots := slots) ok hd hdsl L fs.tys t ht hok hs
      rw [← addFieldsWith_eq] at this
      exact sort?_isSome_le (addTyssWith_le hd _ vs) _ this
    · exact addTyssWith_sort? hd hdsl _ vs fs hm t ht hok hs

structure OkClosed : Prop where
  tuple : ∀ ts, ok (.tuple ts) → ∀ t ∈ ts, ok t
  adt : ∀ i a vs, ok (.adt i a vs) → ∀ fs ∈ vs, ∀ t ∈ fs.tys, ok t
  list : ∀ t, ok (.list t) → ok t
  bag : ∀ t, ok (.bag t) → ok t
  table : ∀ k w, ok (.table k w) → ok k ∧ ok w
  fn : ∀ ps r, ok (.fn ps r) → (∀ p ∈ ps, ok p) ∧ ok r

theorem sortedss_mem : {vs : List (Alt Ty)} → Ty.sortedss vs = true → ∀ fs ∈ vs, Ty.sorteds fs.tys = true
  | _ :: _, h, _, .head _ => by simp only [Ty.sortedss, Bool.and_eq_true, Ty.sortedFields_iff] at h; exact h.1
  | _ :: _, h, fs, .tail _ hf => by simp only [Ty.sortedss, Bool.and_eq_true] at h; exact sortedss_mem h.2 fs hf

theorem sorted_slot {t : Ty} (ht : t.sorted = true) : (Ty.tuple [Ty.bool, t]).sorted = true := by
  simp [Ty.sorted, Ty.sorteds, ht]

theorem sorted_slot2 {k w : Ty} (hk : k.sorted = true) (hw : w.sorted = true) :
    (Ty.tuple [Ty.bool, k, w]).sorted = true := by
  simp [Ty.sorted, Ty.sorteds, hk, hw]

variable (hc : OkClosed ok) (hd : ∀ L k a, Le L (dsl L k a))
  (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true)
  (K : Layout) (hds : ∀ L k a, Le K L → DatatypesOk L → ok (.dsl k a) → (Ty.dsl k a).sortable = true → DatatypesOk (dsl L k a))
include hc hd hdsl hds

set_option linter.unusedSectionVars false in
mutual
theorem addTyWith_dts : (L : Layout) → Le K L → DatatypesOk L → (t : Ty) → ok t → t.sortable = true →
    DatatypesOk (addTyWith slots dsl L t)
  | L, hK, h, .tuple ts, hok, ht => by
    have hs : Ty.sorteds ts = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact datatypesOk_push (addTysWith_dts L hK h ts fun t ht' => ⟨hc.tuple ts hok t ht', sortable_of_sorted t (sorteds_mem hs t ht')⟩)
      _ _ fun u hu => sort?_isSome_le (push_le _ _ _) u
        (addTysWith_sort? ok hd hdsl L ts u hu (hc.tuple ts hok u hu) (sorteds_mem hs u hu))
  | L, hK, h, .adt i a vs, hok, ht => by
    have hs : Ty.sortedss vs = true := by simpa [Ty.sortable, Ty.sorted] using ht
    exact datatypesOk_push (addTyssWith_dts L hK h vs (hc.adt _ a vs hok) hs) _ _ fun fs hfs u hu =>
      sort?_isSome_le (push_le _ _ _) u (addTyssWith_sort? ok hd hdsl L vs fs hfs u hu (hc.adt _ a vs hok fs hfs u hu)
        (sorteds_mem (sortedss_mem hs fs hfs) u hu))
  | L, _, h, .id, _, _ => datatypesOk_push h _ _ trivial
  | L, hK, h, .list t, hok, ht => by
    have hs : t.sorted = true := by simpa [Ty.sortable, Ty.sorted] using ht
    refine datatypesOk_push (datatypesOk_push (addTyWith_dts L hK h t (hc.list t hok) (sortable_of_sorted t hs)) _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot hs) (isSome_le (push_le _ _ _) (find?_push _ _ _)))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl L u (hc.list u hok) hs)
  | L, hK, h, .bag t, hok, ht => by
    have hs : t.sorted = true := by simpa [Ty.sortable, Ty.sorted] using ht
    refine datatypesOk_push (datatypesOk_push (addTyWith_dts L hK h t (hc.bag t hok) (sortable_of_sorted t hs)) _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot hs) (isSome_le (push_le _ _ _) (find?_push _ _ _)))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl L u (hc.bag u hok) hs)
  | L, hK, h, .table k w, hok, ht => by
    have hs : k.sorted = true ∧ w.sorted = true := by simpa [Ty.sortable, Ty.sorted] using ht
    have hk1 := addTyWith_dts L hK h k (hc.table k w hok).1 (sortable_of_sorted k hs.1)
    have hw1 := addTyWith_dts _ (hK.trans (addTyWith_le hd L k)) hk1 w (hc.table k w hok).2 (sortable_of_sorted w hs.2)
    refine datatypesOk_push (datatypesOk_push hw1 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot2 hs.1 hs.2) (isSome_le (push_le _ _ _) (find?_push _ _ _)))
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le ((addTyWith_le hd _ w).trans (push_le _ _ _)) _
        (addTyWith_sort? ok hdsl L u (hc.table u w hok).1 hs.1)
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl _ u (hc.table k u hok).2 hs.2)
  | L, hK, h, .fn ps r, hok, ht => by
    simp only [Ty.sortable, Bool.and_eq_true] at ht
    exact addTyWith_dts _ (hK.trans (addTysWith_le hd L ps)) (addTysWith_dts L hK h ps fun p hp => ⟨(hc.fn ps r hok).1 p hp, sortables_mem (slots := slots) (dsl := dsl) (K := L) ht.1 p hp⟩) r
      (hc.fn ps r hok).2 ht.2
  | L, hK, h, .dsl k a, hok, ht => hds L k a hK h hok ht
  | _, _, h, .int, _, _ | _, _, h, .str, _, _ | _, _, h, .point _, _, _ | _, _, h, .param _, _, _ | _, _, h, .span, _, _ | _, _, h, .bool, _, _ => h
theorem addTysWith_dts : (L : Layout) → Le K L → DatatypesOk L → (ts : List Ty) → (∀ t ∈ ts, ok t ∧ t.sortable = true) →
    DatatypesOk (addTysWith slots dsl L ts)
  | _, _, h, [], _ => h
  | L, hK, h, t :: ts, ht => addTysWith_dts _ (hK.trans (addTyWith_le hd L t)) (addTyWith_dts L hK h t (ht t (by simp)).1 (ht t (by simp)).2) ts
      fun t' h' => ht t' (by simp [h'])
theorem addTyssWith_dts : (L : Layout) → Le K L → DatatypesOk L → (vs : List (Alt Ty)) → (∀ fs ∈ vs, ∀ t ∈ fs.tys, ok t) →
    Ty.sortedss vs = true → DatatypesOk (addTyssWith slots dsl L vs)
  | _, _, h, [], _, _ => h
  | L, hK, h, ⟨_, ts⟩ :: vs, hok, hv => by
    simp only [Ty.sortedss, Bool.and_eq_true, Ty.sortedFields_iff] at hv
    exact addTyssWith_dts _ (hK.trans (addFieldsWith_le hd L ts)) (addFieldsWith_dts L hK h ts fun t ht => ⟨hok _ (.head _) t ht,
      sortable_of_sorted t (sorteds_mem hv.1 t ht)⟩) vs (fun fs hfs => hok fs (by simp [hfs])) hv.2
theorem addFieldsWith_dts : (L : Layout) → Le K L → DatatypesOk L → (ts : List (Field Ty)) →
    (∀ t ∈ ts.map Field.ty, ok t ∧ t.sortable = true) →
    DatatypesOk (addFieldsWith slots dsl L ts)
  | _, _, h, [], _ => h
  | L, hK, h, ⟨_, t⟩ :: ts, ht => addFieldsWith_dts _ (hK.trans (addTyWith_le hd L t)) (addTyWith_dts L hK h t (ht t (by simp)).1 (ht t (by simp)).2) ts
      fun t' h' => ht t' (by simp [h'])
end

end

theorem isStructureFree_of_mem : {ts : List Ty} → Ty.isStructureFrees ts = true → ∀ t ∈ ts, t.isStructureFree = true
  | _ :: _, h, _, .head _ => by simp only [Ty.isStructureFrees, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, t, .tail _ ht => by simp only [Ty.isStructureFrees, Bool.and_eq_true] at h; exact isStructureFree_of_mem h.2 t ht

theorem isStructureFrees_of_mem : {vs : List (Alt Ty)} → Ty.isStructureFreess vs = true → ∀ fs ∈ vs, Ty.isStructureFrees fs.tys = true
  | _ :: _, h, _, .head _ => by simp only [Ty.isStructureFreess, Bool.and_eq_true, Ty.isStructureFreeFields_iff] at h; exact h.1
  | _ :: _, h, fs, .tail _ hf => by simp only [Ty.isStructureFreess, Bool.and_eq_true] at h; exact isStructureFrees_of_mem h.2 fs hf

theorem okClosed_isStructureFree : OkClosed (fun t => t.isStructureFree = true) where
  tuple ts h t ht := by simp only [Ty.isStructureFree] at h; exact isStructureFree_of_mem h t ht
  adt i a vs h fs hfs t ht := by simp only [Ty.isStructureFree] at h; exact isStructureFree_of_mem (isStructureFrees_of_mem h fs hfs) t ht
  list t h := by simpa [Ty.isStructureFree] using h
  bag t h := by simpa [Ty.isStructureFree] using h
  table k w h := by simpa [Ty.isStructureFree] using h
  fn ps r h := by simp only [Ty.isStructureFree, Bool.and_eq_true] at h; exact ⟨isStructureFree_of_mem h.1, h.2⟩

theorem okClosed_true : OkClosed (fun _ => True) :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    fun _ _ _ => ⟨trivial, trivial⟩, fun _ _ _ => ⟨fun _ _ => trivial, trivial⟩⟩

theorem fold_dts (slots : Ty → Nat) : (fss : List (List Ty)) → (∀ fs ∈ fss, ∀ t ∈ fs, t.isStructureFree = true ∧ t.sorted = true) →
    (L : Layout) → DatatypesOk L → DatatypesOk (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L)
  | [], _, _, h => h
  | fs :: fss, hf, L, h => fold_dts slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (addTysWith_dts (fun t => t.isStructureFree = true) okClosed_isStructureFree (fun L _ _ => Le.refl L)
        (fun _ _ he => by simp [Ty.isStructureFree] at he) L (fun _ _ _ _ h _ _ => h) L (Le.refl L) h fs
        fun t ht => ⟨(hf fs (by simp) t ht).1, sortable_of_sorted t (hf fs (by simp) t ht).2⟩)

theorem fold_sort? (slots : Ty → Nat) : (fss : List (List Ty)) → (L : Layout) → ∀ fs ∈ fss, ∀ t ∈ fs, t.isStructureFree = true →
    t.sorted = true → ((fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) L fs) L).sort? t).isSome = true
  | [], _, _, h, _, _, _, _ => nomatch h
  | gs :: fss, L, fs, hm, t, ht, hd, hs => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sort?_isSome_le (fold_le slots fss _) _ (addTysWith_sort? (fun t => t.isStructureFree = true) (fun L _ _ => Le.refl L)
        (fun _ _ he => by simp [Ty.isStructureFree] at he) L fs t ht hd hs)
    · exact fold_sort? slots fss _ fs hm t ht hd hs

theorem addRequest_dts (slots : Ty → Nat) (L : Layout) (e : Ty) (h : DatatypesOk L)
    (hk : ∀ fs ∈ L.requestFields e, ∀ t ∈ fs, t.isStructureFree = true ∧ t.sorted = true) : DatatypesOk (addRequest slots L e) := by
  refine datatypesOk_push (fold_dts slots _ hk L h) _ _ ?_
  have hf := requestFields_le (addRequest_le slots L e) e
  unfold addRequest at hf
  show ∀ fs ∈ _, _
  rw [hf]
  exact fun fs hfs u hu => sort?_isSome_le (push_le _ _ _) u
    (fold_sort? slots _ L fs hfs u hu (hk fs hfs u hu).1 (hk fs hfs u hu).2)

theorem addTys_dts (slots : Ty → Nat) (L : Layout) (hL : L.types = [])
    (hk : ∀ e, ∀ fs ∈ L.requestFields e, ∀ t ∈ fs, t.isStructureFree = true ∧ t.sorted = true) (ts : List Ty)
    (hts : ∀ t ∈ ts, t.sortable = true) : DatatypesOk (addTys slots L ts) := by
  unfold addTys
  refine addTysWith_dts (fun _ => True) okClosed_true ?_ ?_ L ?_ L (Le.refl L) (fun p hp => by simp [hL] at hp) ts
    fun t ht => ⟨trivial, hts t ht⟩
  · intro L' k a
    split
    · rename_i e; exact addRequest_le _ L' e
    · exact Le.refl L'
  · intro L' e _; exact find?_push _ _ _
  · intro L' k a hK h' _ _
    split
    · exact addRequest_dts _ L' _ h' (by rw [requestFields_le hK]; exact hk _)
    · exact h'

end Layout

theorem datatypes_ofService (v : ServiceV T) {bnd : BoundsV T Nat v.data} : ∃ dts, (Layout.ofService ks v bnd).datatypes? = some dts := by
  obtain ⟨hK, hO⟩ := kindsOf_fields v
  have h := Layout.addTys_dts (stepSlots v bnd (heldColls v) (reachLits v) (reachCaps v))
    { Layout.kindsOf ks v with written := bnd.written } rfl (fun e fs hfs t ht => by
      simp only [Layout.requestFields, Layout.externalsOf, Layout.ownsOf, List.mem_append, List.mem_map,
        List.mem_filter] at hfs
      have hStructureFree : ∀ {fs : List Ty}, Ty.sorteds fs = true ∧ (Ty.tuple fs).isStructureFree = true → t ∈ fs →
          t.isStructureFree = true ∧ t.sorted = true := fun hf ht' =>
        ⟨Layout.isStructureFree_of_mem (by simpa [Ty.isStructureFree] using hf.2) t ht', Layout.sorteds_mem hf.1 t ht'⟩
      rcases hfs with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
      · exact hStructureFree (hK k hk) ht
      · exact hStructureFree (hO k hk) ht)
    ((stepTys v ++ reachTys v bnd ++ useTys v (Layout.kindsOf ks v)).filter Ty.sortable) (fun t ht => (List.mem_filter.1 ht).2)
  exact Option.isSome_iff_exists.1 ((mapM_isSome_iff _ _).2 fun q hq => (Layout.datatype_isSome_iff _ q.1 q.2).2 (h q hq))

end Tazuna.Smt
