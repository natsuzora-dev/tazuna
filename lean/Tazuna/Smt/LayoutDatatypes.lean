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
  | .tuple _, hs | .adt _ _, hs | .id, hs | .list _, hs | .bag _, hs | .table _ _, hs | .fn _ _, hs
  | .param _, hs => by simp only [sort?, Option.isSome_map] at hs ⊢; exact isSome_le h hs
  | .dsl k a, hs => by
    cases k <;> first | rfl | (simp only [sort?, Option.isSome_map] at hs ⊢; exact isSome_le h hs)

/-- What `datatype?` needs of the layout `L` to declare `t`'s datatype under the table `T`: a sort for each field. -/
def DatatypeCondition (L : Layout) (T : List TypeDecl) : Ty → Prop
  | .tuple ts => ∀ u ∈ ts, (L.sort? u).isSome = true
  | .adt i a => ∀ fs ∈ TypeDecl.altsAt T i a, ∀ u ∈ fs.tys, (L.sort? u).isSome = true
  | .id => True
  | .bag t | .list t => (L.sort? (.tuple [Ty.bool, t])).isSome = true
  | .table k w => (L.sort? (.tuple [Ty.bool, k, w])).isSome = true
  | .dsl .request [e] => ∀ fs ∈ L.requestFields e, ∀ u ∈ fs, (L.sort? u).isSome = true
  | _ => False

theorem mapM_mapM_isSome {α β : Type} (f : α → Option β) (vs : List (List α)) :
    (vs.mapM (fun fs : List α => fs.mapM f)).isSome = true ↔ ∀ fs ∈ vs, ∀ u ∈ fs, (f u).isSome = true := by
  rw [mapM_isSome_iff]; exact forall₂_congr fun fs _ => mapM_isSome_iff f fs

theorem datatype_isSome_iff (L : Layout) (t : Ty) (n : Nat) :
    (L.datatype? T (t, n)).isSome = true ↔ L.DatatypeCondition T t := by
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
      · rw [← mapM_mapM_isSome]; cases (L.requestFields e).mapM (fun fs : List Ty => fs.mapM L.sort?) <;> simp
    | [] | _ :: _ :: _ => simp [datatype?, DatatypeCondition]
  | int | span | str | bool | point _ | fn | param => simp [datatype?, DatatypeCondition]

theorem datatypeCondition_le {L L' : Layout} (h : Le L L') : (t : Ty) → L.DatatypeCondition T t → L'.DatatypeCondition T t
  | .tuple _, c => fun u hu => sort?_isSome_le h u (c u hu)
  | .adt _ _, c => fun fs hfs u hu => sort?_isSome_le h u (c fs hfs u hu)
  | .id, c => c
  | .bag _, c | .list _, c | .table _ _, c => sort?_isSome_le h _ c
  | .dsl .request [e], c => by
    simp only [DatatypeCondition, requestFields_le h] at c ⊢; exact fun fs hfs u hu => sort?_isSome_le h u (c fs hfs u hu)
  | .int, c | .str, c | .point _, c | .fn _ _, c | .param _, c | .span, c => c.elim
  | .dsl .fresh _, c => c.elim

theorem sort?_of_find {L : Layout} : (t : Ty) → t.sorted T = true → (L.find? t).isSome = true → (L.sort? t).isSome = true
  | .int, _, _ | .str, _, _ | .point _, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .dsl .fresh _, _, _ => rfl
  | .tuple _, _, hf | .adt _ _, _, hf | .id, _, hf | .list _, _, hf | .bag _, _, hf | .table _ _, _, hf
  | .fn _ _, _, hf | .param _, _, hf => by simpa only [sort?, Option.isSome_map] using hf
  | .dsl k a, _, hf => by cases k <;> first | rfl | simpa only [sort?, Option.isSome_map] using hf

theorem sort?_bool (L : Layout) : (L.sort? Ty.bool).isSome = true := rfl

def DatatypesOk (L : Layout) (T : List TypeDecl) : Prop := ∀ p ∈ L.types, L.DatatypeCondition T p.1

theorem datatypesOk_push {L : Layout} (h : DatatypesOk L T) (t : Ty) (n : Nat) (ht : (L.push t n).DatatypeCondition T t) :
    DatatypesOk (L.push t n) T := by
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
theorem foldlMem_mem {α : Type} (P : α → Layout → Prop) (hP : ∀ x L L', Le L L' → P x L → P x L') :
    (xs : List α) → (f : (x : α) → x ∈ xs → Layout → Layout) → (∀ x h L, Le L (f x h L)) →
    (∀ x (h : x ∈ xs) L, P x (f x h L)) → ∀ L, ∀ x ∈ xs, P x (foldlMem xs L f)
  | [], _, _, _, _, _, h => nomatch h
  | y :: ys, f, hle, hx, L, x, hm => by
    show P x (foldlMem ys (f y List.mem_cons_self L) fun z h => f z (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hP _ _ _ (foldlMem_le ys _ (fun z _ L => hle z _ L) _) (hx _ _ L)
    · exact foldlMem_mem P hP ys _ (fun z _ L => hle z _ L) (fun z _ L => hx z _ L) _ x hm

section
variable {slots : Ty → Nat} {dsl : Layout → Dsl → List Ty → Layout} (ok : Ty → Prop)

theorem addTyWith_sort?
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true) (L : Layout)
    (t : Ty) (hok : ok t) (ht : t.sorted T = true) : ((addTyWith slots dsl T L t).sort? t).isSome = true := by
  cases t with
  | tuple => rw [addTyWith_tuple]; exact sort?_of_find _ ht (find?_push _ _ _)
  | adt => rw [addTyWith_adt]; exact sort?_of_find _ ht (find?_push _ _ _)
  | id | list | bag | table => rw [addTyWith]; exact sort?_of_find _ ht (find?_push _ _ _)
  | dsl k a =>
    cases k <;> try (simp [Ty.sorted] at ht; done)
    case fresh => rfl
    case rule => rfl
    case request =>
      match a with
      | [e] => rw [addTyWith]; exact sort?_of_find _ ht (hdsl L e hok)
      | [] | _ :: _ :: _ => simp [Ty.sorted] at ht
  | int | span | str | bool | point _ => rfl
  | fn | param => simp [Ty.sorted] at ht

/-- Each of the types `ts` added in turn has a sort in the result. -/
theorem foldlMem_sort? (hd : ∀ L k a, Le L (dsl L k a))
    (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true)
    (L : Layout) (ts : List Ty) :
    ∀ t ∈ ts, ok t → t.sorted T = true → ((foldlMem ts L fun u _ L => addTyWith slots dsl T L u).sort? t).isSome = true :=
  foldlMem_mem (fun t L => ok t → t.sorted T = true → (L.sort? t).isSome = true)
    (fun _ _ _ h hp ho hs => sort?_isSome_le h _ (hp ho hs)) ts _ (fun u _ L => addTyWith_le hd L u)
    (fun u _ L => addTyWith_sort? ok hdsl L u) L

structure OkClosed (T : List TypeDecl) : Prop where
  tuple : ∀ ts, ok (.tuple ts) → ∀ t ∈ ts, ok t
  adt : ∀ i a, ok (.adt i a) → ∀ fs ∈ TypeDecl.altsAt T i a, ∀ t ∈ fs.tys, ok t
  list : ∀ t, ok (.list t) → ok t
  bag : ∀ t, ok (.bag t) → ok t
  table : ∀ k w, ok (.table k w) → ok k ∧ ok w
  fn : ∀ ps r, ok (.fn ps r) → (∀ p ∈ ps, ok p) ∧ ok r

theorem sorted_slot {t : Ty} (ht : t.sorted T = true) : (Ty.tuple [Ty.bool, t]).sorted T = true := by
  simp [Ty.sorted, Ty.sorteds, ht]

theorem sorted_slot2 {k w : Ty} (hk : k.sorted T = true) (hw : w.sorted T = true) :
    (Ty.tuple [Ty.bool, k, w]).sorted T = true := by
  simp [Ty.sorted, Ty.sorteds, hk, hw]

variable (hc : OkClosed ok T) (hd : ∀ L k a, Le L (dsl L k a))
  (hdsl : ∀ L e, ok (.dsl .request [e]) → ((dsl L .request [e]).find? (.dsl .request [e])).isSome = true)
  (K : Layout)
  (hds : ∀ L k a, Le K L → DatatypesOk L T → ok (.dsl k a) → (Ty.dsl k a).sortable T = true → DatatypesOk (dsl L k a) T)
include hc hd hdsl hds

theorem addTyWith_dts : (L : Layout) → Le K L ∧ DatatypesOk L T → (t : Ty) → ok t → t.sortable T = true →
    Le K (addTyWith slots dsl T L t) ∧ DatatypesOk (addTyWith slots dsl T L t) T
  | L, h, .tuple ts, hok, ht => by
    have hs : ∀ u ∈ ts, u.sorted T = true := by simpa [Ty.sortable, Ty.sorteds] using ht
    rw [addTyWith_tuple]
    have hf := foldlMem_inv (P := fun L => Le K L ∧ DatatypesOk L T) ts L _
      (fun u hu L h => addTyWith_dts L h u (hc.tuple ts hok u hu) (sortable_of_sorted u (hs u hu))) h
    exact ⟨hf.1.trans (push_le _ _ _), datatypesOk_push hf.2 _ _ fun u hu => sort?_isSome_le (push_le _ _ _) u
      (foldlMem_sort? ok hd hdsl L ts u hu (hc.tuple ts hok u hu) (hs u hu))⟩
  | L, h, .adt i a, hok, ht => by
    have hs : ∀ v ∈ TypeDecl.altsAt T i a, ∀ u ∈ v.tys, u.sorted T = true := by simpa [Ty.sortable] using ht
    rw [addTyWith_adt]
    have hf := foldlMem_inv (P := fun L => Le K L ∧ DatatypesOk L T) _ L _ (fun v hv L h =>
      foldlMem_inv (P := fun L => Le K L ∧ DatatypesOk L T) v.tys L _ (fun u hu L h =>
        addTyWith_dts L h u (hc.adt i a hok v hv u hu) (sortable_of_sorted u (hs v hv u hu))) h) h
    refine ⟨hf.1.trans (push_le _ _ _), datatypesOk_push hf.2 _ _ fun v hv u hu => sort?_isSome_le (push_le _ _ _) u ?_⟩
    exact foldlMem_mem (fun v L => ∀ u ∈ v.tys, ok u → u.sorted T = true → (L.sort? u).isSome = true)
      (fun _ _ _ h hp u hu ho hs => sort?_isSome_le h _ (hp u hu ho hs)) _ _
      (fun v _ L => foldlMem_le v.tys _ (fun u _ L => addTyWith_le hd L u) L)
      (fun v _ L => foldlMem_sort? ok hd hdsl L v.tys) L v hv u hu (hc.adt i a hok v hv u hu) (hs v hv u hu)
  | L, h, .id, _, _ => by rw [addTyWith]; exact ⟨h.1.trans (push_le _ _ _), datatypesOk_push h.2 _ _ trivial⟩
  | L, h, .list t, hok, ht => by
    have hs : t.sorted T = true := by simpa [Ty.sortable, Ty.sorted] using ht
    have h1 := addTyWith_dts L h t (hc.list t hok) (sortable_of_sorted t hs)
    rw [addTyWith]
    refine ⟨(h1.1.trans (push_le _ _ _)).trans (push_le _ _ _), datatypesOk_push (datatypesOk_push h1.2 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot hs) (isSome_le (push_le _ _ _) (find?_push _ _ _)))⟩
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl L u (hc.list u hok) hs)
  | L, h, .bag t, hok, ht => by
    have hs : t.sorted T = true := by simpa [Ty.sortable, Ty.sorted] using ht
    have h1 := addTyWith_dts L h t (hc.bag t hok) (sortable_of_sorted t hs)
    rw [addTyWith]
    refine ⟨(h1.1.trans (push_le _ _ _)).trans (push_le _ _ _), datatypesOk_push (datatypesOk_push h1.2 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot hs) (isSome_le (push_le _ _ _) (find?_push _ _ _)))⟩
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact sort?_bool _
    · exact sort?_isSome_le (push_le _ _ _) _ (addTyWith_sort? ok hdsl L u (hc.bag u hok) hs)
  | L, h, .table k w, hok, ht => by
    have hs : k.sorted T = true ∧ w.sorted T = true := by simpa [Ty.sortable, Ty.sorted] using ht
    have hk1 := addTyWith_dts L h k (hc.table k w hok).1 (sortable_of_sorted k hs.1)
    have hw1 := addTyWith_dts _ hk1 w (hc.table k w hok).2 (sortable_of_sorted w hs.2)
    rw [addTyWith]
    refine ⟨(hw1.1.trans (push_le _ _ _)).trans (push_le _ _ _), datatypesOk_push (datatypesOk_push hw1.2 _ _ ?_) _ _
      (sort?_of_find _ (sorted_slot2 hs.1 hs.2) (isSome_le (push_le _ _ _) (find?_push _ _ _)))⟩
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
    exact addTyWith_dts _ (foldlMem_inv (P := fun L => Le K L ∧ DatatypesOk L T) ps L _ (fun u hu L h =>
      addTyWith_dts L h u ((hc.fn ps r hok).1 u hu) (sortables_mem ht.1 u hu)) h) r (hc.fn ps r hok).2 ht.2
  | L, h, .dsl k a, hok, ht => by
    rw [addTyWith]; exact ⟨h.1.trans (hd L k a), hds L k a h.1 h.2 hok ht⟩
  | _, h, .int, _, _ | _, h, .str, _, _ | _, h, .point _, _, _ | _, h, .param _, _, _ | _, h, .span, _, _
  | _, h, .bool, _, _ => by rw [addTyWith]; exact h
termination_by _ _ t => t.size T

theorem addTysWith_dts (L : Layout) (h : Le K L ∧ DatatypesOk L T) (ts : List Ty) (ht : ∀ t ∈ ts, ok t ∧ t.sortable T = true) :
    Le K (addTysWith slots dsl T L ts) ∧ DatatypesOk (addTysWith slots dsl T L ts) T :=
  foldlMem_inv (P := fun L => Le K L ∧ DatatypesOk L T) ts L _
    (fun u hu L h => addTyWith_dts ok hc hd hdsl K hds L h u (ht u hu).1 (ht u hu).2) h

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
    (L : Layout) → DatatypesOk L T → DatatypesOk (fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L) T
  | [], _, _, h => h
  | fs :: fss, hf, L, h => fold_dts slots fss (fun fs' h' => hf fs' (by simp [h'])) _
      (addTysWith_dts (fun t => t.isStructureFree T = true) okClosed_isStructureFree (fun L _ _ => Le.refl L)
        (fun _ _ he => by simp at he) L (fun _ _ _ _ h _ _ => h) L ⟨Le.refl L, h⟩ fs
        fun t ht => ⟨(hf fs (by simp) t ht).1, sortable_of_sorted t (hf fs (by simp) t ht).2⟩).2

theorem fold_sort? (slots : Ty → Nat) : (fss : List (List Ty)) → (L : Layout) → ∀ fs ∈ fss, ∀ t ∈ fs, t.isStructureFree T = true →
    t.sorted T = true → ((fss.foldl (fun L fs => addTysWith slots (fun L _ _ => L) T L fs) L).sort? t).isSome = true
  | [], _, _, h, _, _, _, _ => nomatch h
  | gs :: fss, L, fs, hm, t, ht, hd, hs => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sort?_isSome_le (fold_le slots T fss _) _ (foldlMem_sort? (fun t => t.isStructureFree T = true)
        (fun L _ _ => Le.refl L) (fun _ _ he => by simp at he) L fs t ht hd hs)
    · exact fold_sort? slots fss _ fs hm t ht hd hs

theorem addRequest_dts (slots : Ty → Nat) (L : Layout) (e : Ty) (h : DatatypesOk L T)
    (hk : ∀ fs ∈ L.requestFields e, ∀ t ∈ fs, t.isStructureFree T = true ∧ t.sorted T = true) :
    DatatypesOk (addRequest slots T L e) T := by
  refine datatypesOk_push (fold_dts slots _ hk L h) _ _ ?_
  have hf := requestFields_le (addRequest_le slots T L e) e
  unfold addRequest at hf
  show ∀ fs ∈ _, _
  rw [hf]
  exact fun fs hfs u hu => sort?_isSome_le (push_le _ _ _) u
    (fold_sort? slots _ L fs hfs u hu (hk fs hfs u hu).1 (hk fs hfs u hu).2)

theorem addTys_dts (slots : Ty → Nat) (L : Layout) (hL : L.types = [])
    (hk : ∀ e, ∀ fs ∈ L.requestFields e, ∀ t ∈ fs, t.isStructureFree T = true ∧ t.sorted T = true) (ts : List Ty)
    (hts : ∀ t ∈ ts, t.sortable T = true) : DatatypesOk (addTys slots T L ts) T := by
  unfold addTys
  refine (addTysWith_dts (fun _ => True) okClosed_true ?_ ?_ L ?_ L ⟨Le.refl L, fun p hp => by simp [hL] at hp⟩ ts
    fun t ht => ⟨trivial, hts t ht⟩).2
  · intro L' k a
    split
    · rename_i e; exact addRequest_le _ T L' e
    · exact Le.refl L'
  · intro L' e _; exact find?_push _ _ _
  · intro L' k a hK h' _ _
    split
    · exact addRequest_dts _ L' _ h' (by rw [requestFields_le hK]; exact hk _)
    · exact h'

end Layout

/-- The service's layout declares every datatype under its layout table, which the step's script declares. -/
theorem datatypes_ofService (v : ServiceV T) {bnd : BoundsV T Nat v.data} :
    ∃ dts, (Layout.ofService ks v bnd).datatypes? (layoutTable v) = some dts := by
  obtain ⟨hK, hO⟩ := kindsOf_fields (ks := ks) v
  have h := Layout.addTys_dts (stepSlots v bnd (heldColls v) (reachLits v) (reachCaps v))
    { Layout.kindsOf ks v with written := bnd.written } rfl (fun e fs hfs t ht => by
      simp only [Layout.requestFields, Layout.externalsOf, Layout.ownsOf, List.mem_append, List.mem_map,
        List.mem_filter] at hfs
      have hStructureFree : ∀ {fs : List Ty}, Ty.sorteds (layoutTable v) fs = true ∧
          (Ty.tuple fs).isStructureFree (layoutTable v) = true → t ∈ fs →
          t.isStructureFree (layoutTable v) = true ∧ t.sorted (layoutTable v) = true := fun hf ht' =>
        ⟨Layout.isStructureFree_of_mem (by simpa using hf.2) t ht', by
          have h1 := hf.1; simp only [Ty.sorteds, List.all_eq_true] at h1; exact h1 t ht'⟩
      rcases hfs with ⟨k, ⟨hk, -⟩, rfl⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
      · exact hStructureFree (hK k hk) ht
      · exact hStructureFree (hO k hk) ht)
    ((stepTys v ++ reachTys v bnd ++ useTys v (Layout.kindsOf ks v)).filter (Ty.sortable (layoutTable v)))
    (fun t ht => (List.mem_filter.1 ht).2)
  exact Option.isSome_iff_exists.1 ((mapM_isSome_iff _ _).2 fun q hq => (Layout.datatype_isSome_iff _ q.1 q.2).2 (h q hq))

end Tazuna.Smt
