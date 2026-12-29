import Tazuna.Smt.State
import Tazuna.Smt.LayoutHas
import Tazuna.Semantics.Checked
import Tazuna.Smt.ServiceSlots

namespace Tazuna.Smt

variable {T : Ir.Signatures}

open Tazuna.Ir

section
variable {D : Dsl → List Ty → Carrier} (S : Ty → Nat)

/-- Every collection a value of type `t` holds has at most the items `S` gives its type. -/
def FitsV : (t : Ty) → (Ty.semWith D T t).1 → Prop
  | .list t, xs => (show List (Ty.semWith D T t).1 from xs).length ≤ S (.list t) ∧
    ∀ x ∈ (show List (Ty.semWith D T t).1 from xs), FitsV t x
  | .bag t, xs => (show List (Ty.semWith D T t).1 from xs).length ≤ S (.bag t) ∧
    ∀ x ∈ (show List (Ty.semWith D T t).1 from xs), FitsV t x
  | .table k w, x => x.1.length ≤ S (.table k w) ∧ ∀ e ∈ x.1, FitsV k e.1 ∧ FitsV w e.2
  | .tuple ts, x => Dens.All ts (fun t _ y => FitsV t y) x
  | .adt _ _, x => Alts.All (fun _ y => Dens.All _ (fun t _ z => FitsV t z) y) (Adt.toAlts x)
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => True
termination_by t => t.size T

/-- `FitsV` value by value. -/
abbrev FitsVs (ts : List Ty) (x : (Ty.semsWith D T ts).1) : Prop := Dens.All ts (fun t _ y => FitsV S t y) x

end

/-! One step of `FitsV` per former (it is well-founded, so it unfolds only by its equations). -/
section FitsStep
variable {D : Dsl → List Ty → Carrier} {S : Ty → Nat}
theorem FitsV_list {t : Ty} {xs : (Ty.semWith D T (.list t)).1} :
    FitsV S (.list t) xs ↔ (show List (Ty.semWith D T t).1 from xs).length ≤ S (.list t) ∧
      ∀ x ∈ (show List (Ty.semWith D T t).1 from xs), FitsV S t x := by simp only [FitsV]
theorem FitsV_bag {t : Ty} {xs : (Ty.semWith D T (.bag t)).1} :
    FitsV S (.bag t) xs ↔ (show List (Ty.semWith D T t).1 from xs).length ≤ S (.bag t) ∧
      ∀ x ∈ (show List (Ty.semWith D T t).1 from xs), FitsV S t x := by simp only [FitsV]
theorem FitsV_table {k w : Ty} {x : (Ty.semWith D T (.table k w)).1} :
    FitsV S (.table k w) x ↔ x.1.length ≤ S (.table k w) ∧ ∀ e ∈ x.1, FitsV S k e.1 ∧ FitsV S w e.2 := by
  simp only [FitsV]
theorem FitsV_tuple {ts : List Ty} {x : (Ty.semWith D T (.tuple ts)).1} : FitsV S (.tuple ts) x ↔ FitsVs S ts x := by
  simp only [FitsVs, FitsV]
theorem FitsV_adt {n : TypeName} {a : List Ty} {x : (Ty.semWith D T (.adt n a)).1} :
    FitsV S (.adt n a) x ↔ Alts.All (fun _ y => FitsVs S _ y) (Adt.toAlts x) := by simp only [FitsVs, FitsV]
end FitsStep

section
variable {S : Ty → Nat}

theorem FitsVs_up : (ts : List Ty) → (h : (Ty.tuple ts).isStructureFree T = true) → (x : (Ty.tuple ts).den0 T) →
    (∀ t ∈ ts, ∀ (ht : t.isStructureFree T = true) (y : t.den0 T), FitsV S t (Ty.up t ht y) ↔ FitsV S t y) →
    (FitsVs S ts (Ty.up (.tuple ts) h x) ↔ FitsVs S ts x)
  | [], _, _, _ => .rfl
  | t :: ts, h, x, ih => by
    have hts := (Bool.and_eq_true _ _ ▸ h : _ ∧ (Ty.tuple ts).isStructureFree T = true).2
    erw [Ty.up_tuple t ts h (Bool.and_eq_true _ _ ▸ h).1 hts]
    exact and_congr (ih t List.mem_cons_self _ _) (FitsVs_up ts hts x.2 fun u hu => ih u (List.mem_cons_of_mem _ hu))

theorem FitsAlts_up : (vs : List (Alt Ty)) → (h : Ty.isStructureFreess T vs = true) → (x : (Ty.semAltsWith Dsl.base T vs).1) →
    (∀ a ∈ vs, ∀ t ∈ a.tys, ∀ (ht : t.isStructureFree T = true) (y : t.den0 T), FitsV S t (Ty.up t ht y) ↔ FitsV S t y) →
    (Alts.All (fun _ y => FitsVs S _ y) (Ty.upAlts vs h x) ↔ Alts.All (fun _ y => FitsVs S _ y) x)
  | [], _, x, _ => nomatch x
  | a :: vs, h, .inl x, ih => by
    have ha : (Ty.tuple a.tys).isStructureFree T = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.1
    rw [Ty.upAlts_inl a vs h ha x]
    exact FitsVs_up a.tys ha x (ih a List.mem_cons_self)
  | a :: vs, h, .inr y, ih => by
    have hvs : Ty.isStructureFreess T vs = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.2
    rw [Ty.upAlts_inr a vs h hvs y]
    exact FitsAlts_up vs hvs y fun b hb => ih b (List.mem_cons_of_mem _ hb)

theorem FitsV_up : (t : Ty) → (h : t.isStructureFree T = true) → (x : t.den0 T) → (FitsV S t (Ty.up t h x) ↔ FitsV S t x)
  | .adt i a, h, x => by
    rw [Ty.up_adt i a h x, FitsV_adt, FitsV_adt, Adt.toAlts_ofAlts]
    exact FitsAlts_up _ _ _ fun b hb t ht hs y => FitsV_up t hs y
  | .tuple ts, h, x => by
    rw [FitsV_tuple, FitsV_tuple]
    exact FitsVs_up ts h x fun t ht hs y => FitsV_up t hs y
  | .list t, h, xs => by
    have ht : t.isStructureFree T = true := by simpa using h
    erw [Ty.up_list t h ht, FitsV_list, FitsV_list, List.length_map]
    exact and_congr_right fun _ => List.forall_mem_map.trans (forall_congr' fun y => imp_congr_right fun _ => FitsV_up t ht y)
  | .bag t, h, xs => by
    have ht : t.isStructureFree T = true := by simpa using h
    erw [Ty.up_bag t h ht, FitsV_bag, FitsV_bag, List.length_map]
    exact and_congr_right fun _ => List.forall_mem_map.trans (forall_congr' fun y => imp_congr_right fun _ => FitsV_up t ht y)
  | .table k w, h, x => by
    have hkw : k.isStructureFree T = true ∧ w.isStructureFree T = true := by simpa using h
    rw [FitsV_table, FitsV_table, Ty.up_table k w h hkw.1 hkw.2, List.length_map]
    exact and_congr_right fun _ => List.forall_mem_map.trans (forall_congr' fun e => imp_congr_right fun _ =>
      and_congr (FitsV_up k hkw.1 e.1) (FitsV_up w hkw.2 e.2))
  | .int, _, _ | .str, _, _ | .bool, _, _ | .fn .., _, _ | .param _, _, _ | .point _, _, _ | .span, _, _ | .id, _, _
  | .dsl .., _, _ => by simp only [FitsV]
termination_by t => t.size T

end

theorem fillSlots_isSome (n : Nat) (item : List Val) (zs : List (List Val)) : (fillSlots n item zs).isSome ↔ zs.length ≤ n := by
  unfold fillSlots; split <;> simp_all

theorem bind_fill_isSome {α : Type} (g : α → Option (List Val)) (xs : List α) (n : Nat) (item : List Val)
    (f : List (Bool × List Val) → Val) : (((xs.mapM g).bind (fillSlots n item)).map f).isSome ↔ (∀ x ∈ xs, (g x).isSome) ∧ xs.length ≤ n := by
  rw [Option.isSome_map]
  cases h : xs.mapM g with
  | none =>
    have : ¬ ∀ x ∈ xs, (g x).isSome := fun hs => by have := (mapM_isSome_iff g xs).2 hs; simp [h] at this
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    exact fun hs => absurd hs this
  | some zs =>
    have hl := mapM_some_length g xs zs h
    simp only [Option.bind_some, fillSlots_isSome, hl]
    exact ⟨fun hn => ⟨(mapM_isSome_iff g xs).1 (by simp [h]), hn⟩, fun hh => hh.2⟩

section
variable {L : LayoutTypes} {D : Dsl → List Ty → Carrier} {caps : List (Ty × Nat)}

theorem fitsVs_of_sizes : (ts : List Ty) → (x : (Ty.semsWith D T ts).1) →
    (∀ t ∈ ts, ∀ y : (Ty.semWith D T t).1, (∀ p ∈ Ty.sizes t y, p ∈ caps) → FitsV L.count t y) →
    (∀ p ∈ (Dens.mapMem ts x fun t _ z => Ty.sizes t z).flatten, p ∈ caps) → FitsVs L.count ts x
  | [], _, _, _ => trivial
  | t :: ts, (x, xs), ih, hs => by
    simp only [Dens.mapMem_cons, List.flatten_cons, List.mem_append] at hs
    exact ⟨ih t List.mem_cons_self x fun p hp => hs p (.inl hp),
      fitsVs_of_sizes ts xs (fun u hu => ih u (List.mem_cons_of_mem _ hu)) fun p hp => hs p (.inr hp)⟩

theorem fitsV_of_sizes (hc : ∀ u, longestCap caps u ≤ L.count u) :
    (t : Ty) → (x : (Ty.semWith D T t).1) → (∀ p ∈ Ty.sizes t x, p ∈ caps) →
    FitsV L.count t x
  | .list t, xs, hs => by
    simp only [Ty.sizes, List.mem_cons] at hs
    exact FitsV_list.2 ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _),
      fun x hx => fitsV_of_sizes hc t x fun p hp => hs p (.inr (List.mem_flatMap.2 ⟨x, hx, hp⟩))⟩
  | .bag t, xs, hs => by
    simp only [Ty.sizes, List.mem_cons] at hs
    exact FitsV_bag.2 ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _),
      fun x hx => fitsV_of_sizes hc t x fun p hp => hs p (.inr (List.mem_flatMap.2 ⟨x, hx, hp⟩))⟩
  | .table k w, x, hs => by
    simp only [Ty.sizes, List.mem_cons, List.mem_flatMap, List.mem_append] at hs
    exact FitsV_table.2 ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _), fun e he =>
      ⟨fitsV_of_sizes hc k e.1 fun p hp => hs p (.inr ⟨e, he, .inl hp⟩),
        fitsV_of_sizes hc w e.2 fun p hp => hs p (.inr ⟨e, he, .inr hp⟩)⟩⟩
  | .tuple ts, x, hs => by
    simp only [Ty.sizes] at hs
    exact FitsV_tuple.2 (fitsVs_of_sizes ts x (fun t _ y => fitsV_of_sizes hc t y) hs)
  | .adt i a, x, hs => by
    simp only [Ty.sizes] at hs
    refine FitsV_adt.2 ((Alts.all_iff_view _ _).2 ?_)
    exact fitsVs_of_sizes _ _ (fun t _ y => fitsV_of_sizes hc t y) hs
  | .int, _, _ => by simp [FitsV]
  | .str, _, _ => by simp [FitsV]
  | .point _, _, _ => by simp [FitsV]
  | .span, _, _ => by simp [FitsV]
  | .bool, _, _ => by simp [FitsV]
  | .id, _, _ => by simp [FitsV]
  | .dsl .., _, _ => by simp [FitsV]
  | .fn .., _, _ => by simp [FitsV]
  | .param _, _, _ => by simp [FitsV]
termination_by t => t.size T

end

section
variable {T : Signatures} {S : Ty → Nat} {n : Nat}

theorem fitsVs_of_maxItemsOks : (ts : List Ty) → (x : (Ty.semsWith Dsl.base T ts).1) →
    (∀ t ∈ ts, ∀ y : t.den0 T, Ty.maxItemsOk (some n) t y = true → FitsV S t y) →
    Ty.maxItemsOks (some n) ts x = true → FitsVs S ts x
  | [], _, _, _ => trivial
  | t :: ts, (x, xs), ih, h => by
    simp only [Dens.all, Bool.and_eq_true] at h
    exact ⟨ih t List.mem_cons_self x h.1, fitsVs_of_maxItemsOks ts xs (fun u hu => ih u (List.mem_cons_of_mem _ hu)) h.2⟩

/-- A value whose collections have at most `n` items fits slots that give each of its types' collections at least `n`. -/
theorem fitsV_of_maxItemsOk : (t : Ty) → (x : t.den0 T) → (∀ u ∈ Ty.collections T t, n ≤ S u) →
    Ty.maxItemsOk (some n) t x = true → FitsV S t x
  | .list t, xs, hS, h => by
    simp only [Ty.collections, List.mem_cons, forall_eq_or_imp] at hS
    simp only [Ty.maxItemsOk, Written.le, Bool.and_eq_true, decide_eq_true_eq] at h
    exact FitsV_list.2 ⟨Nat.le_trans h.1 hS.1, fun x hx => fitsV_of_maxItemsOk t x hS.2 (List.all_eq_true.1 h.2 x hx)⟩
  | .bag t, xs, hS, h => by
    simp only [Ty.collections, List.mem_cons, forall_eq_or_imp] at hS
    simp only [Ty.maxItemsOk, Written.le, Bool.and_eq_true, decide_eq_true_eq] at h
    exact FitsV_bag.2 ⟨Nat.le_trans h.1 hS.1, fun x hx => fitsV_of_maxItemsOk t x hS.2 (List.all_eq_true.1 h.2 x hx)⟩
  | .table k w, x, hS, h => by
    simp only [Ty.collections, List.cons_append, List.mem_cons, List.mem_append, forall_eq_or_imp] at hS
    simp only [Ty.maxItemsOk, Written.le, Bool.and_eq_true, decide_eq_true_eq] at h
    exact FitsV_table.2 ⟨Nat.le_trans h.1 hS.1, fun e he => by
      have := List.all_eq_true.1 h.2 e he
      simp only [Bool.and_eq_true] at this
      exact ⟨fitsV_of_maxItemsOk k e.1 (fun u hu => hS.2 u (.inl hu)) this.1,
        fitsV_of_maxItemsOk w e.2 (fun u hu => hS.2 u (.inr hu)) this.2⟩⟩
  | .tuple ts, x, hS, h => by
    simp only [Ty.collections, List.mem_flatMap] at hS
    rw [Ty.maxItemsOk_tuple] at h
    exact FitsV_tuple.2 (fitsVs_of_maxItemsOks ts x (fun t ht y => fitsV_of_maxItemsOk t y fun u hu => hS u ⟨t, ht, hu⟩) h)
  | .adt i a, x, hS, h => by
    rw [Ty.maxItemsOk_adt] at h
    refine FitsV_adt.2 ((Alts.all_iff_view _ _).2 ?_)
    exact fitsVs_of_maxItemsOks _ _ (fun t ht y => fitsV_of_maxItemsOk t y fun u hu =>
      hS u (Ty.mem_collections_adt (List.get_mem _ _) ht hu)) h
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ | .id, _, _, _ | .dsl .., _, _, _
  | .fn .., _, _, _ | .param _, _, _, _ => by simp [FitsV]
termination_by t => t.size T

theorem fitsV_of_named {m : Nat} (t : Ty) (x : t.den0 T) (hS : ∀ u ∈ Ty.collections T t, n ≤ S u) (hm : m ≤ S t)
    (h : Ty.named (some n) m t x = true) : FitsV S t x := by
  cases t <;> first
    | exact fitsV_of_maxItemsOk _ x hS h
    | (simp only [Ty.named, Bool.and_eq_true, decide_eq_true_eq] at h
       simp only [Ty.collections, List.cons_append, List.mem_cons, List.mem_append, forall_eq_or_imp] at hS
       first
        | exact FitsV_list.2 ⟨Nat.le_trans h.1 hm, fun x hx => fitsV_of_maxItemsOk _ x hS.2 (List.all_eq_true.1 h.2 x hx)⟩
        | exact FitsV_bag.2 ⟨Nat.le_trans h.1 hm, fun x hx => fitsV_of_maxItemsOk _ x hS.2 (List.all_eq_true.1 h.2 x hx)⟩
        | exact FitsV_table.2 ⟨Nat.le_trans h.1 hm, fun e he => by
            have := List.all_eq_true.1 h.2 e he
            simp only [Bool.and_eq_true] at this
            exact ⟨fitsV_of_maxItemsOk _ e.1 (fun u hu => hS.2 u (.inl hu)) this.1,
              fitsV_of_maxItemsOk _ e.2 (fun u hu => hS.2 u (.inr hu)) this.2⟩⟩)

theorem fitsVs_of_fieldsFrom {w : Written} (hw : w.maxItems = some n) : (j : Nat) → (ts : List Ty) → (x : (Ty.semsWith Dsl.base T ts).1) →
    (∀ t ∈ ts, ∀ u ∈ Ty.collections T t, n ≤ S u) → (∀ i t, ts[i]? = some t → ∀ m, (j + i, m) ∈ w.fields → m ≤ S t) →
    w.fieldsFrom j ts x = true → FitsVs S ts x
  | _, [], _, _, _, _ => trivial
  | j, t :: ts, (x, xs), hS, hm, h => by
    simp only [Written.fieldsFrom, Bool.and_eq_true] at h
    refine ⟨?_, fitsVs_of_fieldsFrom hw (j + 1) ts xs (fun u hu => hS u (List.mem_cons_of_mem _ hu))
      (fun i u hu m hf => hm (i + 1) u hu m (by rwa [Nat.add_right_comm] at hf)) h.2⟩
    have h1 := h.1
    unfold Written.field at h1
    rw [hw] at h1
    split at h1
    · exact fitsV_of_named t x (hS t List.mem_cons_self) (hm 0 t rfl _ (by
      obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 ‹w.fields.lookup j = _›
      rw [Nat.add_zero, e]; exact List.mem_append_right _ List.mem_cons_self)) h1
    · exact fitsV_of_maxItemsOk t x (hS t List.mem_cons_self) h1

theorem fitsV_of_alts {w : Written} (hw : w.maxItems = some n) : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base T vs).1) →
    (∀ a ∈ vs, ∀ t ∈ a.tys, ∀ u ∈ Ty.collections T t, n ≤ S u) →
    (∀ a ∈ vs, ∀ i t, a.tys[i]? = some t → ∀ m, (i, m) ∈ w.fields → m ≤ S t) →
    w.alts vs x = true → Alts.All (fun _ y => FitsVs S _ y) x
  | [], x, _, _, _ => nomatch x
  | a :: _, .inl x, hS, hm, h => fitsVs_of_fieldsFrom hw 0 a.tys x (hS a List.mem_cons_self)
      (fun i t ht m hf => hm a List.mem_cons_self i t ht m (by rwa [Nat.zero_add] at hf)) h
  | _ :: vs, .inr x, hS, hm, h => fitsV_of_alts hw vs x (fun a ha => hS a (List.mem_cons_of_mem _ ha))
      (fun a ha => hm a (List.mem_cons_of_mem _ ha)) h

theorem fitsV_of_data {w : Written} (hw : w.maxItems = some n) (d : Ty) (x : d.den0 T) (hS : ∀ u ∈ Ty.collections T d, n ≤ S u)
    (hf : ∀ i m, (i, m) ∈ w.fields → ∃ t, HasFieldAt T d i t ∧ m ≤ S t) (h : w.data d x = true) : FitsV S d x := by
  cases d with
  | adt i a =>
    refine FitsV_adt.2 (fitsV_of_alts hw _ _ (fun a0 h0 t ht u hu => hS u (Ty.mem_collections_adt h0 ht hu)) ?_ h)
    intro a0 h0 j t ht m hm
    obtain ⟨t', ⟨_, _, e, hall⟩, hle⟩ := hf j m hm
    cases e
    cases ht.symm.trans (hall a0 h0)
    exact hle
  | _ => exact fitsV_of_maxItemsOk _ x hS (hw ▸ h)

end

section
variable {T : Program} {v : ServiceV T} (sl : Slots v) (h : v.pastBounds sl.bounds = [])
include h

theorem Slots.data_fits : FitsV sl.count v.data v.initial :=
  fitsV_of_data (w := sl.bounds.written) rfl _ _ (sl.rest v.data List.mem_cons_self) (fun i m hm => by
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hm
    obtain ⟨j, hj, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    exact ⟨_, CollectionV.field_hasTy hj, sl.except c hc⟩) (v.data_within h)

theorem Slots.state_fits {m : MachineV T v.data v.event} (hm : m ∈ v.machines) : FitsV sl.count m.state m.initial :=
  fitsV_of_maxItemsOk _ _ (sl.rest _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))) (v.state_within h hm)

theorem Slots.caller_fits {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) {c : v.caller.den0 T} (hc : c ∈ x.callers.1) :
    FitsV sl.count v.caller c :=
  fitsV_of_maxItemsOk _ _ (sl.rest _ (List.mem_cons_of_mem _ List.mem_cons_self)) (v.caller_within h hx hc)

end

section
variable {L : LayoutTypes} {D : Dsl → List Ty → Prop}

theorem embedVs_iff : (ts : List Ty) → (x : Ty.dens T ts) →
    (∀ t ∈ ts, ∀ y : t.den T, (embedV L t y).isSome ↔ FitsV L.count t y) → ((embedVs L ts x).isSome ↔ FitsVs L.count ts x)
  | [], _, _ => by simp only [embedVs, embedsMem, FitsVs, Option.isSome_some]; exact ⟨fun _ => by trivial, fun _ => by trivial⟩
  | t :: ts, (x, xs), ih => by
    have e1 := ih t List.mem_cons_self x
    have e2 := embedVs_iff ts xs fun u hu => ih u (List.mem_cons_of_mem _ hu)
    simp only [embedVs, FitsVs] at e2 ⊢
    simp only [embedsMem, Dens.All]
    rw [← e1, ← e2]
    cases embedV L t x <;> cases embedsMem ts xs (fun t _ => embedV L t) <;> simp

theorem embedAlts_iff (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) →
    (∀ a ∈ vs, ∀ t ∈ a.tys, ∀ y : t.den T, (embedV L t y).isSome ↔ FitsV L.count t y) →
    ((embedAlts L d k vs x).isSome ↔ Alts.All (fun v y => FitsVs L.count (vs.get v).tys y) x)
  | _, [], x, _ => nomatch x
  | k, a :: _, .inl x, ih => by
    simp only [embedAlts, embedAltsMem, Option.isSome_map]
    exact embedVs_iff a.tys x (ih a List.mem_cons_self)
  | k, _ :: vs, .inr y, ih => by
    simp only [embedAlts, embedAltsMem]
    exact embedAlts_iff d (k + 1) vs y fun b hb => ih b (List.mem_cons_of_mem _ hb)

theorem embed_iff : (t : Ty) → LayoutTypes.HasWith L D T t → t.embeddable T = true → (x : t.den T) →
    ((embedV L t x).isSome ↔ FitsV L.count t x)
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by simp [embedV, FitsV]
  | .dsl k a, _, he, _ => by
    simp only [Ty.embeddable_dsl, beq_iff_eq] at he; subst he; simp [embedV, FitsV]
  | .id, hh, _, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 (LayoutTypes.HasWith_id.1 hh)
    simp [embedV, FitsV, hf]
  | .adt i a, hh, he, x => by
    obtain ⟨hs, hf⟩ := LayoutTypes.HasWith_adt.1 hh
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    have he' := Ty.embeddable_adt.1 he
    rw [embedV, FitsV_adt]
    simp only [hf]
    exact embedAlts_iff d 0 _ (Adt.toAlts x) fun a ha t ht y => embed_iff t (hs a ha t ht) (he' a ha t ht) y
  | .tuple ts, hh, he, x => by
    obtain ⟨hs, hf⟩ := LayoutTypes.HasWith_tuple.1 hh
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    have he' := Ty.embeddable_tuple.1 he
    rw [embedV, FitsV_tuple]
    simp only [hf, Option.isSome_map]
    exact embedVs_iff ts x fun t ht y => embed_iff t (hs t ht) (he' t ht) y
  | .list t, hh, he, xs => by
    obtain ⟨ht, hp, hl⟩ := LayoutTypes.HasWith_list.1 hh
    have he : t.embeddable T = true := by simpa [Ty.embeddable] using he
    obtain ⟨⟨d, n⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨⟨dt, m⟩, hp⟩ := Option.isSome_iff_exists.1 hp
    rw [embedV, FitsV_list]
    simp only [LayoutTypes.coll?_of hl hp, LayoutTypes.count_of_find hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).trans ?_
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun x hx => ?_⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, a⟩⟩
    · exact (embed_iff t ht he x).1 (by simpa using a x hx)
    · simpa using (embed_iff t ht he x).2 (b x hx)
  | .bag t, hh, he, xs => by
    obtain ⟨ht, hp, hl⟩ := LayoutTypes.HasWith_bag.1 hh
    have he : t.embeddable T = true := by simpa [Ty.embeddable] using he
    obtain ⟨⟨d, n⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨⟨dt, m⟩, hp⟩ := Option.isSome_iff_exists.1 hp
    rw [embedV, FitsV_bag]
    simp only [LayoutTypes.coll?_of hl hp, LayoutTypes.count_of_find hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).trans ?_
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun x hx => ?_⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, a⟩⟩
    · exact (embed_iff t ht he x).1 (by simpa using a x hx)
    · simpa using (embed_iff t ht he x).2 (b x hx)
  | .table k w, hh, he, x => by
    obtain ⟨hk, hw, hp, hl⟩ := LayoutTypes.HasWith_table.1 hh
    simp only [Ty.embeddable_table, Bool.and_eq_true] at he
    obtain ⟨⟨d, n⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨⟨dt, m⟩, hp⟩ := Option.isSome_iff_exists.1 hp
    rw [embedV, FitsV_table]
    simp only [LayoutTypes.coll?_of hl hp, LayoutTypes.count_of_find hl]
    refine (bind_fill_isSome (fun e => (embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]) x.1 n _
      (slotsVal d dt)).trans ?_
    have hpair : ∀ e : k.den T × w.den T, (((embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]).isSome ↔
        FitsV L.count k e.1 ∧ FitsV L.count w e.2) := by
      intro e
      rw [← embed_iff k hk he.1 e.1, ← embed_iff w hw he.2 e.2]
      cases embedV L k e.1 <;> cases embedV L w e.2 <;> simp
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun e he' => (hpair e).1 (a e he')⟩, fun ⟨a, b⟩ => ⟨fun e he' => (hpair e).2 (b e he'), a⟩⟩
  | .fn .., _, he, _ | .param _, _, he, _ => by simp [Ty.embeddable] at he
termination_by t => t.size T

end

section
variable {T : Program} {L : Layout T} {D : Dsl → List Ty → Prop} {v : ServiceV T}

def MachinesFit (S : Ty → Nat) {d e : Ty} : {ms : List (MachineV T d e)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts sms => FitsV S m.table (m.tableOf insts) ∧ MachinesFit S sms

theorem embedMachines_iff : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) →
    (∀ m ∈ ms, LayoutTypes.HasWith L D T m.table ∧ m.table.embeddable T = true) → ((embedMachines L sms).isSome ↔ MachinesFit L.count sms)
  | _, .nil, _ => by simp [embedMachines, MachinesFit]
  | m :: _, .cons insts sms, hm => by
    have ih := embedMachines_iff sms fun m' h => hm m' (by simp [h])
    have e := (embed_iff (T := T) m.table (hm m (by simp)).1 (hm m (by simp)).2 (Ty.up _ m.table_isStructureFree (m.tableOf insts))).trans
      (FitsV_up ..)
    simp only [embedMachines, MachinesFit]
    rw [← e, ← ih]
    cases embedV L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts)) <;> cases embedMachines L sms <;> simp

end

end Tazuna.Smt
