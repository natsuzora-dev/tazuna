import Tazuna.Smt.State
import Tazuna.Smt.LayoutHas
import Tazuna.Semantics.Checked

namespace Tazuna.Smt

variable {T : Ir.Signatures}

open Tazuna.Ir

section
variable (L : LayoutTypes)

/-- Every collection a value of type `t` holds has at most its type's slot count in `L`. -/
def FitsV : (t : Ty) → t.den T → Prop
  | .list t, xs => (show List (t.den T) from xs).length ≤ L.count (.list t) ∧ ∀ x ∈ (show List (t.den T) from xs), FitsV t x
  | .bag t, xs => (show List (t.den T) from xs).length ≤ L.count (.bag t) ∧ ∀ x ∈ (show List (t.den T) from xs), FitsV t x
  | .table k w, x => x.1.length ≤ L.count (.table k w) ∧ ∀ e ∈ x.1, FitsV k e.1 ∧ FitsV w e.2
  | .tuple ts, x => Dens.All ts (fun t _ y => FitsV t y) x
  | .adt _ _, x => Alts.All (fun _ y => Dens.All _ (fun t _ z => FitsV t z) y) (Adt.toAlts x)
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => True
termination_by t => t.size T

/-- `FitsV` value by value. -/
abbrev FitsVs (ts : List Ty) (x : Ty.dens T ts) : Prop := Dens.All ts (fun t _ y => FitsV L t y) x

end

/-! One step of `FitsV` per former (it is well-founded, so it unfolds only by its equations). -/
section FitsStep
variable {L : LayoutTypes}
theorem FitsV_list {t : Ty} {xs : (Ty.list t).den T} :
    FitsV L (.list t) xs ↔ (show List (t.den T) from xs).length ≤ L.count (.list t) ∧
      ∀ x ∈ (show List (t.den T) from xs), FitsV L t x := by simp only [FitsV]
theorem FitsV_bag {t : Ty} {xs : (Ty.bag t).den T} :
    FitsV L (.bag t) xs ↔ (show List (t.den T) from xs).length ≤ L.count (.bag t) ∧
      ∀ x ∈ (show List (t.den T) from xs), FitsV L t x := by simp only [FitsV]
theorem FitsV_table {k w : Ty} {x : (Ty.table k w).den T} :
    FitsV L (.table k w) x ↔ x.1.length ≤ L.count (.table k w) ∧ ∀ e ∈ x.1, FitsV L k e.1 ∧ FitsV L w e.2 := by
  simp only [FitsV]
theorem FitsV_tuple {ts : List Ty} {x : (Ty.tuple ts).den T} : FitsV L (.tuple ts) x ↔ FitsVs L ts x := by
  simp only [FitsVs, FitsV]
theorem FitsV_adt {n : TypeName} {a : List Ty} {x : (Ty.adt n a).den T} :
    FitsV L (.adt n a) x ↔ Alts.All (fun _ y => FitsVs L _ y) (Adt.toAlts x) := by simp only [FitsVs, FitsV]
end FitsStep

theorem fillSlots_isSome (n : Nat) (item : List Val) (zs : List (List Val)) : (fillSlots n item zs).isSome ↔ zs.length ≤ n := by
  unfold fillSlots; split <;> simp_all

theorem count_of_find {L : LayoutTypes} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : L.count t = n := by
  simp [LayoutTypes.count, h]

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
variable {L : LayoutTypes} {D : Dsl → List Ty → Prop} {caps : List (Ty × Nat)}

theorem fitsVs_of_sizes : (ts : List Ty) → (x : Ty.dens T ts) →
    (∀ t ∈ ts, ∀ y : t.den T, (∀ p ∈ Ty.sizes t y, p ∈ caps) → FitsV L t y) →
    (∀ p ∈ (Dens.mapMem ts x fun t _ z => Ty.sizes t z).flatten, p ∈ caps) → FitsVs L ts x
  | [], _, _, _ => trivial
  | t :: ts, (x, xs), ih, hs => by
    simp only [Dens.mapMem_cons, List.flatten_cons, List.mem_append] at hs
    exact ⟨ih t List.mem_cons_self x fun p hp => hs p (.inl hp),
      fitsVs_of_sizes ts xs (fun u hu => ih u (List.mem_cons_of_mem _ hu)) fun p hp => hs p (.inr hp)⟩

theorem fitsV_of_sizes (hc : ∀ u, u.isStructureFree T = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (t : Ty) → LayoutTypes.HasWith L D T t → t.isStructureFree T = true → (x : t.den T) → (∀ p ∈ Ty.sizes t x, p ∈ caps) →
    FitsV L t x
  | .list t, hh, hd, xs, hs => by
    obtain ⟨ht, _, hl⟩ := LayoutTypes.HasWith_list.1 hh
    simp only [Ty.sizes, List.mem_cons] at hs
    exact FitsV_list.2 ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _ hd hl),
      fun x hx => fitsV_of_sizes hc t ht (by simpa using hd) x fun p hp => hs p (.inr (List.mem_flatMap.2 ⟨x, hx, hp⟩))⟩
  | .bag t, hh, hd, xs, hs => by
    obtain ⟨ht, _, hl⟩ := LayoutTypes.HasWith_bag.1 hh
    simp only [Ty.sizes, List.mem_cons] at hs
    exact FitsV_bag.2 ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _ hd hl),
      fun x hx => fitsV_of_sizes hc t ht (by simpa using hd) x fun p hp => hs p (.inr (List.mem_flatMap.2 ⟨x, hx, hp⟩))⟩
  | .table k w, hh, hd, x, hs => by
    obtain ⟨hk, hw, _, hl⟩ := LayoutTypes.HasWith_table.1 hh
    simp only [Ty.sizes, List.mem_cons, List.mem_flatMap, List.mem_append] at hs
    have hd' : k.isStructureFree T = true ∧ w.isStructureFree T = true := by simpa using hd
    exact FitsV_table.2 ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _ hd hl), fun e he =>
      ⟨fitsV_of_sizes hc k hk hd'.1 e.1 fun p hp => hs p (.inr ⟨e, he, .inl hp⟩),
        fitsV_of_sizes hc w hw hd'.2 e.2 fun p hp => hs p (.inr ⟨e, he, .inr hp⟩)⟩⟩
  | .tuple ts, hh, hd, x, hs => by
    have hts := (LayoutTypes.HasWith_tuple.1 hh).1
    have hd' := Ty.isStructureFrees_iff.1 (by simpa using hd)
    simp only [Ty.sizes] at hs
    exact FitsV_tuple.2 (fitsVs_of_sizes ts x (fun t ht y => fitsV_of_sizes hc t (hts t ht) (hd' t ht) y) hs)
  | .adt i a, hh, hd, x, hs => by
    have hvs := (LayoutTypes.HasWith_adt.1 hh).1
    have hd' := Ty.isStructureFree_adt_iff.1 hd
    simp only [Ty.sizes] at hs
    refine FitsV_adt.2 ((Alts.all_iff_view _ _).2 ?_)
    exact fitsVs_of_sizes _ _ (fun t ht y => fitsV_of_sizes hc t (hvs _ (List.get_mem _ _) t ht)
      (hd' _ (List.get_mem _ _) t ht) y) hs
  | .int, _, _, _, _ => by simp [FitsV]
  | .str, _, _, _, _ => by simp [FitsV]
  | .point _, _, _, _, _ => by simp [FitsV]
  | .span, _, _, _, _ => by simp [FitsV]
  | .bool, _, _, _, _ => by simp [FitsV]
  | .id, _, _, _, _ => by simp [FitsV]
  | .dsl .., _, _, _, _ => by simp [FitsV]
  | .fn .., _, _, _, _ => by simp [FitsV]
  | .param _, _, _, _, _ => by simp [FitsV]
termination_by t => t.size T

end

section
variable {L : LayoutTypes} {D : Dsl → List Ty → Prop}

theorem embedVs_iff : (ts : List Ty) → (x : Ty.dens T ts) →
    (∀ t ∈ ts, ∀ y : t.den T, (embedV L t y).isSome ↔ FitsV L t y) → ((embedVs L ts x).isSome ↔ FitsVs L ts x)
  | [], _, _ => by simp only [embedVs, embedsMem, FitsVs, Option.isSome_some]; exact ⟨fun _ => by trivial, fun _ => by trivial⟩
  | t :: ts, (x, xs), ih => by
    have e1 := ih t List.mem_cons_self x
    have e2 := embedVs_iff ts xs fun u hu => ih u (List.mem_cons_of_mem _ hu)
    simp only [embedVs, FitsVs] at e2 ⊢
    simp only [embedsMem, Dens.All]
    rw [← e1, ← e2]
    cases embedV L t x <;> cases embedsMem ts xs (fun t _ => embedV L t) <;> simp

theorem embedAlts_iff (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) →
    (∀ a ∈ vs, ∀ t ∈ a.tys, ∀ y : t.den T, (embedV L t y).isSome ↔ FitsV L t y) →
    ((embedAlts L d k vs x).isSome ↔ Alts.All (fun v y => FitsVs L (vs.get v).tys y) x)
  | _, [], x, _ => nomatch x
  | k, a :: _, .inl x, ih => by
    simp only [embedAlts, embedAltsMem, Option.isSome_map]
    exact embedVs_iff a.tys x (ih a List.mem_cons_self)
  | k, _ :: vs, .inr y, ih => by
    simp only [embedAlts, embedAltsMem]
    exact embedAlts_iff d (k + 1) vs y fun b hb => ih b (List.mem_cons_of_mem _ hb)

theorem embed_iff : (t : Ty) → LayoutTypes.HasWith L D T t → t.embeddable T = true → (x : t.den T) →
    ((embedV L t x).isSome ↔ FitsV L t x)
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
    simp only [LayoutTypes.coll?_of hl hp, count_of_find hl]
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
    simp only [LayoutTypes.coll?_of hl hp, count_of_find hl]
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
    simp only [LayoutTypes.coll?_of hl hp, count_of_find hl]
    refine (bind_fill_isSome (fun e => (embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]) x.1 n _
      (slotsVal d dt)).trans ?_
    have hpair : ∀ e : k.den T × w.den T, (((embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]).isSome ↔
        FitsV L k e.1 ∧ FitsV L w e.2) := by
      intro e
      rw [← embed_iff k hk he.1 e.1, ← embed_iff w hw he.2 e.2]
      cases embedV L k e.1 <;> cases embedV L w e.2 <;> simp
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun e he' => (hpair e).1 (a e he')⟩, fun ⟨a, b⟩ => ⟨fun e he' => (hpair e).2 (b e he'), a⟩⟩
  | .fn .., _, he, _ | .param _, _, he, _ => by simp [Ty.embeddable] at he
termination_by t => t.size T

end

section
variable {T : Program} {L : Layout T} {D : Dsl → List Ty → Prop} {v : ServiceV T}

def MachinesFit (L : Layout T) : {ms : List (MachineV T v.data v.event)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts sms => FitsV (T := T) L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts)) ∧ MachinesFit L sms

theorem embedMachines_iff : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) →
    (∀ m ∈ ms, LayoutTypes.HasWith L D T m.table ∧ m.table.embeddable T = true) → ((embedMachines L sms).isSome ↔ MachinesFit L sms)
  | _, .nil, _ => by simp [embedMachines, MachinesFit]
  | m :: _, .cons insts sms, hm => by
    have ih := embedMachines_iff sms fun m' h => hm m' (by simp [h])
    have e := embed_iff (T := T) m.table (hm m (by simp)).1 (hm m (by simp)).2 (Ty.up _ m.table_isStructureFree (m.tableOf insts))
    simp only [embedMachines, MachinesFit]
    rw [← e, ← ih]
    cases embedV L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts)) <;> cases embedMachines L sms <;> simp

theorem embedState_iff {v : ServiceV T} {lf : LayoutFacts v} (s : State v) (pv : PendingVal lf)
    (hr : LayoutTypes.HasWith L D T v.data) (her : v.data.embeddable T = true) (hp : LayoutTypes.HasWith L D lf.table pendingTable)
    (hep : pendingTable.embeddable lf.table = true) (hm : ∀ m ∈ v.machines, LayoutTypes.HasWith L D T m.table ∧ m.table.embeddable T = true) :
    (embedState L s pv).isSome ↔
      FitsV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) ∧ FitsV (T := lf.table) L pendingTable pv ∧ MachinesFit L s.machines := by
  have e1 := embed_iff (T := T) v.data hr her (Ty.up _ v.data_isStructureFree s.data)
  have e2 := embed_iff pendingTable hp hep pv
  have e3 := embedMachines_iff s.machines hm
  simp only [embedState, embedPending]
  rw [← e1, ← e2, ← e3]
  cases embedV L v.data (Ty.up _ v.data_isStructureFree s.data) <;>
    cases embedV L pendingTable pv <;> cases embedMachines L s.machines <;> simp

end

end Tazuna.Smt
