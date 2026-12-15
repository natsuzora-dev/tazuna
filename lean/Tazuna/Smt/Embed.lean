import Tazuna.Smt.State
import Tazuna.Smt.LayoutHas
import Tazuna.Semantics.Checked

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable (L : Layout)

mutual
def FitsV : (t : Ty) → t.den T → Prop
  | .list t, xs => (show List (t.den T) from xs).length ≤ L.count (.list t) ∧ ∀ x ∈ (show List (t.den T) from xs), FitsV t x
  | .bag t, xs => (show List (t.den T) from xs).length ≤ L.count (.bag t) ∧ ∀ x ∈ (show List (t.den T) from xs), FitsV t x
  | .table k w, x => x.1.length ≤ L.count (.table k w) ∧ ∀ e ∈ x.1, FitsV k e.1 ∧ FitsV w e.2
  | .tuple ts, x => FitsVs ts x
  | .adt _ _ vs, x => FitsAlts vs x
  | .int, _ | .str, _ | .bool, _ | .fn .., _ | .param _, _ | .point _, _ | .span, _ | .id, _ | .dsl .., _ => True
def FitsVs : (ts : List Ty) → Ty.dens T ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => FitsV t x ∧ FitsVs ts xs
def FitsAlts : (vs : List (Alt Ty)) → Ty.alts T vs → Prop
  | [], _ => True
  | ⟨_, fs⟩ :: _, .inl x => FitsFields fs x
  | _ :: vs, .inr y => FitsAlts vs y
def FitsFields : (ts : List (Field Ty)) → Ty.fdens T ts → Prop
  | [], _ => True
  | ⟨_, t⟩ :: ts, (x, xs) => FitsV t x ∧ FitsFields ts xs
end

end

theorem fillSlots_isSome (n : Nat) (item : List Val) (zs : List (List Val)) : (fillSlots n item zs).isSome ↔ zs.length ≤ n := by
  unfold fillSlots; split <;> simp_all

theorem count_of_find {L : Layout} {t : Ty} {d n : Nat} (h : L.find? t = some (d, n)) : L.count t = n := by
  simp [Layout.count, h]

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
variable {L : Layout} {D : Dsl → List Ty → Prop} {caps : List (Ty × Nat)}

mutual
theorem fitsV_of_sizes (hc : ∀ u, u.isStructureFree = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (t : Ty) → Layout.HasWith L D t → t.isStructureFree = true → (x : t.den T) → (∀ p ∈ Ty.sizes t x, p ∈ caps) → FitsV L t x
  | .list t, ⟨ht, _, hl⟩, hd, xs, hs => by
    simp only [Ty.sizes, List.mem_cons] at hs
    exact ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _ hd hl),
      fun x hx => fitsV_of_sizes hc t ht hd x fun p hp => hs p (.inr (List.mem_flatMap.2 ⟨x, hx, hp⟩))⟩
  | .bag t, ⟨ht, _, hl⟩, hd, xs, hs => by
    simp only [Ty.sizes, List.mem_cons] at hs
    exact ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _ hd hl),
      fun x hx => fitsV_of_sizes hc t ht hd x fun p hp => hs p (.inr (List.mem_flatMap.2 ⟨x, hx, hp⟩))⟩
  | .table k w, ⟨hk, hw, _, hl⟩, hd, x, hs => by
    simp only [Ty.sizes, List.mem_cons, List.mem_flatMap, List.mem_append] at hs
    have hd' : k.isStructureFree = true ∧ w.isStructureFree = true := by simpa [Ty.isStructureFree] using hd
    exact ⟨Nat.le_trans (longestCap_ge rfl (hs _ (.inl rfl))) (hc _ hd hl), fun e he =>
      ⟨fitsV_of_sizes hc k hk hd'.1 e.1 fun p hp => hs p (.inr ⟨e, he, .inl hp⟩),
        fitsV_of_sizes hc w hw hd'.2 e.2 fun p hp => hs p (.inr ⟨e, he, .inr hp⟩)⟩⟩
  | .tuple ts, ⟨hts, _⟩, hd, x, hs => fitsVs_of_sizes hc ts hts hd x hs
  | .adt _ _ vs, ⟨hvs, _⟩, hd, x, hs => fitsAlts_of_sizes hc vs hvs hd x hs
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _
  | .id, _, _, _, _ | .dsl .., _, _, _, _ | .fn .., _, _, _, _ | .param _, _, _, _, _ => by simp [FitsV]
theorem fitsVs_of_sizes (hc : ∀ u, u.isStructureFree = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (ts : List Ty) → Layout.HasWiths L D ts → Ty.isStructureFrees ts = true → (x : Ty.dens T ts) →
    (∀ p ∈ Ty.sizesVs ts x, p ∈ caps) → FitsVs L ts x
  | [], _, _, _, _ => trivial
  | t :: ts, ⟨ht, hts⟩, hd, (x, xs), hs => by
    simp only [Ty.sizesVs, List.mem_append] at hs
    have hd' : t.isStructureFree = true ∧ Ty.isStructureFrees ts = true := by simpa [Ty.isStructureFrees] using hd
    exact ⟨fitsV_of_sizes hc t ht hd'.1 x fun p hp => hs p (.inl hp),
      fitsVs_of_sizes hc ts hts hd'.2 xs fun p hp => hs p (.inr hp)⟩
theorem fitsAlts_of_sizes (hc : ∀ u, u.isStructureFree = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (vs : List (Alt Ty)) → Layout.HasWithss L D vs → Ty.isStructureFreess vs = true → (x : Ty.alts T vs) →
    (∀ p ∈ Ty.sizesAlts vs x, p ∈ caps) → FitsAlts L vs x
  | [], _, _, x, _ => nomatch x
  | ⟨_, fs⟩ :: _, ⟨hfs, _⟩, hd, .inl x, hs => fitsFields_of_sizes hc fs hfs (by simp_all [Ty.isStructureFreess]) x hs
  | _ :: vs, ⟨_, hvs⟩, hd, .inr y, hs => fitsAlts_of_sizes hc vs hvs (by simp_all [Ty.isStructureFreess]) y hs
theorem fitsFields_of_sizes (hc : ∀ u, u.isStructureFree = true → (L.find? u).isSome = true → longestCap caps u ≤ L.count u) :
    (ts : List (Field Ty)) → Layout.HasWithFields L D ts → Ty.isStructureFreeFields ts = true → (x : Ty.fdens T ts) →
    (∀ p ∈ Ty.sizeFieldsV ts x, p ∈ caps) → FitsFields L ts x
  | [], _, _, _, _ => trivial
  | ⟨_, t⟩ :: ts, ⟨ht, hts⟩, hd, (x, xs), hs => by
    simp only [Ty.sizeFieldsV, List.mem_append] at hs
    have hd' : t.isStructureFree = true ∧ Ty.isStructureFreeFields ts = true := by simpa [Ty.isStructureFreeFields] using hd
    exact ⟨fitsV_of_sizes hc t ht hd'.1 x fun p hp => hs p (.inl hp),
      fitsFields_of_sizes hc ts hts hd'.2 xs fun p hp => hs p (.inr hp)⟩
end

end

section
variable {L : Layout} {D : Dsl → List Ty → Prop}

mutual
theorem embed_iff : (t : Ty) → Layout.HasWith L D t → t.embeddable = true → (x : t.den T) →
    ((embedV L t x).isSome ↔ FitsV L t x)
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by simp [embedV, FitsV]
  | .dsl k a, _, he, _ => by
    simp only [Ty.embeddable_dsl, beq_iff_eq] at he; subst he; simp [embedV, FitsV]
  | .id, hh, _, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hh
    simp [embedV, FitsV, hf]
  | .adt i a vs, ⟨hs, hf⟩, he, x => by
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    simp only [embedV, hf, FitsV]
    exact embedAlts_iff d 0 vs hs he x
  | .tuple ts, ⟨hs, hf⟩, he, x => by
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    simp only [embedV, hf, FitsV, Option.isSome_map]
    exact embedVs_iff ts hs he x
  | .list t, ⟨ht, hp, hl⟩, he, xs => by
    obtain ⟨⟨d, n⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨⟨dt, m⟩, hp⟩ := Option.isSome_iff_exists.1 hp
    simp only [embedV, Layout.coll?_of hl hp, FitsV, count_of_find hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).trans ?_
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun x hx => ?_⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, a⟩⟩
    · exact (embed_iff t ht he x).1 (by simpa using a x hx)
    · simpa using (embed_iff t ht he x).2 (b x hx)
  | .bag t, ⟨ht, hp, hl⟩, he, xs => by
    obtain ⟨⟨d, n⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨⟨dt, m⟩, hp⟩ := Option.isSome_iff_exists.1 hp
    simp only [embedV, Layout.coll?_of hl hp, FitsV, count_of_find hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).trans ?_
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun x hx => ?_⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, a⟩⟩
    · exact (embed_iff t ht he x).1 (by simpa using a x hx)
    · simpa using (embed_iff t ht he x).2 (b x hx)
  | .table k w, ⟨hk, hw, hp, hl⟩, he, x => by
    simp only [Ty.embeddable_table, Bool.and_eq_true] at he
    obtain ⟨⟨d, n⟩, hl⟩ := Option.isSome_iff_exists.1 hl
    obtain ⟨⟨dt, m⟩, hp⟩ := Option.isSome_iff_exists.1 hp
    simp only [embedV, Layout.coll?_of hl hp, FitsV, count_of_find hl]
    refine (bind_fill_isSome (fun e => (embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]) x.1 n _
      (slotsVal d dt)).trans ?_
    have hpair : ∀ e : k.den T × w.den T, (((embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]).isSome ↔
        FitsV L k e.1 ∧ FitsV L w e.2) := by
      intro e
      rw [← embed_iff k hk he.1 e.1, ← embed_iff w hw he.2 e.2]
      cases embedV L k e.1 <;> cases embedV L w e.2 <;> simp
    refine ⟨fun ⟨a, b⟩ => ⟨b, fun e he' => (hpair e).1 (a e he')⟩, fun ⟨a, b⟩ => ⟨fun e he' => (hpair e).2 (b e he'), a⟩⟩
  | .fn .., _, he, _ | .param _, _, he, _ => by simp [Ty.embeddable, Ty.sorted] at he
theorem embedVs_iff : (ts : List Ty) → Layout.HasWiths L D ts → Ty.embeddables ts = true → (x : Ty.dens T ts) →
    ((embedVs L ts x).isSome ↔ FitsVs L ts x)
  | [], _, _, _ => by simp [embedVs, FitsVs]
  | t :: ts, ⟨ht, hts⟩, he, (x, xs) => by
    simp only [Ty.embeddables_cons, Bool.and_eq_true] at he
    simp only [embedVs, FitsVs]
    rw [← embed_iff t ht he.1 x, ← embedVs_iff ts hts he.2 xs]
    cases embedV L t x <;> cases embedVs L ts xs <;> simp
theorem embedAlts_iff (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Layout.HasWithss L D vs →
    Ty.embeddabless vs = true → (x : Ty.alts T vs) → ((embedAlts L d k vs x).isSome ↔ FitsAlts L vs x)
  | _, [], _, _, x => nomatch x
  | k, ⟨_, fs⟩ :: vs, ⟨hfs, _⟩, he, .inl x => by
    simp only [Ty.embeddabless_cons, Bool.and_eq_true] at he
    simp only [embedAlts, FitsAlts, Option.isSome_map]
    exact embedFields_iff fs hfs he.1 x
  | k, _ :: vs, ⟨_, hvs⟩, he, .inr y => by
    simp only [Ty.embeddabless_cons, Bool.and_eq_true] at he
    simp only [embedAlts, FitsAlts]
    exact embedAlts_iff d (k + 1) vs hvs he.2 y
theorem embedFields_iff : (ts : List (Field Ty)) → Layout.HasWithFields L D ts → Ty.embeddableFields ts = true → (x : Ty.fdens T ts) →
    ((embedFields L ts x).isSome ↔ FitsFields L ts x)
  | [], _, _, _ => by simp [embedFields, FitsFields]
  | ⟨_, t⟩ :: ts, ⟨ht, hts⟩, he, (x, xs) => by
    simp only [Ty.embeddableFields_cons, Bool.and_eq_true] at he
    simp only [embedFields, FitsFields]
    rw [← embed_iff t ht he.1 x, ← embedFields_iff ts hts he.2 xs]
    cases embedV L t x <;> cases embedFields L ts xs <;> simp
end

end

section
variable {L : Layout} {v : ServiceV T}

def MachinesFit (L : Layout) : {ms : List (MachineV T v.data v.event)} → Step.Machines ms → Prop
  | _, .nil => True
  | m :: _, .cons insts sms => FitsV (T := T) L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts)) ∧ MachinesFit L sms

theorem embedMachines_iff : {ms : List (MachineV T v.data v.event)} → (sms : Step.Machines ms) →
    (∀ m ∈ ms, L.Has m.table ∧ m.table.embeddable = true) → ((embedMachines L sms).isSome ↔ MachinesFit L sms)
  | _, .nil, _ => by simp [embedMachines, MachinesFit]
  | m :: _, .cons insts sms, hm => by
    have ih := embedMachines_iff sms fun m' h => hm m' (by simp [h])
    have e := embed_iff (T := T) m.table (hm m (by simp)).1 (hm m (by simp)).2 (Ty.up _ m.table_isStructureFree (m.tableOf insts))
    simp only [embedMachines, MachinesFit]
    rw [← e, ← ih]
    cases embedV L m.table (Ty.up _ m.table_isStructureFree (m.tableOf insts)) <;> cases embedMachines L sms <;> simp

theorem embedState_iff {shs : List (PendingShape T v.event)} (s : State v) (pv : PendingVal shs)
    (hr : L.Has v.data) (her : v.data.embeddable = true) (hp : L.Has (pendingTable shs))
    (hep : (pendingTable shs).embeddable = true) (hm : ∀ m ∈ v.machines, L.Has m.table ∧ m.table.embeddable = true) :
    (embedState L s pv).isSome ↔
      FitsV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) ∧ FitsV L (pendingTable shs) pv ∧ MachinesFit L s.machines := by
  have e1 := embed_iff (T := T) v.data hr her (Ty.up _ v.data_isStructureFree s.data)
  have e2 := embed_iff (pendingTable shs) hp hep pv
  have e3 := embedMachines_iff s.machines hm
  simp only [embedState, embedPending]
  rw [← e1, ← e2, ← e3]
  cases embedV L v.data (Ty.up _ v.data_isStructureFree s.data) <;>
    cases embedV L (pendingTable shs) pv <;> cases embedMachines L s.machines <;> simp

end

end Tazuna.Smt
