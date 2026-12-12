import Tazuna.Semantics.IdSupport
import Tazuna.Explore.Move

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

/-- The fresh sources a value holds. -/
def srcLeaf : (t : Ty) → t.den0 → List Nat
  | .dsl .fresh _, n => [show Nat from n]
  | .id, _ | .int, _ | .str, _ | .bool, _ | .list _, _ | .tuple _, _ | .fn .., _ | .adt .., _ | .param _, _
  | .bag _, _ | .table .., _ | .point _, _ | .span, _ | .dsl .., _ => []

section Up
variable {I : IdV → Prop}

theorem flatMap_iff {α : Type} {xs : List α} {P : α → Prop} {f : α → List IdV} {g : α → List Nat}
    (h : ∀ a ∈ xs, P a ↔ (∀ i ∈ f a, I i) ∧ g a = []) :
    (∀ a ∈ xs, P a) ↔ (∀ i ∈ xs.flatMap f, I i) ∧ xs.flatMap g = [] := by
  simp only [List.mem_flatMap, List.flatMap_eq_nil_iff, forall_exists_index, and_imp]
  constructor
  · intro hp
    exact ⟨fun i a ha hi => ((h a ha).1 (hp a ha)).1 i hi, fun a ha => ((h a ha).1 (hp a ha)).2⟩
  · intro ⟨hi, hg⟩ a ha
    exact (h a ha).2 ⟨fun i hia => hi i a ha hia, hg a ha⟩

theorem map_iff {α β : Type} {xs : List α} {f : α → β} {P : β → Prop} {Q : Prop} (h : (∀ a ∈ xs, P (f a)) ↔ Q) :
    (∀ y ∈ xs.map f, P y) ↔ Q :=
  Iff.trans ⟨fun H a ha => H _ (List.mem_map_of_mem ha), fun H y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact H a ha⟩ h

theorem append_iff {P Q : Prop} {f f' : List IdV} {g g' : List Nat} (hp : P ↔ (∀ i ∈ f, I i) ∧ g = [])
    (hq : Q ↔ (∀ i ∈ f', I i) ∧ g' = []) : (P ∧ Q) ↔ (∀ i ∈ f ++ f', I i) ∧ g ++ g' = [] := by
  rw [hp, hq]
  simp only [List.mem_append, List.append_eq_nil_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun i hi => hi.elim (h1 i) (h3 i), h2, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i hi => h1 i (.inl hi), h2⟩, fun i hi => h1 i (.inr hi), h3⟩

theorem holdsFnFields_eq : (fs : List (Field Ty)) → Ty.holdsFnFields fs = Ty.holdsFns (fs.map Field.ty)
  | [] => rfl
  | ⟨_, _⟩ :: fs => by simp [Ty.holdsFnFields, Ty.holdsFns, holdsFnFields_eq fs]

theorem leaveFieldsIn_toDens {α : Type} (leaf : (t : Ty) → t.den0 → List α) : (fs : List (Field Ty)) →
    (x : (Ty.semFieldsWith Dsl.base fs).1) → leaveFieldsIn leaf fs x = leavessIn leaf (fs.map Field.ty) (Fields.toDens x)
  | [], () => rfl
  | ⟨_, _⟩ :: fs, (_, xs) => congrArg _ (leaveFieldsIn_toDens leaf fs xs)

mutual
/-- A structure-free value's `IdsIn` is its ids' being of `I` and its holding no fresh source, for a type holding no
function. -/
theorem idsIn_up : (t : Ty) → (h : t.isStructureFree = true) → t.holdsFn = false → (x : t.den0) →
    (IdsIn I t (Ty.up t h x) ↔ (∀ i ∈ leavesIn idLeaf t x, I i) ∧ leavesIn srcLeaf t x = [])
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .param _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => by
    simp [IdsIn, leavesIn, idLeaf, srcLeaf]
  | .id, _, _, x => by
    show I x ↔ _
    simp only [leavesIn, idLeaf, srcLeaf, and_true]
    exact ⟨fun h i hi => (List.mem_singleton.1 hi) ▸ h, fun h => h x List.mem_cons_self⟩
  | .list t, h, hf, xs => by
    have ht : t.isStructureFree = true := h
    show (∀ y ∈ Ty.listItems (Ty.up (.list t) h xs), IdsIn I t y) ↔ _
    simp only [Ty.listItems, Ty.up_list t h ht, leavesIn]
    exact map_iff (flatMap_iff fun a _ => idsIn_up t ht hf a)
  | .bag t, h, hf, xs => by
    have ht : t.isStructureFree = true := h
    show (∀ y ∈ Ty.bagItems (Ty.up (.bag t) h xs), IdsIn I t y) ↔ _
    simp only [Ty.bagItems, Ty.up_bag t h ht, leavesIn]
    exact map_iff (flatMap_iff fun a _ => idsIn_up t ht hf a)
  | .table k w, h, hf, x => by
    have hk : k.isStructureFree = true := (Bool.and_eq_true _ _ ▸ h).1
    have hw : w.isStructureFree = true := (Bool.and_eq_true _ _ ▸ h).2
    have hfk : k.holdsFn = false := by simp only [Ty.holdsFn, Bool.or_eq_false_iff] at hf; exact hf.1
    have hfw : w.holdsFn = false := by simp only [Ty.holdsFn, Bool.or_eq_false_iff] at hf; exact hf.2
    show (∀ e ∈ Ty.entries (Ty.up (.table k w) h x), IdsIn I k e.1 ∧ IdsIn I w e.2) ↔ _
    simp only [Ty.entries, Ty.up_table k w h hk hw, leavesIn]
    exact map_iff (P := fun (e : k.den × w.den) => IdsIn I k e.1 ∧ IdsIn I w e.2) <| flatMap_iff fun e _ => append_iff (idsIn_up k hk hfk e.1) (idsIn_up w hw hfw e.2)
  | .tuple ts, h, hf, x => idsIns_up ts h hf x
  | .adt k a vs, h, hf, x => idsInAlts_up k a vs h hf x
  | .fn _ _, _, hf, _ => by simp [Ty.holdsFn] at hf
  | .dsl k _, h, _, x => by
    cases k <;> simp [Ty.isStructureFree] at h
    simp [IdsIn, leavesIn, srcLeaf]
termination_by t => sizeOf t
theorem idsIns_up : (ts : List Ty) → (h : (Ty.tuple ts).isStructureFree = true) → Ty.holdsFns ts = false →
    (x : (Ty.tuple ts).den0) →
    (IdsIns I ts (Ty.up (.tuple ts) h x) ↔ (∀ i ∈ leavessIn idLeaf ts x, I i) ∧ leavessIn srcLeaf ts x = [])
  | [], _, _, () => by simp [IdsIns, leavessIn]
  | t :: ts, h, hf, x => by
    have ht : t.isStructureFree = true := (Bool.and_eq_true _ _ ▸ h).1
    have hts : (Ty.tuple ts).isStructureFree = true := (Bool.and_eq_true _ _ ▸ h).2
    have hft : t.holdsFn = false := by simp only [Ty.holdsFns, Bool.or_eq_false_iff] at hf; exact hf.1
    have hfts : Ty.holdsFns ts = false := by simp only [Ty.holdsFns, Bool.or_eq_false_iff] at hf; exact hf.2
    rw [Ty.up_tuple t ts h ht hts x]
    exact append_iff (idsIn_up t ht hft x.1) (idsIns_up ts hts hfts x.2)
termination_by ts => sizeOf ts
theorem idsInAlts_up (k : Nat) (a : List Ty) : (vs : List (Alt Ty)) → (h : (Ty.adt k a vs).isStructureFree = true) →
    Ty.holdsFnss vs = false → (x : (Ty.adt k a vs).den0) →
    (IdsInAlts I vs (Ty.up _ h x) ↔ (∀ i ∈ leavesAltsIn idLeaf vs x, I i) ∧ leavesAltsIn srcLeaf vs x = [])
  | [], _, _, x => nomatch x
  | ⟨_, fs⟩ :: vs, h, hf, .inl x => by
    have hfs : (Ty.tuple (fs.map Field.ty)).isStructureFree = true := by
      have := (Bool.and_eq_true _ _ ▸ h).1; rwa [Ty.isStructureFreeFields_iff] at this
    have hff : Ty.holdsFns (fs.map Field.ty) = false := by
      simp only [Ty.holdsFnss, Bool.or_eq_false_iff] at hf; rw [← holdsFnFields_eq]; exact hf.1
    rw [Ty.up_inl k a fs vs h hfs x]
    show IdsInFields I fs _ ↔ (∀ i ∈ leaveFieldsIn idLeaf fs x, I i) ∧ leaveFieldsIn srcLeaf fs x = []
    rw [idsInFields_iff, leaveFieldsIn_toDens, leaveFieldsIn_toDens]; erw [Fields.toDens_ofDens]
    exact idsIns_up _ hfs hff _
  | ⟨_, fs⟩ :: vs, h, hf, .inr x => by
    have hvs : (Ty.adt k a vs).isStructureFree = true := (Bool.and_eq_true _ _ ▸ h).2
    have hfv : Ty.holdsFnss vs = false := by simp only [Ty.holdsFnss, Bool.or_eq_false_iff] at hf; exact hf.2
    rw [Ty.up_inr k a fs vs h hvs x]
    exact idsInAlts_up k a vs hvs hfv x
termination_by vs => sizeOf vs
decreasing_by all_goals first
  | decreasing_tactic
  | (simp_wf; simp only [] at *; have := Field.sizeOf_map_ty fs; omega)
end

end Up

section Types

mutual
theorem holdsFn_of_sorted : (t : Ty) → t.sorted = true → t.holdsFn = false
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ | .dsl _ _, _ => rfl
  | .param _, h | .fn .., h => by simp [Ty.sorted] at h
  | .list t, h | .bag t, h => holdsFn_of_sorted t h
  | .tuple ts, h => holdsFns_of_sorted ts h
  | .adt _ _ vs, h => holdsFnss_of_sorted vs h
  | .table k v, h => by
    simp only [Ty.sorted, Bool.and_eq_true] at h
    simp [Ty.holdsFn, holdsFn_of_sorted k h.1, holdsFn_of_sorted v h.2]
theorem holdsFns_of_sorted : (ts : List Ty) → Ty.sorteds ts = true → Ty.holdsFns ts = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.sorteds, Bool.and_eq_true] at h
    simp [Ty.holdsFns, holdsFn_of_sorted t h.1, holdsFns_of_sorted ts h.2]
theorem holdsFnss_of_sorted : (vs : List (Alt Ty)) → Ty.sortedss vs = true → Ty.holdsFnss vs = false
  | [], _ => rfl
  | ⟨_, fs⟩ :: vs, h => by
    simp only [Ty.sortedss, Bool.and_eq_true] at h
    simp [Ty.holdsFnss, holdsFnFields_of_sorted fs h.1, holdsFnss_of_sorted vs h.2]
theorem holdsFnFields_of_sorted : (fs : List (Field Ty)) → Ty.sortedFields fs = true → Ty.holdsFnFields fs = false
  | [], _ => rfl
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.sortedFields, Bool.and_eq_true] at h
    simp [Ty.holdsFnFields, holdsFn_of_sorted t h.1, holdsFnFields_of_sorted fs h.2]
end

/-- An empty renaming: a value it relates to itself holds no fresh id and no fresh source. -/
def emptyRen : ValRen := ⟨⟨fun _ _ => False, fun h => h.elim, fun h => h.elim⟩, 0⟩

theorem multi_left {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Multi r xs ys) :
    ∀ a ∈ xs, ∃ b, r a b := by
  obtain ⟨zs, h, -⟩ := h
  induction xs generalizing zs with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    cases zs with
    | nil => exact h.elim
    | cons z zs =>
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨z, h.1⟩
      · exact ih zs h.2 a ha

theorem srcLeaf_rel {R : ValRen} : ∀ t x y, Ty.rel0 R t x y → Multi R.rel (srcLeaf t x) (srcLeaf t y)
  | .dsl .fresh _, _, _, h => Multi.of_forall2 ⟨h, trivial⟩
  | .id, _, _, _ | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .list _, _, _, _ | .tuple _, _, _, _
  | .fn .., _, _, _ | .adt .., _, _, _ | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _
  | .span, _, _, _ => Multi.nil
  | .dsl .spec _, _, _, _ | .dsl .service _, _, _, _ | .dsl .command _, _, _, _ | .dsl .query _, _, _, _
  | .dsl .callers _, _, _, _ | .dsl .machine _, _, _, _ | .dsl .lateness _, _, _, _ | .dsl .reaction _, _, _, _
  | .dsl .external _, _, _, _ | .dsl .externalCommand _, _, _, _ | .dsl .externalQuery _, _, _, _
  | .dsl .topic _, _, _, _ | .dsl .declared _, _, _, _ | .dsl .request _, _, _, _ | .dsl .subscription _, _, _, _
  | .dsl .model _, _, _, _ | .dsl .scope _, _, _, _ | .dsl .values _, _, _, _ | .dsl .valuesFor _, _, _, _
  | .dsl .budgets _, _, _, _ | .dsl .bounds _, _, _, _ | .dsl .bound _, _, _, _
  | .dsl .deadline _, _, _, _
  | .dsl .closure _, _, _, _ | .dsl .requestClosure _, _, _, _ | .dsl .anyService _, _, _, _
  | .dsl .anyMachine _, _, _, _ | .dsl .timers _, _, _, _ | .dsl .inputKind _, _, _, _ | .dsl .explore _, _, _, _
  | .dsl .search _, _, _, _ | .dsl .rule _, _, _, _ => Multi.nil

/-- A structure-free value related to itself by every renaming holds only named ids and no fresh source, as a spec's values
do: no fresh source exists while the spec evaluates. -/
theorem idsIn_of_self {I : IdV → Prop} (hI : ∀ s, I (.named s)) {t : Ty} (h : t.isStructureFree = true)
    (hf : t.holdsFn = false) {x : t.den0} (hx : ∀ R, Ty.rel0 R t x x) : IdsIn I t (Ty.up t h x) := by
  refine (idsIn_up t h hf x).2 ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := multi_left (leavesIn_rel idLeaf_rel t x x (hx emptyRen)) i hi
    rcases hj with ⟨s, rfl, -⟩ | ⟨c, c', l, hc, -, -⟩
    · exact hI s
    · exact hc.elim
  · cases hl : leavesIn srcLeaf t x with
    | nil => rfl
    | cons c cs =>
      obtain ⟨d, hd⟩ := multi_left (leavesIn_rel srcLeaf_rel t x x (hx emptyRen)) c (by rw [hl]; exact List.mem_cons_self)
      exact hd.elim

/-- A kept function's environment, when the function relates to itself by every renaming. -/
theorem envIds {I : IdV → Prop} (hI : ∀ s, I (.named s)) {t : Ty} {f : Fun t} (hf : ∀ R, Fun.Rel R f f) :
    IdsIns I f.Γ (Ty.up _ f.source.hΓ f.env) := by
  obtain ⟨⟨Γ, src, env⟩, ht⟩ := f
  refine idsIn_of_self hI src.hΓ src.hF fun R => ?_
  obtain ⟨env', he, hr⟩ := hf R
  simp only [Fun.mk.injEq, Closure.mk.injEq, heq_eq_eq, true_and] at he
  subst he; exact hr

mutual
theorem encodes_up : (t : Ty) → t.encodes = true → t.isStructureFree = true ∧ t.holdsFn = false
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => ⟨rfl, rfl⟩
  | .param _, h | .fn .., h | .dsl .., h => by simp [Ty.encodes] at h
  | .list t, h | .bag t, h => encodes_up t h
  | .tuple ts, h => encodess_up ts h
  | .adt i _ vs, h => by
    simp only [Ty.encodes] at h
    split at h
    · split at h
      · exact ⟨rfl, rfl⟩
      · cases h
    · simp only [Bool.and_eq_true] at h
      exact encodesAlts_up vs h.2
  | .table k v, h => by
    simp only [Ty.encodes, Bool.and_eq_true] at h
    have hk := encodes_up k h.1
    have hv := encodes_up v h.2
    simp [Ty.isStructureFree, Ty.holdsFn, hk.1, hk.2, hv.1, hv.2]
theorem encodess_up : (ts : List Ty) → Ty.encodess ts = true → Ty.isStructureFrees ts = true ∧ Ty.holdsFns ts = false
  | [], _ => ⟨rfl, rfl⟩
  | t :: ts, h => by
    simp only [Ty.encodess, Bool.and_eq_true] at h
    have h1 := encodes_up t h.1
    have h2 := encodess_up ts h.2
    simp [Ty.isStructureFrees, Ty.holdsFns, h1.1, h1.2, h2.1, h2.2]
theorem encodesAlts_up : (vs : List (Alt Ty)) → Ty.encodesAlts vs = true →
    Ty.isStructureFreess vs = true ∧ Ty.holdsFnss vs = false
  | [], _ => ⟨rfl, rfl⟩
  | ⟨_, fs⟩ :: vs, h => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at h
    have h1 := encodeFields_up fs h.1.2
    have h2 := encodesAlts_up vs h.2
    simp [Ty.isStructureFreess, Ty.holdsFnss, h1.1, h1.2, h2.1, h2.2]
theorem encodeFields_up : (fs : List (Field Ty)) → Ty.encodeFields fs = true →
    Ty.isStructureFreeFields fs = true ∧ Ty.holdsFnFields fs = false
  | [], _ => ⟨rfl, rfl⟩
  | ⟨_, t⟩ :: fs, h => by
    simp only [Ty.encodeFields, Bool.and_eq_true] at h
    have h1 := encodes_up t h.1
    have h2 := encodeFields_up fs h.2
    simp [Ty.isStructureFreeFields, Ty.holdsFnFields, h1.1, h1.2, h2.1, h2.2]
end

mutual
/-- A value of a type a line can write holds no fresh source. -/
theorem encodes_src : (t : Ty) → t.encodes = true → (x : t.den0) → leavesIn srcLeaf t x = []
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .param _, h, _ | .fn .., h, _ | .dsl .., h, _ => by simp [Ty.encodes] at h
  | .list t, h, xs | .bag t, h, xs => by
    simp only [leavesIn]
    exact List.flatMap_eq_nil_iff.2 fun a _ => encodes_src t h a
  | .tuple ts, h, x => encodess_src ts h x
  | .adt i _ vs, h, x => by
    simp only [Ty.encodes] at h
    split at h
    · split at h
      · rename_i n
        match x with
        | .inl () => rfl
      · cases h
    · simp only [Bool.and_eq_true] at h
      exact encodesAlts_src vs h.2 x
  | .table k v, h, x => by
    simp only [Ty.encodes, Bool.and_eq_true] at h
    simp only [leavesIn]
    exact List.flatMap_eq_nil_iff.2 fun e _ => List.append_eq_nil_iff.2 ⟨encodes_src k h.1 e.1, encodes_src v h.2 e.2⟩
theorem encodess_src : (ts : List Ty) → Ty.encodess ts = true → (x : (Ty.tuple ts).den0) → leavessIn srcLeaf ts x = []
  | [], _, () => rfl
  | t :: ts, h, (x, xs) => by
    simp only [Ty.encodess, Bool.and_eq_true] at h
    simp [leavessIn, encodes_src t h.1 x, encodess_src ts h.2 xs]
theorem encodesAlts_src : (vs : List (Alt Ty)) → Ty.encodesAlts vs = true → (x : (Ty.semAltsWith Dsl.base vs).1) →
    leavesAltsIn srcLeaf vs x = []
  | [], _, x => nomatch x
  | ⟨_, fs⟩ :: _, h, .inl x => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at h
    exact encodeFields_src fs h.1.2 x
  | _ :: vs, h, .inr y => by
    simp only [Ty.encodesAlts, Bool.and_eq_true] at h
    exact encodesAlts_src vs h.2 y
theorem encodeFields_src : (fs : List (Field Ty)) → Ty.encodeFields fs = true →
    (x : (Ty.semFieldsWith Dsl.base fs).1) → leaveFieldsIn srcLeaf fs x = []
  | [], _, () => rfl
  | ⟨_, t⟩ :: fs, h, (x, xs) => by
    simp only [Ty.encodeFields, Bool.and_eq_true] at h
    simp [leaveFieldsIn, encodes_src t h.1 x, encodeFields_src fs h.2 xs]
end

end Types

section State
variable {I : IdV → Prop} {v : ServiceV}

/-- A kept function's result, at arguments holding only ids of `I` and no fresh source, holds only ids of `I` and no
fresh source, when the function relates to itself by every renaming. -/
theorem Fun.ids_fn (hI : ∀ s, I (.named s)) {ps : List Ty} {r : Ty} (f : Fun (.fn ps r)) (hf : ∀ R, Fun.Rel R f f)
    (hps : Ty.holdsFns ps = false) (hr : r.holdsFn = false) (xs : (Ty.tuple ps).den0)
    (hxs : ∀ i ∈ leavessIn idLeaf ps xs, I i) (hxs' : leavessIn srcLeaf ps xs = []) :
    (∀ i ∈ leavesIn idLeaf r (f.fn xs), I i) ∧ leavesIn srcLeaf r (f.fn xs) = [] := by
  have hd : (Ty.fn ps r).isStructureFree = true := f.ht
  have hdp : (Ty.tuple ps).isStructureFree = true := Fun.args_isStructureFree f
  have hdr : r.isStructureFree = true := by simp only [Ty.isStructureFree, Bool.and_eq_true] at hd; exact hd.2
  have hg := Closure.ids hI f.toClosure (envIds hI hf) _ ((idsIns_up ps hdp hps xs).2 ⟨hxs, hxs'⟩)
  have e : f.eval (Ty.up _ hdp xs) = Ty.up r hdr (f.fn xs) := by
    have := Ty.up_fn ps r f.ht hdp hdr f.fn xs
    rwa [show Ty.up _ f.ht f.fn = f.eval from Ty.up_down _ _ _] at this
  exact (idsIn_up r hdr hr _).1 (e ▸ hg)

/-- What the id support of a step needs of the service: its kept functions relate to themselves by every renaming,
as a spec's do; its records and machine keys hold no function; and its events and subscribed inputs are lines. -/
structure IdFacts (v : ServiceV) : Prop where
  self : ∀ R, v.Self R
  recordsStructureFree : v.records.isStructureFree = true
  records : v.records.holdsFn = false
  keys : ∀ m ∈ v.machines, m.key.holdsFn = false
  event : v.event.encodes = true
  inputs : ∀ i : Fin v.subscriptions.length, (v.subscriptions.get i).event.encodes = true

theorem IdFacts.of {P : List AnySite} (chk : Ir.Checked P v) (hv : v.Equivariant) : IdFacts v := by
  have hty := Ir.stateTysOk_iff.1 chk.stateTysOk
  refine ⟨hv.self, isStructureFree_of_embeddable _ hty.1.1, holdsFn_of_sorted _ (sorted_of_embeddable _ hty.1.1),
    fun m hm => ?_,
    Trace.wire_encodes chk (ServiceV.wire_of_line (what := "event") (by simp [ServiceV.lineTypes])),
    fun i => Trace.wire_encodes chk (Trace.subscribe_wire i)⟩
  have := holdsFn_of_sorted _ (sorted_of_embeddable _ (hty.2.1 m hm).1)
  simp only [MachineV.table, Ty.holdsFn, Bool.or_eq_false_iff] at this
  exact this.1

/-- Every key of the machines' instances holds only ids of `I`. -/
def KeysIn (I : IdV → Prop) {r e : Ty} : {ms : List (MachineV r e)} → Machines ms → Prop
  | _, .nil => True
  | _, .cons insts rest => (∀ i ∈ insts.1, ∀ id ∈ leavesIn idLeaf _ i.key, I id) ∧ KeysIn I rest

theorem KeysIn.mono {J : IdV → Prop} (h : ∀ i, I i → J i) {r e : Ty} :
    {ms : List (MachineV r e)} → {l : Machines ms} → KeysIn I l → KeysIn J l
  | _, .nil, _ => trivial
  | _, .cons _ _, hk => ⟨fun i hi id hid => h _ (hk.1 i hi id hid), KeysIn.mono h hk.2⟩

theorem KeysIn.get {r e : Ty} : {ms : List (MachineV r e)} → {l : Machines ms} → KeysIn I l → (j : Fin ms.length) →
    ∀ i ∈ l.get j, ∀ id ∈ leavesIn idLeaf _ i.key, I id
  | _ :: _, .cons _ _, hk, ⟨0, _⟩ => hk.1
  | _ :: _, .cons _ _, hk, ⟨j + 1, h⟩ => KeysIn.get hk.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The records and the machines' keys hold only ids of `I`, and the records no fresh source. -/
structure StateIds (I : IdV → Prop) (s : State v) : Prop where
  records : ∀ i ∈ leavesIn idLeaf v.records s.records, I i
  sources : leavesIn srcLeaf v.records s.records = []
  keys : KeysIn I s.machines

theorem StateIds.mono {J : IdV → Prop} (h : ∀ i, I i → J i) {s : State v} (hs : StateIds I s) : StateIds J s :=
  ⟨fun i hi => h _ (hs.records i hi), hs.sources, hs.keys.mono h⟩

/-- The keys a machine's instances function gives at the records. -/
abbrev instanceKeys {r e : Ty} (m : MachineV r e) (records : r.den0) : List m.key.den0 := m.instances.fn (records, ())

theorem reactMachines_keys {r e : Ty} {records : r.den0} {now : Int} {ev : e.den0} :
    {ms : List (MachineV r e)} →
    (∀ m ∈ ms, ∀ k ∈ instanceKeys m records, ∀ id ∈ leavesIn idLeaf m.key k, I id) →
    (l : Machines ms) → KeysIn I (reactMachines records now ev l).1
  | [], _, .nil => trivial
  | m :: _, h, .cons insts rest => by
    refine ⟨fun i hi id hid => ?_, reactMachines_keys (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) rest⟩
    simp only [machineStep, List.map_map, List.mem_map, Function.comp_def] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [reactKey_fst_key] at hid
    have hk' := mem_of_mem_dedupBy _ _ ((List.mergeSort_perm _ _).mem_iff.1 hk)
    exact h m List.mem_cons_self k hk' id hid

theorem react_ids (hf : IdFacts v) (hI : ∀ s, I (.named s)) {s : State v} (hs : StateIds I s) {ev : v.event.den0}
    (hev : ∀ i ∈ leavesIn idLeaf v.event ev, I i) : StateIds I (react s ev).1 := by
  have happ := Fun.ids_fn hI v.apply (fun R => (hf.self R).apply)
    (by simp [Ty.holdsFns, Ty.applyContext, Ty.holdsFn, Ty.holdsFnss, Ty.holdsFnFields, hf.records,
      (encodes_up _ hf.event).2]) hf.records (.inl (s.records, s.now, ()), ev, ())
    (by
      simp only [leavessIn, leavesIn, leavesAltsIn, leaveFieldsIn, Ty.applyContext, idLeaf, List.append_nil,
        List.mem_append]
      exact fun i hi => hi.elim (hs.records i) (hev i))
    (by simp [leavessIn, leavesIn, leavesAltsIn, leaveFieldsIn, Ty.applyContext, srcLeaf, hs.sources,
      encodes_src _ hf.event ev])
  refine ⟨happ.1, happ.2, reactMachines_keys (fun m hm k hk id hid => ?_) _⟩
  have hins := Fun.ids_fn hI m.instances (fun R => ((hf.self R).machines m hm).instances)
    (by simp [Ty.holdsFns, hf.records]) (by simp [Ty.holdsFn, hf.keys m hm]) (v.apply.fn (.inl (s.records, s.now, ()), ev, ()), ())
    (by simpa [leavessIn] using happ.1) (by simpa [leavessIn] using happ.2)
  exact hins.1 id (List.mem_flatMap.2 ⟨k, hk, hid⟩)

theorem StateIds.congr {s s' : State v} (hs : StateIds I s) (hr : s'.records = s.records)
    (hm : s'.machines = s.machines) : StateIds I s' := by
  obtain ⟨h1, h2, h3⟩ := hs
  exact ⟨hr ▸ h1, hr ▸ h2, hm ▸ h3⟩

theorem keys_of_map {r e : Ty} {m : MachineV r e} {P : m.key.den0 → Prop} {l l' : List (Instance m)}
    (h : l'.map (·.key) = l.map (·.key)) (hk : ∀ i ∈ l, P i.key) : ∀ i ∈ l', P i.key := by
  intro i hi
  have : i.key ∈ l.map (·.key) := h ▸ List.mem_map_of_mem hi
  obtain ⟨i', hi', he⟩ := List.mem_map.1 this
  exact he ▸ hk i' hi'

theorem fireAt_keys {r e : Ty} {records : r.den0} {now : Int} : {ms : List (MachineV r e)} → (j : Fin ms.length) →
    (k : (ms.get j).key.den0) → (l : Machines ms) → {x : Machines ms × List (Requester × RequestV e)} →
    fireAt records now j k l = some x → KeysIn I l → KeysIn I x.1
  | _ :: _, ⟨0, _⟩, k, .cons insts rest, x, h, hk => by
    simp only [fireAt, fireIn, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨⟨z, hz⟩, -, rfl⟩ := hy
    exact ⟨keys_of_map (P := fun key => ∀ id ∈ leavesIn idLeaf _ key, I id) (fireKey_keys insts.1 hz) hk.1, hk.2⟩
  | _ :: _, ⟨j + 1, hj⟩, k, .cons insts rest, x, h, hk => by
    simp only [fireAt, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨hk.1, fireAt_keys ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k rest hy hk.2⟩

theorem fire_ids {s : State v} {t : Option (TimerRef v)} {x : State v × List (Requester × RequestV v.event)}
    (h : fire s t = some x) (hs : StateIds I s) : StateIds I x.1 := by
  cases t with
  | none => cases h; exact hs
  | some t =>
    simp only [fire, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨hs.records, hs.sources, fireAt_keys t.machine t.key s.machines hy hs.keys⟩

theorem start_keeps (a : Acc v) : (reqs : List (Requester × RequestV v.event)) → (h : ∀ x ∈ reqs, ReqOk v x.2) →
    (start a reqs h).state.records = a.state.records ∧ (start a reqs h).state.machines = a.state.machines ∧
      (start a reqs h).events = a.events
  | [], _ => ⟨rfl, rfl, rfl⟩
  | (snd, .external r) :: reqs, h => by
    simp only [start]
    exact start_keeps _ reqs _
  | (_, .own o) :: reqs, h => by
    simp only [start]
    exact start_keeps _ reqs _

/-- The step in progress keeps the events it began with first, and its records and machines' keys hold only ids of
`I` or of the events applied after those. -/
def AccIds (I : IdV → Prop) (e0 : List v.event.den0) (a : Acc v) : Prop :=
  ∃ rest, a.events = e0 ++ rest ∧ StateIds (fun i => I i ∨ i ∈ rest.flatMap (leavesIn idLeaf v.event)) a.state

theorem AccIds.start {e0 : List v.event.den0} {a : Acc v} (ha : AccIds I e0 a) (reqs : List (Requester × RequestV v.event))
    (h : ∀ x ∈ reqs, ReqOk v x.2) : AccIds I e0 (start a reqs h) := by
  obtain ⟨hr, hm, he⟩ := start_keeps a reqs h
  obtain ⟨rest, hre, hs⟩ := ha
  exact ⟨rest, he.trans hre, hs.congr hr hm⟩

theorem AccIds.applied (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List v.event.den0} {a : Acc v}
    (ha : AccIds I e0 a) (ev : v.event.den0) : AccIds I e0 (a.applied ev) := by
  obtain ⟨rest, hre, hs⟩ := ha
  refine ⟨rest ++ [ev], by simp [Acc.applied, hre], ?_⟩
  refine react_ids hf (fun s => .inl (hI s)) (hs.mono fun i hi => ?_) fun i hi => .inr ?_
  · exact hi.imp_right fun h => by simp only [List.flatMap_append, List.mem_append]; exact .inl h
  · simp only [List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact .inr hi

theorem AccIds.applyEvents [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List v.event.den0} :
    (evs : List v.event.den0) → {a : Acc v} → AccIds I e0 a → AccIds I e0 (applyEvents a evs)
  | [], _, ha => ha
  | ev :: evs, a, ha => by
    rw [applyEvents_cons]
    exact AccIds.applyEvents hf hI evs ((ha.applied hf hI ev).start _ _)

theorem AccIds.fresh {e0 : List v.event.den0} {a : Acc v} (ha : AccIds I e0 a) :
    AccIds I e0 { a with state := { a.state with fresh := a.state.fresh + 1 } } :=
  let ⟨rest, hre, hs⟩ := ha
  ⟨rest, hre, hs.congr rfl rfl⟩

theorem AccIds.execCommand [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List v.event.den0}
    {a : Acc v} (ha : AccIds I e0 a) {x : CommandV v.records v.event v.caller} {c : (Ty.origin v.caller).den0}
    {payload : x.payload.den0} {r : Ran v x.rejection} (h : execCommand a x c payload = .ok r) :
    match r with
    | .accepted b => AccIds I e0 b
    | .rejected b _ => AccIds I e0 b := by
  unfold Step.execCommand at h
  simp only at h
  split at h
  · split at h
    · cases h
    · cases h; exact AccIds.applyEvents hf hI _ ha.fresh
  · cases h; exact ha.fresh

theorem AccIds.runOwn [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List v.event.den0}
    {a b : Acc v} (ha : AccIds I e0 a) {req : OwnSend v} (h : runOwn a req = .ok b) : AccIds I e0 b := by
  obtain ⟨req, ho⟩ := req
  rcases runOwn_cases h with ⟨x, -, -, name, value, onResponse, -, hr⟩ | ⟨x, -, name, value, onResponse, -, hr⟩
  · unfold Step.runCommand at hr
    split at hr
    · cases hr
    · simp only [bind, Except.bind] at hr
      split at hr
      · cases hr
      · rename_i r hex
        have := ha.execCommand hf hI hex
        split at hr <;> cases hr <;> exact AccIds.applyEvents hf hI _ this
  · unfold Step.runQuery at hr
    split at hr
    · cases hr
    · cases hr; exact AccIds.applyEvents hf hI _ ha.fresh

theorem AccIds.settle [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List v.event.den0} (fuel : Nat)
    {a b : Acc v} (ha : AccIds I e0 a) (h : settle fuel a = .ok b) : AccIds I e0 b :=
  settle_keeps (AccIds I e0) (fun a _ rest _ ha _ h =>
    AccIds.runOwn hf hI (a := { a with own := rest }) (let ⟨r, h1, h2⟩ := ha; ⟨r, h1, h2⟩) h) fuel a ha b h

theorem AccIds.finish [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List v.event.den0}
    {s0 : State v} {a : Acc v} (hs0 : StateIds I s0) (ha : AccIds I e0 a) :
    ((finish s0 a).events = [] ∧ StateIds I (finish s0 a).state) ∨ ∃ rest, (finish s0 a).events = e0 ++ rest ∧
      StateIds (fun i => I i ∨ i ∈ rest.flatMap (leavesIn idLeaf v.event)) (finish s0 a).state := by
  unfold Step.finish ended
  split
  · exact .inl ⟨rfl, hs0⟩
  · rename_i b hb
    split
    · exact .inl ⟨rfl, hs0⟩
    · exact .inr (ha.settle hf hI _ hb)

theorem AccIds.init (s : State v) (hs : StateIds I s) : AccIds I [] ({ state := s } : Acc v) :=
  ⟨[], rfl, hs.mono fun _ h => .inl h⟩

theorem ids_leaves {t : Ty} {x : t.den0} (h : ∀ i ∈ Ir.idsOf t x, I i) : ∀ i ∈ leavesIn idLeaf t x, I i :=
  fun i hi => h i ((idsOf_perm t x).mem_iff.2 hi)

/-- A step keeps the records and the machines' keys to ids of `I` and of the events its lines show, from a state where
they hold only ids of `I` and on an input naming only ids of `I`: no evaluation makes an id but from a fresh source,
which only a command's events, written to its lines, see. -/
theorem step_ids [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {s : State v} {x : Input v}
    (hs : StateIds I s) (hx : ∀ i ∈ x.ids, I i) :
    StateIds (fun i => I i ∨ i ∈ (x.shownEvents (step v s x).events).flatMap (leavesIn idLeaf v.event))
      (step v s x).state := by
  have hfin : ∀ (e0 : List v.event.den0) a, AccIds I e0 a → x.shownEvents (e0 ++ []) = [] →
      (∀ rest, x.shownEvents (e0 ++ rest) = rest) → ∀ s0, StateIds I s0 →
      StateIds (fun i => I i ∨ i ∈ (x.shownEvents (Step.finish s0 a).events).flatMap (leavesIn idLeaf v.event))
        (Step.finish s0 a).state := by
    intro e0 a ha _ hsh s0 hs0
    rcases ha.finish hf hI hs0 with ⟨he, hst⟩ | ⟨rest, he, hst⟩
    · exact hst.mono fun _ h => .inl h
    · rw [he, hsh]; exact hst
  have hhalt : StateIds I (haltState s x) := by cases x <;> exact hs.congr rfl rfl
  refine step_cases (motive := fun r => StateIds (fun i => I i ∨ i ∈ (x.shownEvents r.events).flatMap
    (leavesIn idLeaf v.event)) r.state) (fun _ _ => hhalt.mono fun _ h => .inl h) (fun a hb => ?_)
  have hst := cascade_inv hb
  cases x with
  | command i caller payload =>
    have ha := (AccIds.init s hs).execCommand hf hI hst.2
    exact hfin [] a ha rfl (fun _ => rfl) _ hhalt
  | query => exact hst.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, e, -, -, rfl⟩ := hst
    have h0 : StateIds I (s.filterPending (·.id != to)) := hs.congr rfl rfl
    exact hfin [] _ (AccIds.applyEvents hf hI _ (AccIds.init _ h0)) rfl (fun _ => rfl) _ hhalt
  | event i value =>
    have hw := Fun.ids_fn hI (v.subscriptions.get i).wrap
      (fun R => (hf.self R).subscriptions _ (List.get_mem _ _))
      (by simp only [Ty.holdsFns, Bool.or_false]; exact (encodes_up _ (hf.inputs i)).2) (encodes_up _ hf.event).2
      (value, ()) (by simpa only [leavessIn, List.append_nil] using ids_leaves hx)
      (by simp only [leavessIn, List.append_nil]; exact encodes_src _ (hf.inputs i) value)
    have ha : AccIds I [(v.subscriptions.get i).wrap.fn (value, ())] a := by
      rw [← hst]
      refine AccIds.start ⟨[], rfl, ?_⟩ _ _
      exact react_ids hf (fun s => .inl (hI s)) (hs.mono fun _ h => .inl h) fun i hi => .inl (hw.1 i hi)
    exact hfin _ a ha rfl (fun _ => rfl) _ hhalt
  | clock advance =>
    obtain ⟨s', reqs, -, hfire, rfl⟩ := hst
    have h0 : StateIds I { s with now := s.now + advance } := hs.congr rfl rfl
    exact hfin [] _ ((AccIds.init s' (fire_ids hfire h0)).start _ _) rfl (fun _ => rfl) _ hhalt
  | timer t =>
    obtain ⟨s', reqs, -, hfire, rfl⟩ := hst
    exact hfin [] _ ((AccIds.init s' (fire_ids hfire hs)).start _ _) rfl (fun _ => rfl) _ hhalt

theorem KeysIn.mono_on {J K : IdV → Prop} {r e : Ty} :
    {ms : List (MachineV r e)} → {l : Machines ms} → KeysIn J l → (∀ i, J i → i ∈ machineLeaves idLeaf l → K i) →
    KeysIn K l
  | _, .nil, _, _ => trivial
  | _, .cons insts rest, hk, h => by
    refine ⟨fun i hi id hid => h id (hk.1 i hi id hid) ?_, hk.2.mono_on fun j hj hm => h j hj ?_⟩
    · simp only [machineLeaves, PerMachine.toSigma_cons, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      exact .inl ⟨i, hi, .inl hid⟩
    · simp only [machineLeaves, PerMachine.toSigma_cons, List.flatMap_cons, List.mem_append] at hm ⊢
      exact .inr hm

/-- `StateIds` at `J` gives it at `K` where `J` implies `K` on the ids the state holds. -/
theorem StateIds.mono_on {J K : IdV → Prop} {s : State v} (hs : StateIds J s)
    (h : ∀ i, J i → i ∈ stateLeaves idLeaf s → K i) : StateIds K s :=
  ⟨fun i hi => h i (hs.records i hi) (List.mem_append_left _ (List.mem_append_left _ hi)), hs.sources,
    hs.keys.mono_on fun i hi hm => h i hi (List.mem_append_left _ (List.mem_append_right _ hm))⟩

theorem keysIn_init {r e : Ty} : (ms : List (MachineV r e)) →
    KeysIn I (PerMachine.ofFn (fun m => (⟨[], .nil⟩ : Instances m)) ms)
  | [] => trivial
  | _ :: ms => ⟨fun _ hi => (nomatch hi), keysIn_init ms⟩

theorem stateIds_init (hf : IdFacts v) (hI : ∀ s, I (.named s)) : StateIds I (State.init v) := by
  have h := idsIn_of_self hI hf.recordsStructureFree hf.records (x := v.initial) fun R => (hf.self R).initial
  obtain ⟨h1, h2⟩ := (idsIn_up _ _ hf.records _).1 h
  exact ⟨h1, h2, keysIn_init _⟩

end State

end Tazuna.Explore
