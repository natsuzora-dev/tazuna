import Tazuna.Semantics.IdSupport
import Tazuna.Explore.Move

namespace Tazuna.Explore

variable {T : Ir.TypeTable}

open Tazuna.Ir Tazuna.Ir.Step

def freshLeaf : (t : Ty) → t.den0 T → List Nat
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

/-- `IdsIn` of a tuple brought into the meaning, read off its values' leaves, given it for each value. -/
theorem idsIns_up_of : {ts : List Ty} → (h : (Ty.tuple ts).isStructureFree T = true) →
    (∀ t ∈ ts, ∀ (ht : t.isStructureFree T = true) (y : t.den0 T),
      IdsIn (T := T) I t (Ty.up t ht y) ↔ (∀ i ∈ leavesIn idLeaf t y, I i) ∧ leavesIn freshLeaf t y = []) →
    (x : (Ty.tuple ts).den0 T) →
    (IdsIns (T := T) I ts (Ty.up (.tuple ts) h x) ↔
      (∀ i ∈ (Dens.mapMem ts x fun t _ y => leavesIn idLeaf t y).flatten, I i) ∧
        (Dens.mapMem ts x fun t _ y => leavesIn freshLeaf t y).flatten = [])
  | [], _, _, () => iff_of_true trivial (by simp [Dens.mapMem_nil])
  | t :: ts, h, ih, (x, xs) => by
    have h' : t.isStructureFree T = true ∧ (Ty.tuple ts).isStructureFree T = true := by simpa using h
    rw [Ty.up_tuple t ts h h'.1 h'.2 (x, xs)]
    simp only [Dens.mapMem_cons, List.flatten_cons]
    exact append_iff (ih t List.mem_cons_self h'.1 x)
      (idsIns_up_of h'.2 (fun t' m => ih t' (List.mem_cons_of_mem _ m)) xs)

/-- `IdsIn` of variants brought into the meaning is the property of the value's variant, given it for each variant. -/
theorem idsInAlts_up_of : {vs : List (Alt Ty)} →
    {P : (v : Fin vs.length) → (Ty.semsWith Dsl.base T (vs.get v).tys).1 → Prop} → (h : Ty.isStructureFreess T vs = true) →
    (∀ v (hv : (Ty.tuple (vs.get v).tys).isStructureFree T = true) y,
      IdsIns (T := T) I _ (Ty.up (.tuple (vs.get v).tys) hv y) ↔ P v y) →
    (x : (Ty.semAltsWith Dsl.base T vs).1) →
    (IdsInAlts (T := T) I vs (Ty.upAlts vs h x) ↔ P (Alts.view x).1 (Alts.view x).2)
  | [], _, _, _, x => nomatch x
  | a :: vs, _, h, ih, .inl x => by
    have ha : (Ty.tuple a.tys).isStructureFree T = true := by simp_all
    rw [Ty.upAlts_inl a vs h ha x]
    exact ih ⟨0, by simp⟩ ha x
  | a :: vs, _, h, ih, .inr y => by
    have hvs : Ty.isStructureFreess T vs = true := by simp_all
    rw [Ty.upAlts_inr a vs h hvs y]
    exact idsInAlts_up_of hvs (fun v => ih v.succ) y

theorem idsIn_up : (t : Ty) → (h : t.isStructureFree T = true) → t.holdsFn T = false → (x : t.den0 T) →
    (IdsIn (T := T) I t (Ty.up t h x) ↔ (∀ i ∈ leavesIn idLeaf t x, I i) ∧ leavesIn freshLeaf t x = [])
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .param _, _, _, _ | .span, _, _, _ | .bool, _, _, _ =>
    iff_of_true (by simp only [IdsIn]) (by simp [leavesIn, idLeaf, freshLeaf])
  | .id, _, _, x => by
    rw [IdsIn_id]
    show I x ↔ _
    simp only [leavesIn, idLeaf, freshLeaf, and_true]
    exact ⟨fun h i hi => (List.mem_singleton.1 hi) ▸ h, fun h => h x List.mem_cons_self⟩
  | .list t, h, hf, xs => by
    have ht : t.isStructureFree T = true := by simpa using h
    rw [IdsIn_list]
    simp only [Ty.listItems, Ty.up_list t h ht, leavesIn]
    exact map_iff (flatMap_iff fun a _ => idsIn_up t ht (by simpa using hf) a)
  | .bag t, h, hf, xs => by
    have ht : t.isStructureFree T = true := by simpa using h
    rw [IdsIn_bag]
    simp only [Ty.bagItems, Ty.up_bag t h ht, leavesIn]
    exact map_iff (flatMap_iff fun a _ => idsIn_up t ht (by simpa using hf) a)
  | .table k w, h, hf, x => by
    have hk : k.isStructureFree T = true ∧ w.isStructureFree T = true := by simpa using h
    have hfk : k.holdsFn T = false ∧ w.holdsFn T = false := by simpa using hf
    rw [IdsIn_table]
    simp only [Ty.entries, Ty.up_table k w h hk.1 hk.2, leavesIn]
    exact map_iff (P := fun (e : k.den T × w.den T) => IdsIn I k e.1 ∧ IdsIn I w e.2) <|
      flatMap_iff fun e _ => append_iff (idsIn_up k hk.1 hfk.1 e.1) (idsIn_up w hk.2 hfk.2 e.2)
  | .tuple ts, h, hf, x => by
    rw [IdsIn_tuple]
    simp only [leavesIn]
    exact idsIns_up_of h (fun t m ht y => idsIn_up t ht (Ty.holdsFns_false.1 (Ty.holdsFn_tuple ▸ hf) t m) y) x
  | .adt i a, h, hf, x => by
    rw [IdsIn_adt, Ty.up_adt, Adt.toAlts_ofAlts]
    simp only [leavesIn]
    exact idsInAlts_up_of _ (fun v hv y => idsIns_up_of hv
      (fun t m ht z => idsIn_up t ht (Ty.holdsFn_adt_false.1 hf _ (List.get_mem _ _) t m) z) y) _
  | .fn _ _, _, hf, _ => by simp at hf
  | .dsl k _, h, _, x => by
    cases k <;> simp at h
    simp [IdsIn_dsl, leavesIn, freshLeaf]
termination_by t => t.size T

end Up

section Types

theorem holdsFn_of_sorted : (t : Ty) → t.sorted T = true → t.holdsFn T = false
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ | .dsl _ _, _ => by simp
  | .param _, h | .fn .., h => by simp [Ty.sorted] at h
  | .list t, h => by rw [Ty.sorted] at h; simpa using holdsFn_of_sorted t h
  | .bag t, h => by rw [Ty.sorted] at h; simpa using holdsFn_of_sorted t h
  | .tuple ts, h => by
    simp only [Ty.sorted_tuple, Ty.sorteds, List.all_eq_true] at h
    exact Ty.holdsFn_tuple ▸ Ty.holdsFns_false.2 fun t ht => holdsFn_of_sorted t (h t ht)
  | .adt i a, h => by
    simp only [Ty.sorted_adt, List.all_eq_true] at h
    exact Ty.holdsFn_adt_false.2 fun v hv t ht => holdsFn_of_sorted t (h v hv t ht)
  | .table k v, h => by
    rw [Ty.sorted, Bool.and_eq_true] at h
    simp [holdsFn_of_sorted k h.1, holdsFn_of_sorted v h.2]
termination_by t => t.size T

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

theorem freshLeaf_rel {R : ValRen} : ∀ t (x y : t.den0 T), Ty.rel0 R t x y → Multi R.rel (freshLeaf t x) (freshLeaf t y)
  | .dsl .fresh _, _, _, h => Multi.of_forall2 ⟨Ty.relWith_dsl.1 h, trivial⟩
  | .id, _, _, _ | .int, _, _, _ | .str, _, _, _ | .bool, _, _, _ | .list _, _, _, _ | .tuple _, _, _, _
  | .fn .., _, _, _ | .adt .., _, _, _ | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _
  | .span, _, _, _ => Multi.nil
  | .dsl .spec _, _, _, _ | .dsl .service _, _, _, _ | .dsl .command _, _, _, _ | .dsl .query _, _, _, _
  | .dsl .ownCommand _, _, _, _ | .dsl .ownQuery _, _, _, _
  | .dsl .callers _, _, _, _ | .dsl .machine _, _, _, _ | .dsl .lateness _, _, _, _ | .dsl .reaction _, _, _, _
  | .dsl .external _, _, _, _ | .dsl .externalCommand _, _, _, _ | .dsl .externalQuery _, _, _, _
  | .dsl .topic _, _, _, _ | .dsl .declared _, _, _, _ | .dsl .request _, _, _, _ | .dsl .subscription _, _, _, _
  | .dsl .model _, _, _, _ | .dsl .scope _, _, _, _ | .dsl .values _, _, _, _ | .dsl .valuesFor _, _, _, _
  | .dsl .budgets _, _, _, _ | .dsl .bounds _, _, _, _ | .dsl .bound _, _, _, _
  | .dsl .deadline _, _, _, _
  | .dsl .closure _, _, _, _ | .dsl .requestClosure _, _, _, _ | .dsl .anyService _, _, _, _
  | .dsl .timers _, _, _, _ | .dsl .inputKind _, _, _, _ | .dsl .explore _, _, _, _
  | .dsl .search _, _, _, _ | .dsl .rule _, _, _, _ => Multi.nil

theorem idsIn_of_self {I : IdV → Prop} (hI : ∀ s, I (.named s)) {t : Ty} (h : t.isStructureFree T = true)
    (hf : t.holdsFn T = false) {x : t.den0 T} (hx : ∀ R, Ty.rel0 R t x x) : IdsIn (T := T) I t (Ty.up t h x) := by
  refine (idsIn_up t h hf x).2 ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := multi_left (leavesIn_rel idLeaf_rel t x x (hx emptyRen)) i hi
    rcases hj with ⟨s, rfl, -⟩ | ⟨c, c', l, hc, -, -⟩
    · exact hI s
    · exact hc.elim
  · cases hl : leavesIn freshLeaf t x with
    | nil => rfl
    | cons c cs =>
      obtain ⟨d, hd⟩ := multi_left (leavesIn_rel freshLeaf_rel t x x (hx emptyRen)) c (by rw [hl]; exact List.mem_cons_self)
      exact hd.elim

theorem envIds {I : IdV → Prop} (hI : ∀ s, I (.named s)) {t : Ty} {f : Fun T t} (hf : ∀ R, Fun.Rel R f f) :
    IdsIns (T := T) I f.Γ (Ty.up _ f.source.hΓ f.env) := by
  obtain ⟨⟨Γ, src, env⟩, ht⟩ := f
  refine IdsIn_tuple.1 (idsIn_of_self hI src.hΓ src.hF fun R => ?_)
  obtain ⟨env', he, hr⟩ := hf R
  simp only [Fun.mk.injEq, Closure.mk.injEq, heq_eq_eq, true_and] at he
  subst he; exact hr

theorem encodes_up (t : Ty) (h : t.encodes T = true) : t.isStructureFree T = true ∧ t.holdsFn T = false :=
  Ty.isStructureFree_of_isPlain t (Ty.isPlain_of_encodes t h)

theorem encodes_noFresh : (t : Ty) → t.encodes T = true → (x : t.den0 T) → leavesIn freshLeaf t x = []
  | .int, _, _ | .str, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by simp [leavesIn, freshLeaf]
  | .param _, h, _ | .fn .., h, _ | .dsl .., h, _ => by simp [Ty.encodes] at h
  | .list t, h, xs => by
    rw [Ty.encodes] at h
    simp only [leavesIn]
    exact List.flatMap_eq_nil_iff.2 fun a _ => encodes_noFresh t h a
  | .bag t, h, xs => by
    rw [Ty.encodes] at h
    simp only [leavesIn]
    exact List.flatMap_eq_nil_iff.2 fun a _ => encodes_noFresh t h a
  | .tuple ts, h, x => by
    simp only [Ty.encodes_tuple, List.all_eq_true] at h
    simp only [leavesIn]
    exact Dens.flatten_mapMem_nil (fun t m y => encodes_noFresh t (h t m) y) x
  | .adt i args, h, x => by
    simp only [leavesIn]
    by_cases hi : i = PreludeTy.nil.index
    · have hv : ∀ a ∈ TypeDecl.altsAt T i args, a.tys = [] := by
        rw [Ty.encodes] at h
        simp only [hi, ite_true] at h
        rw [hi]
        generalize TypeDecl.altsAt T PreludeTy.nil.index args = vs at h
        intro a ha
        match vs, h, ha with
        | [⟨_, []⟩], _, ha => obtain rfl := List.mem_singleton.1 ha; rfl
      exact Dens.flatten_mapMem_nil
        (fun t m _ => absurd ((hv _ (List.get_mem _ _)) ▸ m) List.not_mem_nil) _
    · rw [Ty.encodes_adt hi] at h
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      exact Dens.flatten_mapMem_nil (fun t m y => encodes_noFresh t ((h.2 _ (List.get_mem _ _)).2 t m) y) _
  | .table k v, h, x => by
    rw [Ty.encodes, Bool.and_eq_true] at h
    simp only [leavesIn]
    exact List.flatMap_eq_nil_iff.2 fun e _ =>
      List.append_eq_nil_iff.2 ⟨encodes_noFresh k h.1 e.1, encodes_noFresh v h.2 e.2⟩
termination_by t => t.size T

end Types

section State
variable {I : IdV → Prop} {v : ServiceV T}

theorem Fun.ids_fn (hI : ∀ s, I (.named s)) {ps : List Ty} {r : Ty} (f : Fun T (.fn ps r)) (hf : ∀ R, Fun.Rel R f f)
    (hps : Ty.holdsFns T ps = false) (hr : r.holdsFn T = false) (xs : (Ty.tuple ps).den0 T)
    (hxs : ∀ i ∈ leavesIn idLeaf (.tuple ps) xs, I i) (hxs' : leavesIn freshLeaf (.tuple ps) xs = []) :
    (∀ i ∈ leavesIn idLeaf r (f.fn xs), I i) ∧ leavesIn freshLeaf r (f.fn xs) = [] := by
  have hd : (Ty.fn ps r).isStructureFree T = true := f.ht
  have hdp : (Ty.tuple ps).isStructureFree T = true := Fun.args_isStructureFree f
  have hdr : r.isStructureFree T = true := by simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at hd; exact hd.2
  have hg := IdsIn_fn.1 (Closure.ids hI f.toClosure (envIds hI hf)) _ (IdsIn_tuple.1 ((idsIn_up (.tuple ps) hdp (Ty.holdsFn_tuple ▸ hps) xs).2 ⟨hxs, hxs'⟩))
  have e : f.eval (Ty.up _ hdp xs) = Ty.up r hdr (f.fn xs) := by
    have := Ty.up_fn (T := T) ps r f.ht hdp hdr f.fn xs
    rwa [show Ty.up _ f.ht f.fn = f.eval from Ty.up_down _ _ _] at this
  exact (idsIn_up r hdr hr _).1 (e ▸ hg)

structure IdFacts (v : ServiceV T) : Prop where
  self : ∀ R, v.Self R
  dataStructureFree : v.data.isStructureFree T = true
  data : v.data.holdsFn T = false
  keys : ∀ m ∈ v.machines, m.key.holdsFn T = false
  event : v.event.encodes T = true
  inputs : ∀ i : Fin v.subscriptions.length, (v.subscriptions.get i).event.encodes T = true

theorem IdFacts.of {P : List (AnySite T)} (chk : Ir.Checked P v) (hv : v.Equivariant) : IdFacts v := by
  have hty := Ir.stateTysOk_iff.1 chk.stateTysOk
  refine ⟨hv.self, isStructureFree_of_embeddable _ hty.1.1, holdsFn_of_sorted _ (sorted_of_embeddable _ hty.1.1),
    fun m hm => ?_,
    Trace.wire_encodes chk (ServiceIn.wire_of_line (what := "event") (by simp [ServiceIn.lineTypes])),
    fun i => Trace.wire_encodes chk (Trace.subscribe_wire i)⟩
  have := holdsFn_of_sorted _ (sorted_of_embeddable _ (hty.2.1 m hm).1)
  simp only [MachineV.table, Ty.holdsFn_table, Bool.or_eq_false_iff] at this
  exact this.1

def KeysIn (I : IdV → Prop) {d e : Ty} : {ms : List (MachineV T d e)} → Machines ms → Prop
  | _, .nil => True
  | _, .cons insts rest => (∀ i ∈ insts.1, ∀ id ∈ leavesIn idLeaf _ i.key, I id) ∧ KeysIn I rest

theorem KeysIn.mono {J : IdV → Prop} (h : ∀ i, I i → J i) {d e : Ty} :
    {ms : List (MachineV T d e)} → {l : Machines ms} → KeysIn I l → KeysIn J l
  | _, .nil, _ => trivial
  | _, .cons _ _, hk => ⟨fun i hi id hid => h _ (hk.1 i hi id hid), KeysIn.mono h hk.2⟩

theorem KeysIn.get {d e : Ty} : {ms : List (MachineV T d e)} → {l : Machines ms} → KeysIn I l → (j : Fin ms.length) →
    ∀ i ∈ l.get j, ∀ id ∈ leavesIn idLeaf _ i.key, I id
  | _ :: _, .cons _ _, hk, ⟨0, _⟩ => hk.1
  | _ :: _, .cons _ _, hk, ⟨j + 1, h⟩ => KeysIn.get hk.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩

structure StateIds (I : IdV → Prop) (s : State v) : Prop where
  data : ∀ i ∈ leavesIn idLeaf v.data s.data, I i
  noFresh : leavesIn freshLeaf v.data s.data = []
  keys : KeysIn I s.machines

theorem StateIds.mono {J : IdV → Prop} (h : ∀ i, I i → J i) {s : State v} (hs : StateIds I s) : StateIds J s :=
  ⟨fun i hi => h _ (hs.data i hi), hs.noFresh, hs.keys.mono h⟩

abbrev instanceKeys {d e : Ty} (m : MachineV T d e) (data : d.den0 T) : List (m.key.den0 T) := m.instances.fn (data, ())

theorem reactMachines_keys {d e : Ty} {data : d.den0 T} {now : Int} {ev : e.den0 T} :
    {ms : List (MachineV T d e)} →
    (∀ m ∈ ms, ∀ k ∈ instanceKeys m data, ∀ id ∈ leavesIn idLeaf m.key k, I id) →
    (l : Machines ms) → KeysIn I (reactMachines data now ev l).1
  | [], _, .nil => trivial
  | m :: _, h, .cons insts rest => by
    refine ⟨fun i hi id hid => ?_, reactMachines_keys (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) rest⟩
    simp only [machineStep, List.map_map, List.mem_map, Function.comp_def] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    rw [reactKey_fst_key] at hid
    have hk' := mem_of_mem_dedupBy _ _ ((List.mergeSort_perm _ _).mem_iff.1 hk)
    exact h m List.mem_cons_self k hk' id hid

theorem leavesIn_apply {α : Type} (leaf : (t : Ty) → t.den0 T → List α) (d e : Ty) (x : d.den0 T) (n : Int)
    (y : e.den0 T) :
    leavesIn leaf (.tuple [Ty.applyContext d, e]) ((.inl (x, n, ()), y, ()) : (Ty.tuple [Ty.applyContext d, e]).den0 T) =
      leavesIn leaf d x ++ leaf (.point .ms) n ++ leavesIn leaf e y := by
  refine (leavesIn_tuple_cons _).trans (congr (congrArg (· ++ ·) ((leavesIn_adt _).trans ?_)) (leavesIn_single _))
  show leavesIn leaf d x ++ (leavesIn leaf (.point .ms) n ++ []) = _
  rw [List.append_nil]
  exact congrArg _ (leavesIn_point _)

theorem react_ids (hf : IdFacts v) (hI : ∀ s, I (.named s)) {s : State v} (hs : StateIds I s) {ev : v.event.den0 T}
    (hev : ∀ i ∈ leavesIn idLeaf v.event ev, I i) : StateIds I (react s ev).1 := by
  have happ := Fun.ids_fn hI v.apply (fun R => (hf.self R).apply)
    (by
      simp only [Ty.holdsFns_cons, Ty.holdsFns_nil, Ty.applyContext, (encodes_up _ hf.event).2, Bool.or_false]
      exact Ty.holdsFn_adt_false.2 fun a ha t ht => by
        simp [TypeDecl.altsAt_applyContext] at ha
        subst ha
        simp [Alt.tys] at ht
        rcases ht with rfl | rfl
        · exact hf.data
        · rfl)
    hf.data (.inl (s.data, s.now, ()), ev, ())
    (by
      rw [leavesIn_apply]
      simp only [idLeaf, List.append_nil, List.mem_append]
      exact fun i hi => hi.elim (hs.data i) (hev i))
    (by rw [leavesIn_apply]; simp [freshLeaf, hs.noFresh, encodes_noFresh _ hf.event ev])
  refine ⟨happ.1, happ.2, reactMachines_keys (fun m hm k hk id hid => ?_) _⟩
  have hins := Fun.ids_fn hI m.instances (fun R => ((hf.self R).machines m hm).instances)
    (by simp [hf.data]) (by simp [hf.keys m hm]) (v.apply.fn (.inl (s.data, s.now, ()), ev, ()), ())
    (by rw [leavesIn_single]; exact happ.1) (by rw [leavesIn_single]; exact happ.2)
  exact hins.1 id (by rw [leavesIn_bag]; exact List.mem_flatMap.2 ⟨k, hk, hid⟩)

theorem StateIds.congr {s s' : State v} (hs : StateIds I s) (hr : s'.data = s.data)
    (hm : s'.machines = s.machines) : StateIds I s' := by
  obtain ⟨h1, h2, h3⟩ := hs
  exact ⟨hr ▸ h1, hr ▸ h2, hm ▸ h3⟩

theorem keys_of_map {d e : Ty} {m : MachineV T d e} {P : m.key.den0 T → Prop} {l l' : List (Instance m)}
    (h : l'.map (·.key) = l.map (·.key)) (hk : ∀ i ∈ l, P i.key) : ∀ i ∈ l', P i.key := by
  intro i hi
  have : i.key ∈ l.map (·.key) := h ▸ List.mem_map_of_mem hi
  obtain ⟨i', hi', he⟩ := List.mem_map.1 this
  exact he ▸ hk i' hi'

theorem fireAt_keys {d e : Ty} {data : d.den0 T} {now : Int} : {ms : List (MachineV T d e)} → (j : Fin ms.length) →
    (k : (ms.get j).key.den0 T) → (l : Machines ms) → {x : Machines ms × List (Requester T × RequestV T e)} →
    fireAt data now j k l = some x → KeysIn I l → KeysIn I x.1
  | _ :: _, ⟨0, _⟩, k, .cons insts rest, x, h, hk => by
    simp only [fireAt, fireIn, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    obtain ⟨⟨z, hz⟩, -, rfl⟩ := hy
    exact ⟨keys_of_map (P := fun key => ∀ id ∈ leavesIn idLeaf _ key, I id) (fireKey_keys insts.1 hz) hk.1, hk.2⟩
  | _ :: _, ⟨j + 1, hj⟩, k, .cons insts rest, x, h, hk => by
    simp only [fireAt, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨hk.1, fireAt_keys ⟨j, Nat.lt_of_succ_lt_succ hj⟩ k rest hy hk.2⟩

theorem fire_ids {s : State v} {t : Option (TimerRef v)} {x : State v × List (Requester T × RequestV T v.event)}
    (h : fire s t = some x) (hs : StateIds I s) : StateIds I x.1 := by
  cases t with
  | none => cases h; exact hs
  | some t =>
    simp only [fire, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact ⟨hs.data, hs.noFresh, fireAt_keys t.machine t.key s.machines hy hs.keys⟩

theorem start_keeps (a : Acc v) : (reqs : List (Requester T × RequestV T v.event)) → (h : ∀ x ∈ reqs, ReqOk v x.2) →
    (start a reqs h).state.data = a.state.data ∧ (start a reqs h).state.machines = a.state.machines ∧
      (start a reqs h).events = a.events
  | [], _ => ⟨rfl, rfl, rfl⟩
  | (snd, .external r) :: reqs, h => by
    simp only [start]
    exact start_keeps _ reqs _
  | (_, .own o) :: reqs, h => by
    simp only [start]
    exact start_keeps _ reqs _

def AccIds (I : IdV → Prop) (e0 : List (v.event.den0 T)) (a : Acc v) : Prop :=
  ∃ rest, a.events = e0 ++ rest ∧ StateIds (fun i => I i ∨ i ∈ rest.flatMap (leavesIn idLeaf v.event)) a.state

theorem AccIds.start {e0 : List (v.event.den0 T)} {a : Acc v} (ha : AccIds I e0 a) (reqs : List (Requester T × RequestV T v.event))
    (h : ∀ x ∈ reqs, ReqOk v x.2) : AccIds I e0 (start a reqs h) := by
  obtain ⟨hr, hm, he⟩ := start_keeps a reqs h
  obtain ⟨rest, hre, hs⟩ := ha
  exact ⟨rest, he.trans hre, hs.congr hr hm⟩

theorem AccIds.applied (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List (v.event.den0 T)} {a : Acc v}
    (ha : AccIds I e0 a) (ev : v.event.den0 T) : AccIds I e0 (a.applied ev) := by
  obtain ⟨rest, hre, hs⟩ := ha
  refine ⟨rest ++ [ev], by simp [Acc.applied, hre], ?_⟩
  refine react_ids hf (fun s => .inl (hI s)) (hs.mono fun i hi => ?_) fun i hi => .inr ?_
  · exact hi.imp_right fun h => by simp only [List.flatMap_append, List.mem_append]; exact .inl h
  · simp only [List.flatMap_append, List.mem_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact .inr hi

theorem AccIds.applyEvents [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List (v.event.den0 T)} :
    (evs : List (v.event.den0 T)) → {a : Acc v} → AccIds I e0 a → AccIds I e0 (applyEvents a evs)
  | [], _, ha => ha
  | ev :: evs, a, ha => by
    rw [applyEvents_cons]
    exact AccIds.applyEvents hf hI evs ((ha.applied hf hI ev).start _ _)

theorem AccIds.fresh {e0 : List (v.event.den0 T)} {a : Acc v} (ha : AccIds I e0 a) :
    AccIds I e0 { a with state := { a.state with fresh := a.state.fresh + 1 } } :=
  let ⟨rest, hre, hs⟩ := ha
  ⟨rest, hre, hs.congr rfl rfl⟩

theorem AccIds.execCommand [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List (v.event.den0 T)}
    {a : Acc v} (ha : AccIds I e0 a) {side : Side} {x : CommandEntry T v.data v.event side}
    {cx : (side.commandContext v.data x.payload).den0 T} {r : Ran v x.rejection} (h : execCommand a x cx = .ok r) :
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

theorem AccIds.runOwn [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List (v.event.den0 T)}
    {a b : Acc v} (ha : AccIds I e0 a) {req : OwnSend v} (h : runOwn a req = .ok b) : AccIds I e0 b := by
  obtain ⟨req, ho⟩ := req
  rcases runOwn_cases h with ⟨x, -, name, value, onResponse, -, hr⟩ | ⟨x, -, name, value, onResponse, -, hr⟩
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
    · cases hr; exact AccIds.applyEvents hf hI _ ha

theorem AccIds.settle [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List (v.event.den0 T)} (fuel : Nat)
    {a b : Acc v} (ha : AccIds I e0 a) (h : settle fuel a = .ok b) : AccIds I e0 b :=
  settle_keeps (AccIds I e0) (fun a _ rest _ ha _ h =>
    AccIds.runOwn hf hI (a := { a with own := rest }) (let ⟨r, h1, h2⟩ := ha; ⟨r, h1, h2⟩) h) fuel a ha b h

theorem AccIds.finish [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {e0 : List (v.event.den0 T)}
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

theorem ids_leaves {t : Ty} {x : t.den0 T} (h : ∀ i ∈ Ir.idsOf t x, I i) : ∀ i ∈ leavesIn idLeaf t x, I i :=
  fun i hi => h i ((idsOf_perm t x).mem_iff.2 hi)

theorem step_ids [Runnable v] (hf : IdFacts v) (hI : ∀ s, I (.named s)) {s : State v} {x : Input v}
    (hs : StateIds I s) (hx : ∀ i ∈ x.ids, I i) :
    StateIds (fun i => I i ∨ i ∈ (x.shownEvents (step v s x).events).flatMap (leavesIn idLeaf v.event))
      (step v s x).state := by
  have hfin : ∀ (e0 : List (v.event.den0 T)) a, AccIds I e0 a → x.shownEvents (e0 ++ []) = [] →
      (∀ rest, x.shownEvents (e0 ++ rest) = rest) → ∀ s0, StateIds I s0 →
      StateIds (fun i => I i ∨ i ∈ (x.shownEvents (Step.finish s0 a).events).flatMap (leavesIn idLeaf v.event))
        (Step.finish s0 a).state := by
    intro e0 a ha _ hsh s0 hs0
    rcases ha.finish hf hI hs0 with ⟨he, hst⟩ | ⟨rest, he, hst⟩
    · exact hst.mono fun _ h => .inl h
    · rw [he, hsh]; exact hst
  have hhalt : ∀ h, StateIds I (haltState s h) := fun h => by cases h <;> exact hs.congr rfl rfl
  refine step_cases (motive := fun r => StateIds (fun i => I i ∨ i ∈ (x.shownEvents r.events).flatMap
    (leavesIn idLeaf v.event)) r.state) (fun h _ => (hhalt h).mono fun _ h => .inl h) (fun a hb => ?_)
  have hst := cascade_inv hb
  cases x with
  | command i caller payload =>
    have ha := (AccIds.init s hs).execCommand hf hI hst.2
    exact hfin [] a ha rfl (fun _ => rfl) _ hs
  | query => exact hst.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, e, -, -, rfl⟩ := hst
    have h0 : StateIds I (s.filterPending (·.id != to)) := hs.congr rfl rfl
    exact hfin [] _ (AccIds.applyEvents hf hI _ (AccIds.init _ h0)) rfl (fun _ => rfl) _ hs
  | event i value =>
    have hw := Fun.ids_fn hI (v.subscriptions.get i).wrap
      (fun R => (hf.self R).subscriptions _ (List.get_mem _ _))
      (by simp only [Ty.holdsFns_cons, Ty.holdsFns_nil, Bool.or_false]; exact (encodes_up _ (hf.inputs i)).2)
      (encodes_up _ hf.event).2
      (value, ()) (by rw [leavesIn_single]; exact ids_leaves hx)
      (by rw [leavesIn_single]; exact encodes_noFresh _ (hf.inputs i) value)
    have ha : AccIds I [(v.subscriptions.get i).wrap.fn (value, ())] a := by
      rw [← hst]
      refine AccIds.start ⟨[], rfl, ?_⟩ _ _
      exact react_ids hf (fun s => .inl (hI s)) (hs.mono fun _ h => .inl h) fun i hi => .inl (hw.1 i hi)
    exact hfin _ a ha rfl (fun _ => rfl) _ hs
  | clock advance =>
    obtain ⟨s', reqs, -, hfire, rfl⟩ := hst
    have h0 : StateIds I { s with now := s.now + advance } := hs.congr rfl rfl
    exact hfin [] _ ((AccIds.init s' (fire_ids hfire h0)).start _ _) rfl (fun _ => rfl) _ hs
  | timer t =>
    obtain ⟨s', reqs, -, hfire, rfl⟩ := hst
    exact hfin [] _ ((AccIds.init s' (fire_ids hfire hs)).start _ _) rfl (fun _ => rfl) _ hs

theorem KeysIn.mono_on {J K : IdV → Prop} {d e : Ty} :
    {ms : List (MachineV T d e)} → {l : Machines ms} → KeysIn J l → (∀ i, J i → i ∈ machineLeaves idLeaf l → K i) →
    KeysIn K l
  | _, .nil, _, _ => trivial
  | _, .cons insts rest, hk, h => by
    refine ⟨fun i hi id hid => h id (hk.1 i hi id hid) ?_, hk.2.mono_on fun j hj hm => h j hj ?_⟩
    · simp only [machineLeaves, PerMachine.toSigma_cons, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      exact .inl ⟨i, hi, .inl hid⟩
    · simp only [machineLeaves, PerMachine.toSigma_cons, List.flatMap_cons, List.mem_append] at hm ⊢
      exact .inr hm

theorem StateIds.mono_on {J K : IdV → Prop} {s : State v} (hs : StateIds J s)
    (h : ∀ i, J i → i ∈ stateLeaves idLeaf s → K i) : StateIds K s :=
  ⟨fun i hi => h i (hs.data i hi) (List.mem_append_left _ (List.mem_append_left _ hi)), hs.noFresh,
    hs.keys.mono_on fun i hi hm => h i hi (List.mem_append_left _ (List.mem_append_right _ hm))⟩

theorem keysIn_init {d e : Ty} : (ms : List (MachineV T d e)) →
    KeysIn I (PerMachine.ofFn (fun m => (⟨[], .nil⟩ : Instances m)) ms)
  | [] => trivial
  | _ :: ms => ⟨fun _ hi => (nomatch hi), keysIn_init ms⟩

theorem stateIds_init (hf : IdFacts v) (hI : ∀ s, I (.named s)) : StateIds I (State.init v) := by
  have h := idsIn_of_self (T := T) hI hf.dataStructureFree hf.data (x := v.initial) fun R => (hf.self R).initial
  obtain ⟨h1, h2⟩ := (idsIn_up _ _ hf.data _).1 h
  exact ⟨h1, h2, keysIn_init _⟩

end State

end Tazuna.Explore
