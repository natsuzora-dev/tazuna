import Tazuna.Semantics.CutSites
import Tazuna.Semantics.Checked

/-! A cut service is checked where the service is. -/

namespace Tazuna.Ir

variable {T : Program} {K : Closed T}

theorem _root_.List.Sublist.flatMap' {α β : Type} {xs ys : List α} (h : xs.Sublist ys) (f : α → List β) :
    (xs.flatMap f).Sublist (ys.flatMap f) := by
  induction h with
  | slnil => exact .refl _
  | cons _ _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons _ _ ih => rw [List.flatMap_cons, List.flatMap_cons]; exact (List.Sublist.refl _).append ih

section Only
variable {v : ServiceV T} (k : StepKind v)

theorem ServiceV.commands_only : (v.only k).commands.Sublist v.commands := by
  cases k with
  | command i => simp [ServiceOf.commands, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
      DeclaredV.command?]
  | query i => simp [ServiceOf.commands, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
      DeclaredV.command?, List.filterMap_cons]
  | _ => simp [ServiceOf.commands, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
      DeclaredV.command?]

theorem ServiceV.queries_only : (v.only k).queries.Sublist v.queries := by
  cases k with
  | query i => simp [ServiceOf.queries, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
      DeclaredV.query?]
  | command i => simp [ServiceOf.queries, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
      DeclaredV.query?, List.filterMap_cons]
  | _ => simp [ServiceOf.queries, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
      DeclaredV.query?]

theorem ServiceV.subscriptions_only : (v.only k).subscriptions.Sublist v.subscriptions := by
  cases k <;> simp [ServiceV.only]

theorem ServiceV.rootFuns_only : ∀ f ∈ rootFuns (v.only k), f ∈ rootFuns v := by
  refine List.Sublist.subset (l₂ := rootFuns v) ?_
  unfold rootFuns
  rw [ServiceV.ownCommands_only, ServiceV.ownQueries_only]
  exact ((((((((List.Sublist.refl _).append ((ServiceV.commands_only k).flatMap' _)).append ((ServiceV.queries_only k).flatMap' _)).append
    (.refl _)).append (.refl _)).append (.refl _)).append (.refl _)).append ((ServiceV.subscriptions_only k).map _)).append (.refl _)

theorem ServiceV.wireTys_only : ∀ t ∈ (v.only k).wireTys, t ∈ v.wireTys := by
  refine List.Sublist.subset (l₂ := v.wireTys) ?_
  unfold ServiceIn.wireTys ServiceIn.lineTypes
  rw [ServiceV.ownCommands_only, ServiceV.ownQueries_only]
  exact ((((((((List.Sublist.refl _).append ((ServiceV.commands_only k).flatMap' _)).append ((ServiceV.queries_only k).flatMap' _)).append
    (.refl _)).append (.refl _)).map _).append ((ServiceV.subscriptions_only k).map _)).append (.refl _)).append (.refl _)

theorem Checked.only (chk : Checked v) : Checked (v.only k) where
  keys := chk.keys
  outputs x hx := chk.outputs x ((ServiceV.queries_only k).subset hx)
  ownOutputs := ServiceV.ownQueries_only k ▸ chk.ownOutputs
  stored := chk.stored
  storedWire := chk.storedWire
  sends h hh := by
    obtain ⟨f, hf, hh⟩ := List.mem_flatMap.1 hh
    have := chk.sends h (List.mem_flatMap.2 ⟨f, ServiceV.rootFuns_only k f hf, hh⟩)
    revert this
    unfold ServiceIn.lists
    rw [ServiceV.ownCommands_only, ServiceV.ownQueries_only]
    exact id
  loaded := chk.loaded
  keysKeyable := chk.keysKeyable
  wireKeysKeyable t ht := chk.wireKeysKeyable t (ServiceV.wireTys_only k t ht)
  wire := List.all_eq_true.2 fun t ht => List.all_eq_true.1 chk.wire t (ServiceV.wireTys_only k t ht)
  requests := by
    rw [ServiceV.ownCommands_only, ServiceV.ownQueries_only]
    exact ((((((ServiceV.commands_only k).map _).append ((ServiceV.queries_only k).map _)).append (.refl _)).append (.refl _))).nodup
      chk.requests
  declaredOnce := chk.declaredOnce
  subscriptions := ((ServiceV.subscriptions_only k).map _).nodup chk.subscriptions
  machineNames := chk.machineNames
  idle := chk.idle
  initHolds := chk.initHolds

end Only

section Cut
variable {v : ServiceV T} (h : v.KeptBy K)

theorem flatMap_pmap_congr {α β γ : Type} {p : α → Prop} (f : ∀ a, p a → β) {g : β → List γ} {g' : α → List γ} :
    (xs : List α) → (H : ∀ a ∈ xs, p a) → (∀ a h, g (f a h) = g' a) → (xs.pmap f H).flatMap g = xs.flatMap g'
  | [], _, _ => rfl
  | x :: xs, H, e => by
    rw [List.pmap_cons, List.flatMap_cons, List.flatMap_cons, e, flatMap_pmap_congr f xs _ e]

theorem any_pmap_congr {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) {g : β → Bool} {g' : α → Bool} :
    (xs : List α) → (H : ∀ a ∈ xs, p a) → (∀ a h, g (f a h) = g' a) → (xs.pmap f H).any g = xs.any g'
  | [], _, _ => rfl
  | x :: xs, H, e => by
    rw [List.pmap_cons, List.any_cons, List.any_cons, e, any_pmap_congr f xs _ e]

/-- A kept function and its cut. -/
inductive AnyClosure.CutTo (K : Closed T) : AnyClosure T → AnyClosure K.program → Prop
  | mk {t : Ty} {f : Closure T t} (h : K.Keeps f.any) : AnyClosure.CutTo K f.any (f.cut h).any

theorem RuleV.anys_cut {t : Ty} {rs : List (RuleV T t)} (h : ∀ r ∈ rs, K.Keeps r.holds.any) :
    Forall2 (AnyClosure.CutTo K) (RuleV.anys rs) (RuleV.anys (RuleV.cuts rs h)) :=
  forall2_map2 (r := fun r r' => ∃ h, r' = r.cut h) (by rintro r _ ⟨h, rfl⟩; exact .mk h) (forall2_pmap h fun _ _ h => ⟨h, rfl⟩)

theorem rootFuns_cut : Forall2 (AnyClosure.CutTo K) (rootFuns v) (rootFuns (v.cut h)) := by
  unfold rootFuns
  rw [ServiceV.commands_cut, ServiceV.queries_cut, ServiceV.ownCommands_cut, ServiceV.ownQueries_cut]
  have hc {s : Side} {xs : List (CommandEntry T v.data v.event s)} (hx : ∀ x ∈ xs, x.KeptBy K) :
      Forall2 (AnyClosure.CutTo K) (xs.flatMap fun x => RuleV.anys x.validates ++ [x.decide.any] ++ RuleV.anys x.ensures)
        ((xs.pmap CommandEntry.cut hx).flatMap fun x => RuleV.anys x.validates ++ [x.decide.any] ++ RuleV.anys x.ensures) :=
    forall2_flatMap_mem (r := fun x x' => ∃ h, x' = x.cut h) (by
      rintro x - _ ⟨h, rfl⟩
      exact forall2_append (forall2_append (RuleV.anys_cut h.validates) ⟨.mk h.decide, trivial⟩) (RuleV.anys_cut h.ensures))
      (forall2_pmap hx fun _ _ h => ⟨h, rfl⟩)
  have hq {s : Side} {xs : List (QueryEntry T v.data s)} (hx : ∀ x ∈ xs, x.KeptBy K) :
      Forall2 (AnyClosure.CutTo K) (xs.flatMap fun x => RuleV.anys x.validates ++ [x.resolve.any])
        ((xs.pmap QueryEntry.cut hx).flatMap fun x => RuleV.anys x.validates ++ [x.resolve.any]) :=
    forall2_flatMap_mem (r := fun x x' => ∃ h, x' = x.cut h) (by
      rintro x - _ ⟨h, rfl⟩
      exact forall2_append (RuleV.anys_cut h.validates) ⟨.mk h.resolve, trivial⟩)
      (forall2_pmap hx fun _ _ h => ⟨h, rfl⟩)
  refine forall2_append (forall2_append (forall2_append (forall2_append (forall2_append (forall2_append (forall2_append (forall2_append
    (forall2_append ⟨.mk (h.funs _ root_apply), trivial⟩ (RuleV.anys_cut fun r hr => h.funs _ (root_invariants r hr))) (hc _)) (hq _)) (hc _)) (hq _)) ?_) ?_) ?_) ?_
  · refine forall2_flatMap_mem (r := fun x x' => ∃ h, x' = MachineV.cut x h) ?_ (forall2_pmap _ fun _ _ h => ⟨h, rfl⟩)
    rintro m - _ ⟨h, rfl⟩
    refine forall2_append (forall2_append (forall2_append ⟨.mk h.instances, .mk h.on, trivial⟩ ?_) (RuleV.anys_cut h.invariants))
      ⟨.mk h.entry, trivial⟩
    have hd := h.due
    revert hd
    show ∀ hd : ∀ t ∈ m.timers, K.Keeps t.due.any, Forall2 (AnyClosure.CutTo K) (m.timers.toList.map (·.due.any))
      ((m.timers.pmap (fun t ht => (⟨t.due.cut ht, t.lateness.unplaced⟩ : TimersV K.program _ _ _)) hd).toList.map (·.due.any))
    generalize m.timers = o
    intro hd
    cases o with
    | none => trivial
    | some t => exact ⟨.mk (hd t rfl), trivial⟩
  · exact forall2_map2 (r := fun x x' => ∃ h, x' = ReactionV.cut x h) (by rintro x _ ⟨h, rfl⟩; exact .mk h)
      (forall2_pmap _ fun _ _ h => ⟨h, rfl⟩)
  · exact forall2_map2 (r := fun x x' => ∃ h, x' = SubscriptionV.cut x h) (by rintro x _ ⟨h, rfl⟩; exact .mk h)
      (forall2_pmap _ fun _ _ h => ⟨h, rfl⟩)
  · exact forall2_flatMap_mem (r := fun x x' => ∃ h, x' = DeadlineV.cut x h)
      (by rintro x - _ ⟨h, rfl⟩; exact ⟨.mk h.after, .mk h.then_, .mk h.at_, trivial⟩) (forall2_pmap _ fun _ _ h => ⟨h, rfl⟩)

theorem Closure.cut_handles {t : Ty} (f : Closure T t) (h : K.Keeps f.any) :
    f.row T.uses.handles.1 = (f.cut h).row K.program.uses.handles.1 :=
  forall2_eq (K.rel.reached (r := Eq) (fun h => h.handlesC) f.site.found (K.atSize f.site.found h))

theorem Closure.cut_sends {t : Ty} (f : Closure T t) (h : K.Keeps f.any) :
    Forall2 SendSite.Rel (f.row T.uses.sends.1) ((f.cut h).row K.program.uses.sends.1) :=
  K.rel.reached (f := sendsC T.uses.handles) (f' := sendsC K.program.uses.handles) (fun h => K.rel.sendsC h) f.site.found (K.atSize f.site.found h)

theorem handlesIn_eq {T T' : Program} {w : SendSite T} {w' : SendSite T'} (hw : w.Rel w') {H H' : List HandleSite} (h : H = H') :
    w.handlesIn H = w'.handlesIn H' := by
  subst h; unfold SendSite.handlesIn; rw [← hw.handles]

theorem sentHandles_cut : v.sentHandles T.uses = (v.cut h).sentHandles K.program.uses := by
  refine forall2_eq (forall2_flatMap_mem (r := AnyClosure.CutTo K) ?_ (rootFuns_cut h))
  rintro _ - _ ⟨hf⟩
  refine forall2_flatMap_mem (r := SendSite.Rel) ?_ (Closure.cut_sends _ hf)
  intro w _ w' hw
  exact handlesIn_eq hw (Closure.cut_handles _ hf) ▸ forall2_refl_of fun _ _ => rfl

theorem ServiceV.machine_cut {m' : MachineV K.program v.data v.event} (hm : m' ∈ (v.cut h).machines) :
    ∃ m ∈ v.machines, ∃ hk, m' = MachineV.cut m hk := by
  obtain ⟨m, hm, e⟩ := List.mem_pmap.1 hm
  exact ⟨m, hm, _, e.symm⟩

theorem PendingShape.Rel.fields {T T' : Signatures} {ds : List (String × ExternalHandle)} {e : Ty} {sh : PendingShape T ds e}
    {sh' : PendingShape T' ds e} (h : sh.Rel sh') : sh.fields = sh'.fields := by
  obtain ⟨⟨k, x, o⟩, r⟩ := sh
  obtain ⟨⟨k', x', o'⟩, r'⟩ := sh'
  obtain ⟨hr, -, hk⟩ := h
  have h1 : r.fields = r'.fields := by cases hr <;> rfl
  have h2 : k.fields = k'.fields := by
    cases hk with
    | mk he hs =>
      cases hs
      cases he with
      | command => rfl
      | query hs => cases hs; rfl
  exact congr (congrArg (.tuple · :: ·) h1) h2

theorem pendingTys_cut : pendingTys v = pendingTys (v.cut h) :=
  forall2_eq (forall2_flatMap_mem (r := PendingShape.Rel) (fun _ _ _ hs => hs.fields ▸ forall2_refl_of fun _ _ => rfl) (shapes_cut h))

theorem ServiceV.stateTys_cut : v.stateTys = (v.cut h).stateTys := by
  unfold ServiceIn.stateTys
  rw [← pendingTys_cut h]
  have : v.machines.map MachineV.table = (v.cut h).machines.map MachineV.table := by
    simp only [ServiceV.cut, List.map_pmap]; exact (List.pmap_eq_map ..).symm
  rw [← this]; rfl

theorem append_congr {α : Type} {xs xs' ys ys' : List α} (h : xs = xs') (h' : ys = ys') : xs ++ ys = xs' ++ ys' := h ▸ h' ▸ rfl

theorem ServiceV.lineTypes_cut : (v.cut h).lineTypes = v.lineTypes :=
  append_congr (append_congr (append_congr (append_congr rfl
    ((congrArg (List.flatMap _) (ServiceV.commands_cut h)).trans (flatMap_pmap_congr _ _ _ fun _ _ => rfl)))
    ((congrArg (List.flatMap _) (ServiceV.queries_cut h)).trans (flatMap_pmap_congr _ _ _ fun _ _ => rfl)))
    ((congrArg (List.flatMap _) (ServiceV.ownCommands_cut h)).trans (flatMap_pmap_congr _ _ _ fun _ _ => rfl)))
    ((congrArg (List.flatMap _) (ServiceV.ownQueries_cut h)).trans (flatMap_pmap_congr _ _ _ fun _ _ => rfl))

theorem ServiceV.wireTys_cut : v.wireTys = (v.cut h).wireTys :=
  (append_congr (append_congr (append_congr (congrArg _ (ServiceV.lineTypes_cut h)) (map_pmap_congr _ _ _ _ _ fun _ _ => rfl)) rfl)
    (map_pmap_congr _ _ _ _ _ fun _ _ => rfl)).symm

theorem ServiceV.names_cut : (v.cut h).commands.map (·.name) ++ (v.cut h).queries.map (·.name) ++ (v.cut h).ownCommands.map (·.name) ++
    (v.cut h).ownQueries.map (·.name) =
      v.commands.map (·.name) ++ v.queries.map (·.name) ++ v.ownCommands.map (·.name) ++ v.ownQueries.map (·.name) :=
  append_congr (append_congr (append_congr
    ((congrArg (List.map _) (ServiceV.commands_cut h)).trans (map_pmap_congr _ _ _ _ _ fun _ _ => rfl))
    ((congrArg (List.map _) (ServiceV.queries_cut h)).trans (map_pmap_congr _ _ _ _ _ fun _ _ => rfl)))
    ((congrArg (List.map _) (ServiceV.ownCommands_cut h)).trans (map_pmap_congr _ _ _ _ _ fun _ _ => rfl)))
    ((congrArg (List.map _) (ServiceV.ownQueries_cut h)).trans (map_pmap_congr _ _ _ _ _ fun _ _ => rfl))

theorem ServiceV.lists_cut (x : HandleSite) : v.lists x = (v.cut h).lists x := by
  cases x with
  | ownCommand => exact ((congrArg (List.any · _) (ServiceV.ownCommands_cut h)).trans (any_pmap_congr _ _ _ fun _ _ => rfl)).symm
  | ownQuery => exact ((congrArg (List.any · _) (ServiceV.ownQueries_cut h)).trans (any_pmap_congr _ _ _ fun _ _ => rfl)).symm
  | _ => rfl

/-- A declaration of the cut is one of the service's. -/
theorem ServiceV.declaration_cut {d : DeclaredV K.program v.data v.event v.caller} (hd : d ∈ (v.cut h).declarations) :
    (∃ x ∈ v.commands, ∃ hk, d = .command (CommandEntry.cut x hk)) ∨ (∃ x ∈ v.queries, ∃ hk, d = .query (QueryEntry.cut x hk)) ∨
      (∃ x ∈ v.ownCommands, ∃ hk, d = .ownCommand (CommandEntry.cut x hk)) ∨ ∃ x ∈ v.ownQueries, ∃ hk, d = .ownQuery (QueryEntry.cut x hk) := by
  rcases List.mem_append.1 hd with hd | hd
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd <;> obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy
      · exact .inl ⟨x, hx, _, rfl⟩
      · exact .inr (.inl ⟨x, hx, _, rfl⟩)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd; obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy
      exact .inr (.inr (.inl ⟨x, hx, _, rfl⟩))
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hd; obtain ⟨x, hx, rfl⟩ := List.mem_pmap.1 hy
    exact .inr (.inr (.inr ⟨x, hx, _, rfl⟩))

theorem ServiceV.cut_tysWithin {Q : Ty → Prop} (hq : v.TysWithin Q) : (v.cut h).TysWithin Q where
  decl :=
    { data := hq.decl.data
      event := hq.decl.event
      caller := hq.decl.caller
      machines := fun _ hm => by obtain ⟨m, hm', hk, rfl⟩ := ServiceV.machine_cut h hm; exact hq.decl.machines m hm'
      declarations := fun d hd => by
        rcases ServiceV.declaration_cut h hd with ⟨x, hx, hk, rfl⟩ | ⟨x, hx, hk, rfl⟩ | ⟨x, hx, hk, rfl⟩ | ⟨x, hx, hk, rfl⟩ <;>
          obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hx <;> cases y <;> cases e <;> exact hq.decl.declarations _ hy
      subscriptions := fun _ hx => by obtain ⟨x, hx', rfl⟩ := List.mem_pmap.1 hx; exact hq.decl.subscriptions x hx' }
  declared := hq.declared

theorem Checked.cut (chk : Checked v) (he : v.Equivariant) : Checked (v.cut h) :=
  have hc := ServiceV.cut_tysWithin h h.tys
  have hst : ∀ t ∈ v.stateTys, t.within K.types.has = true := ServiceV.stateTys_cut h ▸ stateTys_within hc
  have hwr : ∀ t ∈ v.wireTys, t.within K.types.has = true := ServiceV.wireTys_cut h ▸ wireTys_within hc
  have hd := h.tys.decl.data
  have hm := h.tys.decl.machines
  { keys _ hx := by obtain ⟨m, hm', _, rfl⟩ := ServiceV.machine_cut h hx; exact (Ty.orderable_le K.le (hm m hm').1).symm.trans (chk.keys m hm')
    outputs _ hx := by
      rw [ServiceV.queries_cut] at hx
      obtain ⟨x, hx', rfl⟩ := List.mem_pmap.1 hx; exact chk.outputs x hx'
    ownOutputs _ hx := by
      rw [ServiceV.ownQueries_cut] at hx
      obtain ⟨x, hx', rfl⟩ := List.mem_pmap.1 hx; exact chk.ownOutputs x hx'
    stored := ⟨(Ty.isPlain_le K.le hd).symm.trans chk.stored.1, fun _ hx => by
      obtain ⟨m, hm', _, rfl⟩ := ServiceV.machine_cut h hx; exact (Ty.isPlain_le K.le (hm m hm').2).symm.trans (chk.stored.2 m hm')⟩
    storedWire := ⟨(Ty.encodes_le K.le hd).symm.trans chk.storedWire.1, fun _ hx => by
      obtain ⟨m, hm', _, rfl⟩ := ServiceV.machine_cut h hx; exact (Ty.encodes_le K.le (hm m hm').2).symm.trans (chk.storedWire.2 m hm')⟩
    sends x hx := ServiceV.lists_cut h x ▸ chk.sends x (sentHandles_cut h ▸ hx)
    loaded := by
      rw [ServiceIn.loadedTys, ← ServiceV.stateTys_cut h]
      exact List.all_eq_true.2 fun t ht => (Ty.embeddable_le K.le (hst t ht)).symm.trans (List.all_eq_true.1 chk.loaded t ht)
    keysKeyable := ⟨(Ty.keysKeyable_le K.le hd).symm.trans chk.keysKeyable.1,
      fun _ hx => by obtain ⟨m, hm', _, rfl⟩ := ServiceV.machine_cut h hx; exact (Ty.keysKeyable_le K.le (hm m hm').2).symm.trans (chk.keysKeyable.2.1 m hm'),
      pendingTys_cut h ▸ fun t ht => (Ty.keysKeyable_le K.le (hst t (by simp [ServiceIn.stateTys, ht]))).symm.trans (chk.keysKeyable.2.2 t ht)⟩
    wireKeysKeyable := ServiceV.wireTys_cut h ▸ fun t ht => (Ty.keysKeyable_le K.le (hwr t ht)).symm.trans (chk.wireKeysKeyable t ht)
    wire := by
      rw [ServiceIn.wireOk, ← ServiceV.wireTys_cut h]
      refine List.all_eq_true.2 fun t ht => .trans ?_ (List.all_eq_true.1 chk.wire t ht)
      show (t.encodes K.types && t.comparable K.types) = (t.encodes T && t.comparable T)
      rw [Ty.encodes_le K.le (hwr t ht), Ty.comparable_le K.le (hwr t ht)]
    requests := (congrArg List.Nodup (ServiceV.names_cut h)).mpr chk.requests
    declaredOnce := chk.declaredOnce
    subscriptions := (congrArg List.Nodup (map_pmap_congr SubscriptionV.cut _ v.eventName _ _ fun _ _ => rfl)).mpr chk.subscriptions
    machineNames := (congrArg List.Nodup (map_pmap_congr MachineV.cut _ _ _ _ fun _ _ => rfl)).mpr chk.machineNames
    idle _ hm := by
      obtain ⟨m, hm', hk, rfl⟩ := ServiceV.machine_cut h hm
      have hs := (he.machines m hm').self ValRen.refl
      have := Fun.Rel.app K.rel (f := m.instances) (g := (m.cut hk).instances) (Closure.cut_rel hk.instances hs.instances) (v.initial, ())
        ((v.cut h).initial, ()) ⟨(Ty.rel0_push_right K.le hd).2 (Ty.rel0_refl _ chk.dataComparable _), trivial⟩
      rw [chk.idle m hm'] at this
      obtain ⟨zs, h1, h2⟩ := Ty.relWith_bag.1 this
      cases zs with
      | nil => exact List.nil_perm.1 h2
      | cons => exact h1.elim
    initHolds := by
      rw [← chk.initHolds]
      exact (Step.broken_rulesAt_rel K.rel (RuleV.cuts_rel _ (he.self ValRen.refl).invariants)
        ((Ty.rel0_push_right K.le hd).2 (Ty.rel0_refl _ chk.dataComparable _))).symm }

end Cut

end Tazuna.Ir
