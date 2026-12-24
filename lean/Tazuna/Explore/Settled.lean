import Tazuna.Explore.Witness

/-! What holds at every node the search reaches, so that a step that halts leaves the node its key: no counter of the node is
past its state's, and the ids it shows and the deadlines it watches are those its state and time still hold. -/

namespace Tazuna.Explore

variable {T : Ir.Program}

open Tazuna.Ir Tazuna.Ir.Step

variable {v : ServiceV T} {w : Written} {sc : Tries T}

section Events

theorem settle_fresh [Runnable v] {n : Nat} (fuel : Nat) (a : Acc v) (h : n ≤ a.state.fresh) :
    ∀ b, settle fuel a = .ok b → n ≤ b.state.fresh :=
  settle_keeps (fun a => n ≤ a.state.fresh) (fun _ req _ _ ha b hb => by
    obtain ⟨e, _⟩ := req
    rcases runOwn_cases hb with ⟨x, -, _, _, _, -, h⟩ | ⟨x, -, _, _, _, -, h⟩
    · have := runCommand_fresh h; simp only at this; omega
    · have := runQuery_fresh h; simp only at this; omega) fuel a h

theorem applyEvents_fresh_le [Runnable v] {n : Nat} {a : Acc v} {evs : List (v.event.den0 T)} (h : n ≤ a.state.fresh) :
    n ≤ (applyEvents a evs).state.fresh := by rw [applyEvents_fresh]; exact h

theorem fired_fresh_le [Runnable v] {s s' : State v} {t : Option (TimerRef v)} {reqs : List (Requester T × RequestV T v.event)}
    (hf : fire s t = some (s', reqs)) (hok : ∀ x ∈ reqs, ReqOk v x.2) :
    s.fresh ≤ (start { state := s' } reqs hok).state.fresh := by
  rw [start_fresh, show s'.fresh = s.fresh by rw [fire_state hf]]; exact Nat.le_refl _

theorem begins_fresh [Runnable v] {s : State v} {x : Input v} {a : Acc v} (h : begins s x = some a) :
    s.fresh ≤ a.state.fresh := by
  have hi := begins_inv h
  cases x with
  | command i caller payload =>
    have h := hi.2
    unfold execCommand at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h; exact applyEvents_fresh_le (a := { state := { s with fresh := s.fresh + 1 } }) (Nat.le_succ _)
    · cases h
  | query => exact hi.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, e, -, -, rfl⟩ := hi
    exact applyEvents_fresh_le (a := { state := s.filterPending (·.id != to) }) (Nat.le_refl _)
  | event i value => obtain rfl : _ = a := hi; exact applyEvents_fresh_le (a := { state := s }) (Nat.le_refl _)
  | clock advance =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hi
    exact fired_fresh_le hf _
  | timer t =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hi
    exact fired_fresh_le hf _

/-- A step's counter does not go back, and no event it writes holds a counter past it. -/
theorem step_events [Runnable v] (hv : v.Equivariant) (he : v.event.comparable T = true) {s : State v} (hs : StateBelowCounter s)
    {x : Input v} (hx : x.Valid s) : s.fresh ≤ (step v s x).state.fresh ∧ ∀ ev ∈ (step v s x).events,
      ∀ P : PartialBijection, P.Fixes (step v s x).state.fresh → Ty.rel0 P v.event ev ev := by
  refine step_cases (motive := fun r => s.fresh ≤ r.state.fresh ∧ ∀ ev ∈ r.events, ∀ P : PartialBijection,
    P.Fixes r.state.fresh → Ty.rel0 P v.event ev ev) (fun h _ => ⟨by cases h <;> simp [haltState], nofun⟩) (fun a hb => ?_)
  have hbg := begins_of_cascade hb
  have ha := begins_supp hv hs hx hbg
  have hfr := begins_fresh hbg
  unfold finish ended
  split
  · exact ⟨Nat.le_refl _, nofun⟩
  · rename_i b hset
    split
    · exact ⟨Nat.le_refl _, nofun⟩
    · refine ⟨settle_fresh _ a hfr b hset, fun ev hev P hP => ?_⟩
      have hb' := settle_keeps BelowCounter (fun _ _ _ hown ha _ h1 => runOwn_below hv hown ha h1) _ a ha b hset
      obtain ⟨y, hy⟩ := multi_left (hb' _ (PartialBijection.below_fixes _)).rel.2.1 ev hev
      exact Ty.self_of_below hP _ he hy

end Events

section Below

/-- No counter in the node is past its state's. -/
structure NodeBelow (n : Node v) : Prop where
  state : StateBelowCounter n.state
  shown : ∀ i ∈ n.shown, ∀ P : PartialBijection, P.Fixes n.state.fresh → IdV.Rel P i i
  watch : ∀ trs ∈ n.watch, ∀ p ∈ trs, ∀ P : PartialBijection, P.Fixes n.state.fresh → Ty.rel0 P v.event p.1 p.1

theorem machines_ren (hk : ∀ m ∈ v.machines, m.key.comparable T = true ∧ m.state.comparable T = true) {n : Nat} {P : PartialBijection}
    (hP : P.Fixes n) : {ms : List (MachineV T v.data v.event)} → (∀ m ∈ ms, m ∈ v.machines) → {l : Machines ms} →
    (∀ P : PartialBijection, P.Fixes n → Machines.Rel P l l) → Machines.Renaming P l l
  | [], _, .nil, _ => .nil
  | m :: _, hm, .cons _ _, h => Machines.renaming_cons.2 ⟨forall2_refl_of fun i hi =>
      insts_self (hk m (hm m List.mem_cons_self)).1 (hk m (hm m List.mem_cons_self)).2 (fun P hP => (h P hP).1) i hi P hP,
    machines_ren hk hP (fun m' h' => hm m' (List.mem_cons_of_mem _ h')) fun P hP => (h P hP).2⟩

theorem stateIds_self (chk : Ir.Checked v) {s : State v} (hs : StateBelowCounter s) {i : IdV}
    (hi : i ∈ stateLeaves idLeaf s) {P : PartialBijection} (hP : P.Fixes s.fresh) : IdV.Rel P i i := by
  have hf := PartialBijection.below_fixes s.fresh
  obtain ⟨hd, -, hp⟩ := hs _ hf
  have hr : Multi (IdV.Rel (PartialBijection.below s.fresh)) (stateLeaves idLeaf s) (stateLeaves idLeaf s) :=
    ((leavesIn_rel idLeaf_rel _ _ _ hd).append (machineLeaves_rel (R := ⟨PartialBijection.below s.fresh, .refl⟩) idLeaf_rel
      (machines_ren chk.machinesComparable hf (fun _ h => h) fun P hP => (hs P hP).2.1))).append
      (Multi.flatMap (fun _ _ hab => pendingLeaves_rel (R := ⟨PartialBijection.below s.fresh, .refl⟩) idLeaf_rel hab)
        (Multi.of_forall2 (forall2_refl_of hp)))
  obtain ⟨j, hj⟩ := multi_left hr i hi
  exact IdV.self_of_below hj hP

/-- The inputs tried at the node hold no counter past it. -/
theorem NodeBelow.valid (chk : Ir.Checked v) {n : Node v} (hn : NodeBelow n) (hp : PendingInv n.state) {x : Input v}
    (hx : x ∈ inputsOf sc n) : x.Valid n.state := by
  have hw : ∀ t ∈ v.wireTys, t.comparable T = true := fun t ht => Trace.wire_comparable chk ht
  have hids : ∀ {P : PartialBijection}, P.Fixes n.state.fresh → ∀ count, ∀ i ∈ (n.drawn sc).ids sc count, IdV.Rel P i i := by
    intro P hP count i hi
    rcases nodeIds_shown hi with hi | hi
    · exact hn.shown i hi _ hP
    · cases i with
      | named s => exact .inl ⟨s, rfl, rfl⟩
      | fresh => cases hi
  have hc : ∀ {P : PartialBijection}, P.Fixes n.state.fresh → ∀ {kind owner name p t}, t.comparable T = true →
      ∀ y ∈ cands (domainOf v sc (n.drawn sc) kind owner name) p t, Ty.rel0 P t y y := fun hP _ _ _ p t ht y hy =>
    forall2_self (cands_rel ⟨rfl, rfl, rfl, forall2_refl_of (hids hP _), forall2_refl_of fun _ _ => PartialBijection.point_of_eq rfl, rfl⟩ p t ht) y hy
  simp only [inputsOf, asked, arriving, List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with (⟨j, -, c, hcl, inp, hinp, rfl⟩ | ⟨j, -, c, -, inp, -, rfl⟩) | ((⟨p, hmem, y, hy, rfl⟩ |
    ⟨j, -, y, hy, rfl⟩) | ⟨t, -, rfl⟩) | hcl
  · exact fun P hP => ⟨hc hP (hw _ Trace.caller_wire) _ hcl, hc hP (hw _ (Trace.command_wire j)) _ hinp⟩
  · trivial
  · have htys := Trace.atShapes_tys (hp p hmem)
    exact fun P hP => hc hP (responseTy_comparable (hw _ htys.2.1) fun j hj => hw _ (htys.2.2 j hj)) _ hy
  · exact fun P hP => hc hP (hw _ (Trace.subscribe_wire j)) _ hy
  · trivial
  · simp only [timerLines, List.mem_flatMap, List.mem_map] at hcl
    obtain ⟨j, -, inst, -, rfl⟩ := hcl
    trivial

theorem NodeBelow.init (hv : v.Equivariant) : NodeBelow (Node.init v) :=
  ⟨init_supp hv, nofun, fun trs h p hp => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; cases hp⟩

theorem NodeBelow.next [Runnable v] (chk : Ir.Checked v) (hv : v.Equivariant) {n n' : Node v} (hn : NodeBelow n)
    (hp : PendingInv n.state) {x : Input v} (hx : x ∈ inputsOf sc n) (h : (move w n x).next = some n') : NodeBelow n' := by
  rcases move_next_taken_or h with ht | rfl
  · have hval := hn.valid chk hp hx
    have hst := step_supp hv hn.state x hval
    obtain ⟨hfr, hev⟩ := step_events hv (comparable_data chk).2 hn.state hval
    obtain rfl := move_next_taken h ht
    refine ⟨hst, fun i hi P hP => ?_, fun trs' htrs p hp P hP => ?_⟩
    · simp only [shownNext, sortIds, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter] at hi
      exact stateIds_self chk hst (List.contains_iff_mem.1 hi.2) hP
    · simp only [watchNext, List.map_map, List.mem_map] at htrs
      obtain ⟨⟨deadline, trs⟩, hz, rfl⟩ := htrs
      simp only [Function.comp, watchStep, List.mem_append, List.mem_filter, List.mem_map] at hp
      rcases hp with ⟨hp, -⟩ | ⟨ev, ⟨he, -⟩, rfl⟩
      · exact hn.watch trs (List.of_mem_zip hz).2 p hp P (hP.mono hfr)
      · exact hev ev he P hP
  · exact hn

end Below

section Settled

/-- The renaming that fixes the counters below `n` and moves the rest up by one. -/
def bump (n : Nat) : PartialBijection where
  rel a b := (a < n ∧ b = a) ∨ (n ≤ a ∧ b = a + 1)
  func := by rintro a b b' (⟨h, rfl⟩ | ⟨h, rfl⟩) (⟨h', rfl⟩ | ⟨h', rfl⟩) <;> omega
  inj := by rintro a a' b (⟨h, e⟩ | ⟨h, e⟩) (⟨h', e'⟩ | ⟨h', e'⟩) <;> omega

theorem bump_mono (n : Nat) : (bump n).Mono := by
  intro a b a' b' h h'
  have : (a < a' ↔ b < b') ∧ (a = a' ↔ b = b') := by
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> omega
  rcases Nat.lt_trichotomy a a' with ha | ha | ha
  · rw [Nat.compare_eq_lt.2 ha, Nat.compare_eq_lt.2 (this.1.1 ha)]
  · rw [Nat.compare_eq_eq.2 ha, Nat.compare_eq_eq.2 (this.2.1 ha)]
  · rw [Nat.compare_eq_gt.2 ha, Nat.compare_eq_gt.2 (by omega)]

theorem refl_mono : PartialBijection.refl.Mono := by rintro _ _ _ _ rfl rfl; rfl

/-- A node with its state's counter moved on has its key. -/
theorem NodeBelow.key_bump (chk : Ir.Checked v) {n : Node v} (hn : NodeBelow n) :
    (⟨{ n.state with fresh := n.state.fresh + 1 }, n.shown, n.watch⟩ : Node v).key = n.key := by
  have hP : (bump n.state.fresh).Fixes n.state.fresh := fun c hc => .inl ⟨hc, rfl⟩
  obtain ⟨hd, -, hp⟩ := hn.state _ hP
  refine Eq.symm (link_key (a := n) (b := ⟨{ n.state with fresh := n.state.fresh + 1 }, n.shown, n.watch⟩) ⟨⟨bump n.state.fresh, .refl⟩, bump_mono _, refl_mono, StateRen.of ⟨hd,
    machines_ren chk.machinesComparable hP (fun _ h => h) fun P hP => (hn.state P hP).2.1, forall2_refl_of hp,
    PartialBijection.point_of_eq rfl, fun k => .inr ⟨Nat.le_add_right _ _, Nat.add_right_comm _ _ _⟩, fun _ => rfl⟩,
    forall2_refl_of fun i hi => hn.shown i hi _ hP, forall2_refl_of fun trs ht => forall2_refl_of fun p hp =>
      ⟨hn.watch trs ht p hp _ hP, PartialBijection.point_of_eq rfl⟩⟩)

structure Settled (n : Node v) : Prop where
  below : NodeBelow n
  shown : sortIds (n.shown.filter (stateLeaves idLeaf n.state).contains) = n.shown
  watched : n.watch.length = v.deadlines.length
  due : ∀ q ∈ v.deadlines.zip n.watch, ∀ p ∈ q.2, ¬ n.state.now > p.2 + (q.1.within : Int)

theorem Settled.init (hv : v.Equivariant) : Settled (Node.init v) :=
  ⟨.init hv, by simp [Node.init, sortIds], by simp [Node.init], fun q hq p hp => by
    obtain ⟨_, -, h⟩ := List.mem_map.1 (List.of_mem_zip hq).2
    rw [← h] at hp; cases hp⟩

theorem eraseDups_sublist {α : Type} [BEq α] : (xs : List α) → xs.eraseDups.Sublist xs
  | [] => by simp
  | x :: xs => by
    rw [List.eraseDups_cons]
    exact ((eraseDups_sublist _).trans List.filter_sublist).cons_cons x
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem eraseDups_eraseDups {α : Type} [BEq α] [LawfulBEq α] : (xs : List α) → xs.eraseDups.eraseDups = xs.eraseDups
  | [] => by simp
  | x :: xs => by
    rw [List.eraseDups_cons, List.eraseDups_cons, List.filter_eq_self.2 fun y hy =>
      (List.mem_filter.1 (List.mem_eraseDups.1 hy)).2, eraseDups_eraseDups]
termination_by xs => xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem sortIds_fixed (p : IdV → Bool) (xs : List IdV) : sortIds ((sortIds (xs.filter p)).filter p) = sortIds (xs.filter p) := by
  have hall : ∀ i ∈ sortIds (xs.filter p), p i = true := fun i hi => by
    simp only [sortIds, List.mem_eraseDups, List.mem_mergeSort, List.mem_filter] at hi
    exact hi.2
  rw [List.filter_eq_self.2 hall]
  unfold sortIds
  rw [List.mergeSort_of_pairwise (le := IdV.le) ((List.pairwise_mergeSort (le := IdV.le) (fun _ _ _ => IdV.le_trans) IdV.le_total _).sublist (eraseDups_sublist _)),
    eraseDups_eraseDups]

theorem Settled.next [Runnable v] (chk : Ir.Checked v) (hv : v.Equivariant) {n n' : Node v} (hn : Settled n)
    (hi : PendingInv n.state) {x : Input v} (hx : x ∈ inputsOf sc n) (h : (move w n x).next = some n') : Settled n' := by
  have hb := hn.below.next chk hv hi hx h
  rcases move_next_taken_or h with ht | rfl
  · obtain rfl := move_next_taken h ht
    refine ⟨hb, sortIds_fixed _ _, by simp [watchNext, hn.watched], fun q hq p hp => ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hq
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.1 hj
    obtain ⟨trs, -, he⟩ := watch_next_get h1 h2
    rw [he] at hp
    simp only [watchStep, List.mem_append, List.mem_filter, List.mem_map] at hp
    rcases hp with ⟨-, hp⟩ | ⟨ev, -, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      exact hp.1
    · show ¬ (step v n.state x).state.now > (step v n.state x).state.now + _
      omega
  · exact hn

theorem Reach.settled [Runnable v] (chk : Ir.Checked v) (hv : v.Equivariant) {k : Nat} {n : Node v} (h : Reach w sc k n) :
    Settled n := by
  induction h with
  | init => exact .init hv
  | step hr hx hn ih => exact ih.next chk hv hr.inv hx hn

/-- A halted step that shows no id leaves the watched deadlines and the shown ids. -/
theorem Settled.halted {n : Node v} (hn : Settled n) {x : Input v} {r : Stepped v} (hs : r.state.now = n.state.now)
    (hl : stateLeaves idLeaf r.state = stateLeaves idLeaf n.state) (he : r.events = [])
    (hi : (r.shownIds x).all IdV.isNamed = true) : watchNext n r = ([], n.watch) ∧ shownNext n x r = n.shown := by
  constructor
  · have hstep : ∀ q ∈ v.deadlines.zip n.watch, watchStep q.1 r.moment q.2 = (false, q.2) := fun q hq => by
      have hd := hn.due q hq
      have ht : r.moment.time = n.state.now := hs
      have hev : r.moment.events = [] := he
      simp only [watchStep, ht, hev, List.filter_nil, List.map_nil, List.append_nil, DeadlineV.meets, List.any_nil,
        Bool.not_false, Bool.and_true, Prod.mk.injEq]
      exact ⟨by simpa using fun a b h => Int.not_lt.1 (hd (a, b) h),
        List.filter_eq_self.2 fun p hp => by simpa using Int.not_lt.1 (hd p hp)⟩
    have hmap : (v.deadlines.zip n.watch).map (fun (deadline, trs) => watchStep deadline r.moment trs) =
        (v.deadlines.zip n.watch).map fun q => (false, q.2) := List.map_congr_left hstep
    simp only [watchNext, hmap, Prod.mk.injEq]
    constructor
    · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro p hp
      have := List.fst_mem_of_mem_zipIdx hp
      obtain ⟨q, -, h⟩ := List.mem_map.1 this
      simp [← h]
    · rw [List.map_map]
      exact List.map_snd_zip (Nat.le_of_eq hn.watched)
  · have : (r.shownIds x).filter (!IdV.isNamed ·) = [] :=
      List.filter_eq_nil_iff.2 fun i h => by simp [List.all_eq_true.1 hi i h]
    rw [shownNext, this, List.append_nil, hl]
    exact hn.shown

end Settled

end Tazuna.Explore
