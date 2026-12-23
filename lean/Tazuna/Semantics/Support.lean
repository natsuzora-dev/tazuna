import Tazuna.Semantics.StepReorder

namespace Tazuna.Ir

variable {T : Program}

def PartialBijection.Fixes (P : PartialBijection) (n : Nat) : Prop := ∀ c < n, P.rel c c

def PartialBijection.below (n : Nat) : PartialBijection where
  rel a b := a = b ∧ a < n
  func := by rintro _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  inj := by rintro _ _ _ ⟨rfl, _⟩ ⟨rfl, _⟩; rfl

theorem PartialBijection.below_fixes (n : Nat) : (PartialBijection.below n).Fixes n := fun _ h => ⟨rfl, h⟩

theorem PartialBijection.Fixes.mono {P : PartialBijection} {n m : Nat} (h : P.Fixes m) (hnm : n ≤ m) : P.Fixes n :=
  fun c hc => h c (Nat.lt_of_lt_of_le hc hnm)

def Below {α : Type} (self : ValRen → α → Prop) (n : Nat) (x : α) : Prop := ∀ P : PartialBijection, P.Fixes n → self P x

theorem Below.mono {α : Type} {self : ValRen → α → Prop} {n m : Nat} {x : α} (h : Below self n x) (hnm : n ≤ m) :
    Below self m x :=
  fun P hP => h P (hP.mono hnm)

section Self
variable {n : Nat} {P : PartialBijection}

theorem IdV.self_of_below {a b : IdV} (h : IdV.Rel (PartialBijection.below n) a b) (hP : P.Fixes n) : IdV.Rel P a a := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, ⟨rfl, hc⟩, rfl, rfl⟩
  · exact .inl ⟨s, rfl, rfl⟩
  · exact .inr ⟨c, c, i, hP c hc, rfl, rfl⟩

theorem Multi.self_of {α β : Type} {r : α → β → Prop} {s : α → α → Prop} (h : ∀ a b, r a b → s a a)
    {xs : List α} {ys : List β} : Multi r xs ys → Multi s xs xs
  | ⟨_, hz, _⟩ => Multi.of_forall2 (forall2_self_of h hz)

theorem Ty.self_of_below (hP : P.Fixes n) : (t : Ty) → t.comparable T = true → {x y : t.den0 T} →
    Ty.rel0 (PartialBijection.below n) t x y → Ty.rel0 P t x x
  | .int, _, _, _, _ => Ty.relWith_int.2 rfl
  | .str, _, _, _, _ => Ty.relWith_str.2 rfl
  | .span, _, _, _, _ => Ty.relWith_span.2 rfl
  | .bool, _, _, _, _ => Ty.relWith_bool.2 rfl
  | .point _, _, _, _, _ => Ty.relWith_point.2 (PartialBijection.point_of_eq rfl)
  | .param _, _, _, _, _ => by simp only [Ty.rel0, Ty.relWith]
  | .list t, hw, _, _, h =>
    Ty.relWith_list.2 (forall2_self_of (fun _ _ => Ty.self_of_below hP t hw) (Ty.relWith_list.1 h))
  | .bag t, hw, _, _, h => Ty.relWith_bag.2 (Multi.self_of (fun _ _ => Ty.self_of_below hP t hw) (Ty.relWith_bag.1 h))
  | .table k v, hw, _, _, h => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at hw
    exact Ty.relWith_table.2 (Multi.self_of (fun _ _ hab =>
      ⟨Ty.self_of_below hP k hw.1 hab.1, Ty.self_of_below hP v hw.2 hab.2⟩) (Ty.relWith_table.1 h))
  | .tuple ts, hw, _, _, h => Ty.relWith_tuple.2 (Dens.rel2_self_of
      (r := fun t _ x y => Ty.rel0 (PartialBijection.below n) t x y)
      (fun t m _ _ h => Ty.self_of_below hP t (Ty.comparables_iff.1 hw t m) h) (Ty.relWith_tuple.1 h))
  | .adt _ _, hw, _, _, h => by
    have ho := Ty.comparable_adt_iff.1 hw
    exact Ty.relWith_adt.2 (Alts.rel2_self_of
      (r := fun _ x y => Ty.relsWith (Dsl.rel0 (PartialBijection.below n)) (PartialBijection.below n) _ x y)
      (fun _ _ _ h => Dens.rel2_self_of (r := fun t _ x y => Ty.rel0 (PartialBijection.below n) t x y)
        (fun t m _ _ h => Ty.self_of_below hP t (ho _ (List.get_mem _ _) t m) h) h) (Ty.relWith_adt.1 h))
  | .id, _, _, _, h => Ty.relWith_id.2 (IdV.self_of_below (Ty.relWith_id.1 h) hP)
  | .dsl k _, hw, _, _, h => by
    cases k <;> simp at hw
    refine Ty.relWith_dsl.2 ?_
    obtain ⟨rfl, hc⟩ := Ty.relWith_dsl.1 h
    exact hP _ hc
  | .fn .., hw, _, _, _ => by simp at hw
termination_by t => t.size T

end Self

namespace Step

variable {v : ServiceV T}

structure Acc.Self (P : ValRen) (a : Acc v) : Prop where
  rel : Acc.Rel ⟨P, PartialBijection.refl⟩ a a
  pending : ∀ p ∈ a.state.pending, Pending.Rel ⟨P, PartialBijection.refl⟩ p p
  own : ∀ x ∈ a.own, OwnRequestV.Rel P x.1 x.1

theorem start_self {P : ValRen} {a : Acc v} (ha : Acc.Self P a) {reqs : List (Requester T × RequestV T v.event)}
    (he : ∀ x ∈ reqs, Started.Rel P x x) (hok : ∀ x ∈ reqs, ReqOk v x.2) : Acc.Self P (start a reqs hok) := by
  obtain ⟨ps, hps⟩ := writes_of_declared v.declared (externalRequests reqs) a.state.nextId fun x hx => by
    obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
    obtain ⟨snd, req⟩ := x
    cases req with
    | external r => exact ⟨r, rfl, hok _ hm⟩
    | own => simp [RequestV.isExternal] at hr
  rw [start_requests a reqs hok ps hps]
  have hnew : ∀ p ∈ ps, Pending.Rel ⟨P, PartialBijection.refl⟩ p p := by
    intro p hp
    obtain ⟨x, hx, r, o, hr, -, rfl⟩ := forall2_mem_right hps p hp
    obtain ⟨hs, hrr⟩ := he x.1 (List.mem_filter.1 (List.fst_mem_of_mem_zipIdx hx)).1
    rw [hr] at hrr
    cases hrr with
    | external hrr => exact ⟨rfl, hs, rfl, hrr⟩
  obtain ⟨⟨⟨hdata, hmach, hpend, hnow⟩, hev, hout, hown⟩, hpi, hoi⟩ := ha
  have hqi : ∀ x ∈ queuedOk reqs hok, OwnRequestV.Rel P x.1 x.1 := fun x hx => by
    have hx' : x.1 ∈ queuedOf reqs := queuedOk_val reqs hok ▸ List.mem_map_of_mem hx
    obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.1 hx'
    exact OwnRequestV.rel_iff.2 (RequestV.own?_eq_some hyx ▸ (he y hy).2)
  refine ⟨⟨⟨hdata, hmach, hpend.append (Multi.of_forall2 (forall2_refl_of hnew)), hnow⟩,
    hev, hout.append (Multi.of_forall2 (forall2_refl_of fun o ho => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ho; exact Pending.rel_line (hnew p hp))),
    hown.append (Multi.of_forall2 (forall2_refl_of hqi))⟩, fun p hp => ?_, fun x hx => ?_⟩
  · exact (List.mem_append.1 hp).elim (hpi p) (hnew p)
  · exact (List.mem_append.1 hx).elim (hoi x) (hqi x)

section Machine
variable {d e : Ty} {n : Nat}

theorem machineStep_self {m : MachineV T d e} (hm : m.Equivariant) {data : d.den0 T}
    (hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P d data data) (now : Int) {ev : e.den0 T}
    (hev : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P e ev ev) {insts : Instances m}
    (hl : ∀ P : PartialBijection, P.Fixes n → Instances.Rel P insts insts) :
    ∀ x ∈ (machineStep data now ev m insts).2, ∀ P : PartialBijection, P.Fixes n → Started.Rel P x x := by
  intro x hx P hP
  simp only [machineStep, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨_, ⟨k, hk, rfl⟩, hx⟩ := hx
  have hk0 : k ∈ (show List (m.key.den0 T) from m.instances.fn (data, ())) :=
    mem_of_mem_dedupBy _ _ ((List.mergeSort_perm _ _).mem_iff.1 hk)
  have hb : Multi (Ty.rel0 (PartialBijection.below n) m.key) (show List (m.key.den0 T) from m.instances.fn (data, ()))
      (m.instances.fn (data, ())) :=
    Ty.relWith_bag.1 ((hm.self _).instances.app (.refl T) (data, ()) (data, ()) ⟨hdata _ (PartialBijection.below_fixes n), trivial⟩)
  obtain ⟨k', -, hkk⟩ := hb.mem_left hk0
  have hks : Ty.rel0 P m.key k k := Ty.self_of_below hP m.key hm.key hkk
  exact forall2_self (reactKey_rel hm (hl P hP) (hdata P hP) (PartialBijection.point_of_eq rfl) (hev P hP) hks).2 x hx

theorem reactMachines_self {data : d.den0 T} (hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P d data data) (now : Int)
    {ev : e.den0 T} (hev : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P e ev ev) : {ms : List (MachineV T d e)} →
    (∀ m ∈ ms, m.Equivariant) → (l : Machines ms) → (∀ P : PartialBijection, P.Fixes n → Machines.Rel P l l) →
    ∀ x ∈ (reactMachines data now ev l).2, ∀ P : PartialBijection, P.Fixes n → Started.Rel P x x
  | [], _, .nil, _, x, hx => by simp [reactMachines] at hx
  | _ :: _, hms, .cons insts rest, hl, x, hx => by
    simp only [reactMachines, List.mem_append] at hx
    rcases hx with hx | hx
    · exact machineStep_self (hms _ List.mem_cons_self) hdata now hev
        (fun P hP => (hl P hP).1) x hx
    · exact reactMachines_self hdata now hev (fun m h => hms m (List.mem_cons_of_mem _ h)) rest
        (fun P hP => (hl P hP).2) x hx

end Machine

variable {v : ServiceV T} {n : Nat}

theorem react_self (hv : v.Equivariant) {s : State v}
    (hs : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.data s.data s.data ∧ Machines.Rel P s.machines s.machines)
    {ev : v.event.den0 T} (hev : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.event ev ev) :
    ∀ x ∈ (react s ev).2, ∀ P : PartialBijection, P.Fixes n → Started.Rel P x x := by
  have hdata : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.data (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) :=
    fun P hP => (hv.self P).apply.app (.refl T) _ _
      ⟨Ty.relWith_prelude.2 ⟨(hs P hP).1, Ty.relWith_point.2 (PartialBijection.point_of_eq rfl), trivial⟩, hev P hP, trivial⟩
  intro x hx P hP
  simp only [react, List.mem_append] at hx
  rcases hx with hx | hx
  · exact reactMachines_self hdata s.now hev hv.machines s.machines
      (fun P hP => (hs P hP).2) x hx P hP
  · simp only [List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, hy, req, he, rfl⟩ := hx
    have hl := RequestFun.apply_rel (.refl T) (forall2_self (hv.self P).reactions y hy).react
      (xs := (.inl (v.apply.fn (.inl (s.data, s.now, ()), ev, ()), s.now, ()), ev, ()))
      (ys := (.inl (v.apply.fn (.inl (s.data, s.now, ()), ev, ()), s.now, ()), ev, ()))
      (Ty.relWith_tuple.2 ⟨Ty.relWith_prelude.2 ⟨hdata P hP, Ty.relWith_point.2 (PartialBijection.point_of_eq rfl), trivial⟩,
        hev P hP, trivial⟩)
    exact ⟨.reaction _, Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hl) req he)⟩

theorem applyEvents_self [Runnable v] (hv : v.Equivariant) (n : Nat) :
    (evs : List (v.event.den0 T)) → (a : Acc v) → Below Acc.Self n a →
    (∀ ev ∈ evs, ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.event ev ev) → Below Acc.Self n (applyEvents a evs)
  | [], _, ha, _ => ha
  | ev :: evs, a, ha, hev => by
    rw [applyEvents_cons]
    have hev1 : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.event ev ev := hev ev List.mem_cons_self
    refine applyEvents_self hv n evs _ (fun P hP => ?_) (fun e he => hev e (List.mem_cons_of_mem _ he))
    obtain ⟨hA, hp, ho⟩ := ha P hP
    have hr := react_rel hv (R := ⟨P, PartialBijection.refl⟩) hA.1 (hev1 P hP)
    obtain ⟨_, hevs, hout, hown⟩ := hA
    exact start_self (a := (a.applied ev).1) ⟨⟨hr.1, hevs.append (Multi.cons (hev1 P hP) Multi.nil), hout, hown⟩,
      fun p hp' => hp p (by simpa [Acc.applied, react] using hp'), ho⟩
      (react_self hv (s := a.state) (fun P hP => ⟨(ha P hP).1.1.1, (ha P hP).1.1.2.1⟩) hev1 · · P hP) _

theorem below_fresh {n k : Nat} {a : Acc v} (h : Below Acc.Self n a) :
    Below Acc.Self n { a with state := { a.state with fresh := k } } := fun P hP => by
  obtain ⟨⟨hst, hevs, hout, hown⟩, hp, hoi⟩ := h P hP
  exact ⟨⟨hst, hevs, hout, hown⟩, hp, hoi⟩

theorem Acc.Self.sub_own {P : ValRen} {a : Acc v} (h : Acc.Self P a) {xs : List (OwnSend v)}
    (hxs : ∀ x ∈ xs, x ∈ a.own) : Acc.Self P { a with own := xs } := by
  obtain ⟨⟨hst, hevs, hout, -⟩, hp, hoi⟩ := h
  exact ⟨⟨hst, hevs, hout, Multi.of_forall2 (forall2_refl_of fun x hx => hoi x (hxs x hx))⟩, hp,
    fun x hx => hoi x (hxs x hx)⟩

theorem runCommand_self [Runnable v] (hv : v.Equivariant) {a : Acc v}
    (ha : Below Acc.Self (a.state.fresh + 1) a) {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands)
    {i : x.payload.den0 T}
    (hi : ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) → Ty.rel0 P x.payload i i)
    {f : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    (hf : ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) → Fun.Rel P f f) :
    ∀ b, runCommand a x i f = .ok b → Below Acc.Self (a.state.fresh + 1) b := by
  intro b h
  have hdec : ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) →
      Ty.rel0 P (Ty.result (.list v.event) x.rejection) (x.decide.fn (ownCtx a.state a.state.data i, ()))
        (x.decide.fn (ownCtx a.state a.state.data i, ())) := fun P hP => by
    have hA := ha P hP
    exact ((CommandEntry.rel_self P).1 (hv.ownCommand P hx)).2.2.1.app (.refl T) _ _
      ⟨Ty.relWith_prelude.2 ⟨hA.1.1.1, hi P hP, Ty.relWith_point.2 (PartialBijection.point_of_eq rfl),
        Ty.relWith_dsl.2 (hP _ (Nat.lt_succ_self _)), trivial⟩, trivial⟩
  have ha1 : Below Acc.Self (a.state.fresh + 1) { a with state := { a.state with fresh := a.state.fresh + 1 } } :=
    below_fresh ha
  unfold runCommand execCommand at h
  cases had : rulesBroken x.validates i with
  | some _ => simp [had] at h
  | none =>
    simp only [had] at h
    revert hdec h
    generalize x.decide.fn (ownCtx a.state a.state.data i, ()) = d
    intro hdec h
    match d, hdec with
    | .inl (evs, ()), hdec =>
      simp only [bind, Except.bind] at h
      have hevs : ∀ ev ∈ (show List (v.event.den0 T) from evs), ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) → Ty.rel0 P v.event ev ev :=
        fun ev hev P hP => forall2_self (Ty.relWith_list.1 (Ty.relWith_prelude.1 (hdec P hP)).1) ev hev
      have hs3 := applyEvents_self hv _ evs _ ha1 hevs
      split at h
      · cases h
      · next r heq =>
        split at heq
        · cases heq
        cases heq
        simp only at h
        cases h
        have hans : ∀ ev ∈ (show List (v.event.den0 T) from f.fn (okNil, ())), ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) → Ty.rel0 P v.event ev ev :=
          fun ev hev P hP => forall2_self (Ty.relWith_list.1 ((hf P hP).app (.refl T) (okNil, ()) (okNil, ()) ⟨okNil_rel, trivial⟩)) ev hev
        exact applyEvents_self hv _ _ _ hs3 hans
    | .inr (.inl (j, ())), hdec =>
      simp only [bind, Except.bind] at h
      have hans : ∀ ev ∈ (show List (v.event.den0 T) from f.fn (.inr (.inl (j, ())), ())), ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) →
          Ty.rel0 P v.event ev ev :=
        fun ev hev P hP => by
          obtain ⟨hj, -⟩ := Ty.relWith_prelude.1 (hdec P hP)
          exact forall2_self (Ty.relWith_list.1 ((hf P hP).app (.refl T) (.inr (.inl (j, ())), ()) (.inr (.inl (j, ())), ())
            ⟨Ty.relWith_prelude.2 ⟨hj, trivial⟩, trivial⟩)) ev hev
      cases h
      exact applyEvents_self hv _ _ _ ha1 hans

theorem runQuery_self [Runnable v] (hv : v.Equivariant) {a : Acc v}
    {n : Nat} (ha : Below Acc.Self n a) {x : OwnQueryV T v.data} (hx : x ∈ v.ownQueries)
    {i : x.payload.den0 T}
    (hi : ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P x.payload i i)
    {f : Fun T (Ty.fn [x.result] (.list v.event))} (hf : ∀ P : PartialBijection, P.Fixes n → Fun.Rel P f f) :
    ∀ b, runQuery a x i f = .ok b → Below Acc.Self n b := by
  intro b h
  unfold runQuery at h
  cases had : rulesBroken x.validates i with
  | some _ => simp [had] at h
  | none =>
    simp only [had] at h
    have hans : ∀ ev ∈ (show List (v.event.den0 T) from f.fn (x.resolve.fn (ownQueryContext a.state a.state.data i, ()), ())),
        ∀ P : PartialBijection, P.Fixes n → Ty.rel0 P v.event ev ev := fun ev hev P hP => by
      have hA := ha P hP
      exact forall2_self (Ty.relWith_list.1 ((hf P hP).app (.refl T) (x.resolve.fn (ownQueryContext a.state a.state.data i, ()), ())
        (x.resolve.fn (ownQueryContext a.state a.state.data i, ()), ()) ⟨((QueryEntry.rel_self P).1 (hv.ownQuery P hx)).2.2.app (.refl T) _ _
        ⟨Ty.relWith_prelude.2 ⟨hA.1.1.1, hi P hP, Ty.relWith_point.2 (PartialBijection.point_of_eq rfl), trivial⟩, trivial⟩,
          trivial⟩)) ev hev
    cases h
    exact applyEvents_self hv _ _ a ha hans

theorem start_fresh : (reqs : List (Requester T × RequestV T v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) → (a : Acc v) →
    (start a reqs hok).state.fresh = a.state.fresh
  | [], _, _ => rfl
  | (_, .external _) :: reqs, _, a => start_fresh reqs _ (a.request _ _ _)
  | (_, .own _) :: reqs, _, _ => start_fresh reqs _ _

theorem applyEvents_fresh [Runnable v] : (evs : List (v.event.den0 T)) → (a : Acc v) →
    (applyEvents a evs).state.fresh = a.state.fresh
  | [], _ => rfl
  | _ :: evs, _ => by rw [applyEvents_cons, applyEvents_fresh evs, start_fresh]; rfl

theorem runCommand_fresh [Runnable v] {a b : Acc v} {x : OwnCommandV T v.data v.event}
    {i : x.payload.den0 T} {f : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))}
    (h : runCommand a x i f = .ok b) : b.state.fresh = a.state.fresh + 1 := by
  unfold runCommand execCommand at h
  cases had : rulesBroken x.validates i with
  | some _ => simp [had] at h
  | none =>
    simp only [had] at h
    generalize x.decide.fn (ownCtx a.state a.state.data i, ()) = d at h
    match d with
    | .inl (evs, ()) =>
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      · next r heq =>
        split at heq
        · cases heq
        cases heq
        simp only at h
        cases h
        exact (applyEvents_fresh _ _).trans (applyEvents_fresh _ _)
    | .inr (.inl (j, ())) =>
      simp only [bind, Except.bind] at h
      cases h
      exact applyEvents_fresh _ _

theorem runQuery_fresh [Runnable v] {a b : Acc v} {x : OwnQueryV T v.data} {i : x.payload.den0 T}
    {f : Fun T (Ty.fn [x.result] (.list v.event))} (h : runQuery a x i f = .ok b) : b.state.fresh = a.state.fresh := by
  unfold runQuery at h
  split at h
  · cases h
  · cases h; exact applyEvents_fresh _ _

theorem OwnRequestV.rel_command_inv {P : ValRen} {e : Ty} {n : HandleName} {i j : Ty} {x x' : i.den0 T} {hc : i.comparable T = true}
    {f f' : Fun T (Ty.fn [Ty.result Ty.nil j] (.list e))}
    (h : OwnRequestV.Rel P (.command n i j x f hc) (.command n i j x' f' hc)) :
    Ty.rel0 P i x x' ∧ Fun.Rel P f f' := by
  cases h; exact ⟨‹_›, ‹_›⟩

theorem OwnRequestV.rel_query_inv {P : ValRen} {e : Ty} {n : HandleName} {i o : Ty} {x x' : i.den0 T} {hc : i.comparable T = true}
    {f f' : Fun T (Ty.fn [o] (.list e))}
    (h : OwnRequestV.Rel P (.query n i o x f hc) (.query n i o x' f' hc)) :
    Ty.rel0 P i x x' ∧ Fun.Rel P f f' := by
  cases h; exact ⟨‹_›, ‹_›⟩

abbrev BelowCounter (a : Acc v) : Prop := Below Acc.Self a.state.fresh a

theorem runOwn_self [Runnable v] (hv : v.Equivariant) {a : Acc v} (ha : BelowCounter a) {e : OwnSend v}
    (he : ∀ P : PartialBijection, P.Fixes a.state.fresh → OwnRequestV.Rel P e.1 e.1) :
    ∀ b, runOwn a e = .ok b → BelowCounter b := by
  intro b h
  obtain ⟨e, _⟩ := e
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩ | ⟨x, hmem, _, _, onResponse, ⟨_, rfl⟩, h⟩
  · have he1 : ∀ P : PartialBijection, P.Fixes (a.state.fresh + 1) → OwnRequestV.Rel P _ _ :=
      fun P hP => he P (hP.mono (Nat.le_succ _))
    have hs := runCommand_self hv (ha.mono (Nat.le_succ _)) hmem
      (fun P hP => (OwnRequestV.rel_command_inv (he1 P hP)).1) (fun P hP => (OwnRequestV.rel_command_inv (he1 P hP)).2) b h
    rw [BelowCounter, runCommand_fresh h]; exact hs
  · have hs := runQuery_self hv ha hmem
      (fun P hP => (OwnRequestV.rel_query_inv (he P hP)).1) (fun P hP => (OwnRequestV.rel_query_inv (he P hP)).2) b h
    rw [BelowCounter, runQuery_fresh h]; exact hs

theorem runOwn_below [Runnable v] (hv : v.Equivariant) {a : Acc v} {req : OwnSend v} {rest : List (OwnSend v)}
    (hown : a.own = req :: rest) (ha : BelowCounter a) {b : Acc v} (hb : runOwn { a with own := rest } req = .ok b) :
    BelowCounter b :=
  runOwn_self hv (a := { a with own := rest })
    (fun P hP => (ha P hP).sub_own fun _ hx => hown ▸ List.mem_cons_of_mem _ hx)
    (fun P hP => (ha P hP).own _ (hown ▸ List.mem_cons_self)) b hb

end Step

end Tazuna.Ir
