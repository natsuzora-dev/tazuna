import Tazuna.Prove.Rests
import Tazuna.Prove.Sound
import Tazuna.Questions.Whole
import Tazuna.Questions.Word

/-! **What the verdicts about a spec say of the spec.** -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions

variable {spec : Spec}

/-- A question that ended as `open` is not true: the state shown is one with all that is given, and there the
rule does not hold after the move. -/
theorem open_not_true {q : Question} {e : Env Run q.us.tys} (h : Breaks q.us (q.breaks (keeps [])) e) : ¬ q.True := fun ht => by
  obtain ⟨hc, hp⟩ := Question.breaks_iff.1 h.2
  rw [ht e h.1 fun p hm => (is_iff h.1).1 (hp p hm (by cases p.label with | none => rfl | some l => cases l <;> rfl))] at hc
  cases hc

structure Holds (qs : List Question) (cells : List (Answered [])) : Prop where
  questions : cells.map (·.q) = qs
  given : ∀ c, c ∈ cells → c.Given

private theorem Holds.cons {qs : List Question} {cells : List (Answered [])} {c : Answered []} (h : Holds qs cells)
    (hc : c.Given) : Holds (c.q :: qs) (c :: cells) :=
  ⟨congrArg (c.q :: ·) h.questions, fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact hc
    · exact h.given d hd⟩

private theorem merge_ok {left : List RuleOf} {asked : Answered [] → Bool} : ∀ {cells : List (Answered [])} {as : List (Answered left)},
    as.map (·.q) = (cells.filter asked).map (·.q) → (∀ a, a ∈ as → a.Given) →
    (∀ c, c ∈ cells → c.Given) → Holds (cells.map (·.q)) (merge asked cells as)
  | [], _, _, _, _ => by rw [merge]; exact ⟨rfl, nofun⟩
  | c :: cs, as, h, ha, hc => by
    have hcs := fun d hd => hc d (List.mem_cons_of_mem _ hd)
    cases hasked : asked c with
    | true =>
      rw [List.filter_cons_of_pos hasked] at h
      cases as with
      | nil => cases h
      | cons a as =>
        obtain ⟨h1, h2⟩ := List.cons.inj h
        have rest := merge_ok h2 (fun b hb => ha b (List.mem_cons_of_mem _ hb)) hcs
        have hq : (c.again a).q = c.q := by unfold Answered.again; split <;> rfl
        rw [List.map_cons, ← hq]
        rw [merge]; rotate_left; exact hasked
        refine rest.cons fun uses picks hs => hq ▸ ?_
        unfold Answered.again at hs
        split at hs
        · rename_i how; cases hs; exact (show a.q = c.q from h1) ▸ ha a (List.mem_cons_self ..) _ _ how
        · exact hc c (List.mem_cons_self ..) uses picks hs
    | false =>
      rw [List.filter_cons_of_neg (by simp [hasked])] at h
      rw [merge]
      · exact (merge_ok h ha hcs).cons (hc c (List.mem_cons_self ..))
      · exact fun _ _ h => nomatch hasked.symm.trans h

theorem spread_ok {order : List RuleOf} {qs : List Question} : ∀ {n : Nat} {bad : List RuleOf}
    {cells cells' : List (Answered [])}, Holds qs cells → (spread order n bad cells).Gives cells' → Holds qs cells'
  | 0, _, _, _, hc, h => by obtain rfl := (show _ = _ from h); exact hc
  | n + 1, _, _, _, hc, h => by
      unfold spread at h
      dsimp only at h
      split at h
      · obtain rfl := (show _ = _ from h); exact hc
      · obtain ⟨cells, ⟨as, hq, ha, h1⟩, h⟩ := Plan.gives_bind h
        obtain rfl : merge _ _ as = cells := h1
        exact spread_ok (hc.questions ▸ merge_ok hq ha hc.given) h

theorem whole_ok {js : List (RuleOf × Judged)} (h : (whole spec).Gives js) :
    ∃ cells, js = judge spec cells ∧ Holds (allOf spec) cells := by
  obtain ⟨cells, ⟨as, hq, ha, h1⟩, h⟩ := Plan.gives_bind h
  obtain rfl : as = cells := h1
  obtain ⟨cells, h1, h⟩ := Plan.gives_bind h
  exact ⟨_, (show _ = _ from h).symm, spread_ok ⟨hq, ha⟩ h1⟩

private theorem mem_restingOn {open_ : List RuleOf} {cells : List (Answered [])} {r : RuleOf} (set : List RuleOf) (h : r ∈ set) :
    r ∈ restingOn open_ cells set := by
  fun_induction restingOn open_ cells set with
  | case1 => exact h
  | case2 set c _ ih => exact ih (sub_joined (List.mem_cons_of_mem _ h))

private theorem restingOn_closed {open_ : List RuleOf} {cells : List (Answered [])} (set : List RuleOf) {c : Answered []} (hc : c ∈ cells)
    (ho : c.q.rule ∉ open_) {r : RuleOf} (ht : r ∈ c.uses) (hr : r ∈ restingOn open_ cells set) :
    c.q.rule ∈ restingOn open_ cells set := by
  fun_induction restingOn open_ cells set with
  | case2 _ _ _ ih => exact ih hr
  | case1 set h =>
    have := List.find?_eq_none.1 h c hc
    simp only [Answered.joins, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.contains_eq_mem,
      decide_eq_false_iff_not, decide_eq_true_eq, not_and, not_exists] at this
    exact Classical.byContradiction fun hn => this ⟨hn, ho⟩ r ht hr

private theorem cell_true {c : Answered []} (hn : c.q.us.Named) {uses : List Label} {picks : List Smt.Pick} (hs : c.how = .proved uses picks)
    (hp : Proof c.q uses) {these : RuleOf → Prop} (sub : ∀ r, r ∈ c.uses → these r) : c.q.TrueOf these :=
  fun e he hg => hp.is_true hn e he fun p hm ho => hg p hm fun r hr => sub r (by
    unfold Answered.uses; rw [hs]; exact List.mem_filterMap.2 ⟨_, ho r hr, rfl⟩)

private theorem all_named {q : Questions.Question} (h : q ∈ allOf spec) : q.us.Named := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, _, h⟩ := List.mem_flatMap.1 h; exact questions_named q h
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h; exact words_named q h

/-- The rules that a verdict of `holds` speaks of, and what is known of them: each is assumed, or its proofs
used nothing but them. They are those that rest on no open rule but the assumed ones. -/
private theorem judged {cells : List (Answered [])} (hc : Holds (allOf spec) cells)
    {r : RuleOf} {restsOn : List RuleOf} (h : (r, .holds restsOn) ∈ judge spec cells) :
    ∃ these : RuleOf → Prop, these r ∧ ∀ x, these x → x ∈ restsOn ∨
      x ∉ atStart spec ∧ ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf these := by
  unfold judge at h
  dsimp only at h
  obtain ⟨x, _, he⟩ := List.mem_map.1 h
  clear h
  have h := (Prod.mk.inj he).2
  obtain rfl := (Prod.mk.inj he).1
  clear he
  split at h
  · cases h
  split at h
  · cases h
  obtain rfl := Judged.holds.inj h
  refine ⟨fun y => ∀ o, o ∈ openRules spec cells → y ∈ restingOn (openRules spec cells) cells [o] →
    x ∈ restingOn (openRules spec cells) cells [o], fun _ _ h => h, fun y hy => ?_⟩
  by_cases hyo : y ∈ openRules spec cells
  · refine .inl (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_map.2 ⟨y, hyo, rfl⟩, ?_⟩, rfl⟩)
    simpa using hy y hyo (mem_restingOn _ (List.mem_singleton.2 rfl))
  refine .inr ⟨fun h => hyo (List.mem_filter.2
    ⟨List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ h)), by simp [h]⟩), fun q hq hr => ?_⟩
  have hq' := hq
  rw [← hc.questions] at hq'
  obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hq'
  cases hs : c.how with
  | noProof how =>
    refine absurd (List.mem_filter.2 ⟨List.mem_eraseDups.2 (List.mem_append_right _ (List.mem_map.2 ⟨c, hm, hr⟩)), ?_⟩) hyo
    simp only [Bool.or_eq_true, List.contains_iff_mem]
    exact .inr (List.mem_map.2 ⟨⟨c.q, how⟩, List.mem_filterMap.2 ⟨c, hm, by unfold Answered.unproved; rw [hs]⟩, hr⟩)
  | proved uses picks =>
    exact cell_true (all_named hq) hs (hc.given c hm uses picks hs) fun z hz o ho hzo =>
      hy o ho (hr ▸ restingOn_closed [o] hm (hr ▸ hyo) hz hzo)

/-- Every rule of a company outside, and those that a verdict rests on. -/
def Assumed (restsOn : List RuleOf) (r : RuleOf) : Prop := r.Outside ∨ r ∈ restsOn

private theorem judged_shown {these : RuleOf → Prop} {restsOn : List RuleOf}
    (h : ∀ x, these x → x ∈ restsOn ∨ x ∉ atStart spec ∧ ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf these) :
    ∀ x, these x → Assumed restsOn x ∨ ShownBy spec these x := fun ⟨who, t⟩ hx => by
  cases who with
  | outside x => exact .inl (.inl ⟨x, rfl⟩)
  | service i =>
    refine (h _ hx).imp .inr fun ⟨hs, hq⟩ => ⟨(fun ⟨_, hx⟩ => nomatch hx), fun j hj => ?_⟩
    obtain rfl : i = j := Who.service.inj hj
    refine ⟨fun hb => hs (List.mem_flatMap.2 ⟨j, List.mem_finRange _, List.mem_map.2 ⟨t, hb, rfl⟩⟩), fun q hm ht => ?_⟩
    refine hq q (List.mem_append_left _ (List.mem_flatMap.2 ⟨j, List.mem_finRange _, hm⟩)) ?_
    have who : ∀ q, q ∈ questionsOf spec j → q.rule.who = .service j := questions_who
    have := who q hm
    cases hr : q.rule with
    | mk => rw [hr] at this ht; cases this; cases ht; rfl

private theorem everyone_is (q : Peer spec.topics) : q ∈ everyone spec ↔
    (∃ j : Fin spec.services.length, q = ⟨spec.services[j].party, .service j⟩) ∨ q ∈ outsidePeers spec := by
  simp only [everyone, List.mem_append, List.mem_map, List.mem_finRange, true_and, eq_comm]

private theorem word_shown {these : RuleOf → Prop} {x : Fin spec.externals.length} {d : Deadline spec.topics}
    (hd : d ∈ spec.externals[x].toParty.deadlines)
    (all : ∀ q, q ∈ allOf spec → q.rule = ⟨.outside x, .deadline d.name⟩ → q.TrueOf these) {sh : Shared spec.topics}
    (known : SharedKnown these (everyone spec) sh) : CanMeet spec.externals[x].toParty spec.outside sh d := by
  have hx : (⟨spec.externals[x].toParty, .outside x⟩ : Peer spec.topics) ∈ outsidePeers spec :=
    List.mem_map.2 ⟨x, List.mem_finRange _, rfl⟩
  refine can_settle (p := ⟨spec.externals[x].toParty, .outside x⟩) known hd fun q hm ht => all q ?_ ?_
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hx, hm⟩)
  · obtain ⟨d', _, rfl⟩ := List.mem_map.1 hm
    exact congrArg (RuleOf.mk _) ht

section

variable {js : List (RuleOf × Judged)} {r : RuleOf} {restsOn : List RuleOf}

/-- **A rule holds, if those that it rests on do.** In every run in which the companies outside keep their
word and none of the rules named is broken, it is never broken: whatever is broken beside. -/
theorem holds_if (h : (whole spec).Gives js) (hr : (r, .holds restsOn) ∈ js) {w : World spec}
    (run : Without (Assumed restsOn) w) : Without (· = r) w := by
  obtain ⟨cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  exact (hold_together (judged_shown hall) run).mono fun _ e => e ▸ hr

/-- The step itself: where it is broken in a step of such a run, a promise that it rests on, or one of a
company outside, is broken in the same step. That a deadline is missed in it excuses nobody. -/
theorem holds_in_step_if (h : (whole spec).Gives js) (hr : (r, .holds restsOn) ∈ js) (service : ¬ r.Outside)
    (not : r ∉ restsOn) {w : World spec} (run : Without (Assumed restsOn) w) {e : Event spec} (can : w.can e)
    (promises : ∀ p, Assumed restsOn p → p.IsPromise → ¬ brokenIn w e p) :
    ¬ brokenIn w e r := by
  obtain ⟨cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  exact holds_in_step (judged_shown hall) (hold_together (judged_shown hall) run) can promises hr
    fun ha => ha.elim service not

/-- **A rule that rests on nothing holds**: in every run in which the companies outside keep their word it is
never broken, whatever happens to the other rules of the spec. -/
theorem holds_always (h : (whole spec).Gives js) (hr : (r, .holds []) ∈ js) {w : World spec}
    (run : Without RuleOf.Outside w) : Without (· = r) w :=
  holds_if h hr (run.mono fun _ hr => hr.resolve_right (by simp))

/-- **A deadline of a company outside that holds can be met**: in every such run, whenever it is due, there is
something that the company can say, with its promises kept, that settles it and leaves nothing newly unmet. -/
theorem word_if (h : (whole spec).Gives js) {x : Fin spec.externals.length} {d : Deadline spec.topics}
    (hd : d ∈ spec.externals[x].toParty.deadlines) (hr : (⟨.outside x, .deadline d.name⟩, .holds restsOn) ∈ js)
    (not : ⟨.outside x, .deadline d.name⟩ ∉ restsOn)
    {w : World spec} (run : Without (Assumed restsOn) w) : CanMeet spec.externals[x].toParty spec.outside w.toShared d := by
  obtain ⟨cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  exact word_shown hd ((hall _ hr).resolve_left not).2 (all_shared (hold_together (judged_shown hall) run) everyone_is)

private theorem all_judged (h : (whole spec).Gives js) (all : ∀ x, x ∈ js → x.2 = .holds []) (x : RuleOf) :
    x ∉ atStart spec ∧ ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf fun _ => True := by
  obtain ⟨cells, rfl, hc⟩ := whole_ok h
  have one : ∀ {x}, x ∈ ruleOrder spec cells → x ∉ atStart spec ∧
      ∀ q, q ∈ allOf spec → q.rule = x → q.TrueOf fun _ => True := fun {x} hx => by
    have hm : (x, _) ∈ judge spec cells := List.mem_map.2 ⟨x, hx, rfl⟩
    have := all _ hm
    dsimp only at this
    rw [this] at hm
    obtain ⟨these, hr, hall⟩ := judged hc hm
    obtain ⟨hs, hq⟩ := (hall x hr).resolve_left List.not_mem_nil
    exact ⟨hs, fun q hm he e hf hg => hq q hm he e hf fun p hp _ => hg p hp fun _ _ => trivial⟩
  refine ⟨fun hx => (one (List.mem_eraseDups.2 (List.mem_append_left _ (List.mem_append_right _ hx)))).1 hx,
    fun q hq he => (one (List.mem_eraseDups.2 (List.mem_append_right _ ?_))).2 q hq he⟩
  have hq := hq
  rw [← hc.questions] at hq
  obtain ⟨c, hm, rfl⟩ := List.mem_map.1 hq
  exact List.mem_map.2 ⟨c, hm, he⟩

/-- **A spec of which every rule holds, and rests on nothing.** Take any run of all services together in which the
companies outside keep their word. Nothing was broken in it. In what happens next no service breaks anything,
unless a company breaks a promise in that very step: that it misses a deadline then excuses nobody. Whenever a
deadline of a company is due, the company can meet it. And time can always go on: without the clock moving, the
services and the companies can come to where it may move, with nothing broken as it does. -/
theorem all_hold (h : (whole spec).Gives js) (all : ∀ x, x ∈ js → x.2 = .holds [])
    {w : World spec} (run : Without RuleOf.Outside w) :
    w.Unbroken ∧
    (∀ e, w.can e → (∀ r, r.Outside → r.IsPromise → ¬ brokenIn w e r) → ∀ r, ¬ r.Outside → ¬ brokenIn w e r) ∧
    (∀ x, x ∈ spec.externals → ∀ d, d ∈ x.deadlines → CanMeet x.toParty spec.outside w.toShared d) ∧
    ∃ w' : World spec, w'.Unbroken ∧ w'.now = w.now ∧ w'.can .clock ∧ ∀ r, ¬ brokenIn w' .clock r := by
  have shown : ∀ r : RuleOf, True → r.Outside ∨ ShownBy spec (fun _ => True) r := fun r _ =>
    (judged_shown (restsOn := []) (fun x _ => .inr (all_judged h all x)) r trivial).imp_left fun ha =>
      ha.resolve_right List.not_mem_nil
  have endless : Endless spec :=
    { keeps := fun r _ can promises _ => holds_in_step shown r can promises trivial
      meets := fun r x hx d hd => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact word_shown (x := ⟨i, hi⟩) hd (all_judged h all _).2 (all_shared r everyone_is) }
  have unbroken := hold_together shown run
  exact ⟨unbroken, endless.keeps unbroken, endless.meets unbroken, time_never_stops endless unbroken⟩

/-! `explore` runs one service among others that say anything that keeps their word, though the spec may have them say
less. What holds, holds there too, so no run of `explore` ends against a verdict of `prove`. -/

private theorem alone {these : RuleOf → Prop} (shown : ∀ x, these x → Assumed [] x ∨ ShownBy spec these x)
    {i : Fin spec.services.length} {t : Target} (ht : these ⟨.service i, t⟩) :
    (∀ now, t ∉ brokenNow spec.services[i] (start spec.services[i] now)) ∧
    ∀ v (m : Move spec.services[i]), Reached spec.services[i] (spec.others i) v →
      Next spec.services[i] (spec.others i) v m → t ∉ broken spec.services[i] v m := by
  have shown : ∀ t, these ⟨.service i, t⟩ → t ∉ brokenStart spec.services[i] ∧ AllTrue these (questionsOf spec i) t :=
    fun t ht => ((shown _ ht).resolve_left fun ha => ha.elim (fun ⟨_, hx⟩ => nomatch hx) List.not_mem_nil).2 i rfl
  refine ⟨fun now hb => (shown t ht).1 (start_sub now t hb), fun v m hv next => ?_⟩
  rw [← around_others] at hv next
  exact (alone_kept (around := around spec i) shown hv).2 m next t ht

/-- **A rule of a service that rests on nothing holds in the runs of that service alone** as well. -/
theorem holds_alone (h : (whole spec).Gives js) {i : Fin spec.services.length} {t : Target}
    (hr : (⟨.service i, t⟩, .holds []) ∈ js) :
    (∀ now, t ∉ brokenNow spec.services[i] (start spec.services[i] now)) ∧
    ∀ v (m : Move spec.services[i]), Reached spec.services[i] (spec.others i) v →
      Next spec.services[i] (spec.others i) v m → t ∉ broken spec.services[i] v m := by
  obtain ⟨cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  exact alone (judged_shown hall) hr

/-- **Where every rule holds, each service is right alone.** -/
theorem all_alone (h : (whole spec).Gives js) (all : ∀ x, x ∈ js → x.2 = .holds []) (i : Fin spec.services.length) :
    RightAlone spec.services[i] (spec.others i) :=
  have one := fun t => alone (judged_shown fun x _ => .inr (all_judged h all x)) (i := i) (t := t) trivial
  ⟨fun now => List.eq_nil_iff_forall_not_mem.2 fun t => (one t).1 now,
    fun v m hv next => List.eq_nil_iff_forall_not_mem.2 fun t => (one t).2 v m hv next⟩

/-- **A company outside can meet such a deadline whatever was said**, by parties that keep their word. -/
theorem word_alone (h : (whole spec).Gives js) {x : Fin spec.externals.length} {d : Deadline spec.topics}
    (hd : d ∈ spec.externals[x].toParty.deadlines) (hr : (⟨.outside x, .deadline d.name⟩, .holds []) ∈ js)
    {sh : Shared spec.topics} (run : SharedReached spec.parties sh) :
    CanMeet spec.externals[x].toParty spec.outside sh d := by
  obtain ⟨cells, rfl, hc⟩ := whole_ok h
  obtain ⟨these, hr, hall⟩ := judged hc hr
  rw [← everyone_parties] at run
  exact word_shown hd ((hall _ hr).resolve_left List.not_mem_nil).2 (shared_known run)

end

end Tazuna.Prove
